module

public import PaperLib.Dynamics.ConformalIFS.Basic
public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Basic
public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Continuity
public import PaperLib.Topology.MetricSpace.AssouadSpectrum.InvPowSeq

/-!
# Conformal IFS Cylinder Point Sets and Same-Level Stability

Same-level cylinder point set theory and dimension stability for countable conformal iterated
function systems (CIFSs) on finite-dimensional real inner product spaces:

1. **Cylinder and branch point sets (`Dynamics.IsCylinderPointSet`, `Dynamics.IsBranchPointSet`)**:
   sets selecting a unique point from each level-`n` (respectively level-`1`) cylinder
   `wordMap S w '' X`, with `@[simp]`/`_def`/`_iff` characterizations and interior-point selectors
   (`closure (interior X) = X`).
2. **Global and localized covering comparisons**: uniform multiplicative comparison of global
   external and internal covering numbers, and shifted-radius localized covering comparisons on
   open and closed balls (`R + max R r` with additive constant `C`).
3. **Same-level dimension and spectrum stability**: invariance of `upperBoxDim`, `lowerBoxDim`,
   `assouadDim`, `upperAssouadSpectrum`, `assouadSpectrum`, `quasiAssouadDim`,
   `assouadPhaseTransition`, and `HasThreeParameterAssouadSpectrum` across any two same-level
   cylinder point sets.
4. **Non-vacuity witnesses**: positive and negative branch-point-set witnesses on the middle-thirds
   Cantor CIFS.

## Main declarations

- `Dynamics.IsCylinderPointSet`, `Dynamics.IsBranchPointSet`: same-level cylinder point sets and
  branch point sets.
- `Dynamics.IsConformalIFS.closure_interior_X`,
  `Dynamics.IsConformalIFS.wordMap_image_interior_disjoint_image_X`,
  `Dynamics.IsConformalIFS.isCylinderPointSet_range_of_mem_interior`,
  `Dynamics.IsConformalIFS.isBranchPointSet_range_of_mem_interior`: interior-point selectors.
- `Dynamics.IsConformalIFS.exists_externalCoveringNumber_le_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.exists_coveringNumber_le_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.exists_externalCoveringNumber_inter_closedBall_le_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.exists_externalCoveringNumber_inter_ball_le_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.exists_coveringNumber_inter_closedBall_le_of_isCylinderPointSet`:
  global and localized covering comparisons.
- `Dynamics.IsConformalIFS.upperBoxDim_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.lowerBoxDim_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.assouadDim_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.upperAssouadSpectrum_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.assouadSpectrum_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.quasiAssouadDim_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.assouadPhaseTransition_eq_of_isCylinderPointSet`,
  `Dynamics.IsConformalIFS.hasThreeParameterAssouadSpectrum_iff_of_isCylinderPointSet`:
  dimension and Assouad spectrum stability across same-level cylinder point sets.
- `Dynamics.isBranchPointSet_cantor`, `Dynamics.not_isBranchPointSet_empty_cantor`,
  `Dynamics.not_isBranchPointSet_two_in_branch_cantor`: non-vacuity witnesses on the Cantor CIFS.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

section Helpers

private lemma isDoubling_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Metric.IsDoubling E := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt ((5 : ℝ) ^ Module.finrank ℝ E)
  refine Metric.IsDoublingWith.isDoubling (N := K) fun x r hr ↦ ?_
  obtain ⟨N, _, hN_cov, hN_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (A := closedBall x r) (x := x) (r := Real.toNNReal r) (ε := Real.toNNReal (r / 2))
    (Real.toNNReal_pos.mpr (half_pos hr)).ne' (by rw [Real.coe_toNNReal _ hr.le])
  refine ⟨N, ?_, by rw [isCover_iff_subset_iUnion_closedBall] at hN_cov
                    simpa [Real.coe_toNNReal _ (half_pos hr).le] using hN_cov⟩
  have h5 : (1 + 2 * (Real.toNNReal r : ℝ) / (Real.toNNReal (r / 2) : ℝ)) ^
      Module.finrank ℝ E = (5 : ℝ) ^ Module.finrank ℝ E := by
    rw [Real.coe_toNNReal _ hr.le, Real.coe_toNNReal _ (half_pos hr).le]
    congr 1; field_simp [hr.ne']; ring
  exact Nat.cast_le.mp (hN_card.trans (h5 ▸ hK.le))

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

private lemma totallyBounded_externalCoveringNumber_lt_top {E : Type*} [PseudoMetricSpace E]
    {A : Set E} (hA : TotallyBounded A) {r : ℝ≥0} (hr : 0 < r) :
    externalCoveringNumber r A < ⊤ := by
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hA r (NNReal.coe_pos.mpr hr)
  refine (isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦ ?_).externalCoveringNumber_le_encard
    |>.trans_lt (Set.encard_lt_top_iff.mpr ht_fin)
  rcases mem_iUnion₂.mp (ht_cov hx) with ⟨y, hy, hxy⟩
  exact mem_iUnion₂.mpr ⟨y, hy, ball_subset_closedBall hxy⟩

private lemma exists_nat_eq_externalCoveringNumber {E : Type*} [PseudoMetricSpace E]
    {P : Set E} (hP : TotallyBounded P) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ M : ℕ, (M : ℕ∞) = externalCoveringNumber δ P :=
  ⟨_, ENat.natCast_toNat (totallyBounded_externalCoveringNumber_lt_top hP hδ).ne⟩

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

private lemma externalCoveringNumber_mul_le_of_isDoubling {E : Type*} [PseudoMetricSpace E]
    [Metric.IsDoubling E] {c : ℝ≥0} (hc : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ (S : Set E) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (c * r) S ≤ (K : ℕ∞) * externalCoveringNumber r S := by
  classical
  obtain ⟨N, hN⟩ := Metric.IsDoubling.exists_isDoublingWith (X := E)
  let M := max N 1; have hM : Metric.IsDoublingWith M E := hN.mono (le_max_left N 1)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((c : ℝ)⁻¹) one_lt_two
  have hK_pos : 0 < M ^ k := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) k
  refine ⟨M ^ k, hK_pos, fun S {r} hr ↦ ?_⟩
  by_cases htop : externalCoveringNumber r S = ⊤
  · rw [htop, ENat.mul_top (by exact_mod_cast hK_pos.ne')]; exact le_top
  obtain ⟨D, hD_fin, hD_cov, hD_card⟩ := exists_set_encard_eq_externalCoveringNumber htop
  choose T hT_card hT_cov using fun y : E ↦ hM.exists_finset_cover_pow k y (NNReal.coe_pos.mpr hr)
  have hrad : (r : ℝ) / (2 : ℝ) ^ k ≤ ((c * r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, div_eq_mul_inv, mul_comm (r : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ r.coe_nonneg
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith [(inv_lt_iff_one_lt_mul₀ (show (0 : ℝ) < c from hc)).mp hk]
  have hcov : S ⊆ ⋃ w ∈ (hD_fin.toFinset.biUnion T : Finset E), closedBall w (c * r) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov; intro z hzS
    rcases mem_iUnion₂.mp (hD_cov hzS) with ⟨y, hyD, hzy⟩
    rcases mem_iUnion₂.mp (hT_cov y hzy) with ⟨w, hwT, hzw⟩
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hD_fin.mem_toFinset.mpr hyD, hwT⟩,
      closedBall_subset_closedBall hrad hzw⟩
  exact (isCover_biUnion_externalCoveringNumber_le hD_fin.toFinset T (fun y _ ↦ hT_card y)
    hcov).trans_eq (by rw [← hD_fin.encard_eq_coe_toFinset_card, hD_card])

private lemma isCover_union {E : Type*} [PseudoMetricSpace E] {ε : ℝ≥0} {A B C₁ C₂ : Set E}
    (h₁ : IsCover ε A C₁) (h₂ : IsCover ε B C₂) : IsCover ε (A ∪ B) (C₁ ∪ C₂) := by
  rw [isCover_iff_subset_iUnion_closedBall] at h₁ h₂ ⊢
  rintro x (hx | hx)
  · rcases mem_iUnion₂.mp (h₁ hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inl hy, hxy⟩
  · rcases mem_iUnion₂.mp (h₂ hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inr hy, hxy⟩

private lemma externalCoveringNumber_union_le {E : Type*} [PseudoMetricSpace E] (ε : ℝ≥0)
    (A B : Set E) : externalCoveringNumber ε (A ∪ B) ≤
      externalCoveringNumber ε A + externalCoveringNumber ε B := by
  by_cases hA : externalCoveringNumber ε A = ⊤; · simp [hA]
  by_cases hB : externalCoveringNumber ε B = ⊤; · simp [hB]
  obtain ⟨C₁, _, hC₁, hc₁⟩ := exists_set_encard_eq_externalCoveringNumber hA
  obtain ⟨C₂, _, hC₂, hc₂⟩ := exists_set_encard_eq_externalCoveringNumber hB
  exact (isCover_union hC₁ hC₂).externalCoveringNumber_le_encard.trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

private lemma externalCoveringNumber_biUnion_finset_le {E ι : Type*} [PseudoMetricSpace E]
    (ε : ℝ≥0) (F : Finset ι) (S : ι → Set E) :
    externalCoveringNumber ε (⋃ i ∈ F, S i) ≤ ∑ i ∈ F, externalCoveringNumber ε (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (externalCoveringNumber_union_le ε _ _).trans (add_le_add le_rfl ih)

private lemma exists_finset_cover_closedBall_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : ℝ} (hL : 0 ≤ L) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (c : E) {r : ℝ≥0}, 0 < r →
      ∃ B : Finset E, B.card ≤ K ∧ closedBall c (L * (r : ℝ)) ⊆ ⋃ y ∈ B, closedBall y r := by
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

private lemma cylinder_Q_shift_le {E : Type*} [PseudoMetricSpace E] {Q : Set E}
    {x : E} {r R : ℝ≥0} {D : ℝ≥0}
    (h : ∀ y ∈ Q, (externalCoveringNumber r (Q ∩ closedBall y (4 * R)) : ℝ≥0∞) ≤ ↑D) :
    (externalCoveringNumber r (Q ∩ closedBall x (2 * R)) : ℝ≥0∞) ≤ ↑D := by
  by_cases hne : (Q ∩ closedBall x ((2 * R : ℝ≥0) : ℝ)).Nonempty
  · obtain ⟨y, hyQ, hyb⟩ := hne
    have hsub : Q ∩ closedBall x ((2 * R : ℝ≥0) : ℝ) ⊆
        Q ∩ closedBall y ((4 * R : ℝ≥0) : ℝ) := by
      intro z ⟨hzQ, hzb⟩; refine ⟨hzQ, mem_closedBall.mpr ?_⟩
      rw [mem_closedBall] at hzb hyb; rw [dist_comm] at hyb
      rw [NNReal.coe_mul, NNReal.coe_ofNat] at hzb hyb ⊢; linarith [dist_triangle z x y]
    exact (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans (h y hyQ)
  · have hemp : Q ∩ closedBall x (2 * (R : ℝ)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hne ⟨z, by simpa using hz⟩
    rw [hemp]; simp

private lemma cylinder_closedBall_combine {C : ℕ} {A B : ℕ∞} {D K : ℝ≥0}
    (hcov : A ≤ (C : ℕ∞) * B + C) (hB : (B : ℝ≥0∞) ≤ ↑(D * K)) (hK : 1 ≤ K) :
    (A : ℝ≥0∞) ≤ ↑(((C : ℝ≥0) * D + C) * K) := by
  refine (ENat.toENNReal_mono hcov).trans ?_
  rw [ENat.toENNReal_add, ENat.toENNReal_mul, ENat.toENNReal_coe, ← ENNReal.coe_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_left hB zero_le)
    (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_right zero_le hK))).trans_eq ?_
  rw [← ENNReal.coe_mul, ← ENNReal.coe_add]; congr 1; ring

private lemma externalCoveringNumber_fallback_le {E : Type*} [PseudoMetricSpace E] {P : Set E}
    {δ₀ r K : ℝ≥0} {M₀ : ℕ} (hM₀ : (M₀ : ℕ∞) = externalCoveringNumber δ₀ P)
    (hδr : δ₀ ≤ r) (hK : 1 ≤ K) (C_tot : ℝ≥0) (hM₀_le : (M₀ : ℝ≥0) ≤ C_tot) (x : E)
    (R : ℝ≥0) : (externalCoveringNumber r (P ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C_tot * K) := by
  have h1 : (externalCoveringNumber r (P ∩ closedBall x (R : ℝ)) : ℝ≥0∞) ≤ ↑(M₀ : ℝ≥0) := by
    refine (ENat.toENNReal_mono (((externalCoveringNumber_anti hδr).trans
      (externalCoveringNumber_mono_set (inter_subset_left (t := closedBall x (R : ℝ))))).trans
      hM₀.symm.le)).trans_eq ?_
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast]
  exact h1.trans (ENNReal.coe_le_coe.mpr (hM₀_le.trans (le_mul_of_one_le_right zero_le hK)))

end Helpers

/-! ### Section 1: Same-Level Cylinder Point Stability -/

section CylinderPointSetBase

variable {E ι : Type*}

/-- A set `P ⊆ E` is an `n`-level cylinder point set for `(S, X)` if `P` is contained in the union
of level-`n` cylinders `wordMap S w '' X` and meets each `wordMap S w '' X` (`w.length = n`)
uniquely. -/
def IsCylinderPointSet (S : ι → E → E) (X : Set E) (n : ℕ) (P : Set E) : Prop :=
  P ⊆ (⋃ w ∈ {w : Word ι | w.length = n}, wordMap S w '' X) ∧
    ∀ w : Word ι, w.length = n → ∃! p, p ∈ P ∩ wordMap S w '' X

/-- Definitional unfolding of `Dynamics.IsCylinderPointSet`. -/
lemma isCylinderPointSet_def (S : ι → E → E) (X : Set E) (n : ℕ) (P : Set E) :
    IsCylinderPointSet S X n P =
      (P ⊆ (⋃ w ∈ {w : Word ι | w.length = n}, wordMap S w '' X) ∧
        ∀ w : Word ι, w.length = n → ∃! p, p ∈ P ∩ wordMap S w '' X) := rfl

/-- Logical characterization of `Dynamics.IsCylinderPointSet`. -/
@[simp, grind =]
lemma isCylinderPointSet_iff {S : ι → E → E} {X : Set E} {n : ℕ} {P : Set E} :
    IsCylinderPointSet S X n P ↔
      P ⊆ (⋃ w ∈ {w : Word ι | w.length = n}, wordMap S w '' X) ∧
        ∀ w : Word ι, w.length = n → ∃! p, p ∈ P ∩ wordMap S w '' X := Iff.rfl

/-- A set `P ⊆ E` is a branch point set (`n = 1` cylinder point set) for `(S, X)`. -/
def IsBranchPointSet (S : ι → E → E) (X : Set E) (P : Set E) : Prop :=
  IsCylinderPointSet S X 1 P

/-- Definitional unfolding of `Dynamics.IsBranchPointSet`. -/
lemma isBranchPointSet_def (S : ι → E → E) (X : Set E) (P : Set E) :
    IsBranchPointSet S X P = IsCylinderPointSet S X 1 P := rfl

/-- Characterization of `Dynamics.IsBranchPointSet` in terms of single branches `S i '' X`. -/
@[simp, grind =]
lemma isBranchPointSet_iff {S : ι → E → E} {X : Set E} {P : Set E} :
    IsBranchPointSet S X P ↔ P ⊆ (⋃ i : ι, S i '' X) ∧ ∀ i : ι, ∃! p, p ∈ P ∩ S i '' X := by
  simp only [IsBranchPointSet, IsCylinderPointSet, Set.mem_ofPred_eq, List.length_eq_one_iff]
  constructor
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun x hx ↦ ?_, fun i ↦ by simpa [wordMap_singleton] using huniq [i] ⟨i, rfl⟩⟩
    rcases mem_iUnion₂.mp (hsub hx) with ⟨w, ⟨i, rfl⟩, hxw⟩
    exact mem_iUnion.mpr ⟨i, by simpa [wordMap_singleton] using hxw⟩
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun x hx ↦ ?_, fun w ⟨i, hi⟩ ↦ by subst hi; simpa [wordMap_singleton] using huniq i⟩
    rcases mem_iUnion.mp (hsub hx) with ⟨i, hxi⟩
    exact mem_iUnion₂.mpr ⟨[i], ⟨i, rfl⟩, by simpa [wordMap_singleton] using hxi⟩

end CylinderPointSetBase

section CylinderSmallCover

private lemma cylinder_small_cover {E ι : Type*} [PseudoMetricSpace E]
    {S : ι → E → E} {X : Set E} {n A_cov : ℕ} (hA1 : 1 ≤ A_cov)
    (hcov2 : ∀ (c : E) {r : ℝ≥0}, 0 < r →
      ∃ B : Finset E, B.card ≤ A_cov ∧ closedBall c (2 * (r : ℝ)) ⊆ ⋃ y ∈ B, closedBall y r)
    {p q : {w : Word ι // w.length = n} → E}
    (hdist_pq : ∀ w, dist (p w) (q w) ≤ diam (wordMap S w.1 '' X))
    (T : Set E) {r : ℝ≥0} (hr : 0 < r) (W : Set {w : Word ι // w.length = n})
    (hW_sub : ∀ w ∈ W, q w ∈ T) (hW_diam : ∀ w ∈ W, diam (wordMap S w.1 '' X) ≤ (r : ℝ)) :
    externalCoveringNumber r (p '' W) ≤ (A_cov : ℕ∞) * externalCoveringNumber r T := by
  classical
  by_cases htop : externalCoveringNumber r T = ⊤
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))]; exact le_top
  obtain ⟨C_T, hCT_fin, hCT_cov, hCT_card⟩ := exists_set_encard_eq_externalCoveringNumber htop
  rw [isCover_iff_subset_iUnion_closedBall] at hCT_cov
  choose B hB_card hB_cov using fun c : E ↦ hcov2 c hr
  have hcov : p '' W ⊆ ⋃ z ∈ (hCT_fin.toFinset.biUnion B : Finset E), closedBall z r := by
    rintro _ ⟨w, hw, rfl⟩; rcases mem_iUnion₂.mp (hCT_cov (hW_sub w hw)) with ⟨c, hc, hqc⟩
    have hpc : p w ∈ closedBall c (2 * (r : ℝ)) := by
      rw [mem_closedBall] at hqc ⊢
      linarith [dist_triangle (p w) (q w) c, hdist_pq w, hW_diam w hw]
    rcases mem_iUnion₂.mp (hB_cov c hpc) with ⟨y, hyB, hpy⟩
    exact mem_iUnion₂.mpr
      ⟨y, Finset.mem_biUnion.mpr ⟨c, hCT_fin.mem_toFinset.mpr hc, hyB⟩, hpy⟩
  exact (isCover_biUnion_externalCoveringNumber_le hCT_fin.toFinset B (fun c _ ↦ hB_card c)
    hcov).trans_eq (by rw [← hCT_fin.encard_eq_coe_toFinset_card, hCT_card])

end CylinderSmallCover

section CylinderPointSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

/-- Every cylinder point set of a CIFS is contained in `X`. -/
lemma IsCylinderPointSet.subset_X (h : IsConformalIFS S X V) {n : ℕ} {P : Set E}
    (hP : IsCylinderPointSet S X n P) : P ⊆ X := fun _ hx ↦ by
  rcases mem_iUnion₂.mp (hP.1 hx) with ⟨w, _, hxw⟩
  exact (h.wordMap_mapsTo_X w).image_subset hxw

/-- By the cone condition, `X` equals the closure of its interior. -/
theorem IsConformalIFS.closure_interior_X (h : IsConformalIFS S X V) :
    closure (interior X) = X := by
  refine Subset.antisymm (h.isCompact_X.isClosed.closure_subset_iff.mpr interior_subset) ?_
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨c₀, hc₀, hcone⟩ := h.cone_pos
  let r : ℝ := min ε 1 / 2
  have hr : r ∈ Ioo (0 : ℝ) 1 := by
    dsimp [r]; constructor <;> linarith [min_le_right ε 1, lt_min hε zero_lt_one]
  have hpos : 0 < (volume (ball x r ∩ interior X)).toReal :=
    (mul_pos hc₀ (pow_pos hr.1 _)).trans_le (hcone x hx r hr)
  obtain ⟨y, hyb, hyi⟩ : (ball x r ∩ interior X).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp] at hpos; simp at hpos
  exact ⟨y, hyi, lt_trans (mem_ball'.mp hyb) (by dsimp [r]; linarith [min_le_left ε 1])⟩

/-- Under OSC and the cone condition, `wordMap S u '' interior X` is disjoint from
`wordMap S v '' X` for any prefix-incomparable words `u` and `v`. -/
theorem IsConformalIFS.wordMap_image_interior_disjoint_image_X (h : IsConformalIFS S X V)
    {u v : Word ι} (huv : ¬ u <+: v ∧ ¬ v <+: u) :
    Disjoint (wordMap S u '' interior X) (wordMap S v '' X) := by
  have hcl : wordMap S v '' X ⊆ closure (wordMap S v '' interior X) := by
    nth_rw 1 [← h.closure_interior_X]; rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp
      ((h.wordMap_continuousOn_X v) x (h.closure_interior_X ▸ hx)) ε hε
    obtain ⟨y, hyi, hyd⟩ := Metric.mem_closure_iff.mp hx δ hδ
    exact ⟨wordMap S v y, mem_image_of_mem _ hyi,
      by rw [dist_comm]; exact hmap (interior_subset hyi) (dist_comm x y ▸ hyd)⟩
  have hopen : IsOpen (wordMap S u '' interior X) :=
    h.wordMap_isOpen_image_of_subset_V u isOpen_interior (interior_subset.trans h.X_subset_V)
  exact disjoint_left.mpr fun z hzu hzv ↦ (hopen.isClosed_compl.closure_subset_iff.mpr
    (fun y hy hmem ↦ disjoint_left.mp (h.wordMap_osc_pairwise huv) hmem hy) (hcl hzv)) hzu

private lemma length_eq_prefix_incomp {w₁ w₂ : Word ι} (h1 : w₁.length = w₂.length)
    (hne : w₁ ≠ w₂) : ¬ w₁ <+: w₂ ∧ ¬ w₂ <+: w₁ :=
  ⟨fun ⟨t, ht⟩ ↦ hne (by
    have hlen := congr_arg List.length ht; rw [List.length_append, h1] at hlen
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega); simpa [ht0] using ht),
   fun ⟨t, ht⟩ ↦ hne (Eq.symm (by
    have hlen := congr_arg List.length ht; rw [List.length_append, ← h1] at hlen
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega); simpa [ht0] using ht))⟩

/-- For any `x₀ ∈ interior X` and `n : ℕ`, `{wordMap S w x₀ | w.length = n}` is an `n`-level
cylinder point set. -/
theorem IsConformalIFS.isCylinderPointSet_range_of_mem_interior (h : IsConformalIFS S X V)
    (n : ℕ) {x₀ : E} (hx₀ : x₀ ∈ interior X) :
    IsCylinderPointSet S X n
      (Set.range fun w : {w : Word ι // w.length = n} ↦ wordMap S w.1 x₀) := by
  refine ⟨?_, fun w hw ↦ ⟨wordMap S w x₀,
    ⟨⟨⟨w, hw⟩, rfl⟩, mem_image_of_mem _ (interior_subset hx₀)⟩, ?_⟩⟩
  · rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact mem_iUnion₂.mpr ⟨w, hw, mem_image_of_mem _ (interior_subset hx₀)⟩
  · rintro _ ⟨⟨⟨u, hu⟩, rfl⟩, hmem⟩; by_cases heq : u = w
    · subst heq; rfl
    · exact absurd hmem (disjoint_left.mp (h.wordMap_image_interior_disjoint_image_X
        (length_eq_prefix_incomp (hu.trans hw.symm) heq)) (mem_image_of_mem _ hx₀))

/-- For any `x₀ ∈ interior X`, `Set.range (fun i : ι ↦ S i x₀)` is a branch point set. -/
theorem IsConformalIFS.isBranchPointSet_range_of_mem_interior (h : IsConformalIFS S X V)
    {x₀ : E} (hx₀ : x₀ ∈ interior X) :
    IsBranchPointSet S X (Set.range fun i : ι ↦ S i x₀) := by
  rw [isBranchPointSet_def]
  convert h.isCylinderPointSet_range_of_mem_interior 1 hx₀ using 1
  ext y; simp only [mem_range, Subtype.exists, List.length_eq_one_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨[i], ⟨i, rfl⟩, by simpa [wordMap_singleton] using hi⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by simpa [wordMap_singleton] using hi⟩⟩

private lemma finite_words_of_diam_gt (h : IsConformalIFS S X V) [Nontrivial E] {r : ℝ}
    (hr : 0 < r) : {w : Word ι | r < diam (wordMap S w '' X)}.Finite := by
  obtain ⟨D, hD, hdiam⟩ := h.exists_diam_image_X_bounds
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  refine (h.finite_derivSupNorm_ge (div_pos hr hDpos)).subset fun w (hw : r < _) ↦ ?_
  rw [Set.mem_ofPred_eq, div_le_iff₀ hDpos]; linarith [(hdiam w).2]

private lemma cylinder_large_cover [Nontrivial E] (h : IsConformalIFS S X V) {n M : ℕ}
    (hM1 : 1 ≤ M) (hbo : ∀ (z : E) {r : ℝ}, 0 < r → ∀ s : Finset (Word ι),
      ((s : Set (Word ι)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u) →
      (∀ w ∈ s, (ball z r ∩ (wordMap S w '' X)).Nonempty ∧ r / 2 ≤ diam (wordMap S w '' X)) →
      s.card ≤ M)
    {p q : {w : Word ι // w.length = n} → E} (hq_spec : ∀ w, q w ∈ wordMap S w.1 '' X)
    (T : Set E) {r : ℝ≥0} (hr : 0 < r) (W : Set {w : Word ι // w.length = n})
    (hW_sub : ∀ w ∈ W, q w ∈ T) (hW_diam : ∀ w ∈ W, (r : ℝ) < diam (wordMap S w.1 '' X)) :
    externalCoveringNumber r (p '' W) ≤ (M : ℕ∞) * externalCoveringNumber r T := by
  classical
  by_cases htop : externalCoveringNumber r T = ⊤
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))]; exact le_top
  obtain ⟨C_T, hCT_fin, hCT_cov, hCT_card⟩ := exists_set_encard_eq_externalCoveringNumber htop
  rw [isCover_iff_subset_iUnion_closedBall] at hCT_cov
  let hW_fin := finite_words_of_diam_gt h hr
  let Wc : E → Finset (Word ι) := fun c ↦
    hW_fin.toFinset.filter fun w ↦ ∃ hw : w.length = n, ⟨w, hw⟩ ∈ W ∧ dist (q ⟨w, hw⟩) c ≤ r
  have hWc_card : ∀ c, (Wc c).card ≤ M := fun c ↦
    hbo c (by positivity : (0 : ℝ) < 2 * r) (Wc c)
      (fun _ hu _ hv huv ↦ length_eq_prefix_incomp
        ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm) huv)
      fun w hw ↦ let ⟨hd, hl, _, hc⟩ := Finset.mem_filter.mp hw
        ⟨⟨q ⟨w, hl⟩, mem_ball.mpr (by linarith [NNReal.coe_pos.mpr hr]), hq_spec ⟨w, hl⟩⟩,
          by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact (hW_fin.mem_toFinset.mp hd).le⟩
  let f' : Word ι → E := fun w ↦ if hw : w.length = n then p ⟨w, hw⟩ else 0
  have hcov : p '' W ⊆ ⋃ z ∈ (hCT_fin.toFinset.biUnion fun c ↦ (Wc c).image f' : Finset E),
      closedBall z r := by
    rintro _ ⟨w, hw, rfl⟩; rcases mem_iUnion₂.mp (hCT_cov (hW_sub w hw)) with ⟨c, hc, hqc⟩
    exact mem_iUnion₂.mpr ⟨p w, Finset.mem_biUnion.mpr ⟨c, hCT_fin.mem_toFinset.mpr hc,
      Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr
        ⟨hW_fin.mem_toFinset.mpr (hW_diam w hw), w.2, hw, mem_closedBall.mp hqc⟩,
        by simp [f', w.2]⟩⟩, mem_closedBall_self (NNReal.coe_nonneg r)⟩
  exact (isCover_biUnion_externalCoveringNumber_le hCT_fin.toFinset (fun c ↦ (Wc c).image f')
    (fun c _ ↦ Finset.card_image_le.trans (hWc_card c)) hcov).trans_eq
    (by rw [← hCT_fin.encard_eq_coe_toFinset_card, hCT_card])

private lemma cylinder_huge_fin [Nontrivial E] (h : IsConformalIFS S X V) {n M A_cov : ℕ}
    (hbo : ∀ (z : E) {r : ℝ}, 0 < r → ∀ s : Finset (Word ι),
      ((s : Set (Word ι)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u) →
      (∀ w ∈ s, (ball z r ∩ (wordMap S w '' X)).Nonempty ∧ r / 2 ≤ diam (wordMap S w '' X)) →
      s.card ≤ M)
    {p : {w : Word ι // w.length = n} → E} (hp_spec : ∀ w, p w ∈ wordMap S w.1 '' X)
    (x : E) {r R : ℝ≥0} (hR : R ≠ 0) (W : Set {w : Word ι // w.length = n})
    (hW : ∀ w ∈ W, p w ∈ ball x (2 * (R : ℝ)) ∧ (R : ℝ) < diam (wordMap S w.1 '' X)) :
    externalCoveringNumber r (p '' W) ≤ (A_cov + M : ℕ∞) := by
  classical
  let hW_fin := finite_words_of_diam_gt h (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR))
  let s : Finset (Word ι) := hW_fin.toFinset.filter fun w ↦ ∃ hw : w.length = n, ⟨w, hw⟩ ∈ W
  have hs_card : s.card ≤ M := hbo x (by positivity : (0 : ℝ) < 2 * R) s
    (fun _ hu _ hv huv ↦ length_eq_prefix_incomp
      ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm) huv)
    fun w hw ↦ let ⟨hd, hl, hm⟩ := Finset.mem_filter.mp hw
      ⟨⟨p ⟨w, hl⟩, (hW _ hm).1, hp_spec ⟨w, hl⟩⟩,
        by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact (hW_fin.mem_toFinset.mp hd).le⟩
  let f' : Word ι → E := fun w ↦ if hw : w.length = n then p ⟨w, hw⟩ else 0
  have hsub_s : p '' W ⊆ f' '' (s : Set (Word ι)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hW_fin.mem_toFinset.mpr (hW w hw).2, w.2, hw⟩), by simp [f', w.2]⟩
  refine (externalCoveringNumber_le_encard_self _).trans
    ((encard_le_encard hsub_s).trans ((encard_image_le _ _).trans ?_))
  rw [encard_coe_eq_coe_finsetCard]; exact (Nat.cast_le.mpr hs_card).trans (by simp)

private lemma isCylinderPointSet_covering_core [Nontrivial E] (h : IsConformalIFS S X V) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {P Q : Set E},
      IsCylinderPointSet S X n P → IsCylinderPointSet S X n Q →
      (∀ {r : ℝ≥0}, 0 < r → externalCoveringNumber r P ≤ (C : ℕ∞) * externalCoveringNumber r Q) ∧
      (∀ (x : E) {r R : ℝ≥0}, 0 < r → externalCoveringNumber r (P ∩ closedBall x R) ≤
        (C : ℕ∞) * externalCoveringNumber r (Q ∩ closedBall x (R + max R r)) + C) ∧
      (∀ (x : E) {r R : ℝ≥0}, 0 < r → externalCoveringNumber r (P ∩ ball x R) ≤
        (C : ℕ∞) * externalCoveringNumber r (Q ∩ ball x (R + max R r)) + C) := by
  classical
  obtain ⟨A_cov, hA1, hcov2⟩ := exists_finset_cover_closedBall_mul (E := E) (L := 2) zero_le_two
  obtain ⟨M, hM1, hbo⟩ := h.exists_bounded_overlap
  refine ⟨A_cov + M, le_trans hA1 (Nat.le_add_right _ _), fun {n P Q} hP hQ ↦ ?_⟩
  let p : {w : Word ι // w.length = n} → E := fun w ↦ (hP.2 w.1 w.2).choose
  let q : {w : Word ι // w.length = n} → E := fun w ↦ (hQ.2 w.1 w.2).choose
  have hp_spec : ∀ w, p w ∈ P ∧ p w ∈ wordMap S w.1 '' X :=
    fun w ↦ (hP.2 w.1 w.2).choose_spec.1
  have hq_spec : ∀ w, q w ∈ Q ∧ q w ∈ wordMap S w.1 '' X :=
    fun w ↦ (hQ.2 w.1 w.2).choose_spec.1
  have hp_eq : ∀ z ∈ P, ∃ w, p w = z := fun z hz ↦ by
    rcases mem_iUnion₂.mp (hP.1 hz) with ⟨w, hw, hzw⟩
    exact ⟨⟨w, hw⟩, ((hP.2 w hw).choose_spec.2 z ⟨hz, hzw⟩).symm⟩
  have hdist_pq : ∀ w, dist (p w) (q w) ≤ diam (wordMap S w.1 '' X) := fun w ↦
    dist_le_diam_of_mem (h.isCompact_wordMap_image_X w.1).isBounded (hp_spec w).2 (hq_spec w).2
  have hloc : ∀ (B : ℝ → Set E),
      (∀ {R₁ R₂ : ℝ} {a b : E}, a ∈ B R₁ → dist b a ≤ R₂ → b ∈ B (R₁ + R₂)) →
      ∀ {r R : ℝ≥0}, 0 < r →
      externalCoveringNumber r
          (p '' {w | p w ∈ B R ∧ max (R : ℝ) r < diam (wordMap S w.1 '' X)}) ≤
        (A_cov + M : ℕ∞) →
      externalCoveringNumber r (P ∩ B R) ≤ ((A_cov + M : ℕ) : ℕ∞) *
        externalCoveringNumber r (Q ∩ B ((R + max R r : ℝ≥0) : ℝ)) + ((A_cov + M : ℕ) : ℕ∞) := by
    intro B hB_tri r R hr h3
    let W₁ := {w | p w ∈ B R ∧ diam (wordMap S w.1 '' X) ≤ (r : ℝ)}
    let W₂ := {w | p w ∈ B R ∧ (r : ℝ) < diam (wordMap S w.1 '' X) ∧
      diam (wordMap S w.1 '' X) ≤ max (R : ℝ) r}
    let W₃ := {w | p w ∈ B R ∧ max (R : ℝ) r < diam (wordMap S w.1 '' X)}
    have hsub : P ∩ B (R : ℝ) ⊆ (p '' W₁) ∪ (p '' W₂) ∪ (p '' W₃) := fun z ⟨hzP, hzb⟩ ↦ by
      obtain ⟨w, rfl⟩ := hp_eq z hzP
      rcases le_or_gt (diam (wordMap S w.1 '' X)) (r : ℝ) with h1 | h1
      · exact Or.inl (Or.inl ⟨w, ⟨hzb, h1⟩, rfl⟩)
      · rcases le_or_gt (diam (wordMap S w.1 '' X)) (max (R : ℝ) r) with h2 | h2
        · exact Or.inl (Or.inr ⟨w, ⟨hzb, h1, h2⟩, rfl⟩)
        · exact Or.inr ⟨w, ⟨hzb, h2⟩, rfl⟩
    have h0 := (externalCoveringNumber_mono_set hsub).trans
      ((externalCoveringNumber_union_le r (p '' W₁ ∪ p '' W₂) (p '' W₃)).trans
        (add_le_add (externalCoveringNumber_union_le r (p '' W₁) (p '' W₂)) le_rfl))
    have h1 := cylinder_small_cover hA1 hcov2 hdist_pq (Q ∩ B ((R + max R r : ℝ≥0) : ℝ)) hr W₁
      (fun w hw ↦ ⟨(hq_spec w).1, by
        rw [NNReal.coe_add, NNReal.coe_max]
        exact hB_tri hw.1 (le_trans (by rw [dist_comm]; exact hdist_pq w)
          (hw.2.trans (le_max_right _ _)))⟩)
      (fun _ hw ↦ hw.2)
    have h2 := cylinder_large_cover h hM1 hbo (p := p) (fun w ↦ (hq_spec w).2)
      (Q ∩ B ((R + max R r : ℝ≥0) : ℝ)) hr W₂
      (fun w hw ↦ ⟨(hq_spec w).1, by
        rw [NNReal.coe_add, NNReal.coe_max]
        exact hB_tri hw.1 (le_trans (by rw [dist_comm]; exact hdist_pq w) hw.2.2)⟩)
      (fun _ hw ↦ hw.2.1)
    have hsum := h0.trans (add_le_add (add_le_add h1 h2) h3)
    rwa [← add_mul, ← Nat.cast_add] at hsum
  refine ⟨fun {r} hr ↦ ?_, fun x {r R} hr ↦ hloc (closedBall x)
      (fun {R₁ R₂ a b} ha hb ↦ mem_closedBall.mpr
        (by linarith [dist_triangle b a x, mem_closedBall.mp ha])) hr ?_,
      fun x {r R} hr ↦ hloc (ball x)
      (fun {R₁ R₂ a b} ha hb ↦ mem_ball.mpr
        (by linarith [dist_triangle b a x, mem_ball.mp ha])) hr ?_⟩
  · have hsub : P ⊆ (p '' {w | diam (wordMap S w.1 '' X) ≤ (r : ℝ)}) ∪
        (p '' {w | (r : ℝ) < diam (wordMap S w.1 '' X)}) := fun z hz ↦ by
      obtain ⟨w, rfl⟩ := hp_eq z hz
      rcases le_or_gt (diam (wordMap S w.1 '' X)) (r : ℝ) with hle | hgt
      · exact Or.inl ⟨w, hle, rfl⟩
      · exact Or.inr ⟨w, hgt, rfl⟩
    calc externalCoveringNumber r P ≤ externalCoveringNumber r _ :=
          externalCoveringNumber_mono_set hsub
      _ ≤ _ + _ := externalCoveringNumber_union_le r _ _
      _ ≤ (A_cov : ℕ∞) * externalCoveringNumber r Q + (M : ℕ∞) * externalCoveringNumber r Q :=
          add_le_add
            (cylinder_small_cover hA1 hcov2 hdist_pq Q hr _
              (fun w _ ↦ (hq_spec w).1) fun _ hw ↦ hw)
            (cylinder_large_cover h hM1 hbo (fun w ↦ (hq_spec w).2) Q hr _
              (fun w _ ↦ (hq_spec w).1) fun _ hw ↦ hw)
      _ = ((A_cov + M : ℕ) : ℕ∞) * externalCoveringNumber r Q := by push_cast; ring
  · by_cases hR0 : R = 0
    · subst hR0; refine (externalCoveringNumber_le_encard_self _).trans
        ((encard_le_encard (t := {x}) ?_).trans
          (by rw [encard_singleton]; exact_mod_cast (by omega : 1 ≤ A_cov + M)))
      rintro _ ⟨w, hw, rfl⟩
      exact mem_singleton_iff.mpr
        (dist_eq_zero.mp (le_antisymm (mem_closedBall.mp hw.1) dist_nonneg))
    · have hRpos : (0 : ℝ) < R := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR0)
      exact cylinder_huge_fin h hbo (fun w ↦ (hp_spec w).2) x hR0 _ fun w hw ↦
        ⟨mem_ball.mpr (by linarith [mem_closedBall.mp hw.1]),
          (le_max_left (R : ℝ) r).trans_lt hw.2⟩
  · by_cases hR0 : R = 0
    · subst hR0; have hemp : p '' {w | p w ∈ ball x ((0 : ℝ≥0) : ℝ) ∧
          max ((0 : ℝ≥0) : ℝ) r < diam (wordMap S w.1 '' X)} = ∅ := by
        ext z; simp only [mem_image, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists,
          not_and]
        rintro w hw _; exact absurd (mem_ball.mp hw.1) (not_lt.mpr dist_nonneg)
      rw [hemp]; simp
    · have hRpos : (0 : ℝ) < R := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR0)
      exact cylinder_huge_fin h hbo (fun w ↦ (hp_spec w).2) x hR0 _ fun w hw ↦
        ⟨mem_ball.mpr (by linarith [mem_ball.mp hw.1]), (le_max_left (R : ℝ) r).trans_lt hw.2⟩

/-- Global external covering number comparison between two same-level cylinder point sets. -/
theorem IsConformalIFS.exists_externalCoveringNumber_le_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {P Q : Set E},
      IsCylinderPointSet S X n P → IsCylinderPointSet S X n Q →
      ∀ {r : ℝ≥0}, 0 < r → externalCoveringNumber r P ≤ (C : ℕ∞) * externalCoveringNumber r Q :=
  let ⟨C, hC, hcore⟩ := isCylinderPointSet_covering_core h
  ⟨C, hC, fun hP hQ ↦ (hcore hP hQ).1⟩

/-- Global internal covering number comparison between two same-level cylinder point sets. -/
theorem IsConformalIFS.exists_coveringNumber_le_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {P Q : Set E},
      IsCylinderPointSet S X n P → IsCylinderPointSet S X n Q →
      ∀ {r : ℝ≥0}, 0 < r → coveringNumber (2 * r) P ≤ (C : ℕ∞) * coveringNumber r Q := by
  obtain ⟨C, hC, hcore⟩ := h.exists_externalCoveringNumber_le_of_isCylinderPointSet
  exact ⟨C, hC, fun {n P Q} hP hQ {r} hr ↦
    (coveringNumber_two_mul_le_externalCoveringNumber r _).trans
      ((hcore hP hQ hr).trans (by gcongr; exact externalCoveringNumber_le_coveringNumber r _))⟩

/-- Localized external covering comparison on closed balls for same-level cylinder point sets. -/
theorem IsConformalIFS.exists_externalCoveringNumber_inter_closedBall_le_of_isCylinderPointSet
    [Nontrivial E] (h : IsConformalIFS S X V) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {P Q : Set E},
      IsCylinderPointSet S X n P → IsCylinderPointSet S X n Q →
      ∀ (x : E) {r R : ℝ≥0}, 0 < r →
        externalCoveringNumber r (P ∩ closedBall x R) ≤
          (C : ℕ∞) * externalCoveringNumber r (Q ∩ closedBall x (R + max R r)) + C :=
  let ⟨C, hC, hcore⟩ := isCylinderPointSet_covering_core h
  ⟨C, hC, fun hP hQ ↦ (hcore hP hQ).2.1⟩

/-- Localized external covering comparison on open balls for same-level cylinder point sets. -/
theorem IsConformalIFS.exists_externalCoveringNumber_inter_ball_le_of_isCylinderPointSet
    [Nontrivial E] (h : IsConformalIFS S X V) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {P Q : Set E},
      IsCylinderPointSet S X n P → IsCylinderPointSet S X n Q →
      ∀ (x : E) {r R : ℝ≥0}, 0 < r →
        externalCoveringNumber r (P ∩ ball x R) ≤
          (C : ℕ∞) * externalCoveringNumber r (Q ∩ ball x (R + max R r)) + C :=
  let ⟨C, hC, hcore⟩ := isCylinderPointSet_covering_core h
  ⟨C, hC, fun hP hQ ↦ (hcore hP hQ).2.2⟩

/-- Localized internal covering comparison on closed balls for same-level cylinder point sets. -/
theorem IsConformalIFS.exists_coveringNumber_inter_closedBall_le_of_isCylinderPointSet
    [Nontrivial E] (h : IsConformalIFS S X V) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {P Q : Set E},
      IsCylinderPointSet S X n P → IsCylinderPointSet S X n Q →
      ∀ (x : E) {r R : ℝ≥0}, 0 < r →
        coveringNumber (2 * r) (P ∩ closedBall x R) ≤
          (C : ℕ∞) * coveringNumber r (Q ∩ closedBall x (R + max R r)) + C := by
  obtain ⟨C, hC, hcore⟩ := h.exists_externalCoveringNumber_inter_closedBall_le_of_isCylinderPointSet
  exact ⟨C, hC, fun {n P Q} hP hQ x {r R} hr ↦
    (coveringNumber_two_mul_le_externalCoveringNumber r _).trans
      ((hcore hP hQ x hr).trans (by gcongr; exact externalCoveringNumber_le_coveringNumber r _))⟩

private lemma upperBoxDim_le_of_isCylinderPointSet [Nontrivial E] (h : IsConformalIFS S X V)
    {n : ℕ} {P Q : Set E} (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    upperBoxDim P ≤ upperBoxDim Q := by
  obtain ⟨C, _, hcov⟩ := h.exists_coveringNumber_le_of_isCylinderPointSet
  refine le_iInf₂ fun s ⟨C_Q, hCQ⟩ ↦ upperBoxDim_le_of_hasBoxScaling
    (C := (C : ℝ≥0) * (2 : ℝ≥0) ^ (s : ℝ) * C_Q)
    ⟨h.isCompact_X.isBounded.subset (hP.subset_X h), fun ε hε0 hε1 ↦ ?_⟩
  have hε2_eq : 2 * (ε / 2) = ε := by ext; push_cast; ring
  have h1 := (ENat.toENNReal_mono (hε2_eq ▸ hcov hP hQ (half_pos hε0))).trans (by
    simp only [ENat.toENNReal_mul, ENat.toENNReal_coe]
    exact mul_le_mul_of_nonneg_left (hCQ.2 (half_pos hε0) ((NNReal.half_le_self ε).trans hε1))
      zero_le)
  refine h1.trans_eq ?_; rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1
  rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow]; ring

/-- Any two same-level cylinder point sets have equal upper box-counting dimension. -/
theorem IsConformalIFS.upperBoxDim_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    upperBoxDim P = upperBoxDim Q :=
  le_antisymm (upperBoxDim_le_of_isCylinderPointSet h hP hQ)
    (upperBoxDim_le_of_isCylinderPointSet h hQ hP)

private lemma lowerBoxDim_le_of_isCylinderPointSet [Nontrivial E] (h : IsConformalIFS S X V)
    {n : ℕ} {P Q : Set E} (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    lowerBoxDim P ≤ lowerBoxDim Q := by
  obtain ⟨C, _, hcov⟩ := h.exists_coveringNumber_le_of_isCylinderPointSet
  refine le_iInf₂ fun s ⟨C_Q, hCQ⟩ ↦ lowerBoxDim_le_of_hasLowerBoxScaling
    (C := (C : ℝ≥0) * (2 : ℝ≥0) ^ (s : ℝ) * C_Q)
    ⟨h.isCompact_X.isBounded.subset (hP.subset_X h), fun δ hδ ↦ ?_⟩
  obtain ⟨ε', hε'0, hε'δ, hε'cov⟩ := hCQ.2 (half_pos hδ)
  refine ⟨2 * ε', mul_pos zero_lt_two hε'0,
    (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (by ext; push_cast; ring), ?_⟩
  have h1 := (ENat.toENNReal_mono (hcov hP hQ hε'0)).trans (by
    simp only [ENat.toENNReal_mul, ENat.toENNReal_coe]
    exact mul_le_mul_of_nonneg_left hε'cov zero_le)
  refine h1.trans_eq ?_; rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1
  rw [← NNReal.coe_inj]; push_cast
  have h2s : ((2 : ℝ) ^ (s : ℝ))⁻¹ * (2 : ℝ) ^ (s : ℝ) = 1 :=
    inv_mul_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two]
  calc (C : ℝ) * (C_Q * (ε' : ℝ)⁻¹ ^ (s : ℝ))
      = (C : ℝ) * (((2 : ℝ) ^ (s : ℝ))⁻¹ * (2 : ℝ) ^ (s : ℝ)) * C_Q *
          (ε' : ℝ)⁻¹ ^ (s : ℝ) := by rw [h2s, mul_one, mul_assoc]
    _ = (C : ℝ) * (2 : ℝ) ^ (s : ℝ) * C_Q *
          (((2 : ℝ) ^ (s : ℝ))⁻¹ * (ε' : ℝ)⁻¹ ^ (s : ℝ)) := by ring

/-- Any two same-level cylinder point sets have equal lower box-counting dimension. -/
theorem IsConformalIFS.lowerBoxDim_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    lowerBoxDim P = lowerBoxDim Q :=
  le_antisymm (lowerBoxDim_le_of_isCylinderPointSet h hP hQ)
    (lowerBoxDim_le_of_isCylinderPointSet h hQ hP)

private lemma assouadDim_le_of_isCylinderPointSet [Nontrivial E] (h : IsConformalIFS S X V)
    {n : ℕ} {P Q : Set E} (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    assouadDim P ≤ assouadDim Q := by
  obtain ⟨C, _, hcov⟩ := h.exists_externalCoveringNumber_inter_closedBall_le_of_isCylinderPointSet
  refine le_iInf₂ fun s ⟨C_Q, hCQ⟩ ↦ assouadDim_le_of_isAssouadHomogeneous
    (C := (C : ℝ≥0) * ((4 : ℝ≥0) ^ (s : ℝ) * C_Q) + C) fun x _ r R hr hR ↦ ?_
  have hcov_r := hcov hP hQ x (R := R) hr; rw [max_eq_left hR, ← two_mul] at hcov_r
  have hQ_bd : (externalCoveringNumber r (Q ∩ closedBall x (2 * R)) : ℝ≥0∞) ≤
      ↑(((4 : ℝ≥0) ^ (s : ℝ) * C_Q) * (R / r) ^ (s : ℝ)) :=
    cylinder_Q_shift_le fun y hyQ ↦ by
      have h4R : r ≤ 4 * R := hR.trans (le_mul_of_one_le_left zero_le (by norm_num))
      refine (hCQ hyQ hr h4R).trans_eq ?_
      rw [ENNReal.coe_inj, mul_div_assoc, NNReal.mul_rpow]; ring
  exact cylinder_closedBall_combine hcov_r hQ_bd
    (NNReal.one_le_rpow ((one_le_div hr).mpr hR) s.coe_nonneg)

/-- Any two same-level cylinder point sets have equal Assouad dimension. -/
theorem IsConformalIFS.assouadDim_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    assouadDim P = assouadDim Q :=
  le_antisymm (assouadDim_le_of_isCylinderPointSet h hP hQ)
    (assouadDim_le_of_isCylinderPointSet h hQ hP)

private lemma upperAssouadSpectrum_le_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ P ≤ upperAssouadSpectrum θ Q := by
  classical
  have _ : Metric.IsDoubling E := isDoubling_of_finiteDimensional
  obtain ⟨C, _, hcov⟩ := h.exists_externalCoveringNumber_inter_closedBall_le_of_isCylinderPointSet
  have hPbdd : Bornology.IsBounded P := h.isCompact_X.isBounded.subset (hP.subset_X h)
  have hPtb : TotallyBounded P := Metric.IsBounded.totallyBounded_of_isDoubling hPbdd
  obtain ⟨D_P, _, hDP_fin, hDP_cov, -⟩ := exists_set_encard_eq_coveringNumber
    ((coveringNumber_two_mul_le_externalCoveringNumber (1 / 8) P).trans_lt
      (totallyBounded_externalCoveringNumber_lt_top hPtb (by norm_num))).ne
  rw [isCover_iff_subset_iUnion_closedBall,
    show (2 : ℝ≥0) * (1 / 8 : ℝ≥0) = 1 / 4 by norm_num] at hDP_cov
  let F : Finset E := hDP_fin.toFinset
  let δ₀ : ℝ≥0 := (1 / 4 : ℝ≥0) ^ θ⁻¹
  obtain ⟨M₀, hM₀_eq⟩ := exists_nat_eq_externalCoveringNumber hPtb
    (show 0 < δ₀ by rw [← NNReal.coe_pos, NNReal.coe_rpow]; positivity)
  refine le_iInf₂ fun s ⟨C_Q, hCQ⟩ ↦ ?_
  let C₁ : ℝ≥0 := (C : ℝ≥0) * ((4 : ℝ≥0) ^ (s : ℝ) * C_Q) + C
  let C_tot : ℝ≥0 := max (M₀ : ℝ≥0) ((max F.card 1 : ℕ) * C₁)
  refine upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling
    (C := C_tot) ⟨hPbdd, fun x _ r R hr0 hrR hR1 ↦ ?_⟩
  have hrpow_le : ∀ {R' : ℝ≥0}, 0 < R' → R' ≤ 1 → R' ^ θ⁻¹ ≤ R' := fun hR'0 hR'1 ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
    exact (Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR'0) hR'1
      ((one_le_inv₀ hθ.1).mpr hθ.2.le)).trans_eq (Real.rpow_one _)
  have hRpos : 0 < R := pos_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; rw [NNReal.zero_rpow (inv_ne_zero hθ.1.ne')] at hrR; exact (hr0.trans_le hrR).false
  have hge1 : (1 : ℝ≥0) ≤ (R / r) ^ (s : ℝ) :=
    NNReal.one_le_rpow ((one_le_div hr0).mpr (hrR.trans (hrpow_le hRpos hR1))) s.coe_nonneg
  have hsmall_R : ∀ (x' : E) {R' : ℝ≥0}, R' ≤ 1 / 4 → r ≤ R' ^ θ⁻¹ →
      (externalCoveringNumber r (P ∩ closedBall x' R') : ℝ≥0∞) ≤
        ↑(C₁ * (R' / r) ^ (s : ℝ)) := fun x' R' hR'14 hrR' ↦ by
    have hR'pos : 0 < R' := pos_iff_ne_zero.mpr fun h0 ↦ by
      subst h0; rw [NNReal.zero_rpow (inv_ne_zero hθ.1.ne')] at hrR'
      exact (hr0.trans_le hrR').false
    have hrR'_le : r ≤ R' :=
      hrR'.trans (hrpow_le hR'pos ((NNReal.coe_le_coe.mpr hR'14).trans (by norm_num)))
    have hcov_r := hcov hP hQ x' (R := R') hr0; rw [max_eq_left hrR'_le, ← two_mul] at hcov_r
    refine cylinder_closedBall_combine hcov_r (cylinder_Q_shift_le fun y hyQ ↦ ?_)
      (NNReal.one_le_rpow ((one_le_div hr0).mpr hrR'_le) s.coe_nonneg)
    have h4R'1 : 4 * R' ≤ 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith [show (R' : ℝ) ≤ 1 / 4 from hR'14]
    refine (hCQ.2 hyQ hr0 (hrR'.trans (NNReal.rpow_le_rpow
      (le_mul_of_one_le_left zero_le (by norm_num)) (inv_nonneg.mpr hθ.1.le))) h4R'1).trans_eq ?_
    rw [mul_div_assoc, NNReal.mul_rpow]; congr 1; ring
  by_cases hR14 : R ≤ 1 / 4
  · exact (hsmall_R x hR14 hrR).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left zero_le (Nat.one_le_cast.mpr (le_max_right F.card 1))).trans
        (le_max_right (M₀ : ℝ≥0) _)) zero_le))
  push Not at hR14
  by_cases hr_big : δ₀ < r
  · exact externalCoveringNumber_fallback_le hM₀_eq hr_big.le hge1 C_tot (le_max_left _ _) x R
  have hsub_u : P ∩ closedBall x (R : ℝ) ⊆ ⋃ a ∈ F, P ∩ closedBall a ((1 / 4 : ℝ≥0) : ℝ) :=
    fun z ⟨hzP, _⟩ ↦ let ⟨a, haD, hza⟩ := mem_iUnion₂.mp (hDP_cov hzP)
      mem_iUnion₂.mpr ⟨a, hDP_fin.mem_toFinset.mpr haD, hzP, hza⟩
  have hcov_u : (externalCoveringNumber r (P ∩ closedBall x R) : ℝ≥0∞) ≤
      ∑ _a ∈ F, ↑(C₁ * ((1 / 4 : ℝ≥0) / r) ^ (s : ℝ)) := by
    refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub_u).trans
      (externalCoveringNumber_biUnion_finset_le r F _))).trans ?_
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add]
        exact add_le_add (hsmall_R a le_rfl (not_lt.mp hr_big)) ih
  have hF_le : (F.card : ℝ≥0) * (C₁ * ((1 / 4 : ℝ≥0) / r) ^ (s : ℝ)) ≤
      C_tot * (R / r) ^ (s : ℝ) := by
    calc (F.card : ℝ≥0) * (C₁ * ((1 / 4 : ℝ≥0) / r) ^ (s : ℝ))
        ≤ (max F.card 1 : ℕ) * (C₁ * (R / r) ^ (s : ℝ)) :=
          mul_le_mul (Nat.cast_le.mpr (le_max_left _ _))
            (mul_le_mul_of_nonneg_left
              (NNReal.rpow_le_rpow (div_le_div_of_nonneg_right hR14.le zero_le) s.coe_nonneg)
              zero_le)
            zero_le zero_le
      _ = ((max F.card 1 : ℕ) * C₁) * (R / r) ^ (s : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ C_tot * (R / r) ^ (s : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  exact hcov_u.trans <| by
    simpa [Finset.sum_const, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul] using
      ENNReal.coe_le_coe.mpr hF_le

/-- Any two same-level cylinder point sets have equal upper Assouad spectrum for `θ ∈ (0, 1)`. -/
theorem IsConformalIFS.upperAssouadSpectrum_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ P = upperAssouadSpectrum θ Q :=
  le_antisymm (upperAssouadSpectrum_le_of_isCylinderPointSet h hP hQ hθ)
    (upperAssouadSpectrum_le_of_isCylinderPointSet h hQ hP hθ)

private lemma assouadSpectrum_le_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ P ≤ assouadSpectrum θ Q := by
  have _ : Metric.IsDoubling E := isDoubling_of_finiteDimensional
  let c : ℝ≥0 := (4 : ℝ≥0) ^ (-θ⁻¹)
  obtain ⟨K_d, _, hK_cov⟩ := externalCoveringNumber_mul_le_of_isDoubling (E := E)
    (show 0 < c by rw [← NNReal.coe_pos, NNReal.coe_rpow]; positivity)
  obtain ⟨C, _, hcov⟩ := h.exists_externalCoveringNumber_inter_closedBall_le_of_isCylinderPointSet
  have hPbdd : Bornology.IsBounded P := h.isCompact_X.isBounded.subset (hP.subset_X h)
  have hPtb : TotallyBounded P := Metric.IsBounded.totallyBounded_of_isDoubling hPbdd
  obtain ⟨M₀, hM₀_eq⟩ := exists_nat_eq_externalCoveringNumber hPtb
    (show 0 < (1 / 4 : ℝ≥0) ^ θ⁻¹ by rw [← NNReal.coe_pos, NNReal.coe_rpow]; positivity)
  refine le_iInf₂ fun s ⟨C_Q, hCQ⟩ ↦ ?_
  let C_tot : ℝ≥0 := max M₀ ((C : ℝ≥0) * ((K_d : ℝ≥0) * C_Q) + C)
  refine assouadSpectrum_le_of_hasAssouadSpectrumScaling
    (C := C_tot) ⟨hPbdd, fun x _ R hR0 hR1 ↦ ?_⟩
  have hr0 : 0 < R ^ θ⁻¹ := by rw [← NNReal.coe_pos, NNReal.coe_rpow]; positivity
  have hrR : R ^ θ⁻¹ ≤ R := by
    rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
    exact (Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1
      ((one_le_inv₀ hθ.1).mpr hθ.2.le)).trans_eq (Real.rpow_one _)
  have hge1 : (1 : ℝ≥0) ≤ (R / R ^ θ⁻¹) ^ (s : ℝ) :=
    NNReal.one_le_rpow ((one_le_div hr0).mpr hrR) s.coe_nonneg
  by_cases hR14 : R ≤ 1 / 4
  · have hcov_r := hcov hP hQ x (R := R) hr0; rw [max_eq_left hrR, ← two_mul] at hcov_r
    have hc_mul : c * (4 * R) ^ θ⁻¹ = R ^ θ⁻¹ := by
      dsimp [c]; rw [NNReal.mul_rpow, ← mul_assoc,
        ← NNReal.rpow_add (by norm_num : (4 : ℝ≥0) ≠ 0), neg_add_cancel, NNReal.rpow_zero, one_mul]
    have hQ_bd : (externalCoveringNumber (R ^ θ⁻¹) (Q ∩ closedBall x (2 * R)) : ℝ≥0∞) ≤
        ↑((K_d : ℝ≥0) * C_Q * (R / R ^ θ⁻¹) ^ (s : ℝ)) := by
      refine cylinder_Q_shift_le fun y hyQ ↦ ?_
      have h4R1 : 4 * R ≤ 1 := by
        rw [← NNReal.coe_le_coe]; push_cast; linarith [show (R : ℝ) ≤ 1 / 4 from hR14]
      have hK1 := (congrArg
          (fun ρ ↦ externalCoveringNumber ρ (Q ∩ closedBall y ((4 * R : ℝ≥0) : ℝ)))
          hc_mul.symm).trans_le
        (hK_cov _ (by rw [← NNReal.coe_pos, NNReal.coe_rpow]; positivity))
      have hK2 : (externalCoveringNumber (R ^ θ⁻¹) (Q ∩ closedBall y (4 * R)) : ℝ≥0∞) ≤
          ↑(K_d : ℝ≥0) * ↑(C_Q * ((4 * R) / (4 * R) ^ θ⁻¹) ^ (s : ℝ)) := by
        refine (ENat.toENNReal_mono hK1).trans ?_
        rw [ENat.toENNReal_mul, ENat.toENNReal_coe, ← ENNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (hCQ.2 hyQ (mul_pos (by norm_num) hR0) h4R1) zero_le
      refine hK2.trans ?_; rw [← ENNReal.coe_mul, mul_assoc]
      refine ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (NNReal.rpow_le_rpow ?_ s.coe_nonneg) zero_le) zero_le)
      rw [← NNReal.coe_le_coe]; push_cast
      have h4pow : (4 : ℝ) ≤ (4 : ℝ) ^ θ⁻¹ := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          ((one_le_inv₀ hθ.1).mpr hθ.2.le)
      rw [Real.mul_rpow (by norm_num) R.coe_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h4pow (by positivity : 0 ≤ (R : ℝ) * (R : ℝ) ^ θ⁻¹)]
    exact (cylinder_closedBall_combine hcov_r hQ_bd hge1).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_right (M₀ : ℝ≥0) _) zero_le))
  · exact externalCoveringNumber_fallback_le hM₀_eq
      (NNReal.rpow_le_rpow (lt_of_not_ge hR14).le (inv_nonneg.mpr hθ.1.le))
      hge1 C_tot (le_max_left _ _) x R

/-- Any two same-level cylinder point sets have equal Assouad spectrum for `θ ∈ (0, 1)`. -/
theorem IsConformalIFS.assouadSpectrum_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ P = assouadSpectrum θ Q :=
  le_antisymm (assouadSpectrum_le_of_isCylinderPointSet h hP hQ hθ)
    (assouadSpectrum_le_of_isCylinderPointSet h hQ hP hθ)

/-- Any two same-level cylinder point sets have equal quasi-Assouad dimension. -/
theorem IsConformalIFS.quasiAssouadDim_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    quasiAssouadDim P = quasiAssouadDim Q :=
  iSup_congr fun _ ↦ iSup_congr fun hθ ↦
    h.upperAssouadSpectrum_eq_of_isCylinderPointSet hP hQ hθ

/-- Any two same-level cylinder point sets have equal Assouad phase transition. -/
theorem IsConformalIFS.assouadPhaseTransition_eq_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    assouadPhaseTransition P = assouadPhaseTransition Q := by
  rw [assouadPhaseTransition_def, assouadPhaseTransition_def]; congr 1; congr 1; ext θ
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hθ
  rw [h.assouadSpectrum_eq_of_isCylinderPointSet hP hQ hθ,
    h.quasiAssouadDim_eq_of_isCylinderPointSet hP hQ]

/-- The three-parameter Assouad spectrum property transfers between any two same-level cylinder
point sets. -/
theorem IsConformalIFS.hasThreeParameterAssouadSpectrum_iff_of_isCylinderPointSet [Nontrivial E]
    (h : IsConformalIFS S X V) {n : ℕ} {P Q : Set E}
    (hP : IsCylinderPointSet S X n P) (hQ : IsCylinderPointSet S X n Q) :
    HasThreeParameterAssouadSpectrum P ↔ HasThreeParameterAssouadSpectrum Q := by
  simp only [hasThreeParameterAssouadSpectrum_def, h.upperBoxDim_eq_of_isCylinderPointSet hP hQ,
    h.quasiAssouadDim_eq_of_isCylinderPointSet hP hQ,
    h.assouadPhaseTransition_eq_of_isCylinderPointSet hP hQ]
  exact or_congr_right (forall₂_congr fun θ hθ ↦
    by rw [h.assouadSpectrum_eq_of_isCylinderPointSet hP hQ hθ])

end CylinderPointSet

/-! ### Section 2: Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive non-vacuity witness: `{1 / 6, 5 / 6}` is a branch point set for the middle-thirds
Cantor CIFS. -/
theorem isBranchPointSet_cantor :
    IsBranchPointSet (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) {1 / 6, 5 / 6} := by
  have hmem : (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; norm_num
  convert isConformalIFS_cantor.isBranchPointSet_range_of_mem_interior hmem using 1
  ext y; simp only [mem_insert_iff, mem_singleton_iff, mem_range, Bool.exists_bool]
  norm_num [eq_comm]

/-- Negative non-vacuity witness: `∅` fails `IsBranchPointSet` for the Cantor CIFS. -/
theorem not_isBranchPointSet_empty_cantor :
    ¬ IsBranchPointSet (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) ∅ := by
  intro h; obtain ⟨p, hp, _⟩ := (isBranchPointSet_iff.mp h).2 false; exact hp.1

/-- Negative non-vacuity witness: `{0, 1 / 3, 2 / 3}` fails `IsBranchPointSet` for the Cantor CIFS
because two distinct points lie in `[0, 1 / 3]`. -/
theorem not_isBranchPointSet_two_in_branch_cantor :
    ¬ IsBranchPointSet (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) {0, 1 / 3, 2 / 3} := by
  intro h; obtain ⟨p, _, huniq⟩ := (isBranchPointSet_iff.mp h).2 false
  have h0 : (0 : ℝ) = p := huniq 0 ⟨by simp, ⟨0, by norm_num, by norm_num⟩⟩
  have h1 : (1 / 3 : ℝ) = p := huniq (1 / 3) ⟨by simp, ⟨1, by norm_num, by norm_num⟩⟩
  linarith

end NonVacuity

end Dynamics
