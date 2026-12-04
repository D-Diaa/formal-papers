module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.RidgeRegression.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Restricted Eigenvalue Conditions, Lasso Oracle Inequalities, and Ridge SVD Risk

Non-asymptotic and spectral risk theory connecting Restricted Isometry, Restricted Eigenvalue,
and Compatibility conditions for Lasso estimation with exact singular-value bias–variance
decompositions and minimax tuning for Tikhonov–ridge regression over arbitrary finite index types
`[Fintype ι]` and `[Fintype κ]`, proved under standard Lean axioms:

1. **RE & `RIP ⟹ RE ⟹ Compatibility`**: `SatisfiesRestrictedEigenvalue`, its `@[simp]` API,
   `toCompatibility`, and `satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry`.
2. **Lasso basic inequality & cone membership**: `lasso_raw_basicInequality` and
   `lasso_basicInequality_coneMembership` (`βHat - βStar ∈ C(S, 3)`).
3. **Lasso oracle inequalities**: `lasso_slowRate_bound`, `lasso_slowRate_and_fastOracle_bound`,
   and `lasso_subgaussian_oracle_bounds`.
4. **Ridge SVD risk & tuning**: `ridgeBiasVec`, `ridgeBiasSqSVD`, `ridgeVarSVD`, `ridgeMseSVD`,
   `ridgePredMseSVD`, `ridge_biasVariance_mse_decomposition`, `ridge_predMse_svd_decomposition`,
   `ols_mse_eq_ridgeMseSVD_zero`, `ridge_dominates_ols_of_pos_eigenvalues`, and
   `ridge_minimax_optimal_tuning`.
5. **Non-vacuity witnesses**: `hadamardTwo_lasso_and_rip_witness`,
   `hadamardTwo_ridge_svd_and_tuning_witness`, and
   `overparamDesign_not_satisfiesRestrictedEigenvalue_witness`.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
open PaperLib.Matrix hiding SatisfiesRestrictedEigenvalue satisfiesRestrictedEigenvalue_def
  satisfiesRestrictedEigenvalue_iff lasso_slowRate_bound
open PaperLib.ProbabilityTheory (measureReal_forall_abs_empiricalNoiseCorr_le)

namespace Statistics.HighDimensional.LassoOracle

/-! ### 1. Restricted Eigenvalue Condition and `RIP ⟹ RE ⟹ Compatibility` Hierarchy -/

section RestrictedEigenvalueDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Restricted eigenvalue condition on `(S, α)` with singular-value scale constant `κRE ≥ 0`:
`0 ≤ κRE` and `κRE ^ 2 * ‖Δ‖₂^2 ≤ ‖X Δ‖_n^2` for all `Δ ∈ PaperLib.Matrix.compatibilityCone S α`. -/
def SatisfiesRestrictedEigenvalue (X : Matrix ι κ ℝ) (S : Finset κ) (α κRE : ℝ) : Prop :=
  0 ≤ κRE ∧ PaperLib.Matrix.HasRestrictedEigenvalue X S α (κRE ^ 2)

/-- Definitional unfolding of `SatisfiesRestrictedEigenvalue`. -/
lemma satisfiesRestrictedEigenvalue_def (X : Matrix ι κ ℝ) (S : Finset κ) (α κRE : ℝ) :
    SatisfiesRestrictedEigenvalue X S α κRE =
      (0 ≤ κRE ∧ PaperLib.Matrix.HasRestrictedEigenvalue X S α (κRE ^ 2)) := rfl

/-- Characterization of `SatisfiesRestrictedEigenvalue`. -/
@[simp, grind =]
lemma satisfiesRestrictedEigenvalue_iff {X : Matrix ι κ ℝ} {S : Finset κ} {α κRE : ℝ} :
    SatisfiesRestrictedEigenvalue X S α κRE ↔
      0 ≤ κRE ∧ PaperLib.Matrix.HasRestrictedEigenvalue X S α (κRE ^ 2) := Iff.rfl

/-- Any restricted eigenvalue scale constant `κRE` is nonnegative. -/
lemma SatisfiesRestrictedEigenvalue.nonneg {X : Matrix ι κ ℝ} {S : Finset κ} {α κRE : ℝ}
    (h : SatisfiesRestrictedEigenvalue X S α κRE) : 0 ≤ κRE := h.1

/-- Extracting `Matrix.HasRestrictedEigenvalue` with quadratic curvature `κRE ^ 2`. -/
lemma SatisfiesRestrictedEigenvalue.hasRestrictedEigenvalue {X : Matrix ι κ ℝ} {S : Finset κ}
    {α κRE : ℝ} (h : SatisfiesRestrictedEigenvalue X S α κRE) :
    PaperLib.Matrix.HasRestrictedEigenvalue X S α (κRE ^ 2) := h.2

/-- Quadratic design lower bound `κRE ^ 2 * ‖Δ‖₂^2 ≤ ‖X Δ‖_n^2` on the compatibility cone. -/
lemma SatisfiesRestrictedEigenvalue.designNormSq_ge {X : Matrix ι κ ℝ} {S : Finset κ}
    {α κRE : ℝ} (h : SatisfiesRestrictedEigenvalue X S α κRE) {Δ : κ → ℝ}
    (hΔ : Δ ∈ PaperLib.Matrix.compatibilityCone S α) :
    κRE ^ 2 * vecL2NormSq Δ ≤ designNormSq X Δ := h.hasRestrictedEigenvalue Δ hΔ

/-- Antitonicity of `SatisfiesRestrictedEigenvalue` in cone aperture `α` and scale `κRE ≥ 0`. -/
lemma SatisfiesRestrictedEigenvalue.anti {X : Matrix ι κ ℝ} {S : Finset κ}
    {α₁ α₂ κ₁ κ₂ : ℝ} (hα : α₁ ≤ α₂) (hκ₀ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂)
    (h : SatisfiesRestrictedEigenvalue X S α₂ κ₂) : SatisfiesRestrictedEigenvalue X S α₁ κ₁ :=
  ⟨hκ₀, h.hasRestrictedEigenvalue.anti hα (pow_le_pow_left₀ hκ₀ hκ 2)⟩

/-- **Restricted eigenvalue implies compatibility (`RE ⟹ Compatibility`)**. -/
theorem SatisfiesRestrictedEigenvalue.toCompatibility {X : Matrix ι κ ℝ} {S : Finset κ}
    {α κRE : ℝ} (h : SatisfiesRestrictedEigenvalue X S α κRE) :
    PaperLib.Matrix.HasCompatibilityCondition X S α (κRE ^ 2) :=
  h.hasRestrictedEigenvalue.hasCompatibilityCondition (sq_nonneg κRE)

end RestrictedEigenvalueDefs

section RipToReHelpers

private lemma exists_top_subset_finset {κ : Type*} [DecidableEq κ] (m : ℕ) (h : κ → ℝ)
    (R : Finset κ) :
    ∃ B : Finset κ, B ⊆ R ∧ B.card = min m R.card ∧ ∀ i ∈ B, ∀ j ∈ R \ B, |h j| ≤ |h i| := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R m with
  | ind n ih =>
      rcases Nat.eq_zero_or_pos m with rfl | _
      · exact ⟨∅, Finset.empty_subset R, by simp, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
      rcases R.eq_empty_or_nonempty with rfl | hRne
      · simp only [Finset.card_empty] at hcard
        exact ⟨∅, Finset.Subset.rfl, by simp [← hcard], fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
      obtain ⟨i₀, hi₀R, hi₀max⟩ := Finset.exists_max_image R (fun j ↦ |h j|) hRne
      set R' : Finset κ := R.erase i₀
      have hR'_card : R'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hi₀R
      obtain ⟨B', hB'_sub, hB'_card, hB'_max⟩ := ih R'.card hR'_card (m - 1) R' rfl
      have hi₀_not_B' : i₀ ∉ B' := fun hm ↦ (Finset.mem_erase.mp (hB'_sub hm)).1 rfl
      refine ⟨insert i₀ B', Finset.insert_subset hi₀R (hB'_sub.trans (Finset.erase_subset _ _)),
        ?_, fun i hi j hj ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hi₀_not_B', hB'_card, Finset.card_erase_of_mem hi₀R]; omega
      · rcases Finset.mem_sdiff.mp hj with ⟨hjR, hj_not⟩
        rcases Finset.mem_insert.mp hi with rfl | hiB'
        · exact hi₀max j hjR
        · exact hB'_max i hiB' j (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨fun hjeq ↦ hj_not (hjeq ▸ Finset.mem_insert_self _ _), hjR⟩,
              fun hm ↦ hj_not (Finset.mem_insert_of_mem hm)⟩)

private lemma exists_decreasing_shell_list {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}
    (hm : 0 < m) (h : κ → ℝ) (R : Finset κ) :
    ∃ L : List (Finset κ), (∀ B ∈ L, B ⊆ R ∧ B.card ≤ m) ∧ L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ Matrix.vecL2Norm (Matrix.vecRestrict B h)).sum ≤
        PaperLib.Matrix.vecL1NormOn R h / Real.sqrt m := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      rcases R.eq_empty_or_nonempty with rfl | _
      · exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
      by_cases hle : R.card ≤ m
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _, fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (PaperLib.Matrix.vecL1NormOn_nonneg R h) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : m < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset_finset m h R
      have hB₁_eq : B₁.card = m := by rw [hB₁_card, min_eq_left hlt.le]
      set R' : Finset κ := R \ B₁
      have hR'_card_eq : R'.card = R.card - m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card (by omega) R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < R'.card)
          rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩; exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ m := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hB₂_le : Matrix.vecL2Norm (Matrix.vecRestrict B₂ h) ≤
              PaperLib.Matrix.vecL1NormOn B₁ h / Real.sqrt m := by
            have hpt : ∀ j ∈ B₂, |h j| ≤ PaperLib.Matrix.vecL1NormOn B₁ h / m := fun j hj ↦ by
              rw [le_div_iff₀ hm_pos, PaperLib.Matrix.vecL1NormOn_def]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |h i|) |h j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum; linarith
            have hsq : PaperLib.Matrix.vecL2NormSq (Matrix.vecRestrict B₂ h) ≤
                (PaperLib.Matrix.vecL1NormOn B₁ h / Real.sqrt m) ^ 2 := by
              rw [Matrix.vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hm_pos.le]
              have hsum_le : ∑ j ∈ B₂, h j ^ 2 ≤
                  (B₂.card : ℝ) * (PaperLib.Matrix.vecL1NormOn B₁ h / m) ^ 2 := by
                have h1 : ∑ j ∈ B₂, h j ^ 2 ≤ ∑ _j ∈ B₂, (vecL1NormOn B₁ h / m) ^ 2 :=
                  Finset.sum_le_sum fun j hj ↦ by
                    rw [← sq_abs (h j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                simpa using h1
              exact hsum_le.trans <| (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card)
                (sq_nonneg _)).trans_eq (by field_simp [hm_pos.ne'])
            rw [Matrix.vecL2Norm_def]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg B₁ h) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · exact List.pairwise_cons.mpr ⟨fun B hB ↦ Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁, hL'_disj⟩
          · intro j hj; by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit :
                vecL1NormOn B₁ h + vecL1NormOn R' h = vecL1NormOn R h := by
              rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

private lemma vecRestrict_list_sum_apply {κ : Type*} [DecidableEq κ] (h : κ → ℝ) :
    ∀ L : List (Finset κ), L.Pairwise Disjoint → ∀ j : κ,
      (L.map (fun B ↦ Matrix.vecRestrict B h)).sum j = if ∃ B ∈ L, j ∈ B then h j else 0
  | [], _, _ => by simp
  | B :: rest, hpair, j => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, Pi.add_apply, Matrix.vecRestrict_apply,
        vecRestrict_list_sum_apply h rest hpair.2 j]
      by_cases hjB : j ∈ B
      · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hjB, hnot]
      · simp [hjB]

private lemma vecL2NormSq_disjoint_add {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (hdisj : ∀ j : κ, u j = 0 ∨ v j = 0) :
    vecL2NormSq (u + v) = vecL2NormSq u + vecL2NormSq v := by
  rw [vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rcases hdisj j with h | h <;> simp [h]

private lemma vecL2NormSq_list_sum_disjoint {κ : Type*} [Fintype κ] [DecidableEq κ] (h : κ → ℝ) :
    ∀ L : List (Finset κ), L.Pairwise Disjoint →
      PaperLib.Matrix.vecL2NormSq (L.map fun B ↦ Matrix.vecRestrict B h).sum =
        (L.map fun B ↦ PaperLib.Matrix.vecL2NormSq (Matrix.vecRestrict B h)).sum
  | [], _ => by simp
  | B :: rest, hpair => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        vecL2NormSq_disjoint_add, vecL2NormSq_list_sum_disjoint h rest hpair.2]
      intro j; by_cases hjB : j ∈ B
      · right; rw [vecRestrict_list_sum_apply h rest hpair.2 j]
        have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hnot]
      · left; simp [hjB]

private lemma list_sum_sq_le_sq_sum :
    ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) → (xs.map (· ^ 2)).sum ≤ xs.sum ^ 2
  | [], _ => by simp
  | x :: xs, hnn => by
      have hx : 0 ≤ x := hnn x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hnn y (List.mem_cons_of_mem _ hy)
      have hsum : 0 ≤ xs.sum := List.sum_nonneg hxs
      rw [List.map_cons, List.sum_cons, List.sum_cons]
      nlinarith [list_sum_sq_le_sq_sum xs hxs]

private lemma sqrt_designNormSq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    Real.sqrt (PaperLib.Matrix.designNormSq X v) =
      Real.sqrt (1 / (Fintype.card ι : ℝ)) * Matrix.vecL2Norm (X *ᵥ v) := by
  rw [PaperLib.Matrix.designNormSq_def, Real.sqrt_mul (one_div_nonneg.mpr (Nat.cast_nonneg _)),
    ← PaperLib.Matrix.vecL2NormSq_def, Matrix.vecL2Norm_def]

private lemma sqrt_designNormSq_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (u v : κ → ℝ) :
    Real.sqrt (PaperLib.Matrix.designNormSq X (u + v)) ≤
      Real.sqrt (designNormSq X u) + Real.sqrt (designNormSq X v) := by
  rw [sqrt_designNormSq_eq, sqrt_designNormSq_eq, sqrt_designNormSq_eq, ← mul_add,
    Matrix.mulVec_add]
  exact mul_le_mul_of_nonneg_left (Matrix.vecL2Norm_add_le _ _) (Real.sqrt_nonneg _)

private lemma sqrt_designNormSq_list_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) :
    ∀ L : List (κ → ℝ),
      Real.sqrt (designNormSq X L.sum) ≤ (L.map fun v ↦ Real.sqrt (designNormSq X v)).sum
  | [] => by simp
  | v :: vs => by
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (sqrt_designNormSq_add_le X v vs.sum).trans
        (add_le_add le_rfl (sqrt_designNormSq_list_sum_le X vs))

private lemma shell_tail_decomposition {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : ℕ} (hm : 0 < m) (S : Finset κ) (Δ : κ → ℝ) :
    ∃ (T₁ : Finset κ) (tail : List (Finset κ)),
      Disjoint S T₁ ∧ T₁.card ≤ m ∧ (∀ B ∈ tail, B.card ≤ m ∧ Disjoint S B ∧ Disjoint T₁ B) ∧
      tail.Pairwise Disjoint ∧
      Δ = Matrix.vecRestrict (S ∪ T₁) Δ + (tail.map fun B ↦ Matrix.vecRestrict B Δ).sum ∧
      (tail.map fun B ↦ Matrix.vecL2Norm (Matrix.vecRestrict B Δ)).sum ≤
        PaperLib.Matrix.vecL1NormCompl S Δ / Real.sqrt m := by
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := exists_decreasing_shell_list hm Δ Sᶜ
  set T₁ : Finset κ := L.headD ∅; set tail : List (Finset κ) := L.tail
  have hT₁_sub : T₁ ⊆ Sᶜ := by cases L with
    | nil => exact Finset.empty_subset _ | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).1
  have hT₁_card : T₁.card ≤ m := by cases L with
    | nil => simp [T₁] | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).2
  have hdisj01 : Disjoint S T₁ :=
    Finset.disjoint_right.mpr fun j hj₁ ↦ Finset.mem_compl.mp (hT₁_sub hj₁)
  refine ⟨T₁, tail, hdisj01, hT₁_card, ?_, ?_, ?_, ?_⟩
  · intro B hB; cases L with
    | nil => exact (List.not_mem_nil hB).elim
    | cons _ _ =>
        simp only [tail, List.tail_cons] at hB
        have hB' := hL_sub B (List.mem_cons_of_mem _ hB)
        exact ⟨hB'.2, Finset.disjoint_right.mpr fun j hj ↦ Finset.mem_compl.mp (hB'.1 hj),
          (List.pairwise_cons.mp hL_disj).1 B hB⟩
  · cases L with
    | nil => exact List.Pairwise.nil
    | cons _ _ => exact (List.pairwise_cons.mp hL_disj).2
  · have hL_eq : Matrix.vecRestrict Sᶜ Δ = (L.map fun B ↦ Matrix.vecRestrict B Δ).sum := by
      ext j; rw [vecRestrict_list_sum_apply Δ L hL_disj j, Matrix.vecRestrict_apply]
      by_cases hj : j ∈ Sᶜ
      · simp [hj, hL_cov j hj]
      · have hnot : ¬ ∃ B ∈ L, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ hj ((hL_sub B hB).1 hjB)
        simp [hj, hnot]
    have hsplit :
        Matrix.vecRestrict (S ∪ T₁) Δ = Matrix.vecRestrict S Δ + Matrix.vecRestrict T₁ Δ := by
      ext j; by_cases hj0 : j ∈ S <;> by_cases hj1 : j ∈ T₁
      · exact (Finset.disjoint_left.mp hdisj01 hj0 hj1).elim
      · simp [hj0, hj1]
      · simp [hj0, hj1]
      · simp [hj0, hj1]
    have hht : (L.map fun B ↦ Matrix.vecRestrict B Δ).sum =
        Matrix.vecRestrict T₁ Δ + (tail.map fun B ↦ Matrix.vecRestrict B Δ).sum := by
      cases L <;> simp [T₁, tail]
    calc Δ = Matrix.vecRestrict S Δ + Matrix.vecRestrict Sᶜ Δ :=
          (Matrix.vecRestrict_add_compl S Δ).symm
      _ = Matrix.vecRestrict (S ∪ T₁) Δ + (tail.map fun B ↦ Matrix.vecRestrict B Δ).sum := by
          rw [hL_eq, hht, ← add_assoc, ← hsplit]
  · rwa [PaperLib.Matrix.vecL1NormCompl_eq_vecL1NormOn_compl]

end RipToReHelpers

section RipToReTheorem

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Positivity of the Candès–Plan / Bickel–Ritov–Tsybakov restricted eigenvalue constant induced
by the restricted isometry property. -/
lemma ripToReConstant_pos {s m : ℕ} {δ α : ℝ} (hα : 0 ≤ α) (hm : 1 ≤ m)
    (hlt : α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ) < Real.sqrt (1 - δ)) :
    0 < (Real.sqrt (1 - δ) - α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ)) /
      Real.sqrt (1 + α ^ 2 * (s : ℝ) / (m : ℝ)) := by
  let _ := hα; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact div_pos (sub_pos.mpr hlt) (Real.sqrt_pos.mpr (by positivity))

/-- **`RIP ⟹ RE` (Candès–Plan / Bickel–Ritov–Tsybakov shell-partitioning theorem)**: if `X`
satisfies `Matrix.HasRestrictedIsometry (s + m) δ` with `0 ≤ δ < 1`, `S.card ≤ s`, `0 ≤ α`,
`1 ≤ m`, and `α * √(s / m) * √(1 + δ) < √(1 - δ)`, then `X` satisfies
`SatisfiesRestrictedEigenvalue X S α κRE` with strictly positive constant
`κRE = (√(1 - δ) - α * √(s / m) * √(1 + δ)) / √(1 + α ^ 2 * s / m)`. -/
theorem satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry
    {X : Matrix ι κ ℝ} {S : Finset κ} {s m : ℕ} {δ α : ℝ}
    (hRIP : PaperLib.Matrix.HasRestrictedIsometry X (s + m) δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hS : S.card ≤ s) (hα : 0 ≤ α) (hm : 1 ≤ m)
    (hlt : α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ) < Real.sqrt (1 - δ)) :
    SatisfiesRestrictedEigenvalue X S α
      ((Real.sqrt (1 - δ) - α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ)) /
        Real.sqrt (1 + α ^ 2 * (s : ℝ) / (m : ℝ))) := by
  classical
  set κRE : ℝ := (Real.sqrt (1 - δ) - α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ)) /
    Real.sqrt (1 + α ^ 2 * (s : ℝ) / (m : ℝ))
  refine ⟨(ripToReConstant_pos hα hm hlt).le, fun Δ hΔ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨T₁, tail, hdisj01, hT₁_card, htail_props, htail_disj, hdecomp, hL_sum⟩ :=
    shell_tail_decomposition hm S Δ
  set Δ₀ : κ → ℝ := Matrix.vecRestrict (S ∪ T₁) Δ
  set Δ_tail : κ → ℝ := (tail.map fun B ↦ Matrix.vecRestrict B Δ).sum
  set R : ℝ := (tail.map fun B ↦ Matrix.vecL2Norm (Matrix.vecRestrict B Δ)).sum
  have hR_nonneg : 0 ≤ R := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact Matrix.vecL2Norm_nonneg _
  have hΔ₀_le_norm : Matrix.vecL2Norm (Matrix.vecRestrict S Δ) ≤ Matrix.vecL2Norm Δ₀ := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, Matrix.vecL2NormSq_vecRestrict,
      Matrix.vecL2NormSq_vecRestrict]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ sq_nonneg _)
  have hR_bound : R ≤ α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Matrix.vecL2Norm Δ₀ := by
    have hcone := PaperLib.Matrix.mem_compatibilityCone_iff.mp hΔ
    have hcs : PaperLib.Matrix.vecL1NormOn S Δ ≤
      Real.sqrt S.card * Matrix.vecL2Norm (Matrix.vecRestrict S Δ) := by
      simpa only [Matrix.vecL1NormOn_vecRestrict] using
        Matrix.vecL1NormOn_le_sqrt_card_mul_vecL2Norm S (Matrix.vecRestrict S Δ)
    have hcs' : PaperLib.Matrix.vecL1NormOn S Δ ≤ Real.sqrt s * Matrix.vecL2Norm Δ₀ :=
      hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hS)) hΔ₀_le_norm
        (Matrix.vecL2Norm_nonneg _) (Real.sqrt_nonneg _))
    refine hL_sum.trans <| (div_le_div_of_nonneg_right
      (hcone.trans (mul_le_mul_of_nonneg_left hcs' hα)) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
  have hdes_Δ₀ : Real.sqrt (1 - δ) * Matrix.vecL2Norm Δ₀ ≤ Real.sqrt (designNormSq X Δ₀) := by
    have hST₁_card : (S ∪ T₁).card ≤ s + m := by rw [Finset.card_union_of_disjoint hdisj01]; omega
    rw [Matrix.vecL2Norm_def, ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (hRIP (S ∪ T₁) hST₁_card Δ₀ (fun j hj ↦ by simp [Δ₀, hj])).1
  have hdes_tail : Real.sqrt (PaperLib.Matrix.designNormSq X Δ_tail) ≤ Real.sqrt (1 + δ) * R := by
    have h1 : Real.sqrt (PaperLib.Matrix.designNormSq X Δ_tail) ≤
        (tail.map fun B ↦ Real.sqrt (designNormSq X (Matrix.vecRestrict B Δ))).sum := by
      simpa only [Δ_tail, List.map_map, Function.comp_def] using
        sqrt_designNormSq_list_sum_le X (tail.map fun B ↦ Matrix.vecRestrict B Δ)
    have hlist : ∀ xs : List (Finset κ), (∀ B ∈ xs, B.card ≤ m) →
        (xs.map fun B ↦ Real.sqrt (PaperLib.Matrix.designNormSq X (Matrix.vecRestrict B Δ))).sum ≤
          Real.sqrt (1 + δ) * (xs.map fun B ↦ Matrix.vecL2Norm (Matrix.vecRestrict B Δ)).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons B rest ih =>
          intro hxs
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
          have hB_card : B.card ≤ s + m :=
            (hxs B (List.mem_cons_self ..)).trans (Nat.le_add_left _ _)
          have hB_up : Real.sqrt (PaperLib.Matrix.designNormSq X (Matrix.vecRestrict B Δ)) ≤
              Real.sqrt (1 + δ) * Matrix.vecL2Norm (Matrix.vecRestrict B Δ) := by
            rw [Matrix.vecL2Norm_def, ← Real.sqrt_mul (by linarith)]
            exact Real.sqrt_le_sqrt ((hRIP B hB_card _ (fun j hj ↦ by simp [hj])).2)
          exact add_le_add hB_up (ih fun B' hB' ↦ hxs B' (List.mem_cons_of_mem _ hB'))
    exact h1.trans (hlist tail fun B hB ↦ (htail_props B hB).1)
  have hdes_Δ :
      (Real.sqrt (1 - δ) - α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ)) *
        Matrix.vecL2Norm Δ₀ ≤ Real.sqrt (PaperLib.Matrix.designNormSq X Δ) := by
    have htri : Real.sqrt (PaperLib.Matrix.designNormSq X Δ₀) ≤
        Real.sqrt (designNormSq X Δ) + Real.sqrt (designNormSq X Δ_tail) := by
      have hsub : X *ᵥ Δ₀ = X *ᵥ Δ - X *ᵥ Δ_tail := by
        rw [eq_sub_of_add_eq hdecomp.symm, Matrix.mulVec_sub]
      rw [sqrt_designNormSq_eq, sqrt_designNormSq_eq, sqrt_designNormSq_eq, ← mul_add, hsub]
      exact mul_le_mul_of_nonneg_left (Matrix.vecL2Norm_sub_le _ _) (Real.sqrt_nonneg _)
    have hR_prod : Real.sqrt (1 + δ) * R ≤
        α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ) * Matrix.vecL2Norm Δ₀ :=
      (mul_le_mul_of_nonneg_left hR_bound (Real.sqrt_nonneg _)).trans_eq (by ring)
    linarith
  have hpyth : PaperLib.Matrix.vecL2NormSq Δ ≤
      (1 + α ^ 2 * (s : ℝ) / (m : ℝ)) * PaperLib.Matrix.vecL2NormSq Δ₀ := by
    have hdisj_main : ∀ j : κ, Δ₀ j = 0 ∨ Δ_tail j = 0 := fun j ↦ by
      by_cases hj : j ∈ S ∪ T₁
      · right; dsimp only [Δ_tail]; rw [vecRestrict_list_sum_apply Δ tail htail_disj j]
        have hnot : ¬ ∃ B ∈ tail, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ by
          rcases Finset.mem_union.mp hj with hjS | hjT₁
          · exact Finset.disjoint_left.mp (htail_props B hB).2.1 hjS hjB
          · exact Finset.disjoint_left.mp (htail_props B hB).2.2 hjT₁ hjB
        simp [hnot]
      · left; simp [Δ₀, hj]
    have hsq_split : vecL2NormSq Δ = vecL2NormSq Δ₀ + vecL2NormSq Δ_tail := by
      rw [hdecomp, vecL2NormSq_disjoint_add hdisj_main]
    have htail_sq : PaperLib.Matrix.vecL2NormSq Δ_tail ≤ R ^ 2 := by
      rw [vecL2NormSq_list_sum_disjoint Δ tail htail_disj,
        show (tail.map fun B ↦ PaperLib.Matrix.vecL2NormSq (Matrix.vecRestrict B Δ)).sum =
          ((tail.map fun B ↦ Matrix.vecL2Norm (Matrix.vecRestrict B Δ)).map (· ^ 2)).sum by
          rw [List.map_map]; congr 1
          exact List.map_congr_left fun B _ ↦ (Matrix.sq_vecL2Norm _).symm]
      exact list_sum_sq_le_sq_sum _ fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact Matrix.vecL2Norm_nonneg _
    have hR_sq : R ^ 2 ≤ (α ^ 2 * (s : ℝ) / (m : ℝ)) * PaperLib.Matrix.vecL2NormSq Δ₀ := by
      have h := pow_le_pow_left₀ hR_nonneg hR_bound 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hm_pos.le),
        Matrix.sq_vecL2Norm] at h
      exact h.trans_eq (by ring)
    nlinarith
  set num : ℝ := Real.sqrt (1 - δ) - α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ)
  have hden_pos : 0 < 1 + α ^ 2 * (s : ℝ) / (m : ℝ) := by positivity
  have hsq_des : num ^ 2 * PaperLib.Matrix.vecL2NormSq Δ₀ ≤ PaperLib.Matrix.designNormSq X Δ := by
    have h := pow_le_pow_left₀
      (mul_nonneg (sub_pos.mpr hlt).le (Matrix.vecL2Norm_nonneg _)) hdes_Δ 2
    rwa [mul_pow, Matrix.sq_vecL2Norm, Real.sq_sqrt (PaperLib.Matrix.designNormSq_nonneg X Δ)] at h
  have hκ_sq : κRE ^ 2 = num ^ 2 / (1 + α ^ 2 * (s : ℝ) / (m : ℝ)) := by
    dsimp only [κRE, num]; rw [div_pow, Real.sq_sqrt hden_pos.le]
  rw [hκ_sq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left hpyth (sq_nonneg _)).trans <|
    (by ring : num ^ 2 * ((1 + α ^ 2 * (s : ℝ) / (m : ℝ)) * PaperLib.Matrix.vecL2NormSq Δ₀) =
      (num ^ 2 * PaperLib.Matrix.vecL2NormSq Δ₀) * (1 + α ^ 2 * (s : ℝ) / (m : ℝ))).trans_le
      (mul_le_mul_of_nonneg_right hsq_des hden_pos.le)

/-- Full **`RIP ⟹ RE ⟹ Compatibility`** implication chain. -/
theorem hasCompatibilityCondition_of_hasRestrictedIsometry
    {X : Matrix ι κ ℝ} {S : Finset κ} {s m : ℕ} {δ α : ℝ}
    (hRIP : PaperLib.Matrix.HasRestrictedIsometry X (s + m) δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hS : S.card ≤ s) (hα : 0 ≤ α) (hm : 1 ≤ m)
    (hlt : α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ) < Real.sqrt (1 - δ)) :
    PaperLib.Matrix.HasCompatibilityCondition X S α
      (((Real.sqrt (1 - δ) - α * Real.sqrt ((s : ℝ) / (m : ℝ)) * Real.sqrt (1 + δ)) /
        Real.sqrt (1 + α ^ 2 * (s : ℝ) / (m : ℝ))) ^ 2) :=
  (satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry hRIP hδ0 hδ1 hS hα hm hlt).toCompatibility

end RipToReTheorem

/-! ### 2. Lasso Basic Inequality and Compatibility Cone Membership -/

section LassoBasicAndCone

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Raw Lasso basic inequality** (without sparsity or restricted eigenvalue assumptions). -/
theorem lasso_raw_basicInequality
    (X : Matrix ι κ ℝ) (βStar βHat : κ → ℝ) (ε : ι → ℝ) (lam : ℝ)
    (hMin : PaperLib.Matrix.IsLassoMinimizer X (X *ᵥ βStar + ε) lam βHat) :
    (1 / 2 : ℝ) * PaperLib.Matrix.designNormSq X (βHat - βStar) ≤
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * (X *ᵥ (βHat - βStar)) i +
        lam * (PaperLib.Matrix.vecL1Norm βStar - PaperLib.Matrix.vecL1Norm βHat) := by
  by_cases hι : Nonempty ι
  · exact hMin.basic_inequality
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    have hopt := hMin.le βStar
    simp only [lassoObjective_def, Fintype.card_eq_zero, CharP.cast_eq_zero, mul_zero,
      div_zero, zero_mul, zero_add] at hopt
    simp only [PaperLib.Matrix.designNormSq_def, Fintype.card_eq_zero, CharP.cast_eq_zero, div_zero,
      mul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    linarith

private lemma empiricalNoiseInner_le_of_dual {X : Matrix ι κ ℝ} {ε : ι → ℝ} {c : ℝ}
    (hDual : ∀ j : κ, |(1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * X i j| ≤ c) (Δ : κ → ℝ) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * (X *ᵥ Δ) i ≤ c * PaperLib.Matrix.vecL1Norm Δ := by
  have h_swap : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * (X *ᵥ Δ) i =
      ∑ j : κ, ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * X i j) * Δ j := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦
      (Finset.sum_congr rfl fun i _ ↦ by ring).trans (Finset.sum_mul _ _ _).symm
  rw [h_swap, PaperLib.Matrix.vecL1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <|
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hDual j) (abs_nonneg _))

/-- **Lasso basic inequality and compatibility cone membership**: on the dual-norm event
`∀ j, |(1 / |ι|) ∑ i, ε i * X i j| ≤ lam / 2` with `0 < lam` and `βStar` supported on `S`, any
Lasso minimizer `βHat` satisfies `‖X(βHat - βStar)‖_n^2 + lam * ‖(βHat - βStar)_{S^c}‖₁ ≤
3 * lam * ‖(βHat - βStar)_S‖₁` and `βHat - βStar ∈ PaperLib.Matrix.compatibilityCone S 3`. -/
theorem lasso_basicInequality_coneMembership
    (X : Matrix ι κ ℝ) (S : Finset κ) (βStar βHat : κ → ℝ) (ε : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hS : ∀ j ∉ S, βStar j = 0)
    (hDual : ∀ j : κ, |(1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * X i j| ≤ lam / 2)
    (hMin : PaperLib.Matrix.IsLassoMinimizer X (X *ᵥ βStar + ε) lam βHat) :
    (designNormSq X (βHat - βStar) + lam * vecL1NormCompl S (βHat - βStar) ≤
      3 * lam * PaperLib.Matrix.vecL1NormOn S (βHat - βStar)) ∧
      (βHat - βStar ∈ PaperLib.Matrix.compatibilityCone S 3) := by
  have h_basic := lasso_raw_basicInequality X βStar βHat ε lam hMin
  have h_emp := empiricalNoiseInner_le_of_dual hDual (βHat - βStar)
  rw [← PaperLib.Matrix.vecL1NormOn_add_vecL1NormCompl S (βHat - βStar)] at h_emp
  have h_diff_l1 : PaperLib.Matrix.vecL1Norm βStar - PaperLib.Matrix.vecL1Norm βHat ≤
      vecL1NormOn S (βHat - βStar) - vecL1NormCompl S (βHat - βStar) := by
    have h_star := PaperLib.Matrix.vecL1Norm_eq_vecL1NormOn_of_support_subset hS
    have h_hat : PaperLib.Matrix.vecL1Norm βHat =
        PaperLib.Matrix.vecL1NormOn S βHat + PaperLib.Matrix.vecL1NormCompl S (βHat - βStar) := by
      rw [← PaperLib.Matrix.vecL1NormOn_add_vecL1NormCompl S βHat,
        PaperLib.Matrix.vecL1NormCompl_sub_eq_of_support_subset hS]
    have h_rev : PaperLib.Matrix.vecL1NormOn S βStar - PaperLib.Matrix.vecL1NormOn S βHat ≤
        PaperLib.Matrix.vecL1NormOn S (βHat - βStar) := by
      have h_sub := PaperLib.Matrix.vecL1NormOn_sub_le S βStar βHat
      rwa [show βStar - βHat = -(βHat - βStar) by abel, PaperLib.Matrix.vecL1NormOn_neg] at h_sub
    linarith
  have h1 : designNormSq X (βHat - βStar) + lam * vecL1NormCompl S (βHat - βStar) ≤
      3 * lam * PaperLib.Matrix.vecL1NormOn S (βHat - βStar) := by
    linarith [mul_le_mul_of_nonneg_left h_diff_l1 hlam.le]
  have h_dn : 0 ≤ designNormSq X (βHat - βStar) := designNormSq_nonneg X (βHat - βStar)
  exact ⟨h1,
    mem_compatibilityCone_iff.mpr (le_of_mul_le_mul_left (a := lam) (by linarith) hlam)⟩

end LassoBasicAndCone

/-! ### 3. Slow-Rate and Fast-Rate Deterministic and Sub-Gaussian Lasso Oracle Bounds -/

section LassoOracleBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **General Lasso slow-rate prediction bound** (requiring neither sparsity of `βStar` nor a
restricted eigenvalue condition). -/
theorem lasso_slowRate_bound
    (X : Matrix ι κ ℝ) (βStar βHat : κ → ℝ) (ε : ι → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hDual : ∀ j : κ, |(1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * X i j| ≤ lam / 2)
    (hMin : PaperLib.Matrix.IsLassoMinimizer X (X *ᵥ βStar + ε) lam βHat) :
    PaperLib.Matrix.designNormSq X (βHat - βStar) ≤ 3 * lam * PaperLib.Matrix.vecL1Norm βStar := by
  have h_basic := lasso_raw_basicInequality X βStar βHat ε lam hMin
  have h_tri :
      vecL1Norm (βHat - βStar) ≤ vecL1Norm βHat + vecL1Norm βStar := by
    rw [sub_eq_add_neg]
    exact (vecL1Norm_add_le βHat (-βStar)).trans_eq (by rw [vecL1Norm_neg])
  have h_emp := (empiricalNoiseInner_le_of_dual hDual (βHat - βStar)).trans
    (mul_le_mul_of_nonneg_left h_tri (by positivity))
  linarith [mul_nonneg hlam (PaperLib.Matrix.vecL1Norm_nonneg βHat)]

/-- **Simultaneous slow-rate and fast-rate deterministic Lasso oracle inequalities**: slow
prediction, fast prediction, fast $\ell_1$, and fast $\ell_2$ bounds under `RE(S, 3, κRE)`. -/
theorem lasso_slowRate_and_fastOracle_bound
    (X : Matrix ι κ ℝ) (S : Finset κ) (βStar βHat : κ → ℝ) (ε : ι → ℝ) {lam κRE : ℝ}
    (hlam : 0 < lam) (hS : ∀ j ∉ S, βStar j = 0)
    (hDual : ∀ j : κ, |(1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i * X i j| ≤ lam / 2)
    (hκRE : 0 < κRE) (hRE : SatisfiesRestrictedEigenvalue X S 3 κRE)
    (hMin : PaperLib.Matrix.IsLassoMinimizer X (X *ᵥ βStar + ε) lam βHat) :
    PaperLib.Matrix.designNormSq X (βHat - βStar) ≤ 3 * lam * PaperLib.Matrix.vecL1Norm βStar ∧
      PaperLib.Matrix.designNormSq X (βHat - βStar) ≤ (9 / κRE ^ 2) * (S.card : ℝ) * lam ^ 2 ∧
      PaperLib.Matrix.vecL1Norm (βHat - βStar) ≤ (12 / κRE ^ 2) * (S.card : ℝ) * lam ∧
      Matrix.vecL2Norm (βHat - βStar) ≤ (3 / κRE ^ 2) * Real.sqrt (S.card : ℝ) * lam := by
  have h_slow := lasso_slowRate_bound X βStar βHat ε hlam.le hDual hMin
  obtain ⟨h_ineq, h_cone⟩ :=
    lasso_basicInequality_coneMembership X S βStar βHat ε hlam hS hDual hMin
  set Δ : κ → ℝ := βHat - βStar
  have h_dn_le : PaperLib.Matrix.designNormSq X Δ ≤ 3 * lam * PaperLib.Matrix.vecL1NormOn S Δ := by
    linarith [mul_nonneg hlam.le (PaperLib.Matrix.vecL1NormCompl_nonneg S Δ)]
  have h_re_ineq : κRE ^ 2 * vecL2NormSq Δ ≤ 3 * lam * vecL1NormOn S Δ :=
    (hRE.designNormSq_ge h_cone).trans h_dn_le
  have h_l2_sq : PaperLib.Matrix.vecL2NormSq Δ ≤ (9 / κRE ^ 4) * (S.card : ℝ) * lam ^ 2 := by
    by_cases h0 : PaperLib.Matrix.vecL2NormSq Δ = 0
    · rw [h0]; positivity
    · have hpos : 0 < PaperLib.Matrix.vecL2NormSq Δ :=
        lt_of_le_of_ne (PaperLib.Matrix.vecL2NormSq_nonneg Δ) (Ne.symm h0)
      have h_quad : (κRE ^ 4 * PaperLib.Matrix.vecL2NormSq Δ) * PaperLib.Matrix.vecL2NormSq Δ ≤
          (9 * lam ^ 2 * (S.card : ℝ)) * PaperLib.Matrix.vecL2NormSq Δ := by
        have hsq := pow_le_pow_left₀
          (mul_nonneg (sq_nonneg κRE) (PaperLib.Matrix.vecL2NormSq_nonneg Δ)) h_re_ineq 2
        have hcs := mul_le_mul_of_nonneg_left
          (sq_vecL1NormOn_le_card_mul_vecL2NormSq S Δ) (by positivity : 0 ≤ 9 * lam ^ 2)
        nlinarith [show (κRE ^ 2 * PaperLib.Matrix.vecL2NormSq Δ) ^ 2 =
          (κRE ^ 4 * PaperLib.Matrix.vecL2NormSq Δ) * PaperLib.Matrix.vecL2NormSq Δ by ring,
          show (3 * lam * PaperLib.Matrix.vecL1NormOn S Δ) ^ 2 =
            9 * lam ^ 2 * (PaperLib.Matrix.vecL1NormOn S Δ) ^ 2 by ring,
          show 9 * lam ^ 2 * ((S.card : ℝ) * PaperLib.Matrix.vecL2NormSq Δ) =
            (9 * lam ^ 2 * (S.card : ℝ)) * PaperLib.Matrix.vecL2NormSq Δ by ring]
      exact ((le_div_iff₀' (pow_pos hκRE 4)).mpr (le_of_mul_le_mul_right h_quad hpos)).trans_eq
        (by ring)
  have h_l2 : Matrix.vecL2Norm Δ ≤ (3 / κRE ^ 2) * Real.sqrt (S.card : ℝ) * lam := by
    rw [Matrix.vecL2Norm_def,
      ← Real.sqrt_sq (by positivity : 0 ≤ (3 / κRE ^ 2) * Real.sqrt (S.card : ℝ) * lam)]
    refine Real.sqrt_le_sqrt (h_l2_sq.trans_eq ?_)
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have h_act : PaperLib.Matrix.vecL1NormOn S Δ ≤ (3 / κRE ^ 2) * (S.card : ℝ) * lam := by
    refine (Matrix.vecL1NormOn_le_sqrt_card_mul_vecL2Norm S Δ).trans <|
      (mul_le_mul_of_nonneg_left h_l2 (Real.sqrt_nonneg _)).trans_eq ?_
    calc Real.sqrt (S.card : ℝ) * ((3 / κRE ^ 2) * Real.sqrt (S.card : ℝ) * lam)
      _ = (3 / κRE ^ 2) * (Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ)) * lam := by ring
      _ = (3 / κRE ^ 2) * (S.card : ℝ) * lam := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h_fast_pred : PaperLib.Matrix.designNormSq X Δ ≤ (9 / κRE ^ 2) * (S.card : ℝ) * lam ^ 2 :=
    h_dn_le.trans <| (mul_le_mul_of_nonneg_left h_act (by positivity)).trans_eq (by ring)
  have h_l1 : PaperLib.Matrix.vecL1Norm Δ ≤ (12 / κRE ^ 2) * (S.card : ℝ) * lam :=
    (PaperLib.Matrix.vecL1Norm_le_of_mem_compatibilityCone h_cone).trans <|
      (mul_le_mul_of_nonneg_left h_act (by norm_num)).trans_eq (by ring)
  exact ⟨h_slow, h_fast_pred, h_l1, h_l2⟩

/-- **Sub-Gaussian high-probability specialization of the slow and fast Lasso oracle inequalities**:
for `lam = 2 * C * √(2 * σSq * (log(2 * |κ|) + δ) / |ι|)`, all four bounds hold simultaneously
with probability at least `1 - exp(-δ)`. -/
theorem lasso_subgaussian_oracle_bounds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Nonempty ι] [Nonempty κ]
    (X : Matrix ι κ ℝ) (S : Finset κ) (βStar : κ → ℝ) (ε : ι → Ω → ℝ)
    {σSq : ℝ≥0} (hσ : 0 < σSq) {C : ℝ} (hC : 0 < C) {δ : ℝ} (hδ : 0 ≤ δ)
    {κRE : ℝ} (hκRE : 0 < κRE) (hS : ∀ j ∉ S, βStar j = 0)
    (hRE : SatisfiesRestrictedEigenvalue X S 3 κRE)
    (hIndep : iIndepFun ε P)
    (hSubG : ∀ i : ι, HasSubgaussianMGF (ε i) σSq P)
    (hCol : ∀ j : κ, (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (X i j) ^ 2 ≤ C ^ 2) :
    let lam := 2 * C * Real.sqrt (2 * σSq * (Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι)
    let G : Set Ω :=
      {ω | ∀ j : κ, |(1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ε i ω * X i j| ≤ lam / 2}
    0 < lam ∧ 1 - Real.exp (-δ) ≤ P.real G ∧
      ∀ ω ∈ G, ∀ βHat : κ → ℝ,
        PaperLib.Matrix.IsLassoMinimizer X (X *ᵥ βStar + fun i ↦ ε i ω) lam βHat →
          PaperLib.Matrix.designNormSq X (βHat - βStar) ≤
            6 * Real.sqrt 2 * C * Real.sqrt σSq * PaperLib.Matrix.vecL1Norm βStar *
              Real.sqrt ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) ∧
          PaperLib.Matrix.designNormSq X (βHat - βStar) ≤
            (72 * C ^ 2 * σSq * (S.card : ℝ) / κRE ^ 2) *
              ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) ∧
          PaperLib.Matrix.vecL1Norm (βHat - βStar) ≤
            (24 * Real.sqrt 2 * C * Real.sqrt σSq * (S.card : ℝ) / κRE ^ 2) *
              Real.sqrt ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) ∧
          Matrix.vecL2Norm (βHat - βStar) ≤
            (6 * Real.sqrt 2 * C * Real.sqrt σSq * Real.sqrt (S.card : ℝ) / κRE ^ 2) *
              Real.sqrt ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) := by
  intro lam G
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hκ_ge : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log (2 * Fintype.card κ) := Real.log_pos (by linarith)
  have hσ_pos : (0 : ℝ) < σSq := hσ
  have h_rad_pos :
      0 < 2 * (σSq : ℝ) * (Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι := by positivity
  have hlam_pos : 0 < lam := by simp only [lam]; positivity
  have hlam_eq : lam = 2 * Real.sqrt 2 * C * Real.sqrt σSq *
      Real.sqrt ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) := by
    simp only [lam]
    rw [show 2 * (σSq : ℝ) * (Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι =
        (2 * (σSq : ℝ)) * ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
    ring
  have hlam_sq :
      lam ^ 2 = 8 * C ^ 2 * σSq * ((Real.log (2 * Fintype.card κ) + δ) / Fintype.card ι) := by
    simp only [lam]; rw [mul_pow, Real.sq_sqrt h_rad_pos.le]; ring
  refine ⟨hlam_pos, measureReal_forall_abs_empiricalNoiseCorr_le X ε hσ hC hδ hIndep hSubG hCol,
    fun ω hω βHat hMin ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ :=
    lasso_slowRate_and_fastOracle_bound X S βStar βHat (fun i ↦ ε i ω) hlam_pos hS hω hκRE hRE hMin
  exact ⟨h1.trans_eq (by rw [hlam_eq]; ring), h2.trans_eq (by rw [hlam_sq]; ring),
    h3.trans_eq (by rw [hlam_eq]; ring), h4.trans_eq (by rw [hlam_eq]; ring)⟩

end LassoOracleBounds

/-! ### 4. Ridge Regression SVD Bias–Variance Decomposition, Hoerl–Kennard Dominance, and Tuning -/

section RidgeSpectralRisk

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Deterministic shrinkage bias vector `ridgeEstimate X (X *ᵥ βStar) lam - βStar`. -/
noncomputable def ridgeBiasVec (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) : κ → ℝ :=
  ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar) lam - βStar

/-- Definitional unfolding of `ridgeBiasVec`. -/
lemma ridgeBiasVec_def (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) :
    ridgeBiasVec X lam βStar = ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar) lam - βStar := rfl

/-- Coordinatewise evaluation of `ridgeBiasVec`. -/
@[simp, grind =]
lemma ridgeBiasVec_apply (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) (j : κ) :
    ridgeBiasVec X lam βStar j = ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar) lam j - βStar j :=
  rfl

/-- Spectral (SVD) squared bias `∑ j, (lam / (d j + lam)) ^ 2 * α j ^ 2`. -/
noncomputable def ridgeBiasSqSVD (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) : ℝ :=
  let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
  ∑ j : κ, (lam / (hG.eigenvalues j + lam)) ^ 2 * ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2

/-- Definitional unfolding of `ridgeBiasSqSVD`. -/
lemma ridgeBiasSqSVD_def (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) :
    ridgeBiasSqSVD X lam βStar = let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
      ∑ j : κ, (lam / (hG.eigenvalues j + lam)) ^ 2 *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2 := rfl

/-- Spectral (SVD) parameter variance `σSq * ∑ j, d j / (d j + lam) ^ 2`. -/
noncomputable def ridgeVarSVD (X : Matrix ι κ ℝ) (lam σSq : ℝ) : ℝ :=
  let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
  σSq * ∑ j : κ, hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2

/-- Definitional unfolding of `ridgeVarSVD`. -/
lemma ridgeVarSVD_def (X : Matrix ι κ ℝ) (lam σSq : ℝ) :
    ridgeVarSVD X lam σSq = let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
      σSq * ∑ j : κ, hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2 := rfl

/-- Spectral (SVD) total parameter mean squared error `ridgeBiasSqSVD + ridgeVarSVD`. -/
noncomputable def ridgeMseSVD (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) (σSq : ℝ) : ℝ :=
  ridgeBiasSqSVD X lam βStar + ridgeVarSVD X lam σSq

/-- Definitional unfolding of `ridgeMseSVD`. -/
lemma ridgeMseSVD_def (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) (σSq : ℝ) :
    ridgeMseSVD X lam βStar σSq = ridgeBiasSqSVD X lam βStar + ridgeVarSVD X lam σSq := rfl

/-- Spectral (SVD) total prediction mean squared error. -/
noncomputable def ridgePredMseSVD (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) (σSq : ℝ) : ℝ :=
  let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
  (∑ j : κ, hG.eigenvalues j * (lam / (hG.eigenvalues j + lam)) ^ 2 *
    ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2) +
  σSq * ∑ j : κ, hG.eigenvalues j ^ 2 / (hG.eigenvalues j + lam) ^ 2

/-- Definitional unfolding of `ridgePredMseSVD`. -/
lemma ridgePredMseSVD_def (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) (σSq : ℝ) :
    ridgePredMseSVD X lam βStar σSq =
      let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
      (∑ j : κ, hG.eigenvalues j * (lam / (hG.eigenvalues j + lam)) ^ 2 *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2) +
      σSq * ∑ j : κ, hG.eigenvalues j ^ 2 / (hG.eigenvalues j + lam) ^ 2 := rfl

private lemma gramMatrix_eigenvalues_nonneg (X : Matrix ι κ ℝ) (j : κ) :
    0 ≤ (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues j :=
  (ProbabilityTheory.gramMatrix_posSemidef X).eigenvalues_nonneg j

private lemma gramMatrix_spectral_eq (X : Matrix ι κ ℝ) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    let U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
    ProbabilityTheory.gramMatrix X = U * Matrix.diagonal hG.eigenvalues * Uᵀ := by
  intro hG U; have hsp := hG.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hsp
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp

private lemma eigenvectorUnitary_mul_transpose (X : Matrix ι κ ℝ) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    U * Uᵀ = 1 := by
  intro U
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self
      (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary

private lemma eigenvectorUnitary_transpose_mul (X : Matrix ι κ ℝ) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    Uᵀ * U = 1 := by
  intro U
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self
      (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary

private lemma conj_diagonal_mul_conj_diagonal (X : Matrix ι κ ℝ) (f g : κ → ℝ) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
      U * Matrix.diagonal (fun j ↦ f j * g j) * Uᵀ := by
  intro U
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
    _ = U * Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᵀ := by
        rw [eigenvectorUnitary_transpose_mul X, Matrix.mul_one, Matrix.mul_assoc U]
    _ = U * Matrix.diagonal (fun j ↦ f j * g j) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma conj_diagonal_sandwich_inv (X : Matrix ι κ ℝ) {a d : κ → ℝ}
    (ha : ∀ j : κ, a j ≠ 0) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    (U * Matrix.diagonal (fun j ↦ (a j)⁻¹) * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) *
      (U * Matrix.diagonal (fun j ↦ (a j)⁻¹) * Uᵀ) =
      U * Matrix.diagonal (fun j ↦ d j / (a j) ^ 2) * Uᵀ := by
  intro U
  rw [conj_diagonal_mul_conj_diagonal, conj_diagonal_mul_conj_diagonal]
  congr 2; ext j k; by_cases hjk : j = k
  · subst hjk; simp only [Matrix.diagonal_apply_eq]; field_simp [ha j]
  · simp [hjk]

private lemma trace_conj_diagonal (X : Matrix ι κ ℝ) (f : κ → ℝ) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    Matrix.trace (U * Matrix.diagonal f * Uᵀ) = ∑ j : κ, f j := by
  intro U
  rw [Matrix.trace_mul_cycle, eigenvectorUnitary_transpose_mul X, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma ridgeMatrix_eq_spectral (X : Matrix ι κ ℝ) (lam : ℝ) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    let U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
    ProbabilityTheory.ridgeMatrix X lam =
      U * Matrix.diagonal (fun j ↦ hG.eigenvalues j + lam) * Uᵀ := by
  intro hG U
  have hdiag : Matrix.diagonal (fun j ↦ hG.eigenvalues j + lam) =
      Matrix.diagonal hG.eigenvalues + lam • (1 : Matrix κ κ ℝ) := by
    ext j k; by_cases hjk : j = k <;> simp [hjk]
  rw [ProbabilityTheory.ridgeMatrix_def]
  conv_lhs => rw [gramMatrix_spectral_eq X]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    eigenvectorUnitary_mul_transpose X]

private lemma conj_diagonal_inv_eq (X : Matrix ι κ ℝ) {f : κ → ℝ} (hf : ∀ j : κ, f j ≠ 0) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    (U * Matrix.diagonal f * Uᵀ)⁻¹ = U * Matrix.diagonal (fun j ↦ (f j)⁻¹) * Uᵀ := by
  intro U; refine Matrix.inv_eq_right_inv ?_; rw [conj_diagonal_mul_conj_diagonal]
  have hdiag : Matrix.diagonal (fun j ↦ f j * (f j)⁻¹) = (1 : Matrix κ κ ℝ) := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [hf j]
    · simp [hjk]
  rw [hdiag, Matrix.mul_one, eigenvectorUnitary_mul_transpose X]

private lemma ridgeMatrix_inv_eq_spectral (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    let U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
    (ProbabilityTheory.ridgeMatrix X lam)⁻¹ =
      U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ := by
  intro hG U; rw [ridgeMatrix_eq_spectral X lam]
  exact conj_diagonal_inv_eq X fun j ↦
    (add_pos_of_nonneg_of_pos (gramMatrix_eigenvalues_nonneg X j) hlam).ne'

private lemma gramMatrix_inv_eq_spectral (X : Matrix ι κ ℝ)
    (hEig : ∀ j : κ, 0 < (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues j) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    let U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
    (ProbabilityTheory.gramMatrix X)⁻¹ =
      U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j)⁻¹) * Uᵀ := by
  intro hG U; conv_lhs => rw [gramMatrix_spectral_eq X]
  exact conj_diagonal_inv_eq X fun j ↦ (hEig j).ne'

private lemma eigenvectorUnitary_transpose_mulVec_eq_inner (X : Matrix ι κ ℝ) (v : κ → ℝ) (j : κ) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    let U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
    (Uᵀ *ᵥ v) j = ⟪hG.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℝ := by
  intro hG U; rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : Uᵀ j k = ⇑(hG.eigenvectorBasis j) k := by
    rw [Matrix.transpose_apply]; exact Matrix.IsHermitian.eigenvectorUnitary_apply hG k j
  rw [hcol, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma eigenvectorUnitary_vecL2NormSq_mulVec (X : Matrix ι κ ℝ) (w : κ → ℝ) :
    let U : Matrix κ κ ℝ :=
      ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
    PaperLib.Matrix.vecL2NormSq (U *ᵥ w) = PaperLib.Matrix.vecL2NormSq w := by
  intro U
  rw [PaperLib.Matrix.vecL2NormSq_eq_dotProduct, PaperLib.Matrix.vecL2NormSq_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    eigenvectorUnitary_transpose_mul X, Matrix.one_mulVec]

private lemma sum_sq_inner_eigenvectorBasis (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    (∑ j : κ, ⟪hG.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℝ ^ 2) = PaperLib.Matrix.vecL2NormSq v := by
  intro hG
  have hparseval := hG.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 v)
  simp only [Real.norm_eq_abs, sq_abs] at hparseval
  rw [hparseval, ← Matrix.sq_vecL2Norm, Matrix.vecL2Norm_eq_norm_toLp]

private lemma ridgeBiasVec_eq_eigenvectorUnitary_mulVec
    (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) (βStar : κ → ℝ) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    let U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
    ridgeBiasVec X lam βStar =
      U *ᵥ (fun j ↦ (-lam / (hG.eigenvalues j + lam)) *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ) := by
  intro hG U
  have hG_sp : ProbabilityTheory.gramMatrix X = U * Matrix.diagonal hG.eigenvalues * Uᵀ :=
    gramMatrix_spectral_eq X
  have h_mat : (ProbabilityTheory.ridgeMatrix X lam)⁻¹ * ProbabilityTheory.gramMatrix X - 1 =
      U * Matrix.diagonal (fun j ↦ -lam / (hG.eigenvalues j + lam)) * Uᵀ := by
    rw [ridgeMatrix_inv_eq_spectral X hlam,
      congrArg (fun G ↦ (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ) * G - 1)
        hG_sp, conj_diagonal_mul_conj_diagonal, ← eigenvectorUnitary_mul_transpose X]
    have hsub_diag :
        Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹ * hG.eigenvalues j) -
          (1 : Matrix κ κ ℝ) =
        Matrix.diagonal (fun j ↦ -lam / (hG.eigenvalues j + lam)) := by
      ext j k; by_cases hjk : j = k
      · subst hjk
        have hne : hG.eigenvalues j + lam ≠ 0 :=
          (add_pos_of_nonneg_of_pos (gramMatrix_eigenvalues_nonneg X j) hlam).ne'
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        field_simp [hne]; ring
      · simp [hjk]
    rw [← Matrix.sub_mul, ← hsub_diag, Matrix.mul_sub, Matrix.mul_one]
  have hstep : ridgeBiasVec X lam βStar =
      ((ProbabilityTheory.ridgeMatrix X lam)⁻¹ * ProbabilityTheory.gramMatrix X - 1) *ᵥ βStar := by
    rw [ridgeBiasVec_def, ProbabilityTheory.ridgeEstimate_def, Matrix.mulVec_mulVec βStar Xᵀ X,
      ← ProbabilityTheory.gramMatrix_def, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec]
  rw [hstep, h_mat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 1; ext j
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, eigenvectorUnitary_transpose_mulVec_eq_inner]

private lemma ridgeEstimate_sub_eq_bias_add_noise
    (X : Matrix ι κ ℝ) (lam : ℝ) (βStar : κ → ℝ) (e : ι → ℝ) :
    ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar + e) lam - βStar =
      ridgeBiasVec X lam βStar + ((ProbabilityTheory.ridgeMatrix X lam)⁻¹ * Xᵀ) *ᵥ e := by
  rw [ridgeBiasVec_def, ProbabilityTheory.ridgeEstimate_def, ProbabilityTheory.ridgeEstimate_def,
    Matrix.mulVec_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel

/-- **Exact SVD bias identity**: for `0 < lam`,
`‖ridgeBiasVec X lam βStar‖₂^2 = ∑ j, (lam / (d j + lam)) ^ 2 * α j ^ 2`. -/
theorem ridgeBiasVec_normSq_eq_svd
    (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) (βStar : κ → ℝ) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    PaperLib.Matrix.vecL2NormSq (ridgeBiasVec X lam βStar) =
      ∑ j : κ, (lam / (hG.eigenvalues j + lam)) ^ 2 *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2 := by
  intro hG
  rw [ridgeBiasVec_eq_eigenvectorUnitary_mulVec X hlam βStar,
    eigenvectorUnitary_vecL2NormSq_mulVec X, PaperLib.Matrix.vecL2NormSq_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact SVD noise-trace identity**: for `0 < lam`,
`trace (((ridgeMatrix X lam)⁻¹ * Xᵀ) * ((ridgeMatrix X lam)⁻¹ * Xᵀ)ᵀ) =
∑ j, d j / (d j + lam) ^ 2`. -/
theorem ridgeNoiseTrace_eq_svd
    (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    Matrix.trace
      (((ProbabilityTheory.ridgeMatrix X lam)⁻¹ * Xᵀ) *
        ((ProbabilityTheory.ridgeMatrix X lam)⁻¹ * Xᵀ)ᵀ) =
      ∑ j : κ, hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2 := by
  intro hG
  set U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
  have hG_sp : ProbabilityTheory.gramMatrix X = U * Matrix.diagonal hG.eigenvalues * Uᵀ :=
    gramMatrix_spectral_eq X
  have hR_symm : ((ProbabilityTheory.ridgeMatrix X lam)⁻¹)ᵀ =
      (ProbabilityTheory.ridgeMatrix X lam)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ProbabilityTheory.ridgeMatrix_transpose]
  have ha : ∀ j : κ, hG.eigenvalues j + lam ≠ 0 := fun j ↦
    (add_pos_of_nonneg_of_pos (gramMatrix_eigenvalues_nonneg X j) hlam).ne'
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᵀ X, ← ProbabilityTheory.gramMatrix_def, ← Matrix.mul_assoc,
    ridgeMatrix_inv_eq_spectral X hlam,
    congrArg (fun G ↦ Matrix.trace ((U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ)
      * G * (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ))) hG_sp,
    conj_diagonal_sandwich_inv X ha, trace_conj_diagonal]

private lemma integrable_finset_sum_fun {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [DecidableEq κ] in
private lemma integral_quadratic_form_noise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix κ κ ℝ) (hA : A.IsSymm) (b₀ : κ → ℝ) (M : Matrix κ ι ℝ) (σSq : ℝ)
    (ε : ι → Ω → ℝ) (hMean : ∀ i : ι, ∫ ω, ε i ω ∂P = 0)
    (hVar : ∀ i : ι, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hUncorr : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∫ ω, ε i₁ ω * ε i₂ ω ∂P = 0)
    (hInt : ∀ i : ι, Integrable (ε i) P)
    (hIntProd : ∀ i₁ i₂ : ι, Integrable (fun ω ↦ ε i₁ ω * ε i₂ ω) P) :
    ∫ ω, (b₀ + M *ᵥ (fun i ↦ ε i ω)) ⬝ᵥ (A *ᵥ (b₀ + M *ᵥ (fun i ↦ ε i ω))) ∂P =
      b₀ ⬝ᵥ (A *ᵥ b₀) + σSq * Matrix.trace (Mᵀ * A * M) := by
  classical
  set c : ι → ℝ := (2 : ℝ) • (Mᵀ *ᵥ (A *ᵥ b₀)); set Q : Matrix ι ι ℝ := Mᵀ * A * M
  have h_pt : ∀ ω : Ω,
      (b₀ + M *ᵥ (fun i ↦ ε i ω)) ⬝ᵥ (A *ᵥ (b₀ + M *ᵥ (fun i ↦ ε i ω))) =
      b₀ ⬝ᵥ (A *ᵥ b₀) + (∑ i : ι, c i * ε i ω) +
        ∑ i₁ : ι, ∑ i₂ : ι, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω) := by
    intro ω; set e : ι → ℝ := fun i ↦ ε i ω
    have hcross : (M *ᵥ e) ⬝ᵥ (A *ᵥ b₀) = b₀ ⬝ᵥ (A *ᵥ (M *ᵥ e)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
    have hlin : 2 * (b₀ ⬝ᵥ (A *ᵥ (M *ᵥ e))) = ∑ i : ι, c i * e i := by
      rw [← hcross, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct, Finset.mul_sum]
      simp only [c, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hquad : (M *ᵥ e) ⬝ᵥ (A *ᵥ (M *ᵥ e)) =
        ∑ i₁ : ι, ∑ i₂ : ι, Q i₁ i₂ * (e i₁ * e i₂) := by
      have hq : (M *ᵥ e) ⬝ᵥ (A *ᵥ (M *ᵥ e)) = e ⬝ᵥ (Q *ᵥ e) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hq, dotProduct]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross]
    linarith [hlin, hquad]
  simp_rw [h_pt]
  have hInt0 : Integrable (fun _ : Ω ↦ b₀ ⬝ᵥ (A *ᵥ b₀)) P := integrable_const _
  have hInt1 : Integrable (fun ω ↦ ∑ i : ι, c i * ε i ω) P :=
    integrable_finset_sum_fun Finset.univ _ fun i _ ↦ (hInt i).const_mul (c i)
  have hInt2 : Integrable (fun ω ↦ ∑ i₁ : ι, ∑ i₂ : ι, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω)) P :=
    integrable_finset_sum_fun Finset.univ _ fun i₁ _ ↦
      integrable_finset_sum_fun Finset.univ _ fun i₂ _ ↦ (hIntProd i₁ i₂).const_mul (Q i₁ i₂)
  rw [MeasureTheory.integral_add (f := fun ω ↦ b₀ ⬝ᵥ (A *ᵥ b₀) + ∑ i : ι, c i * ε i ω)
      (g := fun ω ↦ ∑ i₁ : ι, ∑ i₂ : ι, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω)) (hInt0.add hInt1) hInt2,
    MeasureTheory.integral_add (f := fun _ : Ω ↦ b₀ ⬝ᵥ (A *ᵥ b₀))
      (g := fun ω ↦ ∑ i : ι, c i * ε i ω) hInt0 hInt1, MeasureTheory.integral_const]
  have hint1_eq : (∫ ω : Ω, ∑ i : ι, c i * ε i ω ∂P) = 0 := by
    rw [integral_finset_sum_fun Finset.univ _ fun i _ ↦ (hInt i).const_mul (c i)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hMean i, mul_zero]
  have hint2_eq : (∫ ω : Ω, ∑ i₁ : ι, ∑ i₂ : ι, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω) ∂P) =
      σSq * Matrix.trace Q := by
    rw [integral_finset_sum_fun Finset.univ _ fun i₁ _ ↦
      integrable_finset_sum_fun Finset.univ _ fun i₂ _ ↦ (hIntProd i₁ i₂).const_mul (Q i₁ i₂)]
    have hinner_eq : ∀ i₁ : ι,
        (∫ ω : Ω, ∑ i₂ : ι, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω) ∂P) = σSq * Q i₁ i₁ := fun i₁ ↦ by
      rw [integral_finset_sum_fun Finset.univ _ fun i₂ _ ↦ (hIntProd i₁ i₂).const_mul (Q i₁ i₂),
        ← Finset.add_sum_erase Finset.univ (fun i₂ ↦ ∫ ω, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω) ∂P)
          (Finset.mem_univ i₁)]
      have hdiag : (∫ ω : Ω, Q i₁ i₁ * (ε i₁ ω * ε i₁ ω) ∂P) = σSq * Q i₁ i₁ := by
        rw [integral_const_mul,
          show (fun ω ↦ ε i₁ ω * ε i₁ ω) = fun ω ↦ (ε i₁ ω) ^ 2 by funext ω; ring,
          hVar i₁, mul_comm]
      have hoff : (∑ i₂ ∈ Finset.univ.erase i₁, ∫ ω : Ω, Q i₁ i₂ * (ε i₁ ω * ε i₂ ω) ∂P) = 0 :=
        Finset.sum_eq_zero fun i₂ hi₂ ↦ by
          rw [integral_const_mul, hUncorr i₁ i₂ (Finset.ne_of_mem_erase hi₂).symm, mul_zero]
      rw [hdiag, hoff, add_zero]
    simp_rw [hinner_eq, ← Finset.mul_sum]; rfl
  simp [hint1_eq, hint2_eq]

/-- **Exact Ridge Regression Bias–Variance Parameter MSE Decomposition**: for `0 < lam` and
homoscedastic uncorrelated mean-zero noise `ε : ι → Ω → ℝ` on `(Ω, P)`,
`∫ ω, ‖ridgeEstimate X (X *ᵥ βStar + ε ω) lam - βStar‖₂^2 ∂P =
∑ j, (lam / (d j + lam)) ^ 2 * α j ^ 2 + σSq * ∑ j, d j / (d j + lam) ^ 2`. -/
theorem ridge_biasVariance_mse_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) (βStar : κ → ℝ) (σSq : ℝ) (ε : ι → Ω → ℝ)
    (hMean : ∀ i : ι, ∫ ω, ε i ω ∂P = 0) (hVar : ∀ i : ι, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hUncorr : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∫ ω, ε i₁ ω * ε i₂ ω ∂P = 0)
    (hInt : ∀ i : ι, Integrable (ε i) P)
    (hIntProd : ∀ i₁ i₂ : ι, Integrable (fun ω ↦ ε i₁ ω * ε i₂ ω) P) :
    let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
    ∫ ω, PaperLib.Matrix.vecL2NormSq
      (ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) lam - βStar) ∂P =
      (∑ j : κ, (lam / (hG.eigenvalues j + lam)) ^ 2 *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2) +
      σSq * ∑ j : κ, hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2 := by
  intro hG; set M : Matrix κ ι ℝ := (ProbabilityTheory.ridgeMatrix X lam)⁻¹ * Xᵀ
  have herr : ∀ ω : Ω,
      PaperLib.Matrix.vecL2NormSq
        (ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) lam - βStar) =
      (ridgeBiasVec X lam βStar + M *ᵥ (fun i ↦ ε i ω)) ⬝ᵥ
        ((1 : Matrix κ κ ℝ) *ᵥ (ridgeBiasVec X lam βStar + M *ᵥ (fun i ↦ ε i ω))) := fun ω ↦ by
    rw [vecL2NormSq_eq_dotProduct, Matrix.one_mulVec, ridgeEstimate_sub_eq_bias_add_noise]
  simp_rw [herr]
  have hint := integral_quadratic_form_noise (1 : Matrix κ κ ℝ) Matrix.isSymm_one
    (ridgeBiasVec X lam βStar) M σSq ε hMean hVar hUncorr hInt hIntProd
  rw [Matrix.one_mulVec, ← PaperLib.Matrix.vecL2NormSq_eq_dotProduct,
    ridgeBiasVec_normSq_eq_svd X hlam βStar,
    Matrix.mul_one, Matrix.trace_mul_comm, ridgeNoiseTrace_eq_svd X hlam] at hint
  exact hint

/-- **Exact Ridge Regression Prediction MSE Decomposition**. -/
theorem ridge_predMse_svd_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) (βStar : κ → ℝ) (σSq : ℝ) (ε : ι → Ω → ℝ)
    (hMean : ∀ i : ι, ∫ ω, ε i ω ∂P = 0) (hVar : ∀ i : ι, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hUncorr : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∫ ω, ε i₁ ω * ε i₂ ω ∂P = 0)
    (hInt : ∀ i : ι, Integrable (ε i) P)
    (hIntProd : ∀ i₁ i₂ : ι, Integrable (fun ω ↦ ε i₁ ω * ε i₂ ω) P) :
    ∫ ω, PaperLib.Matrix.vecL2NormSq
      (X *ᵥ (ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) lam - βStar)) ∂P =
      ridgePredMseSVD X lam βStar σSq := by
  let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
  set U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul X
  have hG_sp : ProbabilityTheory.gramMatrix X = U * Matrix.diagonal hG.eigenvalues * Uᵀ :=
    gramMatrix_spectral_eq X
  set M : Matrix κ ι ℝ := (ProbabilityTheory.ridgeMatrix X lam)⁻¹ * Xᵀ
  have herr : ∀ ω : Ω,
      PaperLib.Matrix.vecL2NormSq
        (X *ᵥ (ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) lam - βStar)) =
      (ridgeBiasVec X lam βStar + M *ᵥ (fun i ↦ ε i ω)) ⬝ᵥ
        (ProbabilityTheory.gramMatrix X *ᵥ
          (ridgeBiasVec X lam βStar + M *ᵥ (fun i ↦ ε i ω))) := fun ω ↦ by
    rw [PaperLib.Matrix.vecL2NormSq_def, ProbabilityTheory.dotProduct_gramMatrix_mulVec,
      ridgeEstimate_sub_eq_bias_add_noise]
  simp_rw [herr]
  have hint := integral_quadratic_form_noise (ProbabilityTheory.gramMatrix X)
    (ProbabilityTheory.gramMatrix_isSymm X)
    (ridgeBiasVec X lam βStar) M σSq ε hMean hVar hUncorr hInt hIntProd
  have hbias_pred :
      ridgeBiasVec X lam βStar ⬝ᵥ (ProbabilityTheory.gramMatrix X *ᵥ ridgeBiasVec X lam βStar) =
      ∑ j : κ, hG.eigenvalues j * (lam / (hG.eigenvalues j + lam)) ^ 2 *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ ^ 2 := by
    set w : κ → ℝ := fun j ↦
      (-lam / (hG.eigenvalues j + lam)) * ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ
    rw [ridgeBiasVec_eq_eigenvectorUnitary_mulVec X hlam βStar,
      congrArg (fun G ↦ (U *ᵥ w) ⬝ᵥ (G *ᵥ (U *ᵥ w))) hG_sp]
    have hq : (U *ᵥ w) ⬝ᵥ ((U * Matrix.diagonal hG.eigenvalues * Uᵀ) *ᵥ (U *ᵥ w)) =
        w ⬝ᵥ (Matrix.diagonal hG.eigenvalues *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec (U *ᵥ w), ← Matrix.mulVec_mulVec (Uᵀ *ᵥ (U *ᵥ w)),
        Matrix.mulVec_mulVec w Uᵀ U, hUtU, Matrix.one_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    rw [hq, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_diagonal]; dsimp only [w]; ring
  have htr_pred : Matrix.trace (Mᵀ * ProbabilityTheory.gramMatrix X * M) =
      ∑ j : κ, hG.eigenvalues j ^ 2 / (hG.eigenvalues j + lam) ^ 2 := by
    have hR_symm : ((ProbabilityTheory.ridgeMatrix X lam)⁻¹)ᵀ =
        (ProbabilityTheory.ridgeMatrix X lam)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ProbabilityTheory.ridgeMatrix_transpose]
    have ha : ∀ j : κ, hG.eigenvalues j + lam ≠ 0 := fun j ↦
      (add_pos_of_nonneg_of_pos (gramMatrix_eigenvalues_nonneg X j) hlam).ne'
    have h_eq : Mᵀ * ProbabilityTheory.gramMatrix X * M =
        X * (U * Matrix.diagonal (fun j ↦ hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2) * Uᵀ) *
          Xᵀ := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm,
        ridgeMatrix_inv_eq_spectral X hlam, ← Matrix.mul_assoc, Matrix.mul_assoc X]
      have hmid : (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ) *
          ProbabilityTheory.gramMatrix X *
          (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ) =
          U * Matrix.diagonal (fun j ↦ hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2) * Uᵀ :=
        (congrArg (fun G ↦ (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ) * G *
          (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j + lam)⁻¹) * Uᵀ)) hG_sp).trans
          (conj_diagonal_sandwich_inv X ha)
      simp only [Matrix.mul_assoc] at hmid ⊢
      simpa only [Matrix.mul_assoc] using congrArg (fun Z ↦ X * Z * Xᵀ) hmid
    rw [h_eq, Matrix.trace_mul_cycle, ← ProbabilityTheory.gramMatrix_def]
    have htr' := congrArg (fun G ↦ Matrix.trace
      (G * (U * Matrix.diagonal (fun j ↦ hG.eigenvalues j / (hG.eigenvalues j + lam) ^ 2) * Uᵀ)))
      hG_sp
    rw [htr', conj_diagonal_mul_conj_diagonal, trace_conj_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hint, hbias_pred, htr_pred, ridgePredMseSVD_def]

/-- Normalized empirical prediction MSE `∫ ω, designNormSq X (...) ∂P` via `ridgePredMseSVD`. -/
theorem ridge_designNormSq_mse_svd_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) (βStar : κ → ℝ) (σSq : ℝ)
    (ε : ι → Ω → ℝ)
    (hMean : ∀ i : ι, ∫ ω, ε i ω ∂P = 0)
    (hVar : ∀ i : ι, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hUncorr : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∫ ω, ε i₁ ω * ε i₂ ω ∂P = 0)
    (hInt : ∀ i : ι, Integrable (ε i) P)
    (hIntProd : ∀ i₁ i₂ : ι, Integrable (fun ω ↦ ε i₁ ω * ε i₂ ω) P) :
    ∫ ω, PaperLib.Matrix.designNormSq X
      (ProbabilityTheory.ridgeEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) lam - βStar) ∂P =
      (1 / (Fintype.card ι : ℝ)) * ridgePredMseSVD X lam βStar σSq := by
  simpa only [designNormSq_def, ← vecL2NormSq_def, integral_const_mul] using
    congrArg ((1 / (Fintype.card ι : ℝ)) * ·)
      (ridge_predMse_svd_decomposition X hlam βStar σSq ε hMean hVar hUncorr hInt hIntProd)

/-- **Gauss–Markov OLS MSE in spectral coordinates**: when `Xᵀ * X` has strictly positive
eigenvalues `d j > 0`, the expected squared parameter error of `multipleOlsEstimate` equals
`ridgeMseSVD X 0 βStar σSq = σSq * ∑ j, 1 / d j`. -/
theorem ols_mse_eq_ridgeMseSVD_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix ι κ ℝ)
    (hEig : ∀ j : κ, 0 < (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues j)
    (βStar : κ → ℝ) (σSq : ℝ) (ε : ι → Ω → ℝ)
    (hMean : ∀ i : ι, ∫ ω, ε i ω ∂P = 0)
    (hVar : ∀ i : ι, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hUncorr : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∫ ω, ε i₁ ω * ε i₂ ω ∂P = 0)
    (hInt : ∀ i : ι, Integrable (ε i) P)
    (hIntProd : ∀ i₁ i₂ : ι, Integrable (fun ω ↦ ε i₁ ω * ε i₂ ω) P) :
    ∫ ω, PaperLib.Matrix.vecL2NormSq
      (ProbabilityTheory.multipleOlsEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) - βStar) ∂P =
      ridgeMseSVD X 0 βStar σSq := by
  let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
  set U : Matrix κ κ ℝ := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
  have hG_sp : ProbabilityTheory.gramMatrix X = U * Matrix.diagonal hG.eigenvalues * Uᵀ :=
    gramMatrix_spectral_eq X
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det := by
    rw [isUnit_iff_ne_zero, hG.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hEig j).ne'
  set M : Matrix κ ι ℝ := (ProbabilityTheory.gramMatrix X)⁻¹ * Xᵀ
  have herr : ∀ ω : Ω,
      PaperLib.Matrix.vecL2NormSq
        (ProbabilityTheory.multipleOlsEstimate X (X *ᵥ βStar + fun i ↦ ε i ω) - βStar) =
      (0 + M *ᵥ (fun i ↦ ε i ω)) ⬝ᵥ
        ((1 : Matrix κ κ ℝ) *ᵥ (0 + M *ᵥ (fun i ↦ ε i ω))) := fun ω ↦ by
    rw [PaperLib.Matrix.vecL2NormSq_eq_dotProduct, Matrix.one_mulVec, zero_add,
      ProbabilityTheory.multipleOlsEstimate_mulVec_add hunit βStar,
      ProbabilityTheory.multipleOlsEstimate_def, ← Matrix.mulVec_mulVec, add_sub_cancel_left]
  simp_rw [herr]
  have hint := integral_quadratic_form_noise (1 : Matrix κ κ ℝ) Matrix.isSymm_one
    0 M σSq ε hMean hVar hUncorr hInt hIntProd
  simp only [zero_dotProduct, Matrix.mul_one] at hint; rw [Matrix.trace_mul_comm] at hint
  have hG_symm : ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ = (ProbabilityTheory.gramMatrix X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ProbabilityTheory.gramMatrix_transpose]
  have htr : Matrix.trace (M * Mᵀ) = ∑ j : κ, 1 / hG.eigenvalues j := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hG_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ X, ← ProbabilityTheory.gramMatrix_def, ← Matrix.mul_assoc,
      gramMatrix_inv_eq_spectral X hEig,
      congrArg (fun G ↦ Matrix.trace ((U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j)⁻¹) * Uᵀ) *
        G * (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j)⁻¹) * Uᵀ))) hG_sp,
      conj_diagonal_sandwich_inv X (fun j ↦ (hEig j).ne'), trace_conj_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(hEig j).ne']
  rw [hint, htr, ridgeMseSVD_def, ridgeBiasSqSVD_def, ridgeVarSVD_def]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(hEig j).ne']

/-- **Hoerl–Kennard (1970) Existence Theorem**: whenever all eigenvalues `d j` of `Xᵀ * X` are
strictly positive, `0 < σSq`, and `βStar ≠ 0`, Ridge regression strictly dominates OLS in total
parameter MSE for every `0 < lam < 2 * σSq / PaperLib.Matrix.vecL2NormSq βStar`. -/
theorem ridge_dominates_ols_of_pos_eigenvalues
    (X : Matrix ι κ ℝ) (βStar : κ → ℝ) {σSq lam : ℝ}
    (hEig : ∀ j : κ, 0 < (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues j)
    (hσ : 0 < σSq) (hβ : βStar ≠ 0)
    (hlam0 : 0 < lam) (hlamU : lam < 2 * σSq / PaperLib.Matrix.vecL2NormSq βStar) :
    ridgeMseSVD X lam βStar σSq < ridgeMseSVD X 0 βStar σSq := by
  let hG := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian
  set d := hG.eigenvalues
  set α : κ → ℝ := fun j ↦ ⟪hG.eigenvectorBasis j, WithLp.toLp 2 βStar⟫_ℝ
  have h_nonempty : Nonempty κ := by
    by_contra h_empty; have := not_nonempty_iff.mp h_empty; exact hβ (Subsingleton.elim βStar 0)
  have h_norm_pos : 0 < vecL2NormSq βStar := lt_of_le_of_ne (vecL2NormSq_nonneg _)
    (fun h ↦ hβ (PaperLib.Matrix.vecL2NormSq_eq_zero_iff.mp h.symm))
  have h_α_le : ∀ j : κ, α j ^ 2 ≤ PaperLib.Matrix.vecL2NormSq βStar := fun j ↦ by
    rw [← sum_sq_inner_eigenvectorBasis X βStar]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (α k)) (Finset.mem_univ j)
  have h_lam_norm : lam * vecL2NormSq βStar < 2 * σSq := (lt_div_iff₀ h_norm_pos).mp hlamU
  have h_lhs : ridgeMseSVD X lam βStar σSq =
      ∑ j : κ, (lam ^ 2 * α j ^ 2 + σSq * d j) / (d j + lam) ^ 2 := by
    rw [ridgeMseSVD_def, ridgeBiasSqSVD_def, ridgeVarSVD_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [d, α]; field_simp [(add_pos (hEig j) hlam0).ne']
  have h_rhs : ridgeMseSVD X 0 βStar σSq = ∑ j : κ, σSq / d j := by
    rw [ridgeMseSVD_def, ridgeBiasSqSVD_def, ridgeVarSVD_def]
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; field_simp [(hEig j).ne']
  rw [h_lhs, h_rhs]; refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  have hdj : 0 < d j := hEig j
  have hden : 0 < d j * (d j + lam) ^ 2 := mul_pos hdj (sq_pos_of_pos (add_pos hdj hlam0))
  have h_diff : σSq / d j - (lam ^ 2 * α j ^ 2 + σSq * d j) / (d j + lam) ^ 2 =
      lam * (2 * σSq * d j + σSq * lam - lam * d j * α j ^ 2) / (d j * (d j + lam) ^ 2) := by
    field_simp [hdj.ne', (add_pos hdj hlam0).ne']; ring
  have h_num_pos : 0 < lam * (2 * σSq * d j + σSq * lam - lam * d j * α j ^ 2) :=
    mul_pos hlam0 (by nlinarith [mul_pos hσ hlam0, mul_lt_mul_of_pos_right h_lam_norm hdj,
      mul_le_mul_of_nonneg_left (h_α_le j) (mul_nonneg hlam0.le hdj.le)])
  linarith [div_pos h_num_pos hden]

private lemma ridge_univariate_risk_sub_eq
    {d a σSq lam : ℝ} (ha : 0 < a) (hσ : 0 < σSq) (hlam : 0 < lam) (hd : 0 ≤ d) :
    let lamStar : ℝ := σSq / a
    (lam ^ 2 * a + σSq * d) / (d + lam) ^ 2 - σSq / (d + lamStar) =
      a * d * (lam - lamStar) ^ 2 / ((d + lam) ^ 2 * (d + lamStar)) := by
  intro lamStar
  have h1 : d + lam ≠ 0 := (add_pos_of_nonneg_of_pos hd hlam).ne'
  have h2 : d + lamStar ≠ 0 := (add_pos_of_nonneg_of_pos hd (div_pos hσ ha)).ne'
  have h_rel : σSq = a * lamStar := by dsimp only [lamStar]; field_simp [ha.ne']
  rw [h_rel]; field_simp [ha.ne', h1, h2]; ring

/-- **Universal Isotropic Bayes / Average-Risk Optimal Tuning**: `lamStar = p * σSq / B ^ 2`
globally minimizes `∑ j, (lam ^ 2 * (B ^ 2 / p) + σSq * d j) / (d j + lam) ^ 2` over `lam > 0`. -/
theorem ridge_isotropic_bayes_optimal_tuning
    (X : Matrix ι κ ℝ) {B σSq : ℝ} (hB : 0 < B) (hσ : 0 < σSq)
    (hp : 1 ≤ Fintype.card κ) :
    let p : ℝ := Fintype.card κ
    let lamStar : ℝ := p * σSq / B ^ 2
    let d := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues
    ∀ lam : ℝ, 0 < lam →
      (∑ j : κ, (lamStar ^ 2 * (B ^ 2 / p) + σSq * d j) / (d j + lamStar) ^ 2) ≤
        ∑ j : κ, (lam ^ 2 * (B ^ 2 / p) + σSq * d j) / (d j + lam) ^ 2 := by
  intro p lamStar d lam hlam
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have ha_pos : 0 < B ^ 2 / p := div_pos (sq_pos_of_pos hB) hp_pos
  have hlamStar_eq : lamStar = σSq / (B ^ 2 / p) := by
    dsimp only [lamStar]; field_simp [hp_pos.ne', hB.ne']
  have hlamStar_pos : 0 < lamStar := by rw [hlamStar_eq]; exact div_pos hσ ha_pos
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdj : 0 ≤ d j := gramMatrix_eigenvalues_nonneg X j
  have h_id1 := ridge_univariate_risk_sub_eq ha_pos hσ hlam hdj
  have h_id2 := ridge_univariate_risk_sub_eq ha_pos hσ hlamStar_pos hdj
  dsimp only at h_id1 h_id2; rw [← hlamStar_eq] at h_id1 h_id2
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at h_id2
  have h_nn : 0 ≤ (B ^ 2 / p) * d j * (lam - lamStar) ^ 2 /
      ((d j + lam) ^ 2 * (d j + lamStar)) := by positivity
  linarith

/-- **Equal-Eigenvalue $\ell_2$-Ball Minimax Optimal Tuning**: when all eigenvalues of `Xᵀ * X`
equal `c > 0`, `lamStar = p * σSq / B ^ 2` achieves minimax risk `p * σSq * B ^ 2 /
(c * B ^ 2 + p * σSq)` over `‖βStar‖₂ ≤ B` with unique minimizer `lam = lamStar`. -/
theorem ridge_equalEigenvalue_minimax_tuning
    (X : Matrix ι κ ℝ) {B σSq c : ℝ} (hB : 0 < B) (hσ : 0 < σSq) (hc : 0 < c)
    (hp : 1 ≤ Fintype.card κ)
    (hEig : ∀ j : κ, (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues j = c) :
    let p : ℝ := Fintype.card κ
    let lamStar : ℝ := p * σSq / B ^ 2
    (∀ βStar : κ → ℝ, Matrix.vecL2Norm βStar ≤ B →
      ridgeMseSVD X lamStar βStar σSq ≤ p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq)) ∧
    (∀ lam : ℝ, 0 < lam →
      p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq) ≤
        (lam ^ 2 * B ^ 2 + p * σSq * c) / (c + lam) ^ 2 ∧
      (p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq) =
        (lam ^ 2 * B ^ 2 + p * σSq * c) / (c + lam) ^ 2 ↔ lam = lamStar)) := by
  intro p lamStar
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlamStar_pos : 0 < lamStar := by positivity
  have h_mse_eq : ∀ (lam : ℝ) (βStar : κ → ℝ), 0 < lam →
      ridgeMseSVD X lam βStar σSq =
        (lam ^ 2 * PaperLib.Matrix.vecL2NormSq βStar + p * σSq * c) / (c + lam) ^ 2 := by
    intro lam βStar hlam; rw [ridgeMseSVD_def, ridgeBiasSqSVD_def, ridgeVarSVD_def]; dsimp only
    simp_rw [hEig, ← Finset.mul_sum, sum_sq_inner_eigenvectorBasis X βStar,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [(add_pos hc hlam).ne']; ring
  have h_minimax_val :
      (lamStar ^ 2 * B ^ 2 + p * σSq * c) / (c + lamStar) ^ 2 =
        p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq) := by
    dsimp only [lamStar]
    have h1 : c + p * σSq / B ^ 2 ≠ 0 := (add_pos hc hlamStar_pos).ne'
    have h2 : c * B ^ 2 + p * σSq ≠ 0 := (by positivity : 0 < c * B ^ 2 + p * σSq).ne'
    field_simp [pow_ne_zero 2 hB.ne', h1, h2]; ring
  refine ⟨fun βStar hβ ↦ ?_, fun lam hlam ↦ ?_⟩
  · have h_sq : PaperLib.Matrix.vecL2NormSq βStar ≤ B ^ 2 := by
      rw [← Matrix.sq_vecL2Norm]; exact pow_le_pow_left₀ (Matrix.vecL2Norm_nonneg _) hβ 2
    rw [h_mse_eq lamStar βStar hlamStar_pos, ← h_minimax_val]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left h_sq (sq_nonneg _)) le_rfl) (sq_nonneg _)
  · have h1 : c + lam ≠ 0 := (add_pos hc hlam).ne'
    have h2 : c * B ^ 2 + p * σSq ≠ 0 := (by positivity : 0 < c * B ^ 2 + p * σSq).ne'
    have hden_pos : 0 < (c + lam) ^ 2 * (c * B ^ 2 + p * σSq) := by positivity
    have h_diff :
        (lam ^ 2 * B ^ 2 + p * σSq * c) / (c + lam) ^ 2 -
          p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq) =
        c * B ^ 4 * (lam - lamStar) ^ 2 / ((c + lam) ^ 2 * (c * B ^ 2 + p * σSq)) := by
      dsimp only [lamStar]; field_simp [hB.ne', h1, h2]; ring
    have h_nn : 0 ≤ c * B ^ 4 * (lam - lamStar) ^ 2 /
        ((c + lam) ^ 2 * (c * B ^ 2 + p * σSq)) := by positivity
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hlam_eq ↦ by rw [hlam_eq, h_minimax_val]⟩⟩
    have h0 : c * B ^ 4 * (lam - lamStar) ^ 2 /
        ((c + lam) ^ 2 * (c * B ^ 2 + p * σSq)) = 0 := by linarith
    rcases div_eq_zero_iff.mp h0 with hnum0 | hden0
    · rcases mul_eq_zero.mp hnum0 with hcb0 | hsq0
      · exact ((mul_pos hc (pow_pos hB 4)).ne' hcb0).elim
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · exact (hden_pos.ne' hden0).elim

/-- **Exact Minimax and Isotropic Optimal Ridge Tuning**: combines universal isotropic Bayes
optimality of `lamStar = p * σSq / B ^ 2` with $\ell_2$-ball minimax optimality. -/
theorem ridge_minimax_optimal_tuning
    (X : Matrix ι κ ℝ) {B σSq : ℝ} (hB : 0 < B) (hσ : 0 < σSq)
    (hp : 1 ≤ Fintype.card κ) :
    let p : ℝ := Fintype.card κ
    let lamStar : ℝ := p * σSq / B ^ 2
    let d := (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvalues
    (∀ lam : ℝ, 0 < lam →
      (∑ j : κ, (lamStar ^ 2 * (B ^ 2 / p) + σSq * d j) / (d j + lamStar) ^ 2) ≤
        ∑ j : κ, (lam ^ 2 * (B ^ 2 / p) + σSq * d j) / (d j + lam) ^ 2) ∧
    (∀ c : ℝ, 0 < c → (∀ j : κ, d j = c) →
      (∀ βStar : κ → ℝ, Matrix.vecL2Norm βStar ≤ B →
        ridgeMseSVD X lamStar βStar σSq ≤ p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq)) ∧
      (∀ lam : ℝ, 0 < lam →
        p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq) ≤
          (lam ^ 2 * B ^ 2 + p * σSq * c) / (c + lam) ^ 2 ∧
        (p * σSq * B ^ 2 / (c * B ^ 2 + p * σSq) =
          (lam ^ 2 * B ^ 2 + p * σSq * c) / (c + lam) ^ 2 ↔ lam = lamStar))) :=
  ⟨ridge_isotropic_bayes_optimal_tuning X hB hσ hp,
    fun _ hc hEig ↦ ridge_equalEigenvalue_minimax_tuning X hB hσ hc hp hEig⟩

end RidgeSpectralRisk

/-! ### 5. Concrete Positive and Negative Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- **Concrete `Fin 2` Hadamard witness for `RIP ⟹ RE` and Lasso oracle bounds**. -/
theorem hadamardTwo_lasso_and_rip_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := PaperLib.Matrix.hadamardTwo
    let S : Finset (Fin 2) := {0}
    let βStar : Fin 2 → ℝ := ![1, 0]
    let βHat : Fin 2 → ℝ := ![1 / 2, 0]
    SatisfiesRestrictedEigenvalue H S (1 / 2)
      ((Real.sqrt (1 - 0) - (1 / 2 : ℝ) * Real.sqrt ((1 : ℝ) / (1 : ℝ)) * Real.sqrt (1 + 0)) /
        Real.sqrt (1 + (1 / 2 : ℝ) ^ 2 * (1 : ℝ) / (1 : ℝ))) ∧
      SatisfiesRestrictedEigenvalue H S 3 1 ∧
      βHat - βStar ≠ 0 ∧
      (designNormSq H (βHat - βStar) + 1 * vecL1NormCompl S (βHat - βStar) ≤
        3 * 1 * PaperLib.Matrix.vecL1NormOn S (βHat - βStar)) ∧
      (βHat - βStar ∈ PaperLib.Matrix.compatibilityCone S 3) ∧
      (PaperLib.Matrix.designNormSq H (βHat - βStar) ≤ 3 * 1 * PaperLib.Matrix.vecL1Norm βStar ∧
        PaperLib.Matrix.designNormSq H (βHat - βStar) ≤ (9 / 1 ^ 2) * (S.card : ℝ) * 1 ^ 2 ∧
        PaperLib.Matrix.vecL1Norm (βHat - βStar) ≤ (12 / 1 ^ 2) * (S.card : ℝ) * 1 ∧
        Matrix.vecL2Norm (βHat - βStar) ≤ (3 / 1 ^ 2) * Real.sqrt (S.card : ℝ) * 1) := by
  intro H S βStar βHat
  set ε : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hRIP : HasRestrictedIsometry H (1 + 1) 0 := hadamardTwo_hasRestrictedIsometry_zero 2
  have hS_card : S.card ≤ 1 := by simp [S]
  have hlt : (1 / 2 : ℝ) * Real.sqrt (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * Real.sqrt (1 + 0) <
      Real.sqrt (1 - 0) := by norm_num
  have hRE_rip : SatisfiesRestrictedEigenvalue H S (1 / 2)
      ((Real.sqrt (1 - 0) - (1 / 2 : ℝ) * Real.sqrt ((1 : ℝ) / (1 : ℝ)) * Real.sqrt (1 + 0)) /
        Real.sqrt (1 + (1 / 2 : ℝ) ^ 2 * (1 : ℝ) / (1 : ℝ))) := by
    simpa only [Nat.cast_one] using satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry
      (δ := (0 : ℝ)) (α := (1 / 2 : ℝ)) hRIP (le_refl (0 : ℝ)) zero_lt_one hS_card
      (by norm_num) (le_refl 1) hlt
  have hRE3 : SatisfiesRestrictedEigenvalue H S 3 1 :=
    ⟨zero_le_one, by simpa only [one_pow] using hadamardTwo_hasRestrictedEigenvalue_one S 3⟩
  have hne : βHat - βStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [βHat, βStar] at h0; norm_num at h0
  have hSupp : ∀ j ∉ S, βStar j = 0 := fun j hj ↦ by
    fin_cases j; · exact (hj (by simp [S])).elim
    · simp [βStar]
  have hDual : ∀ j : Fin 2,
      |(1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i : Fin 2, ε i * H i j| ≤ (1 : ℝ) / 2 := fun j ↦ by
    fin_cases j
    · simp [H, ε, PaperLib.Matrix.hadamardTwo_def, Fin.sum_univ_two]; norm_num
    · simp [H, ε, PaperLib.Matrix.hadamardTwo_def, Fin.sum_univ_two]
  have hMin : PaperLib.Matrix.IsLassoMinimizer H (H *ᵥ βStar + ε) 1 βHat := fun θ ↦ by
    have hy : H *ᵥ βStar + ε = ![3 / 2, 3 / 2] := by
      ext i; fin_cases i <;>
        · simp only [H, βStar, ε, hadamardTwo_def, Pi.add_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.of_apply]; norm_num
    rw [hy]
    simp only [lassoObjective_def, vecL1Norm_def, Matrix.mulVec, dotProduct,
      H, PaperLib.Matrix.hadamardTwo_def, Fin.sum_univ_two, Matrix.of_apply, Fintype.card_fin, βHat,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    nlinarith [sq_nonneg (θ 0 - 1 / 2), sq_nonneg (θ 1), le_abs_self (θ 0), abs_nonneg (θ 1)]
  have hBasic := lasso_basicInequality_coneMembership H S βStar βHat ε zero_lt_one hSupp hDual hMin
  exact ⟨hRE_rip, hRE3, hne, hBasic.1, hBasic.2,
    lasso_slowRate_and_fastOracle_bound H S βStar βHat ε zero_lt_one hSupp hDual
      zero_lt_one hRE3 hMin⟩

/-- **Concrete `Fin 2` Hadamard witness for Ridge SVD MSE, Hoerl–Kennard dominance, and minimax
optimal tuning**. -/
theorem hadamardTwo_ridge_svd_and_tuning_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := PaperLib.Matrix.hadamardTwo
    let βStar : Fin 2 → ℝ := ![1, 0]
    let hG := (ProbabilityTheory.gramMatrix_posSemidef H).isHermitian
    (∀ j : Fin 2, hG.eigenvalues j = 2) ∧
      ridgeMseSVD H 1 βStar 1 < ridgeMseSVD H 0 βStar 1 ∧
      ridgeMseSVD H 2 βStar 1 = 1 / 2 ∧
      (∀ lam : ℝ, 0 < lam →
        1 / 2 ≤ (lam ^ 2 * 1 ^ 2 + 2 * 1 * 2) / (2 + lam) ^ 2 ∧
        (1 / 2 = (lam ^ 2 * 1 ^ 2 + 2 * 1 * 2) / (2 + lam) ^ 2 ↔ lam = 2)) := by
  intro H βStar hG
  have hG_eq : ProbabilityTheory.gramMatrix H = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [H, ProbabilityTheory.gramMatrix_apply, hadamardTwo_def, Fin.sum_univ_two,
        one_add_one_eq_two]
  have hEig : ∀ j : Fin 2, hG.eigenvalues j = 2 := fun j ↦ by
    have hmul : (hG.eigenvalues j) • ⇑(hG.eigenvectorBasis j) =
        (2 : ℝ) • ⇑(hG.eigenvectorBasis j) := by
      rw [← hG.mulVec_eigenvectorBasis j, congrArg (· *ᵥ ⇑(hG.eigenvectorBasis j)) hG_eq,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    exact smul_left_injective ℝ (hG.eigenvectorBasis.orthonormal.ne_zero j)
      ((WithLp.equiv 2 (Fin 2 → ℝ)).injective hmul)
  have h_normSq : PaperLib.Matrix.vecL2NormSq βStar = 1 := by
    simp [PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two, βStar]
  have hHK := ridge_dominates_ols_of_pos_eigenvalues H βStar
    (fun j ↦ by rw [hEig j]; norm_num) zero_lt_one
    (fun h ↦ by have h0 := congrFun h 0; simp [βStar] at h0)
    zero_lt_one (by rw [h_normSq]; norm_num)
  obtain ⟨hBall, hOpt⟩ := ridge_equalEigenvalue_minimax_tuning H zero_lt_one zero_lt_one
    (by norm_num) (by decide : 1 ≤ Fintype.card (Fin 2)) hEig
  have h_minimax_simp : (2 : ℝ) * 1 * 1 ^ 2 / (2 * 1 ^ 2 + 2 * 1) = 1 / 2 := by norm_num
  have h2 : (2 : ℝ) * 1 / 1 ^ 2 = 2 := by norm_num
  have h_le_half : ridgeMseSVD H 2 βStar 1 ≤ 1 / 2 := by
    have h1 := hBall βStar (by rw [Matrix.vecL2Norm_def, h_normSq, Real.sqrt_one])
    simpa only [Fintype.card_fin, Nat.cast_ofNat, h2, h_minimax_simp] using h1
  have h_ge_half : 1 / 2 ≤ ridgeMseSVD H 2 βStar 1 := by
    rw [ridgeMseSVD_def, ridgeBiasSqSVD_def, ridgeVarSVD_def]; dsimp only
    simp_rw [hEig, ← Finset.mul_sum, sum_sq_inner_eigenvectorBasis H βStar, h_normSq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine ⟨hEig, hHK, le_antisymm h_le_half h_ge_half, fun lam hlam ↦ ?_⟩
  obtain ⟨hLow, hIff⟩ := hOpt lam hlam
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hLow hIff
  rw [h_minimax_simp] at hLow hIff; rw [h2] at hIff; exact ⟨hLow, hIff⟩

/-- **Concrete rank-deficient negative witness**: `PaperLib.Matrix.overparamDesign` fails
`SatisfiesRestrictedEigenvalue overparamDesign {1} 3 κRE` for every `κRE ≠ 0`. -/
theorem overparamDesign_not_satisfiesRestrictedEigenvalue_witness {κRE : ℝ} (hκ : κRE ≠ 0) :
    ¬ SatisfiesRestrictedEigenvalue PaperLib.Matrix.overparamDesign {1} 3 κRE := by
  intro hRE
  exact PaperLib.Matrix.not_overparamDesign_hasRestrictedEigenvalue_singleton_one
    (by norm_num) (sq_pos_of_pos (lt_of_le_of_ne hRE.nonneg hκ.symm)) hRE.hasRestrictedEigenvalue

end ConcreteWitnesses

end Statistics.HighDimensional.LassoOracle
