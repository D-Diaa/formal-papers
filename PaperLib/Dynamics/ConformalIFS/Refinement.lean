module

public import PaperLib.Dynamics.ConformalIFS.Basic
public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Basic

/-!
# Finite CIFS Refinement (`cifsRefinementCutset`)

Finite refinement theory for countable conformal iterated function systems (CIFSs) on
finite-dimensional real inner product spaces:

1. **Refinement cutset (`Dynamics.cifsRefinementCutset`)**: finite nonzero words whose derivative
   supremum norm drops strictly below `lam` while the one-step prefix remains `≥ lam`;
   prefix-freeness and unique stopping along infinite symbolic sequences.
2. **Structural preservation**: `IsConformalIFS` preservation (under branch Lipschitzness on `V`
   or `Convex ℝ V`), `limitSet` coincidence (`limitSet_cifsRefinement_eq`), and transfer of uniform
   distortion, cylinder diameter, bounded overlap, and covering-number scaling bounds.
3. **Selector dimension invariance**: decomposition of the refined selector as a finite union of
   bi-Lipschitz images of cofinite subsets, yielding invariance of `upperBoxDim`, `assouadDim`,
   `upperAssouadSpectrum`, `assouadSpectrum`, and `quasiAssouadDim`.
4. **Non-vacuity witnesses**: positive and negative witnesses on the middle-thirds Cantor CIFS.

## Main declarations

- `Dynamics.cifsRefinementCutset`, `cifsRefinementCutset_def`, `mem_cifsRefinementCutset_iff`,
  `derivSupNorm_cifsRefinement_lt`: refinement cutset at threshold `lam` and single-letter bound.
- `Dynamics.cifsRefinement_dist_bounds`, `cifsRefinement_diam_image_X_bounds`,
  `cifsRefinement_coveringNumber_wordMap_bounds`: distortion, diameter, and covering bounds.
- `Dynamics.IsConformalIFS.cifsRefinementCutset_prefixFree`,
  `existsUnique_prefix_cifsRefinementCutset`, `cifsRefinementCutset_nonempty`: prefix-freeness,
  unique cutset stopping, and nonemptiness for `lam ∈ (0, 1)`.
- `Dynamics.IsConformalIFS.isConformalIFS_cifsRefinement`,
  `isConformalIFS_cifsRefinement_of_convex`, `iUnion_iInter_cifsRefinement_eq_limitSet`,
  `limitSet_cifsRefinement_eq`, `cifsRefinement_bounded_overlap`: CIFS, limit-set, and overlap
  preservation.
- `Dynamics.IsConformalIFS.range_cifsRefinement_eq_biUnion`,
  `upperBoxDim_range_cifsRefinement_eq`, `assouadDim_range_cifsRefinement_eq`,
  `upperAssouadSpectrum_range_cifsRefinement_eq`, `assouadSpectrum_range_cifsRefinement_eq`,
  `quasiAssouadDim_range_cifsRefinement_eq`: selector decomposition and dimension invariance.
- `Dynamics.cifsRefinementCutset_cantor_half`, `not_mem_cifsRefinementCutset_cantor_nil`,
  `isConformalIFS_cifsRefinement_cantor`: Cantor CIFS refinement witnesses.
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
  have h5 : (1 + 2 * (Real.toNNReal r : ℝ) / (Real.toNNReal (r / 2) : ℝ)) ^
      Module.finrank ℝ E = (5 : ℝ) ^ Module.finrank ℝ E := by
    rw [Real.coe_toNNReal _ hr.le, Real.coe_toNNReal _ (half_pos hr).le]; congr 1
    field_simp [hr.ne']; ring
  exact ⟨N, Nat.cast_le.mp (hN_card.trans (h5 ▸ hK.le)), by
    rw [isCover_iff_subset_iUnion_closedBall] at hN_cov
    simpa [Real.coe_toNNReal _ (half_pos hr).le] using hN_cov⟩

private lemma exists_set_encard_eq_externalCoveringNumber {E : Type*} [PseudoMetricSpace E]
    {ε : ℝ≥0} {A : Set E} (h : externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set E, C.Finite ∧ IsCover ε A C ∧ C.encard = externalCoveringNumber ε A := by
  simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
    not_infinite] at h
  obtain ⟨C', hC'_cov, hC'_fin⟩ := h
  have : Nonempty {s : Set E // IsCover ε A s} := ⟨C', hC'_cov⟩
  obtain ⟨C, hC⟩ := ENat.exists_eq_iInf fun C : {s : Set E // IsCover ε A s} ↦ (C : Set E).encard
  exact ⟨C, Set.encard_lt_top_iff.mp (by
    simpa only [hC, iInf_lt_top, encard_lt_top_iff, Subtype.exists, exists_prop] using
      ⟨C', hC'_cov, hC'_fin⟩), C.2, by rw [hC]; simp_rw [iInf_subtype]; rfl⟩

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

private lemma coveringNumber_union_le {E : Type*} [PseudoMetricSpace E] (ε : ℝ≥0) (A B : Set E) :
    coveringNumber ε (A ∪ B) ≤ coveringNumber ε A + coveringNumber ε B := by
  by_cases hA : coveringNumber ε A = ⊤; · simp [hA]
  by_cases hB : coveringNumber ε B = ⊤; · simp [hB]
  obtain ⟨C₁, hC₁A, _, hC₁, hc₁⟩ := exists_set_encard_eq_coveringNumber hA
  obtain ⟨C₂, hC₂A, _, hC₂, hc₂⟩ := exists_set_encard_eq_coveringNumber hB
  exact ((isCover_union hC₁ hC₂).coveringNumber_le_encard (union_subset_union hC₁A hC₂A)).trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

private lemma upperBoxDim_union {E : Type*} [PseudoMetricSpace E] (A B : Set E) :
    upperBoxDim (A ∪ B) = max (upperBoxDim A) (upperBoxDim B) := by
  refine le_antisymm ?_
    (max_le (upperBoxDim_mono subset_union_left) (upperBoxDim_mono subset_union_right))
  by_contra! hlt
  obtain ⟨s₁, hs₁, C₁, h₁⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨s₂, hs₂, C₂, h₂⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  let s := max s₁ s₂
  have hm : ∀ {C₀ s₀ : ℝ≥0} {S : Set E} {ε : ℝ≥0}, 0 < ε → ε ≤ 1 → s₀ ≤ s →
      HasBoxScaling C₀ s₀ S → (coveringNumber ε S : ℝ≥0∞) ≤ ↑(C₀ * ε⁻¹ ^ (s : ℝ)) :=
    fun hε0 hε1 hs0 hS ↦ (hS.2 hε0 hε1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (NNReal.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε0).mpr hε1) hs0) zero_le))
  have hsc : HasBoxScaling (C₁ + C₂) s (A ∪ B) := ⟨h₁.1.union h₂.1, fun ε hε0 hε1 ↦
    ((ENat.toENNReal_mono (coveringNumber_union_le ε A B)).trans_eq (ENat.toENNReal_add _ _)).trans
      ((add_le_add (hm hε0 hε1 (le_max_left _ _) h₁) (hm hε0 hε1 (le_max_right _ _) h₂)).trans_eq
        (by rw [← ENNReal.coe_add]; congr 1; ring))⟩
  exact absurd ((upperBoxDim_le_of_hasBoxScaling hsc).trans_lt (by simpa [s] using max_lt hs₁ hs₂))
    (lt_irrefl _)

private lemma assouadDim_union {E : Type*} [PseudoMetricSpace E] (A B : Set E) :
    assouadDim (A ∪ B) = max (assouadDim A) (assouadDim B) := by
  refine le_antisymm ?_
    (max_le (assouadDim_mono subset_union_left) (assouadDim_mono subset_union_right))
  by_contra! hlt
  obtain ⟨s₁, hs₁, C₁, h₁⟩ :=
    exists_isAssouadHomogeneous_of_assouadDim_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨s₂, hs₂, C₂, h₂⟩ :=
    exists_isAssouadHomogeneous_of_assouadDim_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  let s := max s₁ s₂
  have hhom : IsAssouadHomogeneous ((2 : ℝ≥0) ^ (s : ℝ) * (C₁ + C₂)) s (A ∪ B) :=
    fun x _ r R hr hR ↦ by
      have hp : ∀ {S' : Set E} {C₀ s₀ : ℝ≥0}, s₀ ≤ s → IsAssouadHomogeneous C₀ s₀ S' →
          (externalCoveringNumber r (S' ∩ closedBall x R) : ℝ≥0∞) ≤
            ↑((2 : ℝ≥0) ^ (s : ℝ) * C₀ * (R / r) ^ (s : ℝ)) := fun {S' C₀ s₀} hs0 hS ↦ by
        by_cases hne : (S' ∩ closedBall x (R : ℝ)).Nonempty
        · obtain ⟨y, hyS, hyb⟩ := hne
          have hsub : S' ∩ closedBall x (R : ℝ) ⊆ S' ∩ closedBall y ((2 * R : ℝ≥0) : ℝ) :=
            fun z ⟨hzS, hzb⟩ ↦ ⟨hzS, mem_closedBall.mpr (by
              rw [mem_closedBall] at hzb hyb; rw [dist_comm] at hyb
              rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith [dist_triangle z x y])⟩
          have h2R := hR.trans (le_mul_of_one_le_left zero_le one_le_two)
          refine ((ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans
            (hS hyS hr h2R)).trans (ENNReal.coe_le_coe.mpr (le_trans (mul_le_mul_of_nonneg_left
              (NNReal.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr h2R) hs0) zero_le)
              (by rw [mul_div_assoc, NNReal.mul_rpow]; ring_nf; rfl)))
        · rw [not_nonempty_iff_eq_empty.mp hne]; simp
      rw [union_inter_distrib_right]
      exact ((ENat.toENNReal_mono (externalCoveringNumber_union_le r _ _)).trans_eq
        (ENat.toENNReal_add _ _)).trans ((add_le_add (hp (le_max_left _ _) h₁)
        (hp (le_max_right _ _) h₂)).trans_eq (by rw [← ENNReal.coe_add]; congr 1; ring))
  exact absurd ((assouadDim_le_of_isAssouadHomogeneous hhom).trans_lt
    (by simpa [s] using max_lt hs₁ hs₂)) (lt_irrefl _)

private lemma finset_biUnion_sup {α ι : Type*} (f : Set α → ℝ≥0∞) (h0 : f ∅ = 0)
    (hu : ∀ A B, f (A ∪ B) = max (f A) (f B)) (F : Finset ι) (S : ι → Set α) :
    f (⋃ i ∈ F, S i) = F.sup fun i ↦ f (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [h0]
  | @insert a F ha ih => rw [Finset.set_biUnion_insert, Finset.sup_insert, hu, ih]

private lemma upperBoxDim_finset_biUnion {E ι : Type*} [PseudoMetricSpace E] (F : Finset ι)
    (S : ι → Set E) : upperBoxDim (⋃ i ∈ F, S i) = F.sup fun i ↦ upperBoxDim (S i) :=
  finset_biUnion_sup _ upperBoxDim_empty upperBoxDim_union F S

private lemma assouadDim_finset_biUnion {E ι : Type*} [PseudoMetricSpace E] (F : Finset ι)
    (S : ι → Set E) : assouadDim (⋃ i ∈ F, S i) = F.sup fun i ↦ assouadDim (S i) :=
  finset_biUnion_sup _ assouadDim_empty assouadDim_union F S

end Helpers

/-! ### Finite CIFS Refinement (`cifsRefinementCutset`) -/

section RefinementBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
  {S : ι → E → E} {X V : Set E}

/-- The refinement cutset of finite words `w ≠ []` whose derivative supremum norm drops strictly
below `lam`, while `w.dropLast` still has derivative supremum norm `≥ lam`. -/
def cifsRefinementCutset (S : ι → E → E) (V : Set E) (lam : ℝ) : Set (Word ι) :=
  {w : Word ι | w ≠ [] ∧ derivSupNorm S V w < lam ∧ lam ≤ derivSupNorm S V w.dropLast}

/-- Definitional unfolding of `Dynamics.cifsRefinementCutset`. -/
lemma cifsRefinementCutset_def (S : ι → E → E) (V : Set E) (lam : ℝ) :
    cifsRefinementCutset S V lam =
      {w : Word ι | w ≠ [] ∧ derivSupNorm S V w < lam ∧ lam ≤ derivSupNorm S V w.dropLast} :=
  rfl

/-- Membership characterization for `Dynamics.cifsRefinementCutset`. -/
@[simp, grind =]
lemma mem_cifsRefinementCutset_iff {S : ι → E → E} {V : Set E} {lam : ℝ} {w : Word ι} :
    w ∈ cifsRefinementCutset S V lam ↔
      w ≠ [] ∧ derivSupNorm S V w < lam ∧ lam ≤ derivSupNorm S V w.dropLast := Iff.rfl

private def flattenCutWord {S : ι → E → E} {V : Set E} {lam : ℝ}
    (u : Word (cifsRefinementCutset S V lam)) : Word ι := (u.map Subtype.val).flatten

@[simp] private lemma flattenCutWord_nil {lam : ℝ} :
    flattenCutWord (S := S) (V := V) (lam := lam) [] = [] := rfl

@[simp] private lemma flattenCutWord_cons {lam : ℝ} (a : cifsRefinementCutset S V lam)
    (u : Word (cifsRefinementCutset S V lam)) : flattenCutWord (a :: u) = a.1 ++ flattenCutWord u :=
  rfl

private lemma wordMap_flattenCutWord {lam : ℝ} (u : Word (cifsRefinementCutset S V lam)) :
    wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u =
      wordMap S (flattenCutWord u) := by
  induction u with | nil => rfl | cons a u ih => simp [wordMap_cons, wordMap_append, ih]

private lemma derivSupNorm_flattenCutWord {lam : ℝ} (u : Word (cifsRefinementCutset S V lam)) :
    derivSupNorm (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u =
      derivSupNorm S V (flattenCutWord u) := by simp only [derivSupNorm_def, wordMap_flattenCutWord]

private lemma flattenCutWord_seqRestrict_succ {lam : ℝ}
    (η : ℕ → cifsRefinementCutset S V lam) (n : ℕ) :
    flattenCutWord (seqRestrict η (n + 1)) = flattenCutWord (seqRestrict η n) ++ (η n).1 := by
  induction n generalizing η with
  | zero => simp [seqRestrict_succ, seqRestrict_zero]
  | succ n ih => rw [seqRestrict_succ, flattenCutWord_cons, ih (seqShift η),
      seqRestrict_succ, flattenCutWord_cons, List.append_assoc, seqShift_apply]

private lemma flattenCutWord_seqRestrict_prefix {lam : ℝ}
    (η : ℕ → cifsRefinementCutset S V lam) {a b : ℕ} (hab : a ≤ b) :
    flattenCutWord (seqRestrict η a) <+: flattenCutWord (seqRestrict η b) := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih => rcases Nat.le_succ_iff.mp hab with hle | rfl
                 · exact (ih hle).trans ⟨(η b).1, (flattenCutWord_seqRestrict_succ η b).symm⟩
                 · exact List.prefix_refl _

private lemma flattenCutWord_seqRestrict_length_ge {lam : ℝ}
    (η : ℕ → cifsRefinementCutset S V lam) (n : ℕ) :
    n ≤ (flattenCutWord (seqRestrict η n)).length := by
  induction n with
  | zero => simp
  | succ n ih => have := List.length_pos_iff.mpr (η n).2.1
                 rw [flattenCutWord_seqRestrict_succ, List.length_append]; omega

/-- Every single-letter generator `w` of the refined system has `derivSupNorm < lam`. -/
theorem derivSupNorm_cifsRefinement_lt {lam : ℝ} (w : cifsRefinementCutset S V lam) :
    derivSupNorm (fun u : cifsRefinementCutset S V lam ↦ wordMap S u.1) V [w] < lam := by
  simpa [derivSupNorm_def, wordMap_singleton] using w.2.2.1

/-- Any uniform seed distortion constant `D` for `S` also holds for the refined system. -/
theorem cifsRefinement_dist_bounds {lam : ℝ} {D : ℝ}
    (hdist : ∀ w : Word ι, ∀ x ∈ X, ∀ y ∈ X,
      D⁻¹ * derivSupNorm S V w * dist x y ≤ dist (wordMap S w x) (wordMap S w y) ∧
        dist (wordMap S w x) (wordMap S w y) ≤ D * derivSupNorm S V w * dist x y)
    (u : Word (cifsRefinementCutset S V lam)) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    D⁻¹ * derivSupNorm (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u * dist x y ≤
        dist (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u x)
          (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u y) ∧
      dist (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u x)
          (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u y) ≤
        D * derivSupNorm (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u * dist x y := by
  simpa [wordMap_flattenCutWord, derivSupNorm_flattenCutWord] using
    hdist (flattenCutWord u) x hx y hy

/-- Any cylinder diameter constant `D` for `S` also holds for the refined system. -/
theorem cifsRefinement_diam_image_X_bounds {lam : ℝ} {D : ℝ}
    (hdiam : ∀ w : Word ι, D⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' X) ∧
      diam (wordMap S w '' X) ≤ D * derivSupNorm S V w)
    (u : Word (cifsRefinementCutset S V lam)) :
    D⁻¹ * derivSupNorm (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u ≤
        diam (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' X) ∧
      diam (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' X) ≤
        D * derivSupNorm (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u := by
  simpa [wordMap_flattenCutWord, derivSupNorm_flattenCutWord] using hdiam (flattenCutWord u)

/-- Any covering-number scaling constant `M` for `S` also holds for the refined system. -/
theorem cifsRefinement_coveringNumber_wordMap_bounds {lam : ℝ} {M : ℕ}
    (hcov : ∀ {Y : Set E}, Y ⊆ X → ∀ (w : Word ι) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * externalCoveringNumber r Y ∧
      externalCoveringNumber r Y ≤ (M : ℕ∞) *
        externalCoveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) ∧
      coveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * coveringNumber r Y ∧
      coveringNumber r Y ≤ (M : ℕ∞) *
        coveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y))
    {Y : Set E} (hYX : Y ⊆ X) (u : Word (cifsRefinementCutset S V lam))
    {r : ℝ≥0} (hr : 0 < r) :
    externalCoveringNumber (Real.toNNReal (derivSupNorm
        (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u) * r)
        (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' Y) ≤
        (M : ℕ∞) * externalCoveringNumber r Y ∧
      externalCoveringNumber r Y ≤ (M : ℕ∞) * externalCoveringNumber (Real.toNNReal (derivSupNorm
        (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u) * r)
        (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' Y) ∧
      coveringNumber (Real.toNNReal (derivSupNorm
        (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u) * r)
        (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' Y) ≤
        (M : ℕ∞) * coveringNumber r Y ∧
      coveringNumber r Y ≤ (M : ℕ∞) * coveringNumber (Real.toNNReal (derivSupNorm
        (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) V u) * r)
        (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' Y) := by
  simpa [wordMap_flattenCutWord, derivSupNorm_flattenCutWord] using hcov hYX (flattenCutWord u) hr

end RefinementBase

section Refinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma IsConformalIFS.derivSupNorm_append_le_left (h : IsConformalIFS S X V)
    (u t : Word ι) : derivSupNorm S V (u ++ t) ≤ derivSupNorm S V u := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  exact (h.derivSupNorm_append_le u t).trans (mul_le_of_le_one_right (derivSupNorm_nonneg S V u)
    ((h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le) t).trans
      (pow_le_one₀ hξ.1.le hξ.2.le)))

/-- Distinct words in `cifsRefinementCutset S V lam` are pairwise prefix-incomparable. -/
theorem IsConformalIFS.cifsRefinementCutset_prefixFree (h : IsConformalIFS S X V) {lam : ℝ} :
    (cifsRefinementCutset S V lam).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u := by
  have hnp : ∀ {u v : Word ι}, u ∈ cifsRefinementCutset S V lam →
      v ∈ cifsRefinementCutset S V lam → u ≠ v → ¬ u <+: v := by
    rintro u v hu hv huv ⟨t, rfl⟩
    have ht_ne : t ≠ [] := by rintro rfl; exact huv (by simp)
    have hle := h.derivSupNorm_append_le_left u t.dropLast
    rw [← List.dropLast_append_of_ne_nil ht_ne] at hle; linarith [hu.2.1, hv.2.2]
  exact fun u hu v hv huv ↦ ⟨hnp hu hv huv, hnp hv hu huv.symm⟩

/-- Every infinite symbolic sequence `ω : ℕ → ι` has a unique positive prefix length `n ≥ 1`
such that `seqRestrict ω n ∈ cifsRefinementCutset S V lam`. -/
theorem IsConformalIFS.existsUnique_prefix_cifsRefinementCutset [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ω : ℕ → ι) :
    ∃! n : ℕ, 1 ≤ n ∧ seqRestrict ω n ∈ cifsRefinementCutset S V lam := by
  classical
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  have hex : ∃ m : ℕ, derivSupNorm S V (seqRestrict ω m) < lam := by
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2).eventually
      (gt_mem_nhds hlam.1)).exists
    exact ⟨m, (h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le)
      (seqRestrict ω m)).trans_lt (by simpa [length_seqRestrict] using hm)⟩
  let n : ℕ := Nat.find hex
  have hn_lt : derivSupNorm S V (seqRestrict ω n) < lam := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun h0 ↦ by
    have h1 : derivSupNorm S V ([] : Word ι) < lam := by simpa [n, h0] using hn_lt
    rw [derivSupNorm_nil S h.nonempty_V] at h1; linarith [hlam.2]
  have hdrop_ge : lam ≤ derivSupNorm S V (seqRestrict ω n).dropLast := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [show (seqRestrict ω n).dropLast = seqRestrict ω (n - 1) by
      rw [hm, seqRestrict_succ_append, List.dropLast_concat]; rfl]
    exact not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one))
  have hne : seqRestrict ω n ≠ [] := fun hnil ↦ by
    have := congr_arg List.length hnil; simp [length_seqRestrict] at this; omega
  refine ⟨n, ⟨Nat.one_le_iff_ne_zero.mpr hn0, hne, hn_lt, hdrop_ge⟩, fun m ⟨_, hm_cut⟩ ↦ ?_⟩
  by_contra hmn
  have hpre : ∀ {a b : ℕ}, a < b → seqRestrict ω a <+: seqRestrict ω b := fun {a b} hab ↦ by
    rw [← wordTruncate_seqRestrict hab.le, wordTruncate_def]; exact List.take_prefix a _
  have hne_len : ∀ {a b : ℕ}, a ≠ b → seqRestrict ω a ≠ seqRestrict ω b := fun hab heq ↦
    hab (by simpa [length_seqRestrict] using congr_arg List.length heq)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (h.cifsRefinementCutset_prefixFree hm_cut ⟨hne, hn_lt, hdrop_ge⟩ (hne_len hmn)).1
      (hpre hlt)
  · exact (h.cifsRefinementCutset_prefixFree ⟨hne, hn_lt, hdrop_ge⟩ hm_cut
      (hne_len (Ne.symm hmn))).1 (hpre hgt)

/-- The refinement cutset `cifsRefinementCutset S V lam` is nonempty for `lam ∈ (0, 1)`. -/
lemma IsConformalIFS.cifsRefinementCutset_nonempty [Nontrivial E] (h : IsConformalIFS S X V)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) : (cifsRefinementCutset S V lam).Nonempty :=
  let ⟨i₀⟩ := h.nonempty_index
  ⟨_, (h.existsUnique_prefix_cifsRefinementCutset hlam (fun _ ↦ i₀)).choose_spec.1.2⟩

private lemma list_prefix_or_prefix_of_append_prefix {α : Type*} {l₁ l₂ m₁ m₂ : List α}
    (h : l₁ ++ m₁ <+: l₂ ++ m₂) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  induction l₁ generalizing l₂ with
  | nil => exact Or.inl List.nil_prefix
  | cons a l₁ ih => cases l₂ with
    | nil => exact Or.inr List.nil_prefix
    | cons b l₂ =>
        rcases h with ⟨t, ht⟩; simp only [List.cons_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, ht'⟩
        exact (ih ⟨t, ht'⟩).elim (fun h1 ↦ Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩))
          fun h2 ↦ Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h2⟩)

private lemma IsConformalIFS.prefix_of_flattenCutWord_prefix (h : IsConformalIFS S X V) {lam : ℝ}
    {u v : Word (cifsRefinementCutset S V lam)}
    (hpre : flattenCutWord u <+: flattenCutWord v) : u <+: v := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a u ih => cases v with
    | nil =>
      rcases hpre with ⟨t, ht⟩
      exact (a.2.1 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ht).1).1).elim
    | cons b v =>
      rw [flattenCutWord_cons, flattenCutWord_cons] at hpre
      have hab : a = b := by
        by_contra hne
        have hd := h.cifsRefinementCutset_prefixFree a.2 b.2 (fun heq ↦ hne (Subtype.ext heq))
        exact (list_prefix_or_prefix_of_append_prefix hpre).elim hd.1 hd.2
      subst hab; rcases hpre with ⟨t, ht⟩
      exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨t, by simpa [List.append_assoc] using ht⟩⟩

private lemma IsConformalIFS.flattenCutWord_injective (h : IsConformalIFS S X V) {lam : ℝ} :
    Function.Injective (flattenCutWord (S := S) (V := V) (lam := lam)) := fun u v heq ↦ by
  obtain ⟨t, ht⟩ := h.prefix_of_flattenCutWord_prefix (u := u) (v := v) (by rw [heq])
  obtain ⟨s, hs⟩ := h.prefix_of_flattenCutWord_prefix (u := v) (v := u) (by rw [heq])
  have h1 := congr_arg List.length ht; have h2 := congr_arg List.length hs
  rw [List.length_append] at h1 h2
  have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega); simpa [ht0] using ht

private lemma IsConformalIFS.holderOnWith_fderiv_wordMap (h : IsConformalIFS S X V)
    (hlip : ∀ i : ι, ∃ L : ℝ≥0, LipschitzOnWith L (S i) V) {α : ℝ}
    (hhold : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal α) (fun x ↦ fderiv ℝ (S i) x) V)
    (w : Word ι) :
    ∃ (L C : ℝ≥0), LipschitzOnWith L (wordMap S w) V ∧
      HolderOnWith C (Real.toNNReal α) (fun x ↦ fderiv ℝ (wordMap S w) x) V := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  have hnorm_le_one : ∀ u : Word ι, ∀ x ∈ V, ‖fderiv ℝ (wordMap S u) x‖ ≤ 1 := fun u x hx ↦
    (h.norm_fderiv_wordMap_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le) u hx).trans
      (pow_le_one₀ hξ.1.le hξ.2.le)
  induction w with
  | nil => refine ⟨1, 0, LipschitzWith.id.lipschitzOnWith, fun x _ y _ ↦ ?_⟩; simp [wordMap_nil]
  | cons i u ih =>
      obtain ⟨L_u, C_u, hLu, hCu⟩ := ih
      obtain ⟨L_i, hLi⟩ := hlip i; obtain ⟨C_i, hCi⟩ := hhold i
      refine ⟨L_i * L_u, C_i * L_u ^ (Real.toNNReal α : ℝ) + C_u,
        hLi.comp hLu (h.wordMap_mapsTo_V u), fun x hx y hy ↦ ?_⟩
      have heq : ∀ z ∈ V, fderiv ℝ (wordMap S (i :: u)) z =
          (fderiv ℝ (S i) (wordMap S u z)).comp (fderiv ℝ (wordMap S u) z) := fun z hz ↦ by
        rw [show (i :: u) = [i] ++ u from rfl, h.fderiv_wordMap_append [i] u hz, wordMap_singleton]
      dsimp only; rw [heq x hx, heq y hy]
      let A₁ := fderiv ℝ (S i) (wordMap S u x); let A₂ := fderiv ℝ (S i) (wordMap S u y)
      let B₁ := fderiv ℝ (wordMap S u) x; let B₂ := fderiv ℝ (wordMap S u) y
      have htri : edist (A₁.comp B₁) (A₂.comp B₂) ≤ edist A₁ A₂ + edist B₁ B₂ := by
        rw [edist_dist, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcomp : A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) := by
          ext v; simp
        calc ‖A₁.comp B₁ - A₂.comp B₂‖ ≤ ‖(A₁ - A₂).comp B₁‖ + ‖A₂.comp (B₁ - B₂)‖ :=
              hcomp ▸ norm_add_le _ _
          _ ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := add_le_add
              (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ ‖A₁ - A₂‖ * 1 + 1 * ‖B₁ - B₂‖ := add_le_add
              (mul_le_mul_of_nonneg_left (hnorm_le_one u x hx) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hnorm_le_one [i] _ (h.wordMap_mapsTo_V u hy))
                (norm_nonneg _))
          _ = ‖A₁ - A₂‖ + ‖B₁ - B₂‖ := by ring
      have hA : edist A₁ A₂ ≤
          ↑(C_i * L_u ^ (Real.toNNReal α : ℝ)) * edist x y ^ (Real.toNNReal α : ℝ) :=
        (hCi _ (h.wordMap_mapsTo_V u hx) _ (h.wordMap_mapsTo_V u hy)).trans (by
          rw [ENNReal.coe_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact (ENNReal.rpow_le_rpow (hLu hx hy) (NNReal.coe_nonneg _)).trans_eq (by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (NNReal.coe_nonneg _),
              ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _)]))
      exact htri.trans ((add_le_add hA (hCu _ hx _ hy)).trans_eq
        (by rw [← add_mul, ENNReal.coe_add]))

/-- Under uniform Lipschitzness of the branches `S i` on `V`, the finite-refinement system
`fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1` is an `IsConformalIFS` on `(X, V)`. -/
theorem IsConformalIFS.isConformalIFS_cifsRefinement [Nontrivial E] (h : IsConformalIFS S X V)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hlip : ∀ i : ι, ∃ L : ℝ≥0, LipschitzOnWith L (S i) V) :
    IsConformalIFS (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) X V := by
  have _ : Countable ι := h.countable_index
  have _ : Nonempty (cifsRefinementCutset S V lam) :=
    (h.cifsRefinementCutset_nonempty hlam).to_subtype
  obtain ⟨α, hα, hhold⟩ := h.holder_fderiv_V; obtain ⟨K, hK, hbdp⟩ := h.bdp
  exact ⟨inferInstance, inferInstance, h.isCompact_X, h.isConnected_X, h.nonempty_interior_X,
    fun w ↦ h.wordMap_mapsTo_X w.1, fun w ↦ h.wordMap_osc_mapsTo w.1,
    fun u v huv ↦ h.wordMap_osc_pairwise
      (h.cifsRefinementCutset_prefixFree u.2 v.2 (fun heq ↦ huv (Subtype.ext heq))),
    h.cone_pos, h.isOpen_V, h.isBounded_V, h.isConnected_V, h.X_subset_V,
    fun w ↦ h.wordMap_mapsTo_V w.1, fun w ↦ h.wordMap_isOpen_image_V w.1,
    fun w ↦ h.wordMap_injOn_V w.1, fun w ↦ h.wordMap_contDiffOn_V w.1,
    ⟨α, hα, fun w ↦ let ⟨_, C, _, hC⟩ := h.holderOnWith_fderiv_wordMap hlip hhold w.1; ⟨C, hC⟩⟩,
    fun w x hx ↦ h.wordMap_conformalAt_V w.1 hx,
    ⟨lam, hlam, fun w x hx ↦ (h.le_derivSupNorm w.1 hx).trans_lt w.2.2.1⟩,
    ⟨K, hK, fun u x hx y hy ↦ by
      simpa [wordMap_flattenCutWord] using hbdp (flattenCutWord u) x hx y hy⟩⟩

/-- When `V` is convex, every branch `S i` is `1`-Lipschitz on `V`, so the finite-refinement
system automatically forms an `IsConformalIFS` on `(X, V)`. -/
theorem IsConformalIFS.isConformalIFS_cifsRefinement_of_convex [Nontrivial E]
    (h : IsConformalIFS S X V) (hV : Convex ℝ V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsConformalIFS (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) X V := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  refine h.isConformalIFS_cifsRefinement hlam fun i ↦
    ⟨1, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa [dist_eq_norm] using hV.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (h.conformalAt_V i z hz).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ ((hξ_lt i z hz).le.trans hξ.2.le)) hy hx

/-- Unconditional limit-set equality: the intersection attractor of the finite refinement cutset
equals `h.limitSet`. -/
theorem IsConformalIFS.iUnion_iInter_cifsRefinement_eq_limitSet [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (⋃ η : ℕ → cifsRefinementCutset S V lam, ⋂ n : ℕ,
      wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) (seqRestrict η n) '' X) =
      h.limitSet := by
  classical
  rw [h.limitSet_eq_iUnion_iInter]; ext x; simp only [mem_iUnion, mem_iInter]; constructor
  · rintro ⟨η, hx⟩
    let L : ℕ → ℕ := fun n ↦ (flattenCutWord (seqRestrict η n)).length
    have hL_ge : ∀ n, n ≤ L n := flattenCutWord_seqRestrict_length_ge η
    obtain ⟨i₀⟩ := h.nonempty_index
    let ω : ℕ → ι := fun k ↦ ((flattenCutWord (seqRestrict η (k + 1)))[k]?).getD i₀
    have hseq : ∀ (f : ℕ → ι) (m k : ℕ) (hk : k < (seqRestrict f m).length),
        (seqRestrict f m)[k]'hk = f k := fun f m ↦ by
      induction m generalizing f with
      | zero => intro k hk; simp at hk
      | succ m ihm => rintro k hk; cases k with
          | zero => simp [seqRestrict_succ]
          | succ k => simp only [length_seqRestrict] at hk
                      simpa [seqRestrict_succ] using ihm (seqShift f) k (by simpa using by omega)
    have hpref : ∀ n : ℕ, seqRestrict ω (L n) = flattenCutWord (seqRestrict η n) := fun n ↦ by
      refine List.ext_getElem (by rw [length_seqRestrict]) fun k hk1 hk2 ↦ ?_
      rw [hseq ω (L n) k hk1]; dsimp only [ω]
      have hk' : k < L (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hL_ge (k + 1))
      rw [List.getElem?_eq_getElem hk']; simp only [Option.getD_some]
      rcases le_total (k + 1) n with hkn | hnk
      · obtain ⟨_, ht⟩ := flattenCutWord_seqRestrict_prefix η hkn
        simp_rw [← ht]; exact (List.getElem_append_left hk').symm
      · obtain ⟨_, ht⟩ := flattenCutWord_seqRestrict_prefix η hnk
        simp_rw [← ht]; exact List.getElem_append_left hk2
    refine ⟨ω, fun m ↦ ?_⟩
    have hxm := hx m; rw [wordMap_flattenCutWord, ← hpref m] at hxm
    have htake : seqRestrict ω m ++ (seqRestrict ω (L m)).drop m = seqRestrict ω (L m) := by
      rw [← wordTruncate_seqRestrict (hL_ge m), wordTruncate_def, List.take_append_drop]
    rw [← htake, wordMap_append, image_comp] at hxm
    exact image_mono (h.wordMap_mapsTo_X _).image_subset hxm
  · rintro ⟨ω, hx⟩
    let step : (ℕ → ι) → cifsRefinementCutset S V lam × (ℕ → ι) := fun ω' ↦
      let n := (h.existsUnique_prefix_cifsRefinementCutset hlam ω').choose
      (⟨seqRestrict ω' n, (h.existsUnique_prefix_cifsRefinementCutset hlam ω').choose_spec.1.2⟩,
        seqShift^[n] ω')
    let st : ℕ → (ℕ → ι) := Nat.rec ω (fun _ ω' ↦ (step ω').2)
    let η : ℕ → cifsRefinementCutset S V lam := fun k ↦ (step (st k)).1
    have hsplit : ∀ k : ℕ, ∃ m : ℕ, flattenCutWord (seqRestrict η k) = seqRestrict ω m ∧
        seqAppendWord (flattenCutWord (seqRestrict η k)) (st k) = ω := fun k ↦ by
      induction k with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ k ih =>
          obtain ⟨m, hfl, happ⟩ := ih
          let nk := (h.existsUnique_prefix_cifsRefinementCutset hlam (st k)).choose
          have happ_s : seqAppendWord (flattenCutWord (seqRestrict η (k + 1))) (st (k + 1)) = ω :=
            (congr_arg (seqAppendWord (flattenCutWord (seqRestrict η k)))
              (seqAppendWord_seqRestrict_seqShift (st k) nk)).trans happ |>
              (by rw [flattenCutWord_seqRestrict_succ, seqAppendWord_append]; exact ·)
          have hlen_eq : (flattenCutWord (seqRestrict η (k + 1))).length = m + nk := by
            rw [flattenCutWord_seqRestrict_succ, List.length_append, hfl, length_seqRestrict]
            exact congr_arg (m + ·) (length_seqRestrict (st k) nk)
          refine ⟨m + nk, ?_, happ_s⟩
          conv_rhs => rw [← happ_s, ← hlen_eq, seqRestrict_seqAppendWord]
    refine ⟨η, fun k ↦ ?_⟩; obtain ⟨m, hfl, _⟩ := hsplit k
    simpa [wordMap_flattenCutWord, hfl] using hx m

/-- The limit set of the finite-refinement CIFS coincides with `h.limitSet`. -/
theorem IsConformalIFS.limitSet_cifsRefinement_eq [Nontrivial E] (h : IsConformalIFS S X V)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hT : IsConformalIFS (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) X V) :
    hT.limitSet = h.limitSet := by
  rw [hT.limitSet_eq_iUnion_iInter, h.iUnion_iInter_cifsRefinement_eq_limitSet hlam]

/-- Any bounded-overlap constant `M` for `S` also holds for the refined system. -/
theorem IsConformalIFS.cifsRefinement_bounded_overlap (h : IsConformalIFS S X V) {lam : ℝ}
    {M : ℕ} (hbo : ∀ (z : E) {r : ℝ}, 0 < r → ∀ s : Finset (Word ι),
      ((s : Set (Word ι)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u) →
      (∀ w ∈ s, (ball z r ∩ (wordMap S w '' X)).Nonempty ∧ r / 2 ≤ diam (wordMap S w '' X)) →
      s.card ≤ M)
    (z : E) {r : ℝ} (hr : 0 < r) (s : Finset (Word (cifsRefinementCutset S V lam)))
    (hpair : (s : Set (Word (cifsRefinementCutset S V lam))).Pairwise
      fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u)
    (hs : ∀ u ∈ s, (ball z r ∩
      (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' X)).Nonempty ∧
      r / 2 ≤ diam (wordMap (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1) u '' X)) :
    s.card ≤ M := by
  classical
  rw [← Finset.card_image_of_injective s h.flattenCutWord_injective]
  refine hbo z hr (s.image flattenCutWord) (fun x hx y hy hxy ↦ ?_) fun x hx ↦ ?_
  · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have hp := hpair hu hv (fun heq ↦ hxy (congrArg flattenCutWord heq))
    exact ⟨fun hp1 ↦ hp.1 (h.prefix_of_flattenCutWord_prefix hp1),
      fun hp2 ↦ hp.2 (h.prefix_of_flattenCutWord_prefix hp2)⟩
  · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; simpa [wordMap_flattenCutWord] using hs u hu

private lemma IsConformalIFS.wordMap_biLipschitzOnWith_X [Nontrivial E] (h : IsConformalIFS S X V)
    (u : Word ι) : ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ (wordMap S u) X := by
  obtain ⟨D, hD, hdist⟩ := h.exists_dist_bounds
  have hsn : 0 < derivSupNorm S V u := h.derivSupNorm_pos u
  refine ⟨Real.toNNReal (D / derivSupNorm S V u), Real.toNNReal (D * derivSupNorm S V u),
    biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rw [Real.coe_toNNReal _ (by positivity)]
    convert mul_le_mul_of_nonneg_left (hdist u x hx y hy).1
      (by positivity : 0 ≤ D / derivSupNorm S V u) using 1
    field_simp [(zero_lt_one.trans_le hD).ne', hsn.ne']
  · rw [Real.coe_toNNReal _ (mul_nonneg (zero_le_one.trans hD) hsn.le)]; exact (hdist u x hx y hy).2

/-- Decomposition of the refined selector `Set.range (fun w : cifsRefinementCutset S V lam ↦
wordMap S w.1 x₀)` as a finite union of `wordMap S u`-images of cofinite subsets of
`Set.range (fun i : ι ↦ S i x₀)`. -/
theorem IsConformalIFS.range_cifsRefinement_eq_biUnion [Nontrivial E] (h : IsConformalIFS S X V)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (x₀ : E) :
    let U := {u : Word ι | lam ≤ derivSupNorm S V u}
    let P_u : Word ι → Set E :=
      fun u ↦ {y : E | ∃ i : ι, derivSupNorm S V (u ++ [i]) < lam ∧ S i x₀ = y}
    U.Finite ∧ ([] : Word ι) ∈ U ∧
      (∀ u ∈ U, P_u u ⊆ Set.range (fun i : ι ↦ S i x₀) ∧
        (Set.range (fun i : ι ↦ S i x₀) \ P_u u).Finite) ∧
      Set.range (fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
        ⋃ u ∈ U, wordMap S u '' P_u u := by
  intro U P_u
  have hU_fin : U.Finite := h.finite_derivSupNorm_ge hlam.1
  have hnil : ([] : Word ι) ∈ U := by
    change lam ≤ derivSupNorm S V []; rw [derivSupNorm_nil S h.nonempty_V]; exact hlam.2.le
  refine ⟨hU_fin, hnil, fun u _ ↦ ⟨fun y ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, ?_⟩, ?_⟩
  · have hsub : Set.range (fun i : ι ↦ S i x₀) \ P_u u ⊆
        (fun i : ι ↦ S i x₀) '' {i : ι | u ++ [i] ∈ U} := by
      rintro _ ⟨⟨i, rfl⟩, hnot⟩; refine ⟨i, ?_, rfl⟩
      by_contra hlt; simp only [U, Set.mem_ofPred_eq, not_le] at hlt; exact hnot ⟨i, hlt, rfl⟩
    exact ((hU_fin.preimage fun i _ j _ hij ↦ by simpa using hij).image _).subset hsub
  · ext z; simp only [mem_range, Subtype.exists, mem_iUnion, mem_image]; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.dropLast, hw.2.2, S (w.getLast hw.1) x₀, ⟨w.getLast hw.1, ?_, rfl⟩, ?_⟩
      · simpa [List.dropLast_append_getLast hw.1] using hw.2.1
      · conv_rhs => rw [← List.dropLast_append_getLast hw.1, wordMap_append, Function.comp_apply,
          wordMap_singleton]
    · rintro ⟨u, hu, _, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨u ++ [i], ⟨List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil i []), hi, ?_⟩,
        by rw [wordMap_append, Function.comp_apply, wordMap_singleton]⟩
      simpa [U, List.dropLast_concat] using hu

private lemma range_cifsRefinement_dim_eq [Nontrivial E] (h : IsConformalIFS S X V)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ X) (dim : Set E → ℝ≥0∞)
    (hmono : ∀ {A B : Set E}, A ⊆ B → dim A ≤ dim B)
    (hunion : ∀ A B : Set E, dim (A ∪ B) = max (dim A) (dim B))
    (hbiUnion : ∀ (F : Finset (Word ι)) (T : Word ι → Set E),
      dim (⋃ u ∈ F, T u) = F.sup fun u ↦ dim (T u))
    (hfin : ∀ {A : Set E}, A.Finite → dim A = 0)
    (hbi : ∀ (u : Word ι) {Y : Set E}, Y ⊆ X → dim (wordMap S u '' Y) = dim Y) :
    dim (Set.range fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
      dim (Set.range fun i : ι ↦ S i x₀) := by
  classical
  obtain ⟨hU_fin, hnil, hcof, hdecomp⟩ := h.range_cifsRefinement_eq_biUnion hlam x₀
  have hP_sub : Set.range (fun i : ι ↦ S i x₀) ⊆ X := fun _ ⟨i, hi⟩ ↦ hi ▸ h.mapsTo_X i hx₀
  refine le_antisymm ?_ ?_
  · rw [hdecomp, ← hU_fin.coe_toFinset]; simp_rw [Finset.mem_coe, hbiUnion]
    refine Finset.sup_le fun u hu ↦ ?_
    have huU := hU_fin.mem_toFinset.mp hu
    rw [hbi u ((hcof u huU).1.trans hP_sub)]; exact hmono (hcof u huU).1
  · have hAB := (Set.union_sdiff_cancel (hcof [] hnil).1).symm
    rw [hAB, hunion, hfin (hcof [] hnil).2]; simp only [zero_le, max_eq_left]
    exact hmono fun y hy ↦ by rw [hdecomp]; exact mem_iUnion₂.mpr ⟨[], hnil, ⟨y, hy, rfl⟩⟩

/-- Upper box-counting dimension invariance of the point selector under finite refinement. -/
theorem IsConformalIFS.upperBoxDim_range_cifsRefinement_eq [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    upperBoxDim (Set.range fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
      upperBoxDim (Set.range fun i : ι ↦ S i x₀) :=
  range_cifsRefinement_dim_eq h hlam hx₀ upperBoxDim upperBoxDim_mono upperBoxDim_union
    upperBoxDim_finset_biUnion (fun hA ↦ hA.upperBoxDim_eq_zero) fun u _ hY ↦
      let ⟨_, _, hbi⟩ := h.wordMap_biLipschitzOnWith_X u; (hbi.mono hY).upperBoxDim_image

/-- Assouad dimension invariance of the point selector under finite refinement. -/
theorem IsConformalIFS.assouadDim_range_cifsRefinement_eq [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    assouadDim (Set.range fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
      assouadDim (Set.range fun i : ι ↦ S i x₀) :=
  range_cifsRefinement_dim_eq h hlam hx₀ assouadDim assouadDim_mono assouadDim_union
    assouadDim_finset_biUnion (fun hA ↦ hA.assouadDim_eq_zero) fun u _ hY ↦
      let ⟨_, _, hbi⟩ := h.wordMap_biLipschitzOnWith_X u; (hbi.mono hY).assouadDim_image

/-- Upper Assouad spectrum invariance of the point selector under finite refinement. -/
theorem IsConformalIFS.upperAssouadSpectrum_range_cifsRefinement_eq [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {x₀ : E} (hx₀ : x₀ ∈ X) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ (Set.range fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
      upperAssouadSpectrum θ (Set.range fun i : ι ↦ S i x₀) :=
  have _ : Metric.IsDoubling E := isDoubling_of_finiteDimensional
  range_cifsRefinement_dim_eq h hlam hx₀ (upperAssouadSpectrum θ) (upperAssouadSpectrum_mono θ)
    (Metric.upperAssouadSpectrum_union hθ)
    (fun F T ↦ Metric.upperAssouadSpectrum_finset_biUnion F T hθ)
    (fun hA ↦ hA.upperAssouadSpectrum_eq_zero θ) fun u _ hY ↦
      let ⟨_, _, hbi⟩ := h.wordMap_biLipschitzOnWith_X u
      (hbi.mono hY).upperAssouadSpectrum_image hθ

/-- Assouad spectrum invariance of the point selector under finite refinement. -/
theorem IsConformalIFS.assouadSpectrum_range_cifsRefinement_eq [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {x₀ : E} (hx₀ : x₀ ∈ X) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ (Set.range fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
      assouadSpectrum θ (Set.range fun i : ι ↦ S i x₀) :=
  have _ : Metric.IsDoubling E := isDoubling_of_finiteDimensional
  range_cifsRefinement_dim_eq h hlam hx₀ (assouadSpectrum θ) (assouadSpectrum_mono θ)
    (Metric.assouadSpectrum_union hθ) (fun F T ↦ Metric.assouadSpectrum_finset_biUnion F T hθ)
    (fun hA ↦ hA.assouadSpectrum_eq_zero θ) fun u _ hY ↦
      let ⟨_, _, hbi⟩ := h.wordMap_biLipschitzOnWith_X u; (hbi.mono hY).assouadSpectrum_image hθ

/-- Quasi-Assouad dimension invariance of the point selector under finite refinement. -/
theorem IsConformalIFS.quasiAssouadDim_range_cifsRefinement_eq [Nontrivial E]
    (h : IsConformalIFS S X V) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    quasiAssouadDim (Set.range fun w : cifsRefinementCutset S V lam ↦ wordMap S w.1 x₀) =
      quasiAssouadDim (Set.range fun i : ι ↦ S i x₀) :=
  iSup_congr fun _ ↦ iSup_congr fun hθ ↦
    h.upperAssouadSpectrum_range_cifsRefinement_eq hlam hx₀ hθ

end Refinement

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private lemma derivSupNorm_cantorS (w : Word Bool) :
    derivSupNorm (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Ioo (-1 / 2 : ℝ) (3 / 2)) w = (3⁻¹ : ℝ) ^ w.length := by
  let S : Bool → ℝ → ℝ := fun b x ↦ if b then x / 3 + 2 / 3 else x / 3
  have hWf : ∀ u : Word Bool, ∀ x : ℝ,
      HasFDerivAt (wordMap S u) (((3⁻¹ : ℝ) ^ u.length) • ContinuousLinearMap.id ℝ ℝ) x := by
    intro u; induction u with
    | nil => intro x; simpa using hasFDerivAt_id x
    | cons b u ih =>
        intro x; rw [wordMap_cons]
        have hSb : HasFDerivAt (S b) ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) (wordMap S u x) :=
          (((hasFDerivAt_id (wordMap S u x)).const_smul (3⁻¹ : ℝ)).add_const
            (if b then (2 / 3 : ℝ) else 0)).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ by cases b <;> simp [S, div_eq_inv_mul])
        exact (show ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
          (((3⁻¹ : ℝ) ^ u.length) • ContinuousLinearMap.id ℝ ℝ) =
            ((3⁻¹ : ℝ) ^ (b :: u).length) • ContinuousLinearMap.id ℝ ℝ by
              ext; simp [pow_succ']; ring) ▸ hSb.comp x (ih x)
  have hne : Nonempty (Ioo (-1 / 2 : ℝ) (3 / 2)) := ⟨0, by norm_num⟩; rw [derivSupNorm_def]
  have hconst : ∀ x : Ioo (-1 / 2 : ℝ) (3 / 2),
      ‖fderiv ℝ (wordMap (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3) w) x‖ =
        (3⁻¹ : ℝ) ^ w.length := fun x ↦ by
    rw [(hWf w x).fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [hconst, ciSup_const]

/-- Positive witness for `cifsRefinementCutset`: at threshold `1 / 2`, the Cantor cutset equals
`{[false], [true]}`. -/
theorem cifsRefinementCutset_cantor_half :
    cifsRefinementCutset (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Ioo (-1 / 2 : ℝ) (3 / 2)) (1 / 2) = {[false], [true]} := by
  ext w; simp only [mem_cifsRefinementCutset_iff, mem_insert_iff, mem_singleton_iff]
  rw [derivSupNorm_cantorS, derivSupNorm_cantorS]
  constructor
  · rintro ⟨hne, _, hge⟩; rw [List.length_dropLast] at hge
    have hle1 : w.length ≤ 1 := by
      by_contra hgt
      have hle : (3⁻¹ : ℝ) ^ (w.length - 1) ≤ 3⁻¹ := by
        simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
          (Nat.le_sub_one_of_lt (lt_of_not_ge hgt))
      linarith
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (le_antisymm hle1 (List.length_pos_iff.mpr hne))
    cases b <;> simp
  · rintro (rfl | rfl) <;> norm_num

/-- Negative witness for `cifsRefinementCutset`: `[]` is never in the cutset. -/
theorem not_mem_cifsRefinementCutset_cantor_nil (lam : ℝ) :
    [] ∉ cifsRefinementCutset (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Ioo (-1 / 2 : ℝ) (3 / 2)) lam := by simp

/-- Positive non-vacuity witness: the finite refinement of the Cantor CIFS at threshold `1 / 2`
satisfies `IsConformalIFS` on `([0, 1], (-1/2, 3/2))`. -/
theorem isConformalIFS_cifsRefinement_cantor :
    IsConformalIFS (fun w : cifsRefinementCutset
        (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
        (Ioo (-1 / 2 : ℝ) (3 / 2)) (1 / 2) ↦
        wordMap (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3) w.1)
      (Icc (0 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (3 / 2)) :=
  isConformalIFS_cantor.isConformalIFS_cifsRefinement_of_convex (convex_Ioo _ _)
    ⟨by norm_num, by norm_num⟩

end NonVacuity

end Dynamics
