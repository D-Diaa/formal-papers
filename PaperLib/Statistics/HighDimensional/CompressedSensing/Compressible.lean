module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Compressible Vectors and Mixed $(\ell_2, \ell_1)$ Operator Bounds

This module develops the decreasing coordinate magnitude rearrangement, best $s$-term $\ell_1$ and
$\ell_2$ tail identities, power-law $p$-compressibility ($0 < p < 1$), Needell and Tropp's best
$s$-term approximation error bounds, and Needell and Tropp's mixed $(\ell_2, \ell_1)$ energy bound
under the Restricted Isometry Property on arbitrary finite index types:

1. **Decreasing magnitude rearrangement and norm invariance**:
   `PaperLib.Matrix.magnitudeRearrangement`, monotonicity, positive homogeneity, enumeration via
   antitone magnitude bijections (`PaperLib.Matrix.exists_equiv_antitone_abs`,
   `PaperLib.Matrix.magnitudeRearrangement_eq_of_antitone_abs`), and $\ell_1$ / $\ell_2^2$ norm
   identities (`PaperLib.Matrix.vecL1Norm_eq_sum_magnitudeRearrangement`,
   `PaperLib.Matrix.vecL2NormSq_eq_sum_sq_magnitudeRearrangement`).
2. **Top-$s$ tail identities and $\ell_2$ optimality**: exact tail rearrangements and Euclidean
   best-$s$-term optimality for `Matrix.IsTopMagnitudeSupport` and `Matrix.bestSparseApprox`.
3. **Power-law $p$-compressibility**: `PaperLib.Matrix.IsCompressibleVec` and
   `PaperLib.Matrix.IsSelfNormalizedCompressible`, global rearrangement bounds across all
   $k \in \mathbb{N}$, and scaling invariance.
4. **Needell–Tropp tail and mixed $(\ell_2, \ell_1)$ RIP bounds**: explicit $\ell_1$ and $\ell_2$
   best $s$-term approximation bounds for $p$-compressible vectors, Needell–Tropp's mixed
   $(\ell_2, \ell_1)$ bound
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm`,
   and positive/negative compressibility witnesses on `Fin 3`.

## Main declarations

- `PaperLib.Matrix.magnitudeRearrangement`, `PaperLib.Matrix.antitone_magnitudeRearrangement`,
  `PaperLib.Matrix.magnitudeRearrangement_eq_zero_of_le`,
  `PaperLib.Matrix.exists_equiv_antitone_abs`,
  `PaperLib.Matrix.magnitudeRearrangement_eq_of_antitone_abs`,
  `PaperLib.Matrix.vecL1Norm_eq_sum_magnitudeRearrangement`,
  `PaperLib.Matrix.vecL2NormSq_eq_sum_sq_magnitudeRearrangement`.
- `PaperLib.Matrix.vecL1Norm_sub_vecRestrict_eq_sum_magnitudeRearrangement`,
  `PaperLib.Matrix.vecL2NormSq_sub_vecRestrict_eq_sum_sq_magnitudeRearrangement`,
  `PaperLib.Matrix.vecL2Norm_sub_vecRestrict_le_of_isSparseVec`,
  `PaperLib.Matrix.vecL1Norm_sub_bestSparseApprox_eq_sum_magnitudeRearrangement`,
  `PaperLib.Matrix.vecL2NormSq_sub_bestSparseApprox_eq_sum_sq_magnitudeRearrangement`,
  `PaperLib.Matrix.vecL2Norm_sub_bestSparseApprox_le_of_isSparseVec`,
  `PaperLib.Matrix.vecL2Norm_bestSparseApprox_le`.
- `PaperLib.Matrix.IsCompressibleVec`,
  `PaperLib.Matrix.IsCompressibleVec.magnitudeRearrangement_le`,
  `PaperLib.Matrix.IsCompressibleVec.smul`, `PaperLib.Matrix.IsSelfNormalizedCompressible`,
  `PaperLib.Matrix.isSelfNormalizedCompressible_zero`,
  `PaperLib.Matrix.IsSelfNormalizedCompressible.smul`.
- `PaperLib.Matrix.IsCompressibleVec.vecL1Norm_sub_vecRestrict_le`,
  `PaperLib.Matrix.IsCompressibleVec.vecL1Norm_sub_bestSparseApprox_le`,
  `PaperLib.Matrix.IsCompressibleVec.vecL2Norm_sub_vecRestrict_le`,
  `PaperLib.Matrix.IsCompressibleVec.vecL2Norm_sub_bestSparseApprox_le`,
  `PaperLib.Matrix.IsSelfNormalizedCompressible.vecL1Norm_sub_bestSparseApprox_le`,
  `PaperLib.Matrix.IsSelfNormalizedCompressible.vecL2Norm_sub_bestSparseApprox_le`,
  `PaperLib.Matrix.IsSelfNormalizedCompressible.vecL2Norm_sub_bestSparseApprox_le_neg_div`.
- `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm_of_four_mul`,
  `PaperLib.Matrix.exists_dense_isSelfNormalizedCompressible_fin3`,
  `PaperLib.Matrix.exists_not_isSelfNormalizedCompressible_fin3`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Decreasing magnitude rearrangement and norm identities -/

section MagnitudeRearrangement

/-- Decreasing magnitude rearrangement $|v|_{(k+1)}$ of a real vector $v \in \mathbb{R}^J$,
defined for $k \in \mathbb{N}$ by
$\sup\bigl(\{0\} \cup \{a \in \mathbb{R} : \exists S \subseteq J,\ |S| = k + 1 \text{ and }
\forall j \in S,\ a \le |v_j|\}\bigr)$. -/
noncomputable def magnitudeRearrangement {J : Type*} (v : J → ℝ) (k : ℕ) : ℝ :=
  sSup (insert 0 {a : ℝ | ∃ S : Finset J, S.card = k + 1 ∧ ∀ j ∈ S, a ≤ |v j|})

/-- Definitional unfolding of `PaperLib.Matrix.magnitudeRearrangement`. -/
lemma magnitudeRearrangement_def {J : Type*} (v : J → ℝ) (k : ℕ) :
    magnitudeRearrangement v k =
      sSup (insert 0 {a : ℝ | ∃ S : Finset J, S.card = k + 1 ∧ ∀ j ∈ S, a ≤ |v j|}) := by rfl

@[simp, grind =]
lemma magnitudeRearrangement_zero {J : Type*} (k : ℕ) :
    magnitudeRearrangement (0 : J → ℝ) k = 0 := by
  refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ fun a ha ↦ ?_)
    (le_csSup ⟨0, fun b hb ↦ by
      rcases Set.mem_insert_iff.mp hb with rfl | ⟨S, hScard, hSle⟩
      · exact le_rfl
      · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        simpa using hSle j₀ hj₀⟩ (Set.mem_insert 0 _))
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨S, hScard, hSle⟩
  · exact le_rfl
  · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    simpa using hSle j₀ hj₀

@[simp, grind =]
lemma magnitudeRearrangement_neg {J : Type*} (v : J → ℝ) (k : ℕ) :
    magnitudeRearrangement (-v) k = magnitudeRearrangement v k := by
  simp only [magnitudeRearrangement_def, Pi.neg_apply, abs_neg]

private lemma bddAbove_magnitudeRearrangement_set {J : Type*} [Finite J] (v : J → ℝ) (k : ℕ) :
    BddAbove (insert 0 {a : ℝ | ∃ S : Finset J, S.card = k + 1 ∧ ∀ j ∈ S, a ≤ |v j|}) := by
  have : Fintype J := Fintype.ofFinite J
  refine ⟨vecL1Norm v, fun a ha ↦ ?_⟩
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨S, hScard, hSle⟩
  · exact vecL1Norm_nonneg v
  · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [vecL1Norm_def]
    exact (hSle j₀ hj₀).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ j₀))

variable {J : Type*} [Finite J]

/-- The decreasing magnitude rearrangement is nonnegative for every index $k \in \mathbb{N}$. -/
lemma magnitudeRearrangement_nonneg (v : J → ℝ) (k : ℕ) : 0 ≤ magnitudeRearrangement v k :=
  le_csSup (bddAbove_magnitudeRearrangement_set v k) (Set.mem_insert 0 _)

/-- The sequence $k \mapsto |v|_{(k+1)}$ is nonincreasing (`Antitone`). -/
lemma antitone_magnitudeRearrangement (v : J → ℝ) : Antitone (magnitudeRearrangement v) := by
  intro k₁ k₂ hk
  refine csSup_le_csSup (bddAbove_magnitudeRearrangement_set v k₁) ⟨0, Set.mem_insert 0 _⟩
    fun a ha ↦ ?_
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨S, hScard, hSle⟩
  · exact Set.mem_insert 0 _
  · obtain ⟨S', hS'sub, hS'card⟩ :=
      Finset.exists_subset_card_eq (s := S) (n := k₁ + 1) (by omega)
    exact Set.mem_insert_of_mem 0 ⟨S', hS'card, fun j hj ↦ hSle j (hS'sub hj)⟩

private lemma magnitudeRearrangement_smul_le (c : ℝ) (v : J → ℝ) (k : ℕ) :
    magnitudeRearrangement (c • v) k ≤ |c| * magnitudeRearrangement v k := by
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ fun a ha ↦ ?_
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨S, hScard, hSle⟩
  · exact mul_nonneg (abs_nonneg c) (magnitudeRearrangement_nonneg v k)
  · by_cases hc : c = 0
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      simpa [hc] using hSle j₀ hj₀
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← div_le_iff₀' hpos]
      refine le_csSup (bddAbove_magnitudeRearrangement_set v k) (Set.mem_insert_of_mem 0 ?_)
      refine ⟨S, hScard, fun j hj ↦ (div_le_iff₀' hpos).mpr ?_⟩
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using hSle j hj

/-- Positive homogeneity $|c v|_{(k+1)} = |c|\,|v|_{(k+1)}$ of the magnitude rearrangement. -/
@[simp, grind =]
theorem magnitudeRearrangement_smul (c : ℝ) (v : J → ℝ) (k : ℕ) :
    magnitudeRearrangement (c • v) k = |c| * magnitudeRearrangement v k := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm (magnitudeRearrangement_smul_le c v k) ?_
    have hpos : 0 < |c| := abs_pos.mpr hc
    have hinv := magnitudeRearrangement_smul_le c⁻¹ (c • v) k
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ hpos).mp hinv

end MagnitudeRearrangement

section MagnitudeRearrangementFintype

variable {J : Type*} [Fintype J]

/-- For $k \ge |J|$, the $(k + 1)$-st decreasing magnitude rearrangement vanishes. -/
theorem magnitudeRearrangement_eq_zero_of_le (v : J → ℝ) {k : ℕ} (hk : Fintype.card J ≤ k) :
    magnitudeRearrangement v k = 0 := by
  refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ fun a ha ↦ ?_)
    (magnitudeRearrangement_nonneg v k)
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨S, hScard, _⟩
  · exact le_rfl
  · have := Finset.card_le_univ S; omega

/-- Every vector $v \in \mathbb{R}^J$ admits a bijection $\sigma : \mathrm{Fin}\,|J| \simeq J$
enumerating the coordinates of $v$ in nonincreasing order of magnitude. -/
theorem exists_equiv_antitone_abs (v : J → ℝ) :
    ∃ σ : Fin (Fintype.card J) ≃ J, Antitone fun i ↦ |v (σ i)| := by
  let e := (Fintype.equivFin J).symm
  exact ⟨(Tuple.sortDesc fun i ↦ |v (e i)|).trans e,
    Tuple.antitone_sortDesc fun i ↦ |v (e i)|⟩

/-- Along any bijection $\sigma : \mathrm{Fin}\,|J| \simeq J$ with $i \mapsto |v_{\sigma(i)}|$
nonincreasing, $|v|_{(k+1)} = |v_{\sigma(k)}|$ for every $k < |J|$. -/
theorem magnitudeRearrangement_eq_of_antitone_abs {v : J → ℝ}
    {σ : Fin (Fintype.card J) ≃ J} (hσ : Antitone fun i ↦ |v (σ i)|) {k : ℕ}
    (hk : k < Fintype.card J) :
    magnitudeRearrangement v k = |v (σ ⟨k, hk⟩)| := by
  classical
  refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ fun a ha ↦ ?_) ?_
  · rcases Set.mem_insert_iff.mp ha with rfl | ⟨T, hTcard, hTle⟩
    · exact abs_nonneg _
    · let T' : Finset (Fin (Fintype.card J)) := T.map σ.symm.toEmbedding
      have hnot : ¬ T' ⊆ Finset.Iio ⟨k, hk⟩ := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_map, hTcard, Fin.card_Iio] at hle; dsimp only at hle; omega
      obtain ⟨m, hmT', hmnlt⟩ := Finset.not_subset.mp hnot
      have hidx_le : (⟨k, hk⟩ : Fin (Fintype.card J)) ≤ m :=
        not_lt.mp (by simpa only [Finset.mem_Iio] using hmnlt)
      rcases Finset.mem_map.mp hmT' with ⟨j, hjT, hsymm⟩
      exact (hTle j hjT).trans (σ.eq_symm_apply.mp hsymm.symm ▸ hσ hidx_le)
  · refine le_csSup (bddAbove_magnitudeRearrangement_set v k) (Set.mem_insert_of_mem 0 ?_)
    refine ⟨(Finset.Iic (⟨k, hk⟩ : Fin (Fintype.card J))).map σ.toEmbedding, ?_, fun j hj ↦ ?_⟩
    · rw [Finset.card_map, Fin.card_Iic]
    · rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      exact hσ (Finset.mem_Iic.mp hi)

/-- Rearrangement $\ell_1$ norm identity $\|v\|_1 = \sum_{k=0}^{|J|-1} |v|_{(k+1)}$. -/
theorem vecL1Norm_eq_sum_magnitudeRearrangement (v : J → ℝ) :
    vecL1Norm v = ∑ k ∈ Finset.range (Fintype.card J), magnitudeRearrangement v k := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone_abs v
  rw [vecL1Norm_def, ← Equiv.sum_comp σ fun j ↦ |v j|,
    ← Fin.sum_univ_eq_sum_range (magnitudeRearrangement v) (Fintype.card J)]
  exact Finset.sum_congr rfl fun i _ ↦ (magnitudeRearrangement_eq_of_antitone_abs hσ i.isLt).symm

/-- Rearrangement squared $\ell_2$ norm identity
$\|v\|_2^2 = \sum_{k=0}^{|J|-1} |v|_{(k+1)}^2$. -/
theorem vecL2NormSq_eq_sum_sq_magnitudeRearrangement (v : J → ℝ) :
    vecL2NormSq v = ∑ k ∈ Finset.range (Fintype.card J), (magnitudeRearrangement v k) ^ 2 := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone_abs v
  rw [vecL2NormSq_def, ← Equiv.sum_comp σ fun j ↦ v j ^ 2,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (magnitudeRearrangement v k) ^ 2) (Fintype.card J)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sq_abs (v (σ i)), magnitudeRearrangement_eq_of_antitone_abs hσ i.isLt]

end MagnitudeRearrangementFintype

/-! ### 2. Top-$s$ tail identities and $\ell_2$ best-$s$-term optimality -/

section TopMagnitudeTail

private lemma exists_equiv_antitone_abs_of_isTopMagnitudeSupport {J : Type*} [Fintype J]
    {s : ℕ} {v : J → ℝ} {S : Finset J} (hS : IsTopMagnitudeSupport s v S) :
    ∃ σ : Fin (Fintype.card J) ≃ J,
      (Antitone fun i ↦ |v (σ i)|) ∧
        ∀ i : Fin (Fintype.card J), σ i ∈ S ↔ i.1 < min s (Fintype.card J) := by
  classical
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  set r := min s (Fintype.card J); set n := Fintype.card J
  obtain ⟨σ₁, hσ₁⟩ := exists_equiv_antitone_abs (fun x : S ↦ v x.1)
  obtain ⟨σ₂, hσ₂⟩ := exists_equiv_antitone_abs (fun x : (Sᶜ : Finset J) ↦ v x.1)
  have hcard₁ : Fintype.card S = r := by rw [Fintype.card_coe, hScard]
  have hcard₂ : Fintype.card (Sᶜ : Finset J) = n - r := by
    rw [Fintype.card_coe, Finset.card_compl, hScard]
  let e₁ : Fin r ≃ S := (finCongr hcard₁.symm).trans σ₁
  let e₂ : Fin (n - r) ≃ (Sᶜ : Finset J) := (finCongr hcard₂.symm).trans σ₂
  have he₁_anti : Antitone fun i : Fin r ↦ |v (e₁ i).1| :=
    fun _ _ hle ↦ hσ₁ (by simpa [e₁] using hle)
  have he₂_anti : Antitone fun i : Fin (n - r) ↦ |v (e₂ i).1| :=
    fun _ _ hle ↦ hσ₂ (by simpa [e₂] using hle)
  have hr_le : r ≤ n := min_le_right s n
  let σ : Fin n ≃ J :=
    { toFun := fun i ↦ if hi : i.1 < r then (e₁ ⟨i.1, hi⟩).1 else (e₂ ⟨i.1 - r, by omega⟩).1
      invFun := fun j ↦
        if hj : j ∈ S then ⟨(e₁.symm ⟨j, hj⟩).1, lt_of_lt_of_le (e₁.symm ⟨j, hj⟩).2 hr_le⟩
        else ⟨r + (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1, by
          have := (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2; omega⟩
      left_inv := fun i ↦ by
        ext; dsimp only; split_ifs with hi hmem hmem'
        · simp
        · exact (hmem (e₁ ⟨i.1, hi⟩).2).elim
        · exact (Finset.mem_compl.mp (e₂ ⟨i.1 - r, by omega⟩).2 hmem').elim
        · simp; omega
      right_inv := fun j ↦ by
        dsimp only; split_ifs with hj hi hi'
        · exact congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj⟩)
        · exact (hi (e₁.symm ⟨j, hj⟩).2).elim
        · dsimp only at hi'; omega
        · have hidx : (⟨r + (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 - r, by omega⟩ :
              Fin (n - r)) = e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩ := by ext; dsimp only; omega
          rw [hidx]; exact congrArg Subtype.val (e₂.apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩) }
  refine ⟨σ, fun i₁ i₂ hle ↦ ?_, fun i ↦ ?_⟩
  · simp only [σ, Equiv.coe_fn_mk]
    by_cases h₁ : i₁.1 < r <;> by_cases h₂ : i₂.1 < r <;> simp only [h₁, h₂, ↓reduceDIte]
    · exact he₁_anti hle
    · exact hSmax (e₁ ⟨i₁.1, h₁⟩).1 (e₁ ⟨i₁.1, h₁⟩).2 (e₂ ⟨i₂.1 - r, by omega⟩).1
        (Finset.mem_compl.mp (e₂ ⟨i₂.1 - r, by omega⟩).2)
    · exact absurd (Fin.val_le_of_le hle) (by omega)
    · exact he₂_anti (by simp only [Fin.mk_le_mk]; omega)
  · simp only [σ, Equiv.coe_fn_mk]
    split_ifs with hi
    · exact iff_of_true (e₁ ⟨i.1, hi⟩).2 hi
    · exact iff_of_false (Finset.mem_compl.mp (e₂ ⟨i.1 - r, by omega⟩).2) hi

private lemma sum_sq_le_of_isTopMagnitudeSupport {J : Type*} [Fintype J] {s : ℕ} {v : J → ℝ}
    {S : Finset J} (hS : IsTopMagnitudeSupport s v S) {T : Finset J} (hT : T.card ≤ s) :
    (∑ j ∈ T, v j ^ 2) ≤ ∑ j ∈ S, v j ^ 2 := by
  classical
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  have hT_le_S : T.card ≤ S.card := hScard ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h2; omega
  have hsdiff_le : (∑ j' ∈ T \ S, v j' ^ 2) ≤ ∑ j ∈ S \ T, v j ^ 2 := by
    by_cases hemp : (T \ S) = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun j' ↦ v j' ^ 2)
      (Finset.nonempty_iff_ne_empty.mpr hemp)
    exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (sq_nonneg (v j₀)) hcard_sdiff)).trans <|
      Finset.card_nsmul_le_sum (S \ T) (fun j ↦ v j ^ 2) (v j₀ ^ 2) fun j hj ↦ by
        rw [← sq_abs (v j₀), ← sq_abs (v j)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hSmax j (Finset.mem_sdiff.mp hj).1 j₀ (Finset.mem_sdiff.mp hj₀).2) 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := fun j ↦ v j ^ 2)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := fun j ↦ v j ^ 2)).symm
  rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm S T] at h2; linarith

variable {J : Type*} [Fintype J] [DecidableEq J]

private lemma sum_compl_eq_sum_Ico_of_isTopMagnitudeSupport {s : ℕ} {v : J → ℝ} {S : Finset J}
    (hS : IsTopMagnitudeSupport s v S) (g : ℝ → ℝ) :
    (∑ j ∈ Sᶜ, g |v j|) =
      ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
        g (magnitudeRearrangement v k) := by
  obtain ⟨σ, hσ, hmem⟩ := exists_equiv_antitone_abs_of_isTopMagnitudeSupport hS
  set r := min s (Fintype.card J)
  have h1 : (∑ j ∈ Sᶜ, g |v j|) = ∑ j : J, if j ∉ S then g |v j| else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  rw [h1, ← Equiv.sum_comp σ fun j ↦ if j ∉ S then g |v j| else 0]
  have h2 : (∑ i : Fin (Fintype.card J), if σ i ∉ S then g |v (σ i)| else 0) =
      ∑ i : Fin (Fintype.card J),
        if ¬ i.1 < r then g (magnitudeRearrangement v i.1) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [hmem i, magnitudeRearrangement_eq_of_antitone_abs hσ i.isLt]
  rw [h2, Fin.sum_univ_eq_sum_range
      (fun k ↦ if ¬ k < r then g (magnitudeRearrangement v k) else 0) (Fintype.card J),
    ← Finset.sum_filter]
  exact Finset.sum_congr (by ext k; simp [Finset.mem_Ico]; omega) fun _ _ ↦ rfl

/-- For any top-$s$ magnitude support $S \subseteq J$ of $v$, the $\ell_1$ tail residual equals
$\sum_{k = \min(s, |J|)}^{|J|-1} |v|_{(k+1)}$. -/
theorem vecL1Norm_sub_vecRestrict_eq_sum_magnitudeRearrangement {s : ℕ} {v : J → ℝ}
    {S : Finset J} (hS : IsTopMagnitudeSupport s v S) :
    vecL1Norm (v - vecRestrict S v) =
      ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J), magnitudeRearrangement v k := by
  rw [vecL1Norm_sub_vecRestrict, vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def]
  exact sum_compl_eq_sum_Ico_of_isTopMagnitudeSupport hS id

/-- For any top-$s$ magnitude support $S \subseteq J$ of $v$, the squared $\ell_2$ tail residual
equals $\sum_{k = \min(s, |J|)}^{|J|-1} |v|_{(k+1)}^2$. -/
theorem vecL2NormSq_sub_vecRestrict_eq_sum_sq_magnitudeRearrangement {s : ℕ} {v : J → ℝ}
    {S : Finset J} (hS : IsTopMagnitudeSupport s v S) :
    vecL2NormSq (v - vecRestrict S v) =
      ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
        (magnitudeRearrangement v k) ^ 2 := by
  have hsub : v - vecRestrict S v = vecRestrict Sᶜ v := by
    rw [sub_eq_iff_eq_add, add_comm, vecRestrict_add_compl]
  rw [hsub, vecL2NormSq_vecRestrict]
  have hsq : (∑ j ∈ Sᶜ, v j ^ 2) = ∑ j ∈ Sᶜ, |v j| ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq_abs (v j)).symm
  rw [hsq]
  exact sum_compl_eq_sum_Ico_of_isTopMagnitudeSupport hS (· ^ 2)

/-- Euclidean $\ell_2$ optimality of top-$s$ magnitude truncation: for any top-$s$ magnitude
support $S$ of $v$ and any $s$-sparse vector $w$, $\|v - v_S\|_2 \le \|v - w\|_2$. -/
theorem vecL2Norm_sub_vecRestrict_le_of_isSparseVec {s : ℕ} {v : J → ℝ} {S : Finset J}
    (hS : IsTopMagnitudeSupport s v S) {w : J → ℝ} (hw : IsSparseVec s w) :
    vecL2Norm (v - vecRestrict S v) ≤ vecL2Norm (v - w) := by
  obtain ⟨T, hT, hw0⟩ := isSparseVec_iff.mp hw
  rw [vecL2Norm_def, vecL2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  have hsub : v - vecRestrict S v = vecRestrict Sᶜ v := by
    rw [sub_eq_iff_eq_add, add_comm, vecRestrict_add_compl]
  have hS_split := vecL2NormSq_vecRestrict_add_compl S v
  rw [vecL2NormSq_vecRestrict] at hS_split
  simp only [hsub, vecL2NormSq_def, Pi.sub_apply] at hS_split ⊢
  have hT_split := (Finset.sum_add_sum_compl T fun j ↦ (v j - w j) ^ 2).symm
  have hT_compl : (∑ j ∈ Tᶜ, (v j - w j) ^ 2) = ∑ j ∈ Tᶜ, v j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hw0 j (Finset.mem_compl.mp hj), sub_zero]
  have hT_v := (Finset.sum_add_sum_compl T fun j ↦ v j ^ 2).symm
  have hT_nn : 0 ≤ ∑ j ∈ T, (v j - w j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sq_le_of_isTopMagnitudeSupport hS hT]

/-- Exact $\ell_1$ tail rearrangement identity for `Matrix.bestSparseApprox`. -/
theorem vecL1Norm_sub_bestSparseApprox_eq_sum_magnitudeRearrangement (s : ℕ) (v : J → ℝ) :
    vecL1Norm (v - bestSparseApprox s v) =
      ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J), magnitudeRearrangement v k := by
  rw [bestSparseApprox_def]
  exact vecL1Norm_sub_vecRestrict_eq_sum_magnitudeRearrangement
    (Classical.choose_spec (exists_isTopMagnitudeSupport s v))

/-- Exact squared $\ell_2$ tail rearrangement identity for `Matrix.bestSparseApprox`. -/
theorem vecL2NormSq_sub_bestSparseApprox_eq_sum_sq_magnitudeRearrangement (s : ℕ) (v : J → ℝ) :
    vecL2NormSq (v - bestSparseApprox s v) =
      ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
        (magnitudeRearrangement v k) ^ 2 := by
  rw [bestSparseApprox_def]
  exact vecL2NormSq_sub_vecRestrict_eq_sum_sq_magnitudeRearrangement
    (Classical.choose_spec (exists_isTopMagnitudeSupport s v))

/-- Euclidean $\ell_2$ optimality of `Matrix.bestSparseApprox`: for every $s$-sparse vector $w$,
$\|v - v_{(s)}\|_2 \le \|v - w\|_2$. -/
theorem vecL2Norm_sub_bestSparseApprox_le_of_isSparseVec {s : ℕ} (v : J → ℝ) {w : J → ℝ}
    (hw : IsSparseVec s w) :
    vecL2Norm (v - bestSparseApprox s v) ≤ vecL2Norm (v - w) := by
  rw [bestSparseApprox_def]
  exact vecL2Norm_sub_vecRestrict_le_of_isSparseVec
    (Classical.choose_spec (exists_isTopMagnitudeSupport s v)) hw

/-- Coordinate truncation contraction $\|v_{(s)}\|_2 \le \|v\|_2$ for `Matrix.bestSparseApprox`. -/
theorem vecL2Norm_bestSparseApprox_le (s : ℕ) (v : J → ℝ) :
    vecL2Norm (bestSparseApprox s v) ≤ vecL2Norm v := by
  rw [bestSparseApprox_def]
  exact vecL2Norm_vecRestrict_le _ v

end TopMagnitudeTail

/-! ### 3. Power-law $p$-compressible and self-normalized compressible vectors -/

section Compressibility

variable {J : Type*} [Fintype J]

/-- Power-law $p$-compressibility with magnitude scale $R$: $0 < p < 1$, $R \ge 0$, and
$|v|_{(j)} \le R / j^{1/p}$ for every $1 \le j \le |J|$. -/
def IsCompressibleVec (p R : ℝ) (v : J → ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 ≤ R ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card J →
      magnitudeRearrangement v (j - 1) ≤ R / (j : ℝ) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.Matrix.IsCompressibleVec`. -/
lemma isCompressibleVec_def (p R : ℝ) (v : J → ℝ) :
    IsCompressibleVec p R v =
      (0 < p ∧ p < 1 ∧ 0 ≤ R ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card J →
          magnitudeRearrangement v (j - 1) ≤ R / (j : ℝ) ^ (1 / p)) := by rfl

@[grind =]
lemma isCompressibleVec_iff {p R : ℝ} {v : J → ℝ} :
    IsCompressibleVec p R v ↔
      0 < p ∧ p < 1 ∧ 0 ≤ R ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card J →
          magnitudeRearrangement v (j - 1) ≤ R / (j : ℝ) ^ (1 / p) := Iff.rfl

lemma IsCompressibleVec.pos_p {p R : ℝ} {v : J → ℝ} (hv : IsCompressibleVec p R v) : 0 < p := hv.1

lemma IsCompressibleVec.lt_one_p {p R : ℝ} {v : J → ℝ} (hv : IsCompressibleVec p R v) : p < 1 :=
  hv.2.1

lemma IsCompressibleVec.scale_nonneg {p R : ℝ} {v : J → ℝ} (hv : IsCompressibleVec p R v) :
    0 ≤ R := hv.2.2.1

/-- For a $p$-compressible vector with scale $R$, $|v|_{(k+1)} \le R / (k + 1)^{1/p}$ holds for
every $k \in \mathbb{N}$. -/
theorem IsCompressibleVec.magnitudeRearrangement_le {p R : ℝ} {v : J → ℝ}
    (hv : IsCompressibleVec p R v) (k : ℕ) :
    magnitudeRearrangement v k ≤ R / ((k + 1 : ℕ) : ℝ) ^ (1 / p) := by
  by_cases hk : k < Fintype.card J
  · simpa using hv.2.2.2 (k + 1) (by omega) (by omega)
  · rw [magnitudeRearrangement_eq_zero_of_le v (not_lt.mp hk)]
    exact div_nonneg hv.scale_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Scaling a $p$-compressible vector of scale $R$ by $c \in \mathbb{R}$ yields a $p$-compressible
vector of scale $|c|\,R$. -/
theorem IsCompressibleVec.smul {p R : ℝ} {v : J → ℝ} (hv : IsCompressibleVec p R v) (c : ℝ) :
    IsCompressibleVec p (|c| * R) (c • v) := by
  refine ⟨hv.pos_p, hv.lt_one_p, mul_nonneg (abs_nonneg c) hv.scale_nonneg, fun j hj₁ hj₂ ↦ ?_⟩
  rw [magnitudeRearrangement_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hv.2.2.2 j hj₁ hj₂) (abs_nonneg c)

/-- Self-normalized $p$-compressibility: $v \in \mathbb{R}^J$ is $p$-compressible with magnitude
scale $R = \|v\|_2$. -/
def IsSelfNormalizedCompressible (p : ℝ) (v : J → ℝ) : Prop :=
  IsCompressibleVec p (vecL2Norm v) v

/-- Definitional unfolding of `PaperLib.Matrix.IsSelfNormalizedCompressible`. -/
lemma isSelfNormalizedCompressible_def (p : ℝ) (v : J → ℝ) :
    IsSelfNormalizedCompressible p v = IsCompressibleVec p (vecL2Norm v) v := by rfl

@[simp, grind =]
lemma isSelfNormalizedCompressible_iff {p : ℝ} {v : J → ℝ} :
    IsSelfNormalizedCompressible p v ↔ IsCompressibleVec p (vecL2Norm v) v := Iff.rfl

/-- The zero vector is self-normalized $p$-compressible for every $p \in (0, 1)$. -/
theorem isSelfNormalizedCompressible_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsSelfNormalizedCompressible p (0 : J → ℝ) := by
  rw [isSelfNormalizedCompressible_iff, vecL2Norm_zero, isCompressibleVec_iff]
  exact ⟨hp₀, hp₁, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Self-normalized $p$-compressibility is invariant under arbitrary real scalar multiplication. -/
theorem IsSelfNormalizedCompressible.smul {p : ℝ} {v : J → ℝ}
    (hv : IsSelfNormalizedCompressible p v) (c : ℝ) :
    IsSelfNormalizedCompressible p (c • v) := by
  rw [isSelfNormalizedCompressible_iff, vecL2Norm_smul]
  exact (isSelfNormalizedCompressible_iff.mp hv).smul c

end Compressibility

/-! ### 4. Needell–Tropp best $s$-term $\ell_1$ and $\ell_2$ tail bounds -/

section CompressibleTailBounds

private lemma inv_rpow_succ_le_sub_div {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ ≤
      ((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
  set a : ℝ := (k : ℝ)
  set b : ℝ := ((k + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast Nat.lt_succ_self k
  have hba : b - a = 1 := by dsimp only [a, b]; push_cast; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc a b) := fun t ht ↦
    (ContinuousAt.rpow_const continuousAt_id (Or.inl (ha_pos.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * t ^ ((1 - α) - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
    (fun t : ℝ ↦ (1 - α) * t ^ ((1 - α) - 1)) hab hcont hderiv
  rw [hba, div_one] at hslope
  have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
  have hpow_le : (b ^ α)⁻¹ ≤ ξ ^ (-α) := by
    rw [Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos α)
      (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
  have hα_pos : 0 < α - 1 := by linarith
  rw [le_div_iff₀ hα_pos]
  calc (b ^ α)⁻¹ * (α - 1)
    _ ≤ ξ ^ (-α) * (α - 1) := mul_le_mul_of_nonneg_right hpow_le hα_pos.le
    _ = -((1 - α) * ξ ^ ((1 - α) - 1)) := by rw [show (1 - α) - 1 = -α by ring]; ring
    _ = a ^ (1 - α) - b ^ (1 - α) := by linarith

private lemma sum_Ico_sub_succ {s n : ℕ} (hsn : s ≤ n) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico s n, (g k - g (k + 1))) = g s - g n := by
  induction n, hsn using Nat.le_induction with
  | base => simp
  | succ m hsm ih => rw [Finset.sum_Ico_succ_top hsm, ih]; ring

private lemma sum_Ico_inv_rpow_le {α : ℝ} (hα : 1 < α) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (∑ k ∈ Finset.Ico (min s n) n, (((k + 1 : ℕ) : ℝ) ^ α)⁻¹) ≤
      (s : ℝ) ^ (1 - α) / (α - 1) := by
  have hα_pos : 0 < α - 1 := by linarith
  by_cases hsn : s ≤ n
  · rw [min_eq_left hsn]
    calc ∑ k ∈ Finset.Ico s n, (((k + 1 : ℕ) : ℝ) ^ α)⁻¹
      _ ≤ ∑ k ∈ Finset.Ico s n,
            ((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) :=
          Finset.sum_le_sum fun k hk ↦
            inv_rpow_succ_le_sub_div hα (hs.trans (Finset.mem_Ico.mp hk).1)
      _ = (∑ k ∈ Finset.Ico s n,
            ((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α))) / (α - 1) :=
          (Finset.sum_div _ _ _).symm
      _ = ((s : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / (α - 1) := by
          rw [sum_Ico_sub_succ hsn fun m ↦ (m : ℝ) ^ (1 - α)]
      _ ≤ (s : ℝ) ^ (1 - α) / (α - 1) :=
          div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hα_pos.le
  · rw [min_eq_right (le_of_not_ge hsn), Finset.Ico_self, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) hα_pos.le

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Needell–Tropp $\ell_1$ best $s$-term approximation bound**: if $v \in \mathbb{R}^J$ is
$p$-compressible with scale $R$, $s \ge 1$, and $S$ is a top-$s$ magnitude support of $v$, then
$\|v - v_S\|_1 \le \frac{R}{1/p - 1}\,s^{1 - 1/p}$. -/
theorem IsCompressibleVec.vecL1Norm_sub_vecRestrict_le {p R : ℝ} {v : J → ℝ}
    (hv : IsCompressibleVec p R v) {s : ℕ} (hs : 1 ≤ s) {S : Finset J}
    (hS : IsTopMagnitudeSupport s v S) :
    vecL1Norm (v - vecRestrict S v) ≤ (R / (1 / p - 1)) * (s : ℝ) ^ (1 - 1 / p) := by
  have hα : 1 < 1 / p := one_lt_one_div hv.pos_p hv.lt_one_p
  rw [vecL1Norm_sub_vecRestrict_eq_sum_magnitudeRearrangement hS]
  calc ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J), magnitudeRearrangement v k
    _ ≤ ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
          R * (((k + 1 : ℕ) : ℝ) ^ (1 / p))⁻¹ :=
        Finset.sum_le_sum fun k _ ↦ by
          simpa only [div_eq_mul_inv] using hv.magnitudeRearrangement_le k
    _ = R * ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
          (((k + 1 : ℕ) : ℝ) ^ (1 / p))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ R * ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_rpow_le hα hs (Fintype.card J)) hv.scale_nonneg
    _ = (R / (1 / p - 1)) * (s : ℝ) ^ (1 - 1 / p) := by ring

/-- **Needell–Tropp $\ell_1$ best $s$-term approximation bound** specialized to
`Matrix.bestSparseApprox`. -/
theorem IsCompressibleVec.vecL1Norm_sub_bestSparseApprox_le {p R : ℝ} {v : J → ℝ}
    (hv : IsCompressibleVec p R v) {s : ℕ} (hs : 1 ≤ s) :
    vecL1Norm (v - bestSparseApprox s v) ≤ (R / (1 / p - 1)) * (s : ℝ) ^ (1 - 1 / p) := by
  rw [bestSparseApprox_def]
  exact hv.vecL1Norm_sub_vecRestrict_le hs
    (Classical.choose_spec (exists_isTopMagnitudeSupport s v))

/-- **Needell–Tropp $\ell_2$ best $s$-term approximation bound**: if $v \in \mathbb{R}^J$ is
$p$-compressible with scale $R$, $s \ge 1$, and $S$ is a top-$s$ magnitude support of $v$, then
$\|v - v_S\|_2 \le \frac{R}{\sqrt{2/p - 1}}\,s^{1/2 - 1/p}$. -/
theorem IsCompressibleVec.vecL2Norm_sub_vecRestrict_le {p R : ℝ} {v : J → ℝ}
    (hv : IsCompressibleVec p R v) {s : ℕ} (hs : 1 ≤ s) {S : Finset J}
    (hS : IsTopMagnitudeSupport s v S) :
    vecL2Norm (v - vecRestrict S v) ≤
      (R / Real.sqrt (2 / p - 1)) * (s : ℝ) ^ (1 / 2 - 1 / p) := by
  have h1p : 1 < 1 / p := one_lt_one_div hv.pos_p hv.lt_one_p
  have hα : 1 < 2 / p := by rw [div_eq_mul_one_div]; linarith
  have hden_pos : 0 < 2 / p - 1 := by linarith
  have hrhs_nn : 0 ≤ (R / Real.sqrt (2 / p - 1)) * (s : ℝ) ^ (1 / 2 - 1 / p) :=
    mul_nonneg (div_nonneg hv.scale_nonneg (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg s) _)
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) hrhs_nn).mp ?_
  rw [sq_vecL2Norm, vecL2NormSq_sub_vecRestrict_eq_sum_sq_magnitudeRearrangement hS]
  have hterm : ∀ k : ℕ, (magnitudeRearrangement v k) ^ 2 ≤
      R ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 / p))⁻¹ := fun k ↦ by
    have hle := pow_le_pow_left₀ (magnitudeRearrangement_nonneg v k)
      (hv.magnitudeRearrangement_le k) 2
    have hpow : (((k + 1 : ℕ) : ℝ) ^ (1 / p)) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (1 / p)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg (k + 1))]
      congr 1; push_cast; ring
    rwa [div_pow, hpow, div_eq_mul_inv] at hle
  have hsq_rhs : ((R / Real.sqrt (2 / p - 1)) * (s : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 =
      R ^ 2 * ((s : ℝ) ^ (1 - 2 / p) / (2 / p - 1)) := by
    have hs_pow : ((s : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 = (s : ℝ) ^ (1 - 2 / p) := by
      rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / 2 - 1 / p)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg s)]
      congr 1; push_cast; ring
    rw [mul_pow, div_pow, Real.sq_sqrt hden_pos.le, hs_pow]
    ring
  rw [hsq_rhs]
  calc ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
          (magnitudeRearrangement v k) ^ 2
    _ ≤ ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
          R ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 / p))⁻¹ :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = R ^ 2 * ∑ k ∈ Finset.Ico (min s (Fintype.card J)) (Fintype.card J),
          (((k + 1 : ℕ) : ℝ) ^ (2 / p))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ R ^ 2 * ((s : ℝ) ^ (1 - 2 / p) / (2 / p - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_rpow_le hα hs (Fintype.card J)) (sq_nonneg R)

/-- **Needell–Tropp $\ell_2$ best $s$-term approximation bound** specialized to
`Matrix.bestSparseApprox`. -/
theorem IsCompressibleVec.vecL2Norm_sub_bestSparseApprox_le {p R : ℝ} {v : J → ℝ}
    (hv : IsCompressibleVec p R v) {s : ℕ} (hs : 1 ≤ s) :
    vecL2Norm (v - bestSparseApprox s v) ≤
      (R / Real.sqrt (2 / p - 1)) * (s : ℝ) ^ (1 / 2 - 1 / p) := by
  rw [bestSparseApprox_def]
  exact hv.vecL2Norm_sub_vecRestrict_le hs
    (Classical.choose_spec (exists_isTopMagnitudeSupport s v))

/-- Self-normalized $\ell_1$ best $s$-term approximation bound:
$\|v - v_{(s)}\|_1 \le \frac{\|v\|_2}{1/p - 1}\,s^{1 - 1/p}$. -/
theorem IsSelfNormalizedCompressible.vecL1Norm_sub_bestSparseApprox_le {p : ℝ} {v : J → ℝ}
    (hv : IsSelfNormalizedCompressible p v) {s : ℕ} (hs : 1 ≤ s) :
    vecL1Norm (v - bestSparseApprox s v) ≤
      (vecL2Norm v / (1 / p - 1)) * (s : ℝ) ^ (1 - 1 / p) :=
  (isSelfNormalizedCompressible_iff.mp hv).vecL1Norm_sub_bestSparseApprox_le hs

/-- Self-normalized $\ell_2$ best $s$-term approximation bound:
$\|v - v_{(s)}\|_2 \le \frac{\|v\|_2}{\sqrt{2/p - 1}}\,s^{1/2 - 1/p}$. -/
theorem IsSelfNormalizedCompressible.vecL2Norm_sub_bestSparseApprox_le {p : ℝ} {v : J → ℝ}
    (hv : IsSelfNormalizedCompressible p v) {s : ℕ} (hs : 1 ≤ s) :
    vecL2Norm (v - bestSparseApprox s v) ≤
      (vecL2Norm v / Real.sqrt (2 / p - 1)) * (s : ℝ) ^ (1 / 2 - 1 / p) :=
  (isSelfNormalizedCompressible_iff.mp hv).vecL2Norm_sub_bestSparseApprox_le hs

/-- Self-normalized $\ell_2$ best $s$-term approximation bound written with exponent
$-(2 - p) / (2p)$. -/
theorem IsSelfNormalizedCompressible.vecL2Norm_sub_bestSparseApprox_le_neg_div {p : ℝ} {v : J → ℝ}
    (hv : IsSelfNormalizedCompressible p v) {s : ℕ} (hs : 1 ≤ s) :
    vecL2Norm (v - bestSparseApprox s v) ≤
      (vecL2Norm v / Real.sqrt (2 / p - 1)) * (s : ℝ) ^ (-(2 - p) / (2 * p)) := by
  have hp_ne : p ≠ 0 := (isSelfNormalizedCompressible_iff.mp hv).pos_p.ne'
  have hexp : -(2 - p) / (2 * p) = 1 / 2 - 1 / p := by field_simp [hp_ne]; ring
  rw [hexp]
  exact hv.vecL2Norm_sub_bestSparseApprox_le hs

end CompressibleTailBounds

/-! ### 5. Needell–Tropp RIP mixed $(\ell_2, \ell_1)$ energy bound -/

section RipMixedNorm

private lemma vecL2Norm_finset_sum_le {m α : Type*} [Fintype m] (S : Finset α) (f : α → m → ℝ) :
    vecL2Norm (∑ a ∈ S, f a) ≤ ∑ a ∈ S, vecL2Norm (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (vecL2Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma mulVec_finset_sum {m J α : Type*} [Fintype J] (A : Matrix m J ℝ) (S : Finset α)
    (f : α → J → ℝ) :
    A *ᵥ (∑ a ∈ S, f a) = ∑ a ∈ S, A *ᵥ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, mulVec_add, ih, Finset.sum_insert ha]

/-- **Needell–Tropp mixed $(\ell_2, \ell_1)$ RIP operator bound**: if $s \ge 1$ and $A$ satisfies
`Matrix.IsRestrictedIsometry A s δ`, then every $v \in \mathbb{R}^J$ satisfies
$\|A v\|_2 \le \sqrt{1 + \delta}\bigl(\|v\|_2 + \frac{1}{\sqrt{s}}\,\|v\|_1\bigr)$. -/
theorem IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm {m J : Type*} [Fintype m]
    [Fintype J] {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hA : A.IsRestrictedIsometry s δ) (v : J → ℝ) :
    vecL2Norm (A *ᵥ v) ≤
      Real.sqrt (1 + δ) * (vecL2Norm v + (1 / Real.sqrt s) * vecL1Norm v) := by
  classical
  set n := Fintype.card J
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone_abs v
  let B : ℕ → Finset J := fun q ↦
    (Finset.univ.filter fun i : Fin n ↦ i.1 / s = q).map σ.toEmbedding
  have hmem_B : ∀ (q : ℕ) (j : J), j ∈ B q ↔ (σ.symm j).1 / s = q := fun q j ↦ by
    simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hiq, hij⟩ ↦ by rw [← hij, σ.symm_apply_apply]; exact hiq,
      fun hq ↦ ⟨σ.symm j, hq, σ.apply_symm_apply j⟩⟩
  have hB_card : ∀ q : ℕ, (B q).card ≤ s := fun q ↦ by
    rw [Finset.card_map]
    have hinj : Set.InjOn (fun i : Fin n ↦ (⟨i.1 % s, Nat.mod_lt i.1 hs⟩ : Fin s))
        (Finset.univ.filter fun i : Fin n ↦ i.1 / s = q) := by
      intro i₁ hi₁ i₂ hi₂ hmod
      have hq₁ : i₁.1 / s = q := (Finset.mem_filter.mp hi₁).2
      have hq₂ : i₂.1 / s = q := (Finset.mem_filter.mp hi₂).2
      have hm : i₁.1 % s = i₂.1 % s := congrArg Fin.val hmod
      ext
      have hd₁ := Nat.div_add_mod i₁.1 s
      have hd₂ := Nat.div_add_mod i₂.1 s
      rw [hq₁] at hd₁; rw [hq₂, ← hm] at hd₂; omega
    exact (Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin])
  have hv_sum : v = ∑ q ∈ Finset.range (n + 1), vecRestrict (B q) v := by
    ext j; rw [Finset.sum_apply]
    have hq_mem : (σ.symm j).1 / s ∈ Finset.range (n + 1) := Finset.mem_range.mpr
      (lt_of_le_of_lt (Nat.div_le_self _ s) (lt_trans (σ.symm j).2 (Nat.lt_succ_self n)))
    rw [Finset.sum_eq_single ((σ.symm j).1 / s)
      (fun q _ hne ↦ by simp [vecRestrict_apply, hmem_B, hne.symm]) (fun h ↦ (h hq_mem).elim)]
    simp [vecRestrict_apply, hmem_B]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsucc_le : ∀ r : ℕ,
      vecL2Norm (vecRestrict (B (r + 1)) v) ≤ (1 / Real.sqrt s) * vecL1NormOn (B r) v := fun r ↦ by
    by_cases hemp : B (r + 1) = ∅
    · rw [hemp, vecRestrict_empty, vecL2Norm_zero]
      exact mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (vecL1NormOn_nonneg _ v)
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hsr_bound : s * r + s ≤ (σ.symm j₀).1 := by
      have h := Nat.mul_div_le (σ.symm j₀).1 s
      rw [(hmem_B (r + 1) j₀).mp hj₀, Nat.mul_succ] at h; exact h
    have hBr_card : (B r).card = s := by
      refine le_antisymm (hB_card r) ?_; rw [Finset.card_map]
      let emb : Fin s → Fin n := fun m ↦ ⟨s * r + m.1, by have := (σ.symm j₀).2; have := m.2; omega⟩
      have hemb_mem : ∀ m ∈ (Finset.univ : Finset (Fin s)),
          emb m ∈ Finset.univ.filter fun i : Fin n ↦ i.1 / s = r := fun m _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [emb]
          rw [Nat.mul_add_div hs r m.1, Nat.div_eq_zero_iff.mpr (Or.inr m.2), add_zero]⟩
      have hemb_inj : Set.InjOn emb (Finset.univ : Finset (Fin s)) := fun m₁ _ m₂ _ h ↦ by
        have hv' := congrArg Fin.val h; dsimp only [emb] at hv'; ext; omega
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
    have hpt : ∀ j ∈ B (r + 1), |v j| ≤ vecL1NormOn (B r) v / s := fun j hj ↦ by
      rw [le_div_iff₀ hs_pos]
      have hj_ge : s * r + s ≤ (σ.symm j).1 := by
        have h := Nat.mul_div_le (σ.symm j).1 s
        rw [(hmem_B (r + 1) j).mp hj, Nat.mul_succ] at h; exact h
      have hle_all : ∀ x ∈ B r, |v j| ≤ |v x| := fun x hx ↦ by
        have hx_div : (σ.symm x).1 / s = r := (hmem_B r x).mp hx
        have hx_lt : (σ.symm x).1 < s * r + s := by
          have hlt' : (σ.symm x).1 < (r + 1) * s := (Nat.div_lt_iff_lt_mul hs).mp (by omega)
          rwa [mul_comm, Nat.mul_succ] at hlt'
        have hij : σ.symm x ≤ σ.symm j := Fin.le_iff_val_le_val.mpr (by omega)
        simpa only [σ.apply_symm_apply] using hσ hij
      have hsum := Finset.card_nsmul_le_sum (B r) (fun x ↦ |v x|) |v j| hle_all
      rwa [nsmul_eq_mul, hBr_card, ← vecL1NormOn_def, mul_comm] at hsum
    have hsq : vecL2NormSq (vecRestrict (B (r + 1)) v) ≤
        ((1 / Real.sqrt s) * vecL1NormOn (B r) v) ^ 2 := by
      rw [vecL2NormSq_vecRestrict, mul_pow, div_pow, one_pow, Real.sq_sqrt hs_pos.le]
      calc ∑ j ∈ B (r + 1), v j ^ 2
        _ ≤ ∑ _j ∈ B (r + 1), (vecL1NormOn (B r) v / s) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            rw [← sq_abs (v j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
        _ = (B (r + 1)).card * (vecL1NormOn (B r) v / s) ^ 2 := by simp
        _ ≤ s * (vecL1NormOn (B r) v / s) ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB_card (r + 1))) (sq_nonneg _)
        _ = 1 / s * (vecL1NormOn (B r) v) ^ 2 := by field_simp [hs_pos.ne']
    rw [vecL2Norm_def]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq
      (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (vecL1NormOn_nonneg _ v)))
  have hl1_sum : (∑ r ∈ Finset.range n, vecL1NormOn (B r) v) ≤ vecL1Norm v := by
    have htot : (∑ q ∈ Finset.range (n + 1), vecL1NormOn (B q) v) = vecL1Norm v := by
      simp only [vecL1NormOn_def, vecL1Norm_def]
      simp_rw [show ∀ q : ℕ, (∑ j ∈ B q, |v j|) = ∑ j : J, if j ∈ B q then |v j| else 0 from
        fun q ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq_mem : (σ.symm j).1 / s ∈ Finset.range (n + 1) := Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.div_le_self _ s) (lt_trans (σ.symm j).2 (Nat.lt_succ_self n)))
      rw [Finset.sum_eq_single ((σ.symm j).1 / s)
        (fun q _ hne ↦ by simp [hmem_B, hne.symm]) (fun h ↦ (h hq_mem).elim)]
      simp [hmem_B]
    rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ n)) fun _ _ _ ↦ vecL1NormOn_nonneg _ v
  have hsum_blocks : (∑ q ∈ Finset.range (n + 1), vecL2Norm (vecRestrict (B q) v)) ≤
      vecL2Norm v + (1 / Real.sqrt s) * vecL1Norm v := by
    rw [Finset.sum_range_succ']
    have htail : (∑ r ∈ Finset.range n, vecL2Norm (vecRestrict (B (r + 1)) v)) ≤
        (1 / Real.sqrt s) * vecL1Norm v := by
      calc ∑ r ∈ Finset.range n, vecL2Norm (vecRestrict (B (r + 1)) v)
        _ ≤ ∑ r ∈ Finset.range n, (1 / Real.sqrt s) * vecL1NormOn (B r) v :=
            Finset.sum_le_sum fun r _ ↦ hsucc_le r
        _ = (1 / Real.sqrt s) * ∑ r ∈ Finset.range n, vecL1NormOn (B r) v :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / Real.sqrt s) * vecL1Norm v :=
            mul_le_mul_of_nonneg_left hl1_sum (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    linarith [vecL2Norm_vecRestrict_le (B 0) v]
  calc vecL2Norm (A *ᵥ v)
    _ = vecL2Norm (∑ q ∈ Finset.range (n + 1), A *ᵥ vecRestrict (B q) v) := by
        conv_lhs => rw [hv_sum]
        rw [mulVec_finset_sum]
    _ ≤ ∑ q ∈ Finset.range (n + 1), vecL2Norm (A *ᵥ vecRestrict (B q) v) :=
        vecL2Norm_finset_sum_le _ _
    _ ≤ ∑ q ∈ Finset.range (n + 1),
          Real.sqrt (1 + δ) * vecL2Norm (vecRestrict (B q) v) :=
        Finset.sum_le_sum fun q _ ↦
          hA.vecL2Norm_mulVec_le ((isSparseVec_vecRestrict (B q) v).mono (hB_card q))
    _ = Real.sqrt (1 + δ) * ∑ q ∈ Finset.range (n + 1), vecL2Norm (vecRestrict (B q) v) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt (1 + δ) * (vecL2Norm v + (1 / Real.sqrt s) * vecL1Norm v) :=
        mul_le_mul_of_nonneg_left hsum_blocks (Real.sqrt_nonneg _)

/-- **Needell–Tropp mixed $(\ell_2, \ell_1)$ operator bound** under the order-$4s$ Restricted
Isometry Property. -/
theorem IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm_of_four_mul {m J : Type*}
    [Fintype m] [Fintype J] {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hA : A.IsRestrictedIsometry (4 * s) δ) (v : J → ℝ) :
    vecL2Norm (A *ᵥ v) ≤
      Real.sqrt (1 + δ) * (vecL2Norm v + (1 / Real.sqrt s) * vecL1Norm v) :=
  IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm hs
    (hA.mono (by omega : s ≤ 4 * s) le_rfl) v

end RipMixedNorm

/-! ### 6. Positive and negative compressibility benchmark witnesses on `Fin 3` -/

section CompressibleWitnesses

/-- Positive benchmark witness in $\mathbb{R}^3$: the dense power-law vector
$v = (1, 1/4, 1/9)$ is not $2$-sparse yet is self-normalized $(1/2)$-compressible. -/
theorem exists_dense_isSelfNormalizedCompressible_fin3 :
    ∃ v : Fin 3 → ℝ, ¬ IsSparseVec 2 v ∧ IsSelfNormalizedCompressible (1 / 2) v := by
  let v : Fin 3 → ℝ := ![1, 1 / 4, 1 / 9]
  refine ⟨v, fun hsp ↦ ?_, ?_⟩
  · rw [isSparseVec_iff_card_sparseSupport_le] at hsp
    have hsup : sparseSupport v = Finset.univ := by
      ext i; fin_cases i <;> simp [v]
    rw [hsup, Finset.card_univ, Fintype.card_fin] at hsp
    omega
  · rw [isSelfNormalizedCompressible_iff, isCompressibleVec_iff]
    have hnorm_ge : 1 ≤ vecL2Norm v := by
      have hsq : 1 ≤ vecL2NormSq v := by
        rw [vecL2NormSq_def, Fin.sum_univ_three]
        norm_num [v]
      rw [vecL2Norm_def, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hsq
    have haux : Antitone fun k : Fin 3 ↦ |v k| := fun k₁ k₂ hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all [v] <;> norm_num
    let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    have hσ : Antitone fun i ↦ |v (σ i)| := fun _ _ hle ↦ haux hle
    refine ⟨by norm_num, by norm_num, vecL2Norm_nonneg v, fun j hj₁ hj₂ ↦ ?_⟩
    rw [Fintype.card_fin] at hj₂
    have hlt : j - 1 < Fintype.card (Fin 3) := by rw [Fintype.card_fin]; omega
    rw [magnitudeRearrangement_eq_of_antitone_abs hσ hlt]
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]
    interval_cases j
    · rw [show σ ⟨0, hlt⟩ = 0 from rfl]; norm_num [v]; linarith
    · rw [show σ ⟨1, hlt⟩ = 1 from rfl]; norm_num [v]; linarith
    · rw [show σ ⟨2, hlt⟩ = 2 from rfl]; norm_num [v]; linarith

/-- Negative benchmark witness in $\mathbb{R}^3$: the flat vector $w = (1, 1, 1)$ is not
self-normalized $(1/2)$-compressible. -/
theorem exists_not_isSelfNormalizedCompressible_fin3 :
    ∃ v : Fin 3 → ℝ, ¬ IsSelfNormalizedCompressible (1 / 2) v := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨w, fun hw ↦ ?_⟩
  rw [isSelfNormalizedCompressible_iff, isCompressibleVec_iff] at hw
  have h3 := hw.2.2.2 3 (by omega) (by rw [Fintype.card_fin])
  have hmag : 1 ≤ magnitudeRearrangement w 2 :=
    le_csSup (bddAbove_magnitudeRearrangement_set w 2) (Set.mem_insert_of_mem 0
      ⟨Finset.univ, by simp, fun j _ ↦ by fin_cases j <;> norm_num [w]⟩)
  have hsq : vecL2NormSq w = 3 := by rw [vecL2NormSq_def, Fin.sum_univ_three]; norm_num [w]
  have hnorm_lt : vecL2Norm w < 9 := by nlinarith [sq_vecL2Norm w, vecL2Norm_nonneg w]
  have hexp : ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / (1 / 2 : ℝ)) = 9 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]; norm_num
  rw [show (3 - 1 : ℕ) = 2 from rfl, hexp] at h3
  linarith

end CompressibleWitnesses

end PaperLib.Matrix
