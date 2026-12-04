module

public import PaperLib.Analysis.HarmonicAnalysis.GrandMaximalSparse

import PaperLib.MeasureTheory.Integral.BiLipschitzReparam
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# One-Dimensional Interval Sparsity Closure and Shifted Dyadic Interval Transport

This module supplies the geometric interval and finite-union closure tools needed to transfer
shifted-dyadic Calderón–Zygmund and maximal sparse domination from `Fin 1 → ℝ` to `ℝ`:

1. **Real interval characterization (`MeasureTheory.bounded_of_ordConnected_volume_lt_top`)**:
   every order-connected measurable subset of `ℝ` with positive finite Lebesgue measure has
   `Ioo (sInf I) (sSup I) ⊆ I ⊆ Icc (sInf I) (sSup I)`, `sInf I < sSup I`, and
   `volume I = ENNReal.ofReal (sSup I - sInf I)`.
2. **Finite unions of sparse interval families**:
   - `MeasureTheory.exists_sparse_union_intervals`: the binary union of an `η₁`-sparse and an
     `η₂`-sparse family of bounded positive-measure intervals is `(min η₁ η₂ / 2)`-sparse, proved
     by halving each pairwise intersection `E₁ I ∩ E₂ J` via `TauCeti.exists_Icc_inter_volume_eq`.
   - `MeasureTheory.exists_sparse_iUnion_intervals`: finite indexed unions over `[Finite ι]` and
     `[Nonempty ι]` preserve interval sparsity with an explicit constant depending only on `η` and
     the index cardinality.
3. **One-dimensional shifted dyadic intervals**:
   - `MeasureTheory.shiftedDyadicCubeImage`: transport of `shiftedDyadicCube ω r.1 r.2` on
     `Fin 1 → ℝ` to `ℝ`, together with its `Ico` form, interval bounds, volume identity,
     injectivity, average transport, and sparse-piece pushforward lemmas.

## Main declarations

* `MeasureTheory.bounded_of_ordConnected_volume_lt_top`.
* `MeasureTheory.exists_sparse_union_intervals`, `MeasureTheory.exists_sparse_iUnion_intervals`.
* `MeasureTheory.shiftedDyadicCubeImage`, `MeasureTheory.shiftedDyadicCubeImage_def`,
  `MeasureTheory.mem_shiftedDyadicCubeImage_iff`, `MeasureTheory.preimage_shiftedDyadicCubeImage`,
  `MeasureTheory.shiftedDyadicCubeImage_eq_Ico`,
  `MeasureTheory.isRealInterval_shiftedDyadicCubeImage`,
  `MeasureTheory.volume_shiftedDyadicCubeImage`, `MeasureTheory.shiftedDyadicCubeImage_injective`,
  `MeasureTheory.setLAverage_shiftedDyadicCubeImage`,
  `MeasureTheory.lintegral_sparseOp_mul_eq_tsum_shiftedDyadicCubeImage`,
  `MeasureTheory.exists_shiftedDyadicCubeImage_sparse_pieces`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Real Interval Geometry and Finite Unions of Sparse Families -/

section SparseUnion

/-- Every order-connected measurable subset of `ℝ` with positive finite Lebesgue measure is a
bounded interval with `Ioo (sInf I) (sSup I) ⊆ I ⊆ Icc (sInf I) (sSup I)` and length
`sSup I - sInf I > 0`. -/
theorem bounded_of_ordConnected_volume_lt_top {I : Set ℝ}
    (hord : I.OrdConnected) (hpos : 0 < volume I) (hfin : volume I < ∞) :
    I ⊆ Icc (sInf I) (sSup I) ∧ sInf I < sSup I ∧ Ioo (sInf I) (sSup I) ⊆ I ∧
      volume I = ENNReal.ofReal (sSup I - sInf I) := by
  have hne : I.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  obtain ⟨x₀, hx₀⟩ := hne
  have hbdd_above : BddAbove I := by
    by_contra hnot
    rw [not_bddAbove_iff] at hnot
    obtain ⟨n, hn⟩ := exists_nat_gt (x₀ + (volume I).toReal)
    obtain ⟨y, hy, hny⟩ := hnot (n : ℝ)
    have hsub : Icc x₀ (n : ℝ) ⊆ I :=
      (Icc_subset_Icc le_rfl hny.le).trans (hord.out hx₀ hy)
    have hvol : ENNReal.ofReal ((n : ℝ) - x₀) ≤ volume I := by
      rw [← Real.volume_Icc]
      exact measure_mono hsub
    have hnn : 0 ≤ (n : ℝ) - x₀ := by
      have := (ENNReal.toReal_nonneg : 0 ≤ (volume I).toReal)
      linarith
    have hle : (n : ℝ) - x₀ ≤ (volume I).toReal := by
      have h1 := ENNReal.toReal_mono hfin.ne hvol
      rwa [ENNReal.toReal_ofReal hnn] at h1
    linarith
  have hbdd_below : BddBelow I := by
    by_contra hnot
    rw [not_bddBelow_iff] at hnot
    obtain ⟨n, hn⟩ := exists_nat_gt (-x₀ + (volume I).toReal)
    obtain ⟨y, hy, hny⟩ := hnot (-(n : ℝ))
    have hsub : Icc (-(n : ℝ)) x₀ ⊆ I :=
      (Icc_subset_Icc hny.le le_rfl).trans (hord.out hy hx₀)
    have hvol : ENNReal.ofReal (x₀ - -(n : ℝ)) ≤ volume I := by
      rw [← Real.volume_Icc]
      exact measure_mono hsub
    have hnn : 0 ≤ x₀ - -(n : ℝ) := by
      have := (ENNReal.toReal_nonneg : 0 ≤ (volume I).toReal)
      linarith
    have hle : x₀ + (n : ℝ) ≤ (volume I).toReal := by
      have h1 := ENNReal.toReal_mono hfin.ne hvol
      rw [ENNReal.toReal_ofReal hnn] at h1
      linarith
    linarith
  have hsub_Icc : I ⊆ Icc (sInf I) (sSup I) := fun _ hx =>
    ⟨csInf_le hbdd_below hx, le_csSup hbdd_above hx⟩
  have hIoo_sub : Ioo (sInf I) (sSup I) ⊆ I := fun t ⟨ht_lo, ht_hi⟩ => by
    have hex_lo : ∃ a ∈ I, a < t := by
      by_contra hno
      push Not at hno
      exact not_lt_of_ge (le_csInf ⟨x₀, hx₀⟩ hno) ht_lo
    have hex_hi : ∃ b ∈ I, t < b := by
      by_contra hno
      push Not at hno
      exact not_lt_of_ge (csSup_le ⟨x₀, hx₀⟩ hno) ht_hi
    obtain ⟨a, ha, hat⟩ := hex_lo
    obtain ⟨b, hb, htb⟩ := hex_hi
    exact hord.out ha hb ⟨hat.le, htb.le⟩
  have hlt : sInf I < sSup I := by
    by_contra hge
    push Not at hge
    have hnull : volume I = 0 := by
      refine measure_mono_null hsub_Icc ?_
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    exact hpos.ne' hnull
  have hvol_eq : volume I = ENNReal.ofReal (sSup I - sInf I) := by
    refine le_antisymm ?_ ?_
    · calc volume I ≤ volume (Icc (sInf I) (sSup I)) := measure_mono hsub_Icc
        _ = ENNReal.ofReal (sSup I - sInf I) := Real.volume_Icc
    · calc ENNReal.ofReal (sSup I - sInf I) = volume (Ioo (sInf I) (sSup I)) :=
          Real.volume_Ioo.symm
        _ ≤ volume I := measure_mono hIoo_sub
  exact ⟨hsub_Icc, hlt, hIoo_sub, hvol_eq⟩

private lemma exists_half_split_of_sub_Icc {t T : ℝ} {S : Set ℝ}
    (htT : t ≤ T) (hS : MeasurableSet S) (hS_sub : S ⊆ Icc t T) :
    ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧ A ∪ B = S ∧
      volume A = volume S / 2 ∧ volume B = volume S / 2 := by
  have hS_fin : volume S ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
  have hhalf_eq : ENNReal.ofReal ((volume S).toReal / 2) = volume S / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hS_fin, ENNReal.ofReal_ofNat]
  obtain ⟨r, _, hr_eq⟩ := TauCeti.exists_Icc_inter_volume_eq htT hS hS_sub
    (div_nonneg ENNReal.toReal_nonneg zero_le_two) (by rw [hhalf_eq]; exact ENNReal.half_le_self)
  let A : Set ℝ := S ∩ Icc t r
  let B : Set ℝ := S \ A
  have hA_meas : MeasurableSet A := hS.inter measurableSet_Icc
  have hB_meas : MeasurableSet B := hS.diff hA_meas
  have hA_sub : A ⊆ S := inter_subset_left
  have hA_vol : volume A = volume S / 2 := hr_eq.trans hhalf_eq
  have hB_vol : volume B = volume S / 2 := by
    rw [measure_sdiff hA_sub hA_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hS_fin (measure_mono hA_sub)), hA_vol]
    conv_lhs => arg 1; rw [← ENNReal.add_halves (volume S)]
    exact ENNReal.add_sub_cancel_left (ENNReal.div_ne_top hS_fin (by norm_num))
  exact ⟨A, B, hA_meas, hB_meas, disjoint_sdiff_self_right,
    Set.union_sdiff_cancel hA_sub, hA_vol, hB_vol⟩

private lemma sparse_union_piece_volume_le
    {η₁ η₂ η_cur : ℝ} (hη_min : min η₁ η₂ ≤ η_cur)
    {𝒮_other : Set (Set ℝ)} (h_cnt : 𝒮_other.Countable)
    {E_cur : Set ℝ} {E_other : Set ℝ → Set ℝ} {piece : Set ℝ → Set ℝ}
    (hE_other_sub : ∀ J ∈ 𝒮_other, MeasurableSet (E_other J))
    (hE_other_disj : 𝒮_other.PairwiseDisjoint E_other)
    (hpiece_meas : ∀ J ∈ 𝒮_other, MeasurableSet (piece J))
    (hpiece_sub : ∀ J ∈ 𝒮_other, piece J ⊆ E_cur ∩ E_other J)
    (hpiece_vol : ∀ J ∈ 𝒮_other, volume (piece J) = volume (E_cur ∩ E_other J) / 2)
    (hE_cur_meas : MeasurableSet E_cur)
    {I : Set ℝ} (hE_cur_vol : ENNReal.ofReal η_cur * volume I ≤ volume E_cur) :
    ENNReal.ofReal (min η₁ η₂ / 2) * volume I ≤
      volume ((E_cur \ ⋃ J ∈ 𝒮_other, E_other J) ∪ ⋃ J ∈ 𝒮_other, piece J) := by
  have : Countable 𝒮_other := h_cnt.to_subtype
  let U : Set ℝ := ⋃ J ∈ 𝒮_other, E_other J
  have hpiece_eq : E_cur = (E_cur \ U) ∪ ⋃ J : 𝒮_other, (E_cur ∩ E_other J.1) := by
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_iUnion, mem_inter_iff, Subtype.exists, exists_prop, U]
    constructor
    · intro hx
      by_cases hxU : ∃ J ∈ 𝒮_other, x ∈ E_other J
      · obtain ⟨J, hJ, hxJ⟩ := hxU
        exact Or.inr ⟨J, hJ, hx, hxJ⟩
      · exact Or.inl ⟨hx, by simpa using hxU⟩
    · rintro (⟨hx, _⟩ | ⟨_, _, hx, _⟩) <;> exact hx
  have hnew_eq : (E_cur \ U) ∪ (⋃ J ∈ 𝒮_other, piece J) =
      (E_cur \ U) ∪ ⋃ J : 𝒮_other, piece J.1 := by
    congr 1; ext x; simp [mem_iUnion]
  have hdisj_S : Pairwise fun J₁ J₂ : 𝒮_other =>
      Disjoint (E_cur ∩ E_other J₁.1) (E_cur ∩ E_other J₂.1) := fun J₁ J₂ hne =>
    (hE_other_disj J₁.2 J₂.2 (fun h => hne (Subtype.ext h))).mono inter_subset_right
      inter_subset_right
  have hdisj_P : Pairwise fun J₁ J₂ : 𝒮_other => Disjoint (piece J₁.1) (piece J₂.1) :=
    fun J₁ J₂ hne => (hdisj_S hne).mono (hpiece_sub J₁.1 J₁.2) (hpiece_sub J₂.1 J₂.2)
  have hdisj_diff_S : Disjoint (E_cur \ U) (⋃ J : 𝒮_other, E_cur ∩ E_other J.1) := by
    rw [disjoint_left]
    intro x ⟨_, hx_not⟩ hxU
    rw [mem_iUnion] at hxU
    obtain ⟨J, _, hxJ⟩ := hxU
    exact hx_not (mem_biUnion J.2 hxJ)
  have hdisj_diff_P : Disjoint (E_cur \ U) (⋃ J : 𝒮_other, piece J.1) :=
    hdisj_diff_S.mono_right (iUnion_mono fun J => hpiece_sub J.1 J.2)
  have hvol_E : volume E_cur =
      volume (E_cur \ U) + ∑' J : 𝒮_other, volume (E_cur ∩ E_other J.1) := by
    conv_lhs => rw [hpiece_eq]
    rw [measure_union hdisj_diff_S (MeasurableSet.iUnion fun J =>
        hE_cur_meas.inter (hE_other_sub J.1 J.2)),
      measure_iUnion hdisj_S fun J => hE_cur_meas.inter (hE_other_sub J.1 J.2)]
  have hvol_new : volume ((E_cur \ U) ∪ ⋃ J ∈ 𝒮_other, piece J) =
      volume (E_cur \ U) + ∑' J : 𝒮_other, volume (piece J.1) := by
    rw [hnew_eq, measure_union hdisj_diff_P (MeasurableSet.iUnion fun J => hpiece_meas J.1 J.2),
      measure_iUnion hdisj_P fun J => hpiece_meas J.1 J.2]
  have hsum_P : ∑' J : 𝒮_other, volume (piece J.1) =
      (2 : ℝ≥0∞)⁻¹ * ∑' J : 𝒮_other, volume (E_cur ∩ E_other J.1) := by
    have hterm : ∀ J : 𝒮_other, volume (piece J.1) =
        (2 : ℝ≥0∞)⁻¹ * volume (E_cur ∩ E_other J.1) := fun J => by
      rw [hpiece_vol J.1 J.2, ENNReal.div_eq_inv_mul, mul_comm]
    simp_rw [hterm, ENNReal.tsum_mul_left]
  have hhalf_le : (2 : ℝ≥0∞)⁻¹ * volume E_cur ≤
      volume ((E_cur \ U) ∪ ⋃ J ∈ 𝒮_other, piece J) := by
    rw [hvol_E, hvol_new, hsum_P, mul_add]
    refine add_le_add_left ?_ _
    calc (2 : ℝ≥0∞)⁻¹ * volume (E_cur \ U) ≤ 1 * volume (E_cur \ U) :=
          mul_le_mul_left (by rw [ENNReal.inv_le_one]; norm_num) _
      _ = volume (E_cur \ U) := one_mul _
  calc ENNReal.ofReal (min η₁ η₂ / 2) * volume I
      ≤ ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal η_cur) * volume I := by
        refine mul_le_mul_left ?_ _
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
          show ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ by
            rw [← one_div, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
              ENNReal.ofReal_ofNat, one_div]]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hη_min) _
    _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal η_cur * volume I) := by ring
    _ ≤ (2 : ℝ≥0∞)⁻¹ * volume E_cur := mul_le_mul_right hE_cur_vol _
    _ ≤ volume ((E_cur \ U) ∪ ⋃ J ∈ 𝒮_other, piece J) := hhalf_le

/-- **Finite binary union of `η`-sparse real interval families**: if `𝒮₁` is `η₁`-sparse and
`𝒮₂` is `η₂`-sparse (`0 < η₁, η₂ < 1`), then `𝒮₁ ∪ 𝒮₂` is `(min η₁ η₂ / 2)`-sparse. -/
theorem exists_sparse_union_intervals
    {η₁ η₂ : ℝ} (hη₁₀ : 0 < η₁) (hη₁₁ : η₁ < 1) (hη₂₀ : 0 < η₂) (hη₂₁ : η₂ < 1)
    {𝒮₁ 𝒮₂ : Set (Set ℝ)} (h𝒮₁_cnt : 𝒮₁.Countable) (h𝒮₂_cnt : 𝒮₂.Countable)
    (h𝒮₁_int : ∀ I ∈ 𝒮₁, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞)
    (h𝒮₂_int : ∀ I ∈ 𝒮₂, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞)
    {E₁ E₂ : Set ℝ → Set ℝ}
    (hE₁_sub : ∀ I ∈ 𝒮₁, MeasurableSet (E₁ I) ∧ E₁ I ⊆ I)
    (hE₂_sub : ∀ I ∈ 𝒮₂, MeasurableSet (E₂ I) ∧ E₂ I ⊆ I)
    (hE₁_disj : 𝒮₁.PairwiseDisjoint E₁)
    (hE₂_disj : 𝒮₂.PairwiseDisjoint E₂)
    (hE₁_vol : ∀ I ∈ 𝒮₁, ENNReal.ofReal η₁ * volume I ≤ volume (E₁ I))
    (hE₂_vol : ∀ I ∈ 𝒮₂, ENNReal.ofReal η₂ * volume I ≤ volume (E₂ I)) :
    0 < min η₁ η₂ / 2 ∧ min η₁ η₂ / 2 < 1 ∧ (𝒮₁ ∪ 𝒮₂).Countable ∧
      (∀ I ∈ 𝒮₁ ∪ 𝒮₂, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞) ∧
      ∃ E : Set ℝ → Set ℝ,
        (∀ I ∈ 𝒮₁ ∪ 𝒮₂, MeasurableSet (E I) ∧ E I ⊆ I) ∧
        (𝒮₁ ∪ 𝒮₂).PairwiseDisjoint E ∧
        (∀ I ∈ 𝒮₁ ∪ 𝒮₂, ENNReal.ofReal (min η₁ η₂ / 2) * volume I ≤ volume (E I)) := by
  classical
  have hsplit_pair : ∀ (I : 𝒮₁) (J : 𝒮₂),
      ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
        A ∪ B = E₁ I.1 ∩ E₂ J.1 ∧
        volume A = volume (E₁ I.1 ∩ E₂ J.1) / 2 ∧
        volume B = volume (E₁ I.1 ∩ E₂ J.1) / 2 := by
    intro I J
    have hI := h𝒮₁_int I.1 I.2
    have hbd := bounded_of_ordConnected_volume_lt_top hI.1 hI.2.2.1 hI.2.2.2
    exact exists_half_split_of_sub_Icc hbd.2.1.le
      ((hE₁_sub I.1 I.2).1.inter (hE₂_sub J.1 J.2).1)
      (inter_subset_left.trans ((hE₁_sub I.1 I.2).2.trans hbd.1))
  choose A_of B_of hA_meas hB_meas hAB_disj hAB_union hA_vol hB_vol using hsplit_pair
  let A : Set ℝ → Set ℝ → Set ℝ := fun I J =>
    if hI : I ∈ 𝒮₁ then if hJ : J ∈ 𝒮₂ then A_of ⟨I, hI⟩ ⟨J, hJ⟩ else ∅ else ∅
  let B : Set ℝ → Set ℝ → Set ℝ := fun I J =>
    if hI : I ∈ 𝒮₁ then if hJ : J ∈ 𝒮₂ then B_of ⟨I, hI⟩ ⟨J, hJ⟩ else ∅ else ∅
  let U₁ : Set ℝ := ⋃ I ∈ 𝒮₁, E₁ I
  let U₂ : Set ℝ := ⋃ J ∈ 𝒮₂, E₂ J
  have hU₁_meas : MeasurableSet U₁ := MeasurableSet.biUnion h𝒮₁_cnt fun I hI => (hE₁_sub I hI).1
  have hU₂_meas : MeasurableSet U₂ := MeasurableSet.biUnion h𝒮₂_cnt fun J hJ => (hE₂_sub J hJ).1
  let E₁' : Set ℝ → Set ℝ := fun I => (E₁ I \ U₂) ∪ ⋃ J ∈ 𝒮₂, A I J
  let E₂' : Set ℝ → Set ℝ := fun J => (E₂ J \ U₁) ∪ ⋃ I ∈ 𝒮₁, B I J
  have hA_sub : ∀ {I J}, I ∈ 𝒮₁ → J ∈ 𝒮₂ → A I J ⊆ E₁ I ∩ E₂ J := fun {I J} hI hJ => by
    simp only [A, hI, hJ, ↓reduceDIte]
    exact subset_union_left.trans_eq (hAB_union ⟨I, hI⟩ ⟨J, hJ⟩)
  have hB_sub : ∀ {I J}, I ∈ 𝒮₁ → J ∈ 𝒮₂ → B I J ⊆ E₁ I ∩ E₂ J := fun {I J} hI hJ => by
    simp only [B, hI, hJ, ↓reduceDIte]
    exact subset_union_right.trans_eq (hAB_union ⟨I, hI⟩ ⟨J, hJ⟩)
  have hA_m : ∀ {I J}, I ∈ 𝒮₁ → J ∈ 𝒮₂ → MeasurableSet (A I J) := fun {I J} hI hJ => by
    simp only [A, hI, hJ, ↓reduceDIte]; exact hA_meas ⟨I, hI⟩ ⟨J, hJ⟩
  have hB_m : ∀ {I J}, I ∈ 𝒮₁ → J ∈ 𝒮₂ → MeasurableSet (B I J) := fun {I J} hI hJ => by
    simp only [B, hI, hJ, ↓reduceDIte]; exact hB_meas ⟨I, hI⟩ ⟨J, hJ⟩
  have hE₁'_sub : ∀ I ∈ 𝒮₁, MeasurableSet (E₁' I) ∧ E₁' I ⊆ E₁ I := fun I hI => by
    refine ⟨((hE₁_sub I hI).1.diff hU₂_meas).union
      (MeasurableSet.biUnion h𝒮₂_cnt fun J hJ => hA_m hI hJ), ?_⟩
    exact union_subset sdiff_subset
      (iUnion₂_subset fun J hJ => (hA_sub hI hJ).trans inter_subset_left)
  have hE₂'_sub : ∀ J ∈ 𝒮₂, MeasurableSet (E₂' J) ∧ E₂' J ⊆ E₂ J := fun J hJ => by
    refine ⟨((hE₂_sub J hJ).1.diff hU₁_meas).union
      (MeasurableSet.biUnion h𝒮₁_cnt fun I hI => hB_m hI hJ), ?_⟩
    exact union_subset sdiff_subset
      (iUnion₂_subset fun I hI => (hB_sub hI hJ).trans inter_subset_right)
  have hE₁'₂'_disj : ∀ I ∈ 𝒮₁, ∀ J ∈ 𝒮₂, Disjoint (E₁' I) (E₂' J) := by
    intro I hI J hJ
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hx_in_E₂ : x ∈ E₂ J := (hE₂'_sub J hJ).2 hx₂
    have hx_in_E₁ : x ∈ E₁ I := (hE₁'_sub I hI).2 hx₁
    rcases hx₁ with ⟨_, hx_not_U₂⟩ | hxA
    · exact hx_not_U₂ (mem_biUnion hJ hx_in_E₂)
    · rcases hx₂ with ⟨_, hx_not_U₁⟩ | hxB
      · exact hx_not_U₁ (mem_biUnion hI hx_in_E₁)
      · rw [mem_iUnion₂] at hxA hxB
        obtain ⟨J', hJ', hxA'⟩ := hxA
        obtain ⟨I', hI', hxB'⟩ := hxB
        have hIeq : I = I' := by
          by_contra hne
          exact disjoint_left.mp (hE₁_disj hI hI' hne) hx_in_E₁ (hB_sub hI' hJ hxB').1
        have hJeq : J = J' := by
          by_contra hne
          exact disjoint_left.mp (hE₂_disj hJ hJ' hne) hx_in_E₂ (hA_sub hI hJ' hxA').2
        subst hIeq hJeq
        simp only [A, B, hI, hJ, ↓reduceDIte] at hxA' hxB'
        exact disjoint_left.mp (hAB_disj ⟨I, hI⟩ ⟨J, hJ⟩) hxA' hxB'
  have hE₁'_vol : ∀ I ∈ 𝒮₁, ENNReal.ofReal (min η₁ η₂ / 2) * volume I ≤ volume (E₁' I) :=
    fun I hI => sparse_union_piece_volume_le (min_le_left η₁ η₂) h𝒮₂_cnt
      (fun J hJ => (hE₂_sub J hJ).1) hE₂_disj (fun J hJ => hA_m hI hJ) (fun J hJ => hA_sub hI hJ)
      (fun J hJ => by simp only [A, hI, hJ, ↓reduceDIte]; exact hA_vol ⟨I, hI⟩ ⟨J, hJ⟩)
      (hE₁_sub I hI).1 (hE₁_vol I hI)
  have hE₂'_vol : ∀ J ∈ 𝒮₂, ENNReal.ofReal (min η₁ η₂ / 2) * volume J ≤ volume (E₂' J) :=
    fun J hJ => sparse_union_piece_volume_le (min_le_right η₁ η₂) h𝒮₁_cnt
      (fun I hI => (hE₁_sub I hI).1) hE₁_disj (fun I hI => hB_m hI hJ)
      (fun I hI => (hB_sub hI hJ).trans (Set.inter_comm _ _).subset)
      (fun I hI => by
        simp only [B, hI, hJ, ↓reduceDIte]
        rw [hB_vol ⟨I, hI⟩ ⟨J, hJ⟩, Set.inter_comm])
      (hE₂_sub J hJ).1 (hE₂_vol J hJ)
  let E : Set ℝ → Set ℝ := fun I => if I ∈ 𝒮₁ then E₁' I else E₂' I
  have hsum_lt : η₁ + η₂ < 1 + 1 := add_lt_add hη₁₁ hη₂₁
  have hmin_half : min η₁ η₂ ≤ (η₁ + η₂) / 2 := by
    linarith [min_le_left η₁ η₂, min_le_right η₁ η₂]
  refine ⟨by positivity, by linarith [hsum_lt, hmin_half],
    h𝒮₁_cnt.union h𝒮₂_cnt, fun I hI => hI.elim (h𝒮₁_int I) (h𝒮₂_int I), E, ?_, ?_, ?_⟩
  · intro I hI
    by_cases hI₁ : I ∈ 𝒮₁
    · simp only [E, hI₁, ↓reduceIte]
      exact ⟨(hE₁'_sub I hI₁).1, (hE₁'_sub I hI₁).2.trans (hE₁_sub I hI₁).2⟩
    · have hI₂ : I ∈ 𝒮₂ := hI.resolve_left hI₁
      simp only [E, hI₁, ↓reduceIte]
      exact ⟨(hE₂'_sub I hI₂).1, (hE₂'_sub I hI₂).2.trans (hE₂_sub I hI₂).2⟩
  · intro I hI J hJ hne
    dsimp only [Function.onFun]
    by_cases hI₁ : I ∈ 𝒮₁ <;> by_cases hJ₁ : J ∈ 𝒮₁
    · simp only [E, hI₁, hJ₁, ↓reduceIte]
      exact (hE₁_disj hI₁ hJ₁ hne).mono (hE₁'_sub I hI₁).2 (hE₁'_sub J hJ₁).2
    · have hJ₂ : J ∈ 𝒮₂ := hJ.resolve_left hJ₁
      simp only [E, hI₁, hJ₁, ↓reduceIte]
      exact hE₁'₂'_disj I hI₁ J hJ₂
    · have hI₂ : I ∈ 𝒮₂ := hI.resolve_left hI₁
      simp only [E, hI₁, hJ₁, ↓reduceIte]
      exact (hE₁'₂'_disj J hJ₁ I hI₂).symm
    · have hI₂ : I ∈ 𝒮₂ := hI.resolve_left hI₁
      have hJ₂ : J ∈ 𝒮₂ := hJ.resolve_left hJ₁
      simp only [E, hI₁, hJ₁, ↓reduceIte]
      exact (hE₂_disj hI₂ hJ₂ hne).mono (hE₂'_sub I hI₂).2 (hE₂'_sub J hJ₂).2
  · intro I hI
    by_cases hI₁ : I ∈ 𝒮₁
    · simp only [E, hI₁, ↓reduceIte]; exact hE₁'_vol I hI₁
    · have hI₂ : I ∈ 𝒮₂ := hI.resolve_left hI₁
      simp only [E, hI₁, ↓reduceIte]; exact hE₂'_vol I hI₂

private lemma exists_sparse_iUnion_fin {m : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ η' : ℝ, 0 < η' ∧ η' < 1 ∧
      ∀ {𝒮 : Fin (m + 1) → Set (Set ℝ)} {E : Fin (m + 1) → Set ℝ → Set ℝ},
        (∀ i, (𝒮 i).Countable) →
        (∀ i, ∀ I ∈ 𝒮 i, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞) →
        (∀ i, ∀ I ∈ 𝒮 i, MeasurableSet (E i I) ∧ E i I ⊆ I) →
        (∀ i, (𝒮 i).PairwiseDisjoint (E i)) →
        (∀ i, ∀ I ∈ 𝒮 i, ENNReal.ofReal η * volume I ≤ volume (E i I)) →
        ∃ E' : Set ℝ → Set ℝ,
          (∀ I ∈ ⋃ i, 𝒮 i, MeasurableSet (E' I) ∧ E' I ⊆ I) ∧
          (⋃ i, 𝒮 i).PairwiseDisjoint E' ∧
          (∀ I ∈ ⋃ i, 𝒮 i, ENNReal.ofReal η' * volume I ≤ volume (E' I)) := by
  induction m with
  | zero =>
    refine ⟨η, hη₀, hη₁, fun {𝒮 E} _ _ hE_sub hE_disj hE_vol => ?_⟩
    have hU : (⋃ i : Fin 1, 𝒮 i) = 𝒮 0 := by ext I; simp [Fin.exists_fin_succ]
    refine ⟨E 0, ?_, ?_, ?_⟩
    · intro I hI; rw [hU] at hI; exact hE_sub 0 I hI
    · rw [hU]; exact hE_disj 0
    · intro I hI; rw [hU] at hI; exact hE_vol 0 I hI
  | succ m ih =>
    obtain ⟨η₀, hη₀0, hη₀1, hih⟩ := ih
    refine ⟨min η₀ η / 2, by positivity, by linarith [min_le_right η₀ η],
      fun {𝒮 E} h𝒮_cnt h𝒮_int hE_sub hE_disj hE_vol => ?_⟩
    obtain ⟨E₀, hE₀_sub, hE₀_disj, hE₀_vol⟩ := hih
      (fun i => h𝒮_cnt i.castSucc) (fun i => h𝒮_int i.castSucc)
      (fun i => hE_sub i.castSucc) (fun i => hE_disj i.castSucc)
      (fun i => hE_vol i.castSucc)
    have hU_eq : (⋃ i : Fin (m + 2), 𝒮 i) =
        (⋃ i : Fin (m + 1), 𝒮 i.castSucc) ∪ 𝒮 (Fin.last (m + 1)) := by
      ext I
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
    rw [hU_eq]
    exact (exists_sparse_union_intervals hη₀0 hη₀1 hη₀ hη₁
      (countable_iUnion fun i : Fin (m + 1) => h𝒮_cnt i.castSucc)
      (h𝒮_cnt (Fin.last (m + 1)))
      (fun I hI => by
        rw [mem_iUnion] at hI; obtain ⟨(i : Fin (m + 1)), hi⟩ := hI
        exact h𝒮_int i.castSucc I hi)
      (h𝒮_int (Fin.last (m + 1)))
      hE₀_sub (hE_sub (Fin.last (m + 1)))
      hE₀_disj (hE_disj (Fin.last (m + 1)))
      hE₀_vol (hE_vol (Fin.last (m + 1)))).2.2.2.2

/-- **Finite indexed union of `η`-sparse real interval families**: for any nonempty finite index
type `ι` and `0 < η < 1`, there exists `η' ∈ (0, 1)` such that the union `⋃ i : ι, 𝒮 i` of any
`η`-sparse interval families is `η'`-sparse. -/
theorem exists_sparse_iUnion_intervals
    {ι : Type*} [Finite ι] [Nonempty ι] {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ η' : ℝ, 0 < η' ∧ η' < 1 ∧
      ∀ {𝒮 : ι → Set (Set ℝ)} {E : ι → Set ℝ → Set ℝ},
        (∀ i, (𝒮 i).Countable) →
        (∀ i, ∀ I ∈ 𝒮 i, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞) →
        (∀ i, ∀ I ∈ 𝒮 i, MeasurableSet (E i I) ∧ E i I ⊆ I) →
        (∀ i, (𝒮 i).PairwiseDisjoint (E i)) →
        (∀ i, ∀ I ∈ 𝒮 i, ENNReal.ofReal η * volume I ≤ volume (E i I)) →
        ∃ E' : Set ℝ → Set ℝ,
          (∀ I ∈ ⋃ i, 𝒮 i, MeasurableSet (E' I) ∧ E' I ⊆ I) ∧
          (⋃ i, 𝒮 i).PairwiseDisjoint E' ∧
          (∀ I ∈ ⋃ i, 𝒮 i, ENNReal.ofReal η' * volume I ≤ volume (E' I)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases n with
  | zero => exact (e (Classical.arbitrary ι)).elim0
  | succ m =>
    have eFin : Fin (m + 1) ≃ ι := e.symm
    obtain ⟨η', hη'₀, hη'₁, hfin⟩ := exists_sparse_iUnion_fin (m := m) hη₀ hη₁
    refine ⟨η', hη'₀, hη'₁, fun {𝒮 E} hcnt hint hsub hdisj hvol => ?_⟩
    have hU : (⋃ i : ι, 𝒮 i) = ⋃ j : Fin (m + 1), 𝒮 (eFin j) := by
      ext I
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => ⟨eFin.symm i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨eFin j, hj⟩⟩
    rw [hU]
    exact hfin (fun j => hcnt (eFin j)) (fun j => hint (eFin j))
      (fun j => hsub (eFin j)) (fun j => hdisj (eFin j)) (fun j => hvol (eFin j))

end SparseUnion

/-! ### 2. Shifted Dyadic Intervals on `ℝ` -/

section ShiftedDyadicInterval

private lemma measurePreserving_coord1D :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) (volume : Measure (Fin 1 → ℝ)) volume :=
  MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ

/-- Image of the shifted dyadic cube `shiftedDyadicCube ω r.1 r.2` on `Fin 1 → ℝ` under
`MeasurableEquiv.funUnique (Fin 1) ℝ`. -/
@[expose] noncomputable def shiftedDyadicCubeImage (ω : Fin 1 → Fin 3)
    (r : ℤ × (Fin 1 → ℤ)) : Set ℝ :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ) '' shiftedDyadicCube ω r.1 r.2

/-- Definitional unfolding of `MeasureTheory.shiftedDyadicCubeImage`. -/
theorem shiftedDyadicCubeImage_def (ω : Fin 1 → Fin 3) (r : ℤ × (Fin 1 → ℤ)) :
    shiftedDyadicCubeImage ω r =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) '' shiftedDyadicCube ω r.1 r.2 :=
  rfl

/-- Preimage of a shifted dyadic interval under `MeasurableEquiv.funUnique (Fin 1) ℝ`. -/
theorem preimage_shiftedDyadicCubeImage (ω : Fin 1 → Fin 3) (r : ℤ × (Fin 1 → ℤ)) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' shiftedDyadicCubeImage ω r =
      shiftedDyadicCube ω r.1 r.2 := by
  ext z
  let c := MeasurableEquiv.funUnique (Fin 1) ℝ
  change z ∈ c ⁻¹' (c '' shiftedDyadicCube ω r.1 r.2) ↔ _
  exact ⟨fun ⟨y, hy, hyz⟩ => (c.injective hyz) ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩

/-- Membership characterization for `shiftedDyadicCubeImage` via `funUnique.symm`. -/
@[simp]
theorem mem_shiftedDyadicCubeImage_iff (ω : Fin 1 → Fin 3) (r : ℤ × (Fin 1 → ℤ)) (s : ℝ) :
    s ∈ shiftedDyadicCubeImage ω r ↔
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm s ∈ shiftedDyadicCube ω r.1 r.2 := by
  rw [← preimage_shiftedDyadicCubeImage ω r, mem_preimage]
  simp

/-- Explicit half-open interval formula for `shiftedDyadicCubeImage ω r`. -/
theorem shiftedDyadicCubeImage_eq_Ico (ω : Fin 1 → Fin 3) (r : ℤ × (Fin 1 → ℤ)) :
    shiftedDyadicCubeImage ω r =
      Ico (((r.2 0 : ℝ) + (shiftedSign r.1 : ℝ) * ((ω 0).val : ℝ) / 3) * 2 ^ r.1)
        (((r.2 0 : ℝ) + 1 + (shiftedSign r.1 : ℝ) * ((ω 0).val : ℝ) / 3) * 2 ^ r.1) := by
  ext s
  have h2 : (0 : ℝ) < 2 ^ r.1 := zpow_pos two_pos r.1
  rw [mem_shiftedDyadicCubeImage_iff, mem_shiftedDyadicCube, funext_iff]
  simp only [shiftedDyadicIndex_apply, mem_Ico]
  constructor
  · intro hx
    have hx0 := hx 0
    change ⌊s / 2 ^ r.1 - (shiftedSign r.1 : ℝ) * ((ω 0).val : ℝ) / 3⌋ = r.2 0 at hx0
    rw [Int.floor_eq_iff] at hx0
    constructor
    · rw [← le_div_iff₀ h2]; linarith [hx0.1]
    · rw [← div_lt_iff₀ h2]; linarith [hx0.2]
  · intro hs i
    rw [Fin.eq_zero i]
    change ⌊s / 2 ^ r.1 - (shiftedSign r.1 : ℝ) * ((ω 0).val : ℝ) / 3⌋ = r.2 0
    rw [Int.floor_eq_iff, ← le_div_iff₀ h2, ← div_lt_iff₀ h2] at *
    constructor <;> linarith [hs.1, hs.2]

/-- Every `shiftedDyadicCubeImage ω r` is an order-connected measurable set of positive finite
Lebesgue measure. -/
theorem isRealInterval_shiftedDyadicCubeImage (ω : Fin 1 → Fin 3) (r : ℤ × (Fin 1 → ℤ)) :
    (shiftedDyadicCubeImage ω r).OrdConnected ∧ MeasurableSet (shiftedDyadicCubeImage ω r) ∧
      0 < volume (shiftedDyadicCubeImage ω r) ∧ volume (shiftedDyadicCubeImage ω r) < ∞ := by
  have heq := shiftedDyadicCubeImage_eq_Ico ω r
  have hmeas : MeasurableSet (shiftedDyadicCubeImage ω r) := by rw [heq]; exact measurableSet_Ico
  have hvol : volume (shiftedDyadicCube ω r.1 r.2) = volume (shiftedDyadicCubeImage ω r) := by
    rw [← preimage_shiftedDyadicCubeImage ω r]
    exact measurePreserving_coord1D.measure_preimage hmeas.nullMeasurableSet
  have hpos := volume_shiftedDyadicCube_pos ω r.1 r.2
  have hlt : volume (shiftedDyadicCube ω r.1 r.2) < ∞ :=
    (volume_shiftedDyadicCube_ne_top ω r.1 r.2).lt_top
  rw [hvol] at hpos hlt
  refine ⟨?_, hmeas, hpos, hlt⟩
  rw [heq]; exact ordConnected_Ico

/-- Lebesgue volume equality between `shiftedDyadicCubeImage ω r` and `shiftedDyadicCube ω r.1 r.2`.
-/
theorem volume_shiftedDyadicCubeImage (ω : Fin 1 → Fin 3) (r : ℤ × (Fin 1 → ℤ)) :
    volume (shiftedDyadicCubeImage ω r) = volume (shiftedDyadicCube ω r.1 r.2) := by
  rw [← preimage_shiftedDyadicCubeImage ω r]
  exact (measurePreserving_coord1D.measure_preimage
    (isRealInterval_shiftedDyadicCubeImage ω r).2.1.nullMeasurableSet).symm

/-- Injectivity of `r ↦ shiftedDyadicCubeImage ω r`. -/
theorem shiftedDyadicCubeImage_injective (ω : Fin 1 → Fin 3) :
    Function.Injective (shiftedDyadicCubeImage ω) := by
  intro r₁ r₂ heq
  have hQeq : shiftedDyadicCube ω r₁.1 r₁.2 = shiftedDyadicCube ω r₂.1 r₂.2 := by
    rw [← preimage_shiftedDyadicCubeImage ω r₁, ← preimage_shiftedDyadicCubeImage ω r₂, heq]
  have hvol : volume (shiftedDyadicCube ω r₁.1 r₁.2) = volume (shiftedDyadicCube ω r₂.1 r₂.2) :=
    congrArg volume hQeq
  rw [volume_shiftedDyadicCube, volume_shiftedDyadicCube, Fintype.card_fin, pow_one, pow_one]
    at hvol
  have hr1 : r₁.1 = r₂.1 := by
    have heq2 : (2 : ℝ) ^ r₁.1 = (2 : ℝ) ^ r₂.1 :=
      (ENNReal.ofReal_eq_ofReal_iff (zpow_nonneg zero_le_two _)
        (zpow_nonneg zero_le_two _)).mp hvol
    exact zpow_right_injective₀ (by norm_num) (by norm_num) heq2
  obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω r₁.1 r₁.2
  have hx₂ : x ∈ shiftedDyadicCube ω r₂.1 r₂.2 := hQeq ▸ hx
  have hm : r₁.2 = r₂.2 := by
    have h1 := mem_shiftedDyadicCube.mp hx
    have h2 := mem_shiftedDyadicCube.mp hx₂
    rw [hr1] at h1
    exact h1.symm.trans h2
  exact Prod.ext hr1 hm

/-- Integral-average transport between `shiftedDyadicCubeImage ω r` and
`shiftedDyadicCube ω r.1 r.2`. -/
theorem setLAverage_shiftedDyadicCubeImage (u : ℝ → ℝ≥0∞) (ω : Fin 1 → Fin 3)
    (r : ℤ × (Fin 1 → ℤ)) :
    ⨍⁻ y in shiftedDyadicCubeImage ω r, u y ∂volume =
      ⨍⁻ z in shiftedDyadicCube ω r.1 r.2,
        u (MeasurableEquiv.funUnique (Fin 1) ℝ z) ∂volume := by
  let c := MeasurableEquiv.funUnique (Fin 1) ℝ
  rw [setLAverage_eq, setLAverage_eq, volume_shiftedDyadicCubeImage,
    ← measurePreserving_coord1D.setLIntegral_comp_preimage_emb c.measurableEmbedding u _,
    preimage_shiftedDyadicCubeImage]

/-- Sparse-operator inner-product identity between `Fin 1 → ℝ` and `ℝ`. -/
theorem lintegral_sparseOp_mul_eq_tsum_shiftedDyadicCubeImage
    (ω : Fin 1 → Fin 3) (𝒮 : Set (ℤ × (Fin 1 → ℤ)))
    {f_real g_real : ℝ → ℝ≥0∞} (hg_meas : AEMeasurable g_real volume) :
    ∫⁻ z, sparseOp ω 𝒮 (fun y => f_real (MeasurableEquiv.funUnique (Fin 1) ℝ y)) z *
        g_real (MeasurableEquiv.funUnique (Fin 1) ℝ z) =
      ∑' I : ↥(shiftedDyadicCubeImage ω '' 𝒮),
        (⨍⁻ y in I.1, f_real y ∂volume) * (⨍⁻ y in I.1, g_real y ∂volume) * volume I.1 := by
  let c := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hg_pi : AEMeasurable (fun z => g_real (c z)) volume :=
    hg_meas.comp_quasiMeasurePreserving measurePreserving_coord1D.quasiMeasurePreserving
  let F : 𝒮 → (Fin 1 → ℝ) → ℝ≥0∞ := fun r z =>
    (⨍⁻ y in shiftedDyadicCube ω r.1.1 r.1.2, f_real (c y) ∂volume) *
      ((shiftedDyadicCube ω r.1.1 r.1.2).indicator 1 z * g_real (c z))
  have hfun : (fun z => sparseOp ω 𝒮 (fun y => f_real (c y)) z * g_real (c z)) =
      fun z => ∑' r : 𝒮, F r z := by
    ext z
    rw [sparseOp_def, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun r => ?_
    dsimp only [F]; ring
  have hlint : ∫⁻ z, sparseOp ω 𝒮 (fun y => f_real (c y)) z * g_real (c z) =
      ∑' r : 𝒮, ∫⁻ z, F r z := by
    rw [hfun]
    exact lintegral_tsum fun r =>
      aemeasurable_const.mul ((aemeasurable_const.indicator
        (measurableSet_shiftedDyadicCube ω r.1.1 r.1.2)).mul hg_pi)
  have hterm : ∀ r : 𝒮, ∫⁻ z, F r z =
      (⨍⁻ y in shiftedDyadicCubeImage ω r.1, f_real y ∂volume) *
        (⨍⁻ y in shiftedDyadicCubeImage ω r.1, g_real y ∂volume) *
        volume (shiftedDyadicCubeImage ω r.1) := fun r => by
    have hQ_meas := measurableSet_shiftedDyadicCube ω r.1.1 r.1.2
    have hQ_fin := volume_shiftedDyadicCube_ne_top ω r.1.1 r.1.2
    have hind : ∀ z, (shiftedDyadicCube ω r.1.1 r.1.2).indicator 1 z * g_real (c z) =
        (shiftedDyadicCube ω r.1.1 r.1.2).indicator (fun z => g_real (c z)) z := fun z => by
      by_cases hz : z ∈ shiftedDyadicCube ω r.1.1 r.1.2 <;> simp [hz]
    dsimp only [F]
    simp_rw [hind]
    rw [lintegral_const_mul'' _ (hg_pi.indicator hQ_meas), lintegral_indicator hQ_meas,
      ← measure_mul_setLAverage _ hQ_fin, ← setLAverage_shiftedDyadicCubeImage f_real,
      ← setLAverage_shiftedDyadicCubeImage g_real, ← volume_shiftedDyadicCubeImage]
    ring
  rw [hlint]
  simp_rw [hterm]
  let term : Set ℝ → ℝ≥0∞ := fun I =>
    (⨍⁻ y in I, f_real y ∂volume) * (⨍⁻ y in I, g_real y ∂volume) * volume I
  change ∑' r : 𝒮, term (shiftedDyadicCubeImage ω r.1) =
    ∑' I : ↥(shiftedDyadicCubeImage ω '' 𝒮), term I.1
  exact (Equiv.Set.image (shiftedDyadicCubeImage ω) 𝒮
    (shiftedDyadicCubeImage_injective ω)).tsum_eq (fun I => term I.1)

/-- Transport of pairwise disjoint sparse reserve subsets from `shiftedDyadicCube`s on
`Fin 1 → ℝ` to `shiftedDyadicCubeImage`s on `ℝ`. -/
theorem exists_shiftedDyadicCubeImage_sparse_pieces
    (ω : Fin 1 → Fin 3) (𝒮 : Set (ℤ × (Fin 1 → ℤ)))
    {E : ℤ × (Fin 1 → ℤ) → Set (Fin 1 → ℝ)} {M : ℝ} (hM_pos : 0 < M)
    (hE_meas : ∀ r ∈ 𝒮, MeasurableSet (E r))
    (hE_sub : ∀ r ∈ 𝒮, E r ⊆ shiftedDyadicCube ω r.1 r.2)
    (hE_disj : 𝒮.PairwiseDisjoint E)
    (hE_vol : ∀ r ∈ 𝒮, volume (shiftedDyadicCube ω r.1 r.2) ≤ ENNReal.ofReal M * volume (E r)) :
    ∃ E_real : Set ℝ → Set ℝ,
      (∀ I ∈ shiftedDyadicCubeImage ω '' 𝒮, MeasurableSet (E_real I) ∧ E_real I ⊆ I) ∧
      (shiftedDyadicCubeImage ω '' 𝒮).PairwiseDisjoint E_real ∧
      (∀ I ∈ shiftedDyadicCubeImage ω '' 𝒮, ENNReal.ofReal M⁻¹ * volume I ≤ volume (E_real I)) := by
  classical
  let c := MeasurableEquiv.funUnique (Fin 1) ℝ
  let E_real : Set ℝ → Set ℝ := fun I =>
    if h : ∃ r : ℤ × (Fin 1 → ℤ), shiftedDyadicCubeImage ω r = I then
      c '' E (Classical.choose h)
    else ∅
  have hE_at : ∀ r : ℤ × (Fin 1 → ℤ), E_real (shiftedDyadicCubeImage ω r) = c '' E r :=
    fun r => by
      have hex : ∃ r' : ℤ × (Fin 1 → ℤ), shiftedDyadicCubeImage ω r' = shiftedDyadicCubeImage ω r :=
        ⟨r, rfl⟩
      dsimp only [E_real]
      rw [dite_eq_left_of_eq_true (eq_true hex),
        shiftedDyadicCubeImage_injective ω (Classical.choose_spec hex)]
  have hmeas_img : ∀ r ∈ 𝒮, MeasurableSet (c '' E r) := fun r hr => by
    have hpre : c.symm ⁻¹' E r = c '' E r := by
      ext s
      simp only [mem_preimage, mem_image]
      exact ⟨fun hs => ⟨c.symm s, hs, c.apply_symm_apply s⟩,
        fun ⟨z, hz, hzs⟩ => by rw [← hzs, c.symm_apply_apply]; exact hz⟩
    rw [← hpre]
    exact (hE_meas r hr).preimage c.symm.measurable
  refine ⟨E_real, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    rw [hE_at r]
    exact ⟨hmeas_img r hr, image_mono (hE_sub r hr)⟩
  · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hne
    dsimp only [Function.onFun]
    rw [hE_at r₁, hE_at r₂]
    have hrne : r₁ ≠ r₂ := fun heq => hne (congrArg (shiftedDyadicCubeImage ω) heq)
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    exact disjoint_left.mp (hE_disj hr₁ hr₂ hrne) hz₁ ((c.injective heq) ▸ hz₂)
  · rintro _ ⟨r, hr, rfl⟩
    rw [hE_at r, volume_shiftedDyadicCubeImage]
    have hpre : c ⁻¹' (c '' E r) = E r := by
      ext z; exact ⟨fun ⟨y, hy, hyz⟩ => (c.injective hyz) ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
    have hvol_E : volume (c '' E r) = volume (E r) := by
      rw [← measurePreserving_coord1D.measure_preimage (hmeas_img r hr).nullMeasurableSet, hpre]
    rw [hvol_E]
    have hinv_le : ENNReal.ofReal M⁻¹ * ENNReal.ofReal M = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le), inv_mul_cancel₀ hM_pos.ne',
        ENNReal.ofReal_one]
    calc ENNReal.ofReal M⁻¹ * volume (shiftedDyadicCube ω r.1 r.2)
        ≤ ENNReal.ofReal M⁻¹ * (ENNReal.ofReal M * volume (E r)) :=
          mul_le_mul_right (hE_vol r hr) _
      _ = (ENNReal.ofReal M⁻¹ * ENNReal.ofReal M) * volume (E r) := by ring
      _ = volume (E r) := by rw [hinv_le, one_mul]

end ShiftedDyadicInterval

end MeasureTheory
