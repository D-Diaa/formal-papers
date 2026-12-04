module

public import PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Bochner–Schatten Riesz–Thorin Complex Interpolation

This module proves finite-rank density in Schatten classes `S^b` (`1 ≤ b < ∞`), pointwise
log-convexity of Schatten gauges, finite-rank dual attainment, and the **Bochner–Schatten
Riesz–Thorin complex interpolation theorem** (`TauCeti.schatten_bochner_riesz_thorin`) together
with its fixed-`L²` specialization (`TauCeti.schatten_bochner_riesz_thorin_L2`), building on the
analytic families and Hadamard three-lines pairing bound in
`PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily`.

## Main declarations

- `TauCeti.schatten_bochner_riesz_thorin`: the Bochner–Schatten Riesz–Thorin complex interpolation
  theorem for `ℂ`-linear maps from finite-rank integrable simple functions to measurable
  Schatten-valued functions.
- `TauCeti.schatten_bochner_riesz_thorin_L2`: the fixed-`L²` specialization
  (`p₀ = p₁ = q₀ = q₁ = 2`) for interpolating `L²(μ₁; S^{a₀}) ∩ L²(μ₁; S^{a₁}) → L²(μ₂; S^{b₀}) ∩
  L²(μ₂; S^{b₁})`.
-/

public section
noncomputable section

open Complex Filter Finset InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

section SchattenBochnerInterpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma holderConjugate_div_interp {q : ℝ} (hq : 1 < q) :
    (q / (q - 1)).HolderConjugate q := by
  rw [Real.holderConjugate_iff]
  exact ⟨(one_lt_div (sub_pos.2 hq)).2 (by linarith),
    by field_simp [(zero_lt_one.trans hq).ne', (sub_pos.2 hq).ne']; ring⟩

/-- Exact finite-rank dual attainment for `1 < b`. -/
private lemma exists_dual_test_of_hasFiniteRange {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).HasFiniteRange) {b : ℝ} (hb : 1 < b) :
    ∃ (r : ℕ) (u v : Fin r → H) (c : Fin r → ℝ),
      Orthonormal ℂ u ∧ Orthonormal ℂ v ∧ (∀ k, 0 < c k) ∧
      (∑ k : Fin r, ENNReal.ofReal (c k) ^ (b / (b - 1))) ^ (1 / (b / (b - 1))) ≤ 1 ∧
      ∑ k : Fin r, (c k : ℂ) * ⟪u k, A (v k)⟫_ℂ =
        (((OperatorIdealFamily.schatten ℂ b hb.le).gauge A).toReal : ℂ) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  set b' : ℝ := b / (b - 1); have hb'_pos : 0 < b' := div_pos hb_pos (sub_pos.2 hb)
  obtain ⟨r, e, f, s, he, hf, hs, hA_eq⟩ := exists_fin_svd_of_hasFiniteRange hA
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
      ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩,
      ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩, fun k ↦ Fin.elim0 k, ?_, ?_⟩
    · rw [Fin.sum_univ_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hb'_pos)]; exact bot_le
    · have hA0 : A = 0 := by simpa using hA_eq
      rw [hA0, (OperatorIdealFamily.schatten ℂ b hb.le).gauge_zero]; simp
  have hAe (k : Fin r) : A (e k) = (s k : ℂ) • f k := by
    rw [hA_eq, sum_apply, Finset.sum_eq_single k]
    · simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 k]
    · intro j _ hjk; simp [rankOne_apply, he.2 hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hinner (k : Fin r) : ⟪f k, A (e k)⟫_ℂ = (s k : ℂ) := by
    rw [hAe k, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 k]; simp
  set S : ℝ := ∑ k : Fin r, s k ^ b
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hs k) b)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩)
  let c : Fin r → ℝ := fun k ↦ s k ^ (b - 1) / S ^ (1 / b')
  have hc_pos (k : Fin r) : 0 < c k :=
    div_pos (Real.rpow_pos_of_pos (hs k) _) (Real.rpow_pos_of_pos hS_pos _)
  have hc_norm : (∑ k : Fin r, ENNReal.ofReal (c k) ^ b') ^ (1 / b') ≤ 1 := by
    have hsum1 : ∑ k : Fin r, c k ^ b' = 1 := by
      have hterm (k : Fin r) : c k ^ b' = s k ^ b / S := by
        dsimp only [c]
        rw [Real.div_rpow (Real.rpow_nonneg (hs k).le _) (Real.rpow_nonneg hS_pos.le _),
          ← Real.rpow_mul (hs k).le, ← Real.rpow_mul hS_pos.le,
          one_div_mul_cancel hb'_pos.ne', Real.rpow_one,
          show (b - 1) * b' = b by dsimp only [b']; field_simp [(sub_pos.2 hb).ne']]
      calc ∑ k : Fin r, c k ^ b'
          = ∑ k : Fin r, s k ^ b / S := Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = S / S := by rw [← Finset.sum_div]
        _ = 1 := div_self hS_pos.ne'
    have henn : ∑ k : Fin r, ENNReal.ofReal (c k) ^ b' = 1 := by
      calc ∑ k : Fin r, ENNReal.ofReal (c k) ^ b'
          = ∑ k : Fin r, ENNReal.ofReal (c k ^ b') :=
            Finset.sum_congr rfl fun k _ ↦
              ENNReal.ofReal_rpow_of_nonneg (hc_pos k).le hb'_pos.le
        _ = ENNReal.ofReal (∑ k : Fin r, c k ^ b') :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (hc_pos k).le _).symm
        _ = 1 := by rw [hsum1, ENNReal.ofReal_one]
    rw [henn, ENNReal.one_rpow]
  have hgauge : ((OperatorIdealFamily.schatten ℂ b hb.le).gauge A).toReal = S ^ (1 / b) := by
    rw [hA_eq, gauge_schatten_sum_rankOne_orthonormal he hf _ hb.le]
    have hsum_enn : ∑ k : Fin r, ‖(s k : ℂ)‖ₑ ^ b = ENNReal.ofReal S := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (hs k).le _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hs k).le,
          ENNReal.ofReal_rpow_of_nonneg (hs k).le hb_pos.le]
    rw [hsum_enn, ENNReal.ofReal_rpow_of_nonneg hS_pos.le (one_div_nonneg.2 hb_pos.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hS_pos.le _)]
  refine ⟨r, f, e, c, hf, he, hc_pos, hc_norm, ?_⟩
  simp_rw [hinner, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hgauge]; congr 1
  have hterm (k : Fin r) : c k * s k = s k ^ b / S ^ (1 / b') := by
    dsimp only [c]; rw [div_mul_eq_mul_div, ← Real.rpow_add_one (hs k).ne', sub_add_cancel]
  calc ∑ k : Fin r, c k * s k
      = S / S ^ (1 / b') := by rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div]
    _ = S ^ (1 : ℝ) / S ^ (1 / b') := by rw [Real.rpow_one]
    _ = S ^ (1 - 1 / b') := (Real.rpow_sub hS_pos 1 (1 / b')).symm
    _ = S ^ (1 / b) := by
      congr 1; dsimp only [b']; field_simp [hb_pos.ne', (sub_pos.2 hb).ne']; ring

/-- Pointwise Schatten log-convexity: if `1 / b = (1 - θ) / b₀ + θ / b₁` with `θ ∈ (0, 1)`,
then `gauge_b A ≤ (gauge_{b₀} A)^(1 - θ) * (gauge_{b₁} A)^θ`. -/
private lemma gauge_schatten_le_rpow_mul_rpow (A : H →L[ℂ] H)
    {b₀ b₁ b θ : ℝ} (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁) (hb : 1 ≤ b)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hbeq : 1 / b = (1 - θ) / b₀ + θ / b₁) :
    (OperatorIdealFamily.schatten ℂ b hb).gauge A ≤
      (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge A ^ (1 - θ) *
        (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge A ^ θ := by
  have hb₀_pos : 0 < b₀ := zero_lt_one.trans_le hb₀
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans_le hb₁
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  set r₀ : ℝ := b₀ / ((1 - θ) * b); set r₁ : ℝ := b₁ / (θ * b)
  have hr₀_pos : 0 < r₀ := div_pos hb₀_pos (mul_pos (sub_pos.2 hθ.2) hb_pos)
  have hr₁_pos : 0 < r₁ := div_pos hb₁_pos (mul_pos hθ.1 hb_pos)
  have hinv_sum : r₀⁻¹ + r₁⁻¹ = 1 := by
    have h1 := congrArg (· * b) hbeq; rw [one_div_mul_cancel hb_pos.ne'] at h1
    simpa [r₀, r₁] using (show (1 - θ) * b / b₀ + θ * b / b₁ = 1 by
      linarith [show ((1 - θ) / b₀ + θ / b₁) * b = (1 - θ) * b / b₀ + θ * b / b₁ by ring])
  have hr₀_gt1 : 1 < r₀ := by
    have : r₀⁻¹ < 1 := by linarith [inv_pos.2 hr₁_pos]
    exact (one_lt_inv₀ (inv_pos.2 hr₀_pos)).2 this |> fun h ↦ by simpa using h
  have hconj : r₀.HolderConjugate r₁ := (Real.holderConjugate_iff).2 ⟨hr₀_gt1, hinv_sum⟩
  rw [OperatorIdealFamily.gauge_schatten, OperatorIdealFamily.gauge_schatten,
    OperatorIdealFamily.gauge_schatten]
  have htsum : ∑' n : ℕ, (A.singularValue n : ℝ≥0∞) ^ b ≤
      (∑' n : ℕ, (A.singularValue n : ℝ≥0∞) ^ b₀) ^ (1 / r₀) *
        (∑' n : ℕ, (A.singularValue n : ℝ≥0∞) ^ b₁) ^ (1 / r₁) := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    have hsplit (n : ℕ) : (A.singularValue n : ℝ≥0∞) ^ b =
        (A.singularValue n : ℝ≥0∞) ^ ((1 - θ) * b) * (A.singularValue n : ℝ≥0∞) ^ (θ * b) := by
      rw [← ENNReal.rpow_add_of_nonneg ((1 - θ) * b) (θ * b)
        (mul_nonneg (sub_nonneg.2 hθ.2.le) hb_pos.le)
        (mul_nonneg hθ.1.le hb_pos.le)]; congr 1; ring
    simp_rw [hsplit]
    refine (ENNReal.inner_le_Lp_mul_Lq s _ _ hconj).trans ?_
    gcongr
    · refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le (_root_.sum_le_tsum s)
      rw [← ENNReal.rpow_mul, show (1 - θ) * b * r₀ = b₀ by
        dsimp only [r₀]; field_simp [(sub_pos.2 hθ.2).ne', hb_pos.ne']]
    · refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le (_root_.sum_le_tsum s)
      rw [← ENNReal.rpow_mul, show θ * b * r₁ = b₁ by
        dsimp only [r₁]; field_simp [hθ.1.ne', hb_pos.ne']]
  refine (ENNReal.rpow_le_rpow htsum (one_div_nonneg.2 hb_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hb_pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 1 <;> congr 1
  · dsimp only [r₀]; field_simp [hb₀_pos.ne', (sub_pos.2 hθ.2).ne', hb_pos.ne']
  · dsimp only [r₁]; field_simp [hb₁_pos.ne', hθ.1.ne', hb_pos.ne']

/-- Finite-rank density in the Schatten `b`-class: every operator with finite `S^b` gauge can be
approximated arbitrarily closely in `S^b` by a finite-rank operator. -/
private lemma exists_hasFiniteRange_gauge_schatten_sub_lt {A : H →L[ℂ] H} {b : ℝ} (hb : 1 ≤ b)
    (hA : (OperatorIdealFamily.schatten ℂ b hb).gauge A < ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : H →L[ℂ] H, (R : H →ₗ[ℂ] H).HasFiniteRange ∧
      (OperatorIdealFamily.schatten ℂ b hb).gauge (A - R) < δ := by
  classical
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  rw [OperatorIdealFamily.gauge_schatten] at hA
  have hsum_lt : ∑' n : ℕ, (A.singularValue n : ℝ≥0∞) ^ b < ∞ := by
    by_contra htop; simp only [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hb_pos)] at hA; exact lt_irrefl ∞ hA
  have hsumm : Summable fun n : ℕ ↦ (A.singularValue n : ℝ) ^ b := by
    have hnn : Summable fun n : ℕ ↦ (A.singularValue n : ℝ≥0) ^ b :=
      ENNReal.tsum_coe_ne_top_iff_summable.1
        (by simpa [ENNReal.coe_rpow_of_nonneg _ hb_pos.le] using hsum_lt.ne)
    exact (NNReal.summable_coe.2 hnn).congr fun n ↦ by simp [NNReal.coe_rpow]
  have htend0 : Tendsto (fun n : ℕ ↦ (A.singularValue n : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (one_div_nonneg.2 hb_pos.le)).continuousAt.tendsto.comp
      hsumm.tendsto_atTop_zero
    rw [Real.zero_rpow (one_div_pos.2 hb_pos).ne'] at h1
    exact h1.congr fun n ↦ by
      simp only [Function.comp_apply, ← Real.rpow_mul (NNReal.coe_nonneg _),
        mul_one_div_cancel hb_pos.ne', Real.rpow_one]
  have hcomp : IsCompactOperator A :=
    ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue.2 <| by
      simpa [← NNReal.tendsto_coe] using htend0
  obtain ⟨s, b_basis, -, hpair⟩ := hcomp.exists_hilbertBasis_pairwise_inner_eq_zero
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, (A.singularValue (n + N) : ℝ≥0∞) ^ b)
      atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add _ hsum_lt.ne
  have hδb_pos : 0 < δ ^ b := ENNReal.rpow_pos_of_nonneg hδ hb_pos.le
  obtain ⟨N, hN⟩ := (htail_zero.eventually (Iio_mem_nhds hδb_pos)).exists
  have hbdd : BddAbove (Set.range fun i : s ↦ ‖A (b_basis i)‖) := ⟨‖A‖, by
    rintro _ ⟨i, rfl⟩; simpa [b_basis.orthonormal.1 i] using A.le_opNorm (b_basis i)⟩
  have hsing (n : ℕ) : (A.singularValue n : ℝ) =
      decreasingRearrangement (fun i : s ↦ ‖A (b_basis i)‖) n :=
    b_basis.singularValue_eq_decreasingRearrangement hpair n
  let F_gt : Finset s := (finite_setOf_decreasingRearrangement_lt hbdd N).toFinset
  have hFgt_card : F_gt.card ≤ N :=
    card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by simpa [F_gt] using hi
  have hF_exists : ∃ F : Finset s,
      ∀ n : ℕ, decreasingRearrangement (fun i : s ↦ if i ∈ F then 0 else ‖A (b_basis i)‖) n ≤
        (A.singularValue (n + N) : ℝ) := by
    by_cases hN0 : (A.singularValue N : ℝ) = 0
    · refine ⟨F_gt, fun n ↦ ?_⟩
      have hzero (i : s) : (if i ∈ F_gt then 0 else ‖A (b_basis i)‖) = 0 := by
        by_cases hi : i ∈ F_gt
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          have hnot :
              ¬ decreasingRearrangement (fun i : s ↦ ‖A (b_basis i)‖) N < ‖A (b_basis i)‖ := by
            simpa [F_gt] using hi
          exact le_antisymm (hN0 ▸ hsing N ▸ not_lt.1 hnot) (norm_nonneg _)
      simp_rw [hzero]
      exact (decreasingRearrangement_zero (ι := s) n).le.trans (NNReal.coe_nonneg _)
    · have hNpos : 0 < (A.singularValue N : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hN0)
      have hge_fin : {i : s | (A.singularValue N : ℝ) ≤ ‖A (b_basis i)‖}.Finite := by
        have hev := (b_basis.orthonormal.tendsto_norm_apply_cofinite hcomp).eventually
          (Iio_mem_nhds hNpos)
        rw [Filter.Eventually, mem_cofinite] at hev
        exact hev.subset fun i hi ↦ by simpa [not_lt] using hi
      have hcard_ge : N ≤ hge_fin.toFinset.card := by
        by_contra hlt; push Not at hlt
        have hhalf_fin : {i : s | (A.singularValue N : ℝ) / 2 ≤ ‖A (b_basis i)‖}.Finite := by
          have hev := (b_basis.orthonormal.tendsto_norm_apply_cofinite hcomp).eventually
            (Iio_mem_nhds (half_pos hNpos))
          rw [Filter.Eventually, mem_cofinite] at hev
          exact hev.subset fun i hi ↦ by simpa [not_lt] using hi
        let S_lt : Finset s :=
          hhalf_fin.toFinset.filter fun i ↦ ‖A (b_basis i)‖ < (A.singularValue N : ℝ)
        let m : ℝ :=
          if hne : S_lt.Nonempty then
            max ((A.singularValue N : ℝ) / 2) (S_lt.sup' hne fun i ↦ ‖A (b_basis i)‖)
          else (A.singularValue N : ℝ) / 2
        have hm_nonneg : 0 ≤ m := by
          dsimp only [m]; split_ifs
          · exact le_trans (by positivity) (le_max_left _ _)
          · positivity
        have hm_lt : m < (A.singularValue N : ℝ) := by
          dsimp only [m]; split_ifs with hne
          · exact max_lt (by linarith)
              ((Finset.sup'_lt_iff hne).2 fun i hi ↦ (Finset.mem_filter.1 hi).2)
          · linarith
        have hle := decreasingRearrangement_le_of_card_le (r := fun i : s ↦ ‖A (b_basis i)‖)
          (a := m) hm_nonneg (s := hge_fin.toFinset) (n := N) hlt.le fun i hi ↦ by
            have hlt_i : ‖A (b_basis i)‖ < (A.singularValue N : ℝ) := by
              simpa [not_le] using hi
            by_cases hh : (A.singularValue N : ℝ) / 2 ≤ ‖A (b_basis i)‖
            · have hiS : i ∈ S_lt := Finset.mem_filter.2 ⟨hhalf_fin.mem_toFinset.2 hh, hlt_i⟩
              have hne : S_lt.Nonempty := ⟨i, hiS⟩
              simp only [m, dite_eq_left hne]
              exact le_trans (Finset.le_sup' (fun j ↦ ‖A (b_basis j)‖) hiS) (le_max_right _ _)
            · have hle_half : ‖A (b_basis i)‖ ≤ (A.singularValue N : ℝ) / 2 := le_of_not_ge hh
              dsimp only [m]; split_ifs
              · exact hle_half.trans (le_max_left _ _)
              · exact hle_half
        rw [← hsing N] at hle; linarith
      have hsub_gt : F_gt ⊆ hge_fin.toFinset := fun i hi ↦ by
        simp only [F_gt, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hsing N] at hi ⊢; exact hi.le
      have hdiff_le : N - F_gt.card ≤ (hge_fin.toFinset \ F_gt).card := by
        rw [Finset.card_sdiff_of_subset hsub_gt]; omega
      obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hdiff_le
      let F : Finset s := F_gt ∪ E
      have hFgt_sub : F_gt ⊆ F := Finset.subset_union_left
      have hF_sub : F ⊆ hge_fin.toFinset :=
        Finset.union_subset hsub_gt (hE_sub.trans Finset.sdiff_subset)
      have hF_card : F.card = N := by
        have hdisjE : Disjoint F_gt E :=
          Finset.disjoint_left.2 fun i hiF hiE ↦ (Finset.mem_sdiff.1 (hE_sub hiE)).2 hiF
        rw [Finset.card_union_of_disjoint hdisjE, hE_card]; omega
      refine ⟨F, fun n ↦ ?_⟩
      let r_tail : s → ℝ := fun i ↦ if i ∈ F then 0 else ‖A (b_basis i)‖
      have hbdd_t : BddAbove (Set.range r_tail) := ⟨‖A‖, by
        rintro _ ⟨i, rfl⟩; dsimp only [r_tail]; split_ifs
        · exact norm_nonneg A
        · simpa [b_basis.orthonormal.1 i] using A.le_opNorm (b_basis i)⟩
      rw [hsing (n + N)]; refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      rcases lt_or_ge a 0 with ha0 | ha0
      · exact ha0.le.trans (decreasingRearrangement_nonneg (n + N))
      · obtain ⟨t, ht_card, hta⟩ := (lt_decreasingRearrangement_iff hbdd_t ha0 n).1 ha
        have hdisj : Disjoint t F := Finset.disjoint_left.2 fun i hit hiF ↦ by
          have := hta i hit; simp [r_tail, hiF] at this; linarith
        have ha_lt_N : a < (A.singularValue N : ℝ) := by
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
          have hi₀_notF : i₀ ∉ F := Finset.disjoint_left.1 hdisj hi₀
          have h1 := hta i₀ hi₀; simp only [r_tail, hi₀_notF, ↓reduceIte] at h1
          have hnot :
              ¬ decreasingRearrangement (fun i : s ↦ ‖A (b_basis i)‖) N < ‖A (b_basis i₀)‖ := by
            simpa [F_gt] using fun h ↦ hi₀_notF (hFgt_sub h)
          exact h1.trans_le (hsing N ▸ not_lt.1 hnot)
        refine le_decreasingRearrangement hbdd (s := t ∪ F) ?_ fun i hi ↦ ?_
        · rw [Finset.card_union_of_disjoint hdisj, hF_card]; omega
        · rcases Finset.mem_union.1 hi with hit | hiF
          · have hi_notF : i ∉ F := Finset.disjoint_left.1 hdisj hit
            have := hta i hit; simp only [r_tail, hi_notF, ↓reduceIte] at this; exact this.le
          · have := hF_sub hiF; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
            exact ha_lt_N.le.trans this
  obtain ⟨F, htail_sv⟩ := hF_exists
  let R : H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (A (b_basis i)) (b_basis i)
  have hR_fin : (R : H →ₗ[ℂ] H).HasFiniteRange := by
    have : (R : H →ₗ[ℂ] H) =
        ∑ i ∈ F, ((rankOne ℂ (A (b_basis i)) (b_basis i) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      ext x; simp [R]
    rw [this]; exact Finset.sum_induction _ (fun f : H →ₗ[ℂ] H ↦ f.HasFiniteRange)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) (by simp) fun i _ ↦
        hasFiniteRange_rankOne (A (b_basis i)) (b_basis i)
  have hsub_apply (i : s) : (A - R) (b_basis i) = if i ∈ F then 0 else A (b_basis i) := by
    rw [sub_apply, sum_apply]
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp [rankOne_apply, inner_self_eq_norm_sq_to_K, b_basis.orthonormal.1 i]
      · intro j _ hji; simp [rankOne_apply, b_basis.orthonormal.2 hji]
      · intro hnot; exact (hnot hi).elim
    · rw [ite_eq_right hi, Finset.sum_eq_zero fun j hj ↦ by
        simp [rankOne_apply, b_basis.orthonormal.2 (show j ≠ i from fun h ↦ hi (h ▸ hj))], sub_zero]
  have hpair_sub : Pairwise fun i j : s ↦ ⟪(A - R) (b_basis i), (A - R) (b_basis j)⟫_ℂ = 0 := by
    intro i j hij; rw [hsub_apply i, hsub_apply j]; split_ifs <;> simp [hpair hij]
  have hsv_sub (n : ℕ) : ((A - R).singularValue n : ℝ) ≤ (A.singularValue (n + N) : ℝ) := by
    rw [b_basis.singularValue_eq_decreasingRearrangement hpair_sub n]
    have hnorm_eq : (fun i : s ↦ ‖(A - R) (b_basis i)‖) =
        fun i : s ↦ if i ∈ F then 0 else ‖A (b_basis i)‖ := by
      ext i; rw [hsub_apply i]; split_ifs <;> simp
    rw [hnorm_eq]; exact htail_sv n
  refine ⟨R, hR_fin, ?_⟩
  rw [OperatorIdealFamily.gauge_schatten]
  have htsum_lt : ∑' n : ℕ, ((A - R).singularValue n : ℝ≥0∞) ^ b < δ ^ b :=
    (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow
      (ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (hsv_sub n))) hb_pos.le).trans_lt hN
  calc (∑' n : ℕ, ((A - R).singularValue n : ℝ≥0∞) ^ b) ^ (1 / b)
      < (δ ^ b) ^ (1 / b) := ENNReal.rpow_lt_rpow htsum_lt (one_div_pos.2 hb_pos)
    _ = δ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hb_pos.ne', ENNReal.rpow_one]

/-- **Bochner–Schatten Riesz–Thorin complex interpolation theorem.** Let `(M₁, μ₁)` and `(M₂, μ₂)`
be measure spaces, `H` a complex Hilbert space, `1 ≤ p₀, p₁, q₀, q₁, a₀, a₁, b₀, b₁ < ∞`, and
`θ ∈ [0, 1]` with `1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`,
`1 / a = (1 - θ) / a₀ + θ / a₁`, `1 / b = (1 - θ) / b₀ + θ / b₁` (with `1 < q` and `1 < b` for
interior `θ ∈ (0, 1)`). Suppose `T` is a `ℂ`-linear map on finite-rank integrable simple functions
`f : M₁ →ₛ (H →L[ℂ] H)` into `M₂ → (H →L[ℂ] H)` whose images are strongly measurable in the target
Schatten carrier `S^b` and satisfy the endpoint `L^{p₀}(μ₁; S^{a₀}) → L^{q₀}(μ₂; S^{b₀})` and
`L^{p₁}(μ₁; S^{a₁}) → L^{q₁}(μ₂; S^{b₁})` bounds with constants `C₀, C₁ ≥ 0`. Then for every
finite-rank integrable simple function `f`,
`(∫⁻ y, ‖T f y‖_{S^b}^q ∂μ₂)^(1/q) ≤ C₀^(1-θ) * C₁^θ * (∫⁻ x, ‖f x‖_{S^a}^p ∂μ₁)^(1/p)`. -/
theorem schatten_bochner_riesz_thorin {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    {μ₁ : Measure M₁} {μ₂ : Measure M₂}
    {p₀ p₁ q₀ q₁ a₀ a₁ b₀ b₁ p q a b θ C₀ C₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hq_gt : θ ∈ Ioo (0 : ℝ) 1 → 1 < q) (hb_gt : θ ∈ Ioo (0 : ℝ) 1 → 1 < b)
    (hpeq : 1 / p = (1 - θ) / p₀ + θ / p₁) (hqeq : 1 / q = (1 - θ) / q₀ + θ / q₁)
    (haeq : 1 / a = (1 - θ) / a₀ + θ / a₁) (hbeq : 1 / b = (1 - θ) / b₀ + θ / b₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (T : finiteRankSimpleFuncs μ₁ H →ₗ[ℂ] (M₂ → (H →L[ℂ] H)))
    (hT_meas : ∀ g : finiteRankSimpleFuncs μ₁ H,
      ∃ G : M₂ → ((OperatorIdealFamily.schatten ℂ b hb).operatorGauge H H).Carrier,
        AEStronglyMeasurable G μ₂ ∧ ∀ᵐ y ∂μ₂, (G y).toContinuousLinearMap = T g y)
    (hT₀ : ∀ g : finiteRankSimpleFuncs μ₁ H,
      (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T g y) ^ q₀ ∂μ₂) ^ (1 / q₀) ≤
        ENNReal.ofReal C₀ *
          (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge (g.1 x) ^ p₀ ∂μ₁) ^ (1 / p₀))
    (hT₁ : ∀ g : finiteRankSimpleFuncs μ₁ H,
      (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T g y) ^ q₁ ∂μ₂) ^ (1 / q₁) ≤
        ENNReal.ofReal C₁ *
          (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₁ ha₁).gauge (g.1 x) ^ p₁ ∂μ₁) ^ (1 / p₁))
    (f : finiteRankSimpleFuncs μ₁ H) :
    (∫⁻ y, (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) ^ q ∂μ₂) ^ (1 / q) ≤
      ENNReal.ofReal (C₀ ^ (1 - θ) * C₁ ^ θ) *
        (∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.1 x) ^ p ∂μ₁) ^ (1 / p) := by
  classical
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · have hpe : p = p₀ := inv_injective (by simpa [one_div] using hpeq)
    have hqe : q = q₀ := inv_injective (by simpa [one_div] using hqeq)
    have hae : a = a₀ := inv_injective (by simpa [one_div] using haeq)
    have hbe : b = b₀ := inv_injective (by simpa [one_div] using hbeq)
    subst hpe hqe hae hbe; simpa using hT₀ f
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt1
  · have hpe : p = p₁ := inv_injective (by simpa [one_div] using hpeq)
    have hqe : q = q₁ := inv_injective (by simpa [one_div] using hqeq)
    have hae : a = a₁ := inv_injective (by simpa [one_div] using haeq)
    have hbe : b = b₁ := inv_injective (by simpa [one_div] using hbeq)
    subst hpe hqe hae hbe; simpa using hT₁ f
  have hθ_oo : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ_pos, hθ_lt1⟩
  have hq1 : 1 < q := hq_gt hθ_oo; have hb1 : 1 < b := hb_gt hθ_oo
  have hq_pos : 0 < q := zero_lt_one.trans hq1; have hb_pos : 0 < b := zero_lt_one.trans hb1
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans_le hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  set q' : ℝ := q / (q - 1); set b' : ℝ := b / (b - 1)
  have hq'_pos : 0 < q' := div_pos hq_pos (sub_pos.2 hq1)
  have hb'_pos : 0 < b' := div_pos hb_pos (sub_pos.2 hb1)
  let γb := (OperatorIdealFamily.schatten ℂ b hb).operatorGauge H H
  have hT_inner_meas (g : finiteRankSimpleFuncs μ₁ H) (u v : H) :
      AEStronglyMeasurable (fun y ↦ ⟪u, T g y v⟫_ℂ) μ₂ := by
    obtain ⟨G, hGm, hGae⟩ := hT_meas g
    have hcont : Continuous fun X : γb.Carrier ↦
        ⟪u, (OperatorGauge.Carrier.toContinuousLinearMapL γb X) v⟫_ℂ :=
      continuous_const.inner (((ContinuousLinearMap.apply ℂ H v).continuous).comp
        (OperatorGauge.Carrier.toContinuousLinearMapL γb).continuous)
    exact (hcont.comp_aestronglyMeasurable hGm).congr (hGae.mono fun y hy ↦ by
      simp [OperatorGauge.Carrier.toContinuousLinearMapL_apply, hy])
  obtain ⟨G, hG_meas, hG_ae⟩ := hT_meas f
  have hG_enorm_ae : (fun y ↦ ‖G y‖ₑ) =ᵐ[μ₂]
      fun y ↦ (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) :=
    hG_ae.mono fun y hy ↦ by
      dsimp only
      rw [OperatorGauge.Carrier.enorm_eq_gauge, OperatorIdealFamily.operatorGauge_apply, hy]
  have hG_clm_meas : AEStronglyMeasurable (T f) μ₂ :=
    ((OperatorGauge.Carrier.toContinuousLinearMapL γb).continuous.comp_aestronglyMeasurable
      hG_meas).congr (hG_ae.mono fun y hy ↦ by
        simp [OperatorGauge.Carrier.toContinuousLinearMapL_apply, hy])
  have hgauge_aemeas (b_e : ℝ) (hb_e : 1 ≤ b_e) :
      AEMeasurable (fun y ↦ (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (T f y)) μ₂ := by
    simp_rw [OperatorIdealFamily.gauge_schatten]
    refine (AEMeasurable.tsum fun n ↦ ?_).pow_const (1 / b_e)
    exact ((ENNReal.continuous_coe.comp
      (ContinuousLinearMap.continuous_singularValue n)).comp_aestronglyMeasurable
      hG_clm_meas).aemeasurable.pow_const b_e
  have hfin_in (p_e a_e : ℝ) (hp_e : 1 ≤ p_e) (ha_e : 1 ≤ a_e) :
      (∫⁻ x, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge (f.1 x) ^ p_e ∂μ₁) ^ (1 / p_e) <
        ∞ := by
    have hp_e_pos : 0 < p_e := zero_lt_one.trans_le hp_e
    have ha_e_pos : 0 < a_e := zero_lt_one.trans_le ha_e
    have hf_mem := (mem_finiteRankSimpleFuncs_iff μ₁).1 f.2
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_e_pos.le) ?_
    have hval_lt (A : H →L[ℂ] H) (hA : A ∈ f.1.range) :
        (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge A < ∞ := by
      obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hA
      obtain ⟨rA, bA, uA, sA, hbA, huA, _, hAeq⟩ := exists_fin_svd_of_hasFiniteRange (hf_mem.2 x)
      rw [hAeq, gauge_schatten_sum_rankOne_orthonormal hbA huA _ ha_e]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ha_e_pos.le)
        (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.rpow_lt_top_of_nonneg ha_e_pos.le eNorm_ne_top).ne
    have hpw (x : M₁) :
        (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge (f.1 x) ^ p_e =
          ∑ A ∈ f.1.range.filter (· ≠ 0), (f.1 ⁻¹' {A}).indicator
            (fun _ ↦ (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge A ^ p_e) x := by
      by_cases h0 : f.1 x = 0
      · rw [h0, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge_zero,
          ENNReal.zero_rpow_of_pos hp_e_pos]
        symm; exact Finset.sum_eq_zero fun A hA ↦
          Set.indicator_of_notMem (show x ∉ f.1 ⁻¹' {A} from fun h ↦
            (Finset.mem_filter.1 hA).2 (by have : f.1 x = A := h; rw [← this, h0])) _
      · rw [Finset.sum_eq_single (f.1 x)]
        · rw [Set.indicator_of_mem (show x ∈ f.1 ⁻¹' {f.1 x} from rfl)]
        · intro A _ hAne
          exact Set.indicator_of_notMem (show x ∉ f.1 ⁻¹' {A} from fun h ↦ hAne h.symm) _
        · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨f.1.mem_range_self x, h0⟩)).elim
    simp_rw [hpw]
    rw [lintegral_finsetSum _ fun A _ ↦ measurable_const.indicator (f.1.measurableSet_fiber A)]
    exact (ENNReal.sum_lt_top.2 fun A hA ↦ by
      rw [lintegral_indicator_const (f.1.measurableSet_fiber A)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_e_pos.le
        (hval_lt A (Finset.mem_filter.1 hA).1).ne)
        (hf_mem.1.meas_preimage_singleton_ne_zero (Finset.mem_filter.1 hA).2)).ne
  have hG_memLp : MemLp G (ENNReal.ofReal q) μ₂ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top hG_meas, ENNReal.toReal_ofReal hq_pos.le]
    have hq_congr : ∫⁻ y, ‖G y‖ₑ ^ q ∂μ₂ =
        ∫⁻ y, (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) ^ q ∂μ₂ :=
      lintegral_congr_ae (hG_enorm_ae.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    rw [hq_congr]
    set s₀ : ℝ := q₀ / ((1 - θ) * q); set s₁ : ℝ := q₁ / (θ * q)
    have hs₀_pos : 0 < s₀ := div_pos hq₀_pos (mul_pos (sub_pos.2 hθ_lt1) hq_pos)
    have hs₁_pos : 0 < s₁ := div_pos hq₁_pos (mul_pos hθ_pos hq_pos)
    have hsinv : s₀⁻¹ + s₁⁻¹ = 1 := by
      have h1 := congrArg (· * q) hqeq; rw [one_div_mul_cancel hq_pos.ne'] at h1
      simpa [s₀, s₁] using (show (1 - θ) * q / q₀ + θ * q / q₁ = 1 by
        linarith [show ((1 - θ) / q₀ + θ / q₁) * q = (1 - θ) * q / q₀ + θ * q / q₁ by ring])
    have hs₀_gt1 : 1 < s₀ := by
      have : s₀⁻¹ < 1 := by linarith [inv_pos.2 hs₁_pos]
      exact (one_lt_inv₀ (inv_pos.2 hs₀_pos)).2 this |> fun h ↦ by simpa using h
    have hsconj : s₀.HolderConjugate s₁ := (Real.holderConjugate_iff).2 ⟨hs₀_gt1, hsinv⟩
    have hB0_lt :=
      (hT₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin_in p₀ a₀ hp₀ ha₀))
    have hB1_lt :=
      (hT₁ f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin_in p₁ a₁ hp₁ ha₁))
    have hI0_lt : ∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T f y) ^ q₀ ∂μ₂ < ∞ := by
      by_contra htop; simp only [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hq₀_pos)] at hB0_lt; exact lt_irrefl ∞ hB0_lt
    have hI1_lt : ∫⁻ y, (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T f y) ^ q₁ ∂μ₂ < ∞ := by
      by_contra htop; simp only [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hq₁_pos)] at hB1_lt; exact lt_irrefl ∞ hB1_lt
    have hholder : ∫⁻ y, (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) ^ q ∂μ₂ ≤
        (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T f y) ^ q₀ ∂μ₂) ^ (1 / s₀) *
          (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T f y) ^ q₁ ∂μ₂) ^ (1 / s₁) := by
      calc ∫⁻ y, (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) ^ q ∂μ₂
          ≤ ∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T f y) ^ ((1 - θ) * q) *
              (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T f y) ^ (θ * q) ∂μ₂ :=
            lintegral_mono fun y ↦ by
              refine (ENNReal.rpow_le_rpow
                (gauge_schatten_le_rpow_mul_rpow (T f y) hb₀ hb₁ hb hθ_oo hbeq)
                hq_pos.le).trans_eq ?_
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        _ ≤ (∫⁻ y,
              ((OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T f y) ^ ((1 - θ) * q)) ^ s₀ ∂μ₂) ^
              (1 / s₀) *
            (∫⁻ y, ((OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T f y) ^ (θ * q)) ^ s₁ ∂μ₂) ^
              (1 / s₁) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ₂ hsconj
              ((hgauge_aemeas b₀ hb₀).pow_const _) ((hgauge_aemeas b₁ hb₁).pow_const _)
        _ = _ := by
            congr 1 <;> congr 1 <;> refine lintegral_congr fun y ↦ ?_
            · rw [← ENNReal.rpow_mul, show (1 - θ) * q * s₀ = q₀ by
                dsimp only [s₀]; field_simp [(sub_pos.2 hθ_lt1).ne', hq_pos.ne']]
            · rw [← ENNReal.rpow_mul, show θ * q * s₁ = q₁ by
                dsimp only [s₁]; field_simp [hθ_pos.ne', hq_pos.ne']]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq_pos.le)
      (hholder.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hs₀_pos.le) hI0_lt.ne)
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hs₁_pos.le) hI1_lt.ne))).ne
  set RHS : ℝ≥0∞ := ENNReal.ofReal (C₀ ^ (1 - θ) * C₁ ^ θ) *
    (∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.1 x) ^ p ∂μ₁) ^ (1 / p)
  have hLHS_eq : (∫⁻ y, (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) ^ q ∂μ₂) ^ (1 / q) =
      eLpNorm G (ENNReal.ofReal q) μ₂ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top hG_meas, ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    exact lintegral_congr_ae (hG_enorm_ae.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  rw [hLHS_eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε4_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 4 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
  obtain ⟨g₁, hg₁_err, hg₁_mem⟩ :=
    hG_memLp.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top hε4_pos.ne'
  have hg₁_finSupp : g₁.FinMeasSupp μ₂ := by
    rw [SimpleFunc.finMeasSupp_iff_support]
    have hlt := hg₁_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top g₁.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le] at hlt
    have hsum_lt : ∫⁻ y, ‖g₁ y‖ₑ ^ q ∂μ₂ < ∞ := by
      by_contra htop; simp only [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hq_pos)] at hlt; exact lt_irrefl ∞ hlt
    have hsub : Function.support g₁ ⊆ ⋃ X ∈ g₁.range.filter (· ≠ 0), g₁ ⁻¹' {X} := fun y hy ↦
      Set.mem_biUnion (Finset.mem_filter.2 ⟨g₁.mem_range_self y, hy⟩) rfl
    refine lt_of_le_of_lt (measure_mono hsub) ((measure_biUnion_finset_le _ _).trans_lt ?_)
    refine ENNReal.sum_lt_top.2 fun X hX ↦ ?_
    have hXne : X ≠ 0 := (Finset.mem_filter.1 hX).2
    have hXpos : 0 < ‖X‖ₑ ^ q := ENNReal.rpow_pos (eNorm_pos.2 hXne) eNorm_ne_top
    have hle : ‖X‖ₑ ^ q * μ₂ (g₁ ⁻¹' {X}) ≤ ∫⁻ y, ‖g₁ y‖ₑ ^ q ∂μ₂ := by
      rw [← lintegral_indicator_const (g₁.measurableSet_fiber X)]
      exact lintegral_mono fun y ↦ by
        by_cases hy : y ∈ g₁ ⁻¹' {X}
        · have heq : g₁ y = X := hy; rw [Set.indicator_of_mem hy, heq]
        · rw [Set.indicator_of_notMem hy]; exact bot_le
    have hm_lt : ‖X‖ₑ ^ q * μ₂ (g₁ ⁻¹' {X}) < ∞ := hle.trans_lt hsum_lt
    by_contra htop; simp only [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hXpos.ne'] at hm_lt; exact lt_irrefl ∞ hm_lt
  let S₁ : Finset γb.Carrier := g₁.range.filter (· ≠ 0)
  let δ_val (X : γb.Carrier) : ℝ≥0∞ :=
    ((ε : ℝ≥0∞) / 4) / ((S₁.card + 1 : ℕ) * (μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) + 1))
  have hδ_pos (X : γb.Carrier) (hX : X ∈ S₁) : 0 < δ_val X := by
    have hm_lt : μ₂ (g₁ ⁻¹' {X}) < ∞ :=
      hg₁_finSupp.meas_preimage_singleton_ne_zero (Finset.mem_filter.1 hX).2
    refine ENNReal.div_pos hε4_pos.ne' (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.add_ne_top.2
        ⟨(ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq_pos.le) hm_lt.ne).ne,
        ENNReal.one_ne_top⟩))
  have hδ_lt_top (X : γb.Carrier) : δ_val X < ∞ :=
    ENNReal.div_lt_top (ENNReal.div_lt_top ENNReal.coe_ne_top (by norm_num)).ne
      (ENNReal.mul_pos (by simp) (by simp)).ne'
  have happrox (X : γb.Carrier) :
      ∃ R : γb.Carrier, (R.toContinuousLinearMap : H →ₗ[ℂ] H).HasFiniteRange ∧
        (X ∈ S₁ → ‖X - R‖ₑ < δ_val X) ∧ (X = 0 → R = 0) := by
    by_cases hX : X ∈ S₁
    · have hX_lt : (OperatorIdealFamily.schatten ℂ b hb).gauge X.toContinuousLinearMap < ∞ := by
        simpa only [γb, OperatorIdealFamily.operatorGauge_apply] using
          OperatorGauge.Carrier.gauge_lt_top X
      obtain ⟨R₀, hR₀_fin, hR₀_lt⟩ :=
        exists_hasFiniteRange_gauge_schatten_sub_lt hb hX_lt (hδ_pos X hX)
      have hR₀_lt' : γb (X.toContinuousLinearMap - R₀) < δ_val X := by
        simpa only [γb, OperatorIdealFamily.operatorGauge_apply] using hR₀_lt
      have hR₀_gauge : R₀ ∈ γb.finiteSubmodule := by
        rw [OperatorGauge.mem_finiteSubmodule]
        have htri : γb R₀ ≤ γb (R₀ - X.toContinuousLinearMap) + γb X.toContinuousLinearMap := by
          simpa [sub_add_cancel] using
            γb.map_add_le (R₀ - X.toContinuousLinearMap) X.toContinuousLinearMap
        have hneg : γb (R₀ - X.toContinuousLinearMap) = γb (X.toContinuousLinearMap - R₀) := by
          rw [← γb.map_neg, neg_sub]
        rw [hneg] at htri
        exact htri.trans_lt (ENNReal.add_lt_top.2 ⟨hR₀_lt'.trans (hδ_lt_top X),
          OperatorGauge.Carrier.gauge_lt_top X⟩)
      refine ⟨⟨R₀, hR₀_gauge⟩, hR₀_fin, fun _ ↦ ?_, fun h0 ↦ absurd h0 (Finset.mem_filter.1 hX).2⟩
      rw [OperatorGauge.Carrier.enorm_eq_gauge, OperatorGauge.Carrier.toContinuousLinearMap_sub]
      exact hR₀_lt'
    · exact ⟨0, by simp, fun h ↦ absurd h hX, fun _ ↦ rfl⟩
  choose approxR happroxR_fin happroxR_err happroxR_zero using happrox
  let g₀ : SimpleFunc M₂ γb.Carrier := g₁.map approxR
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
  have hg₁_sub_g₀ : eLpNorm (⇑g₁ - ⇑g₀) (ENNReal.ofReal q) μ₂ ≤ (ε : ℝ≥0∞) / 4 := by
    have hpw_sub (y : M₂) : g₁ y - g₀ y =
        ∑ X ∈ S₁, (g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X) y := by
      change g₁ y - approxR (g₁ y) = _
      by_cases h0 : g₁ y = 0
      · rw [h0, happroxR_zero 0 rfl, sub_self]; symm
        exact Finset.sum_eq_zero fun X hX ↦ Set.indicator_of_notMem
          (show y ∉ g₁ ⁻¹' {X} from fun h ↦ (Finset.mem_filter.1 hX).2 (by
            have : g₁ y = X := h; rw [← this, h0])) _
      · have hmem : g₁ y ∈ S₁ := Finset.mem_filter.2 ⟨g₁.mem_range_self y, h0⟩
        rw [Finset.sum_eq_single (g₁ y)]
        · rw [Set.indicator_of_mem (show y ∈ g₁ ⁻¹' {g₁ y} from rfl)]
        · intro X _ hXne
          exact Set.indicator_of_notMem (show y ∉ g₁ ⁻¹' {X} from fun h ↦ hXne h.symm) _
        · intro hnot; exact (hnot hmem).elim
    have hfun_eq : (⇑g₁ - ⇑g₀ : M₂ → γb.Carrier) =
        ∑ X ∈ S₁, (g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X) := by
      ext y; simp [hpw_sub y]
    rw [hfun_eq]
    refine (eLpNorm_sum_le hq_ge1).trans ?_
    calc ∑ X ∈ S₁, eLpNorm ((g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X)) (ENNReal.ofReal q) μ₂
        = ∑ X ∈ S₁, ‖X - approxR X‖ₑ * μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          rw [eLpNorm_indicator_const (g₁.measurableSet_fiber X).nullMeasurableSet
            (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hq_pos.le]
      _ ≤ ∑ X ∈ S₁, ((ε : ℝ≥0∞) / 4) / (S₁.card + 1 : ℕ) := by
          refine Finset.sum_le_sum fun X hX ↦ ?_
          calc ‖X - approxR X‖ₑ * μ₂ (g₁ ⁻¹' {X}) ^ (1 / q)
              ≤ δ_val X * μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) := mul_le_mul_left (happroxR_err X hX).le _
            _ = (((ε : ℝ≥0∞) / 4) / (S₁.card + 1 : ℕ)) *
                  (μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) / (μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) + 1)) := by
                dsimp only [δ_val]
                have hinv :
                    (((S₁.card + 1 : ℕ) : ℝ≥0∞) * (μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) + 1))⁻¹ =
                      ((S₁.card + 1 : ℕ) : ℝ≥0∞)⁻¹ * (μ₂ (g₁ ⁻¹' {X}) ^ (1 / q) + 1)⁻¹ :=
                  ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _))
                rw [div_eq_mul_inv, hinv]
                simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
                ring
            _ ≤ ((ε : ℝ≥0∞) / 4) / (S₁.card + 1 : ℕ) * 1 := by
                gcongr; exact ENNReal.div_le_of_le_mul (by simp)
            _ = _ := mul_one _
      _ = (S₁.card : ℝ≥0∞) * (((ε : ℝ≥0∞) / 4) / (S₁.card + 1 : ℕ)) := by simp
      _ ≤ (ε : ℝ≥0∞) / 4 := by
          rw [mul_comm, div_eq_mul_inv, mul_assoc]
          refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
          rw [mul_comm, ← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by simp)
  have hG_sub_g₀ : eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ ≤ (ε : ℝ≥0∞) / 2 := by
    have hsplit : (G - ⇑g₀ : M₂ → γb.Carrier) = (G - ⇑g₁) + (⇑g₁ - ⇑g₀) := by ext y; simp
    rw [hsplit]
    calc eLpNorm ((G - ⇑g₁) + (⇑g₁ - ⇑g₀)) (ENNReal.ofReal q) μ₂
        ≤ eLpNorm (G - ⇑g₁) (ENNReal.ofReal q) μ₂ + eLpNorm (⇑g₁ - ⇑g₀) (ENNReal.ofReal q) μ₂ :=
          eLpNorm_add_le hq_ge1
      _ ≤ (ε : ℝ≥0∞) / 4 + (ε : ℝ≥0∞) / 4 := add_le_add hg₁_err.le hg₁_sub_g₀
      _ = (ε : ℝ≥0∞) / 2 := by
          have h4 : (ε : ℝ≥0∞) / 4 = ((ε : ℝ≥0∞) / 2) / 2 := by
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, div_eq_mul_inv,
              div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_assoc]
          rw [h4, ENNReal.add_halves]
  -- Bound `eLpNorm g₀ q μ₂ ≤ RHS + eLpNorm (G - ⇑g₀) q μ₂` via dual testing on active fibers.
  have hg₀_bound :
      eLpNorm g₀ (ENNReal.ofReal q) μ₂ ≤ RHS + eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ := by
    let S₀ : Finset γb.Carrier := g₀.range.filter fun X ↦ X ≠ 0 ∧ 0 < μ₂ (g₀ ⁻¹' {X})
    have hg₀_fin (X : γb.Carrier) (hX : X ∈ S₀) :
        MeasurableSet (g₀ ⁻¹' {X}) ∧ μ₂ (g₀ ⁻¹' {X}) < ∞ ∧ 0 < μ₂ (g₀ ⁻¹' {X}) ∧
          (X.toContinuousLinearMap : H →ₗ[ℂ] H).HasFiniteRange := by
      have hX' := Finset.mem_filter.1 hX
      obtain ⟨y, hy⟩ := SimpleFunc.mem_range.1 hX'.1
      have hfin_m : μ₂ (g₀ ⁻¹' {X}) < ∞ := by
        have hsub : g₀ ⁻¹' {X} ⊆ Function.support g₁ := fun z hz ↦ by
          have hgz : g₀ z = X := hz; intro h1
          have : g₀ z = 0 := by change approxR (g₁ z) = 0; rw [h1, happroxR_zero 0 rfl]
          exact hX'.2.1 (hgz.symm.trans this)
        exact lt_of_le_of_lt (measure_mono hsub) (SimpleFunc.finMeasSupp_iff_support.1 hg₁_finSupp)
      have hfr : (X.toContinuousLinearMap : H →ₗ[ℂ] H).HasFiniteRange := by
        rw [← hy]; exact happroxR_fin (g₁ y)
      exact ⟨g₀.measurableSet_fiber X, hfin_m, hX'.2.2, hfr⟩
    have hg₀_eq : eLpNorm g₀ (ENNReal.ofReal q) μ₂ =
        (∑ X ∈ S₀, ‖X‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X})) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
        ENNReal.ofReal_ne_top g₀.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]; congr 1
      have hnull : μ₂ (⋃ X ∈ g₀.range.filter (fun X ↦ X ≠ 0 ∧ μ₂ (g₀ ⁻¹' {X}) = 0),
          g₀ ⁻¹' {X}) = 0 :=
        (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun X hX ↦
          (Finset.mem_filter.1 hX).2.2
      have hae : (fun y ↦ ‖g₀ y‖ₑ ^ q) =ᵐ[μ₂]
          fun y ↦ ∑ X ∈ S₀, (g₀ ⁻¹' {X}).indicator (fun _ ↦ ‖X‖ₑ ^ q) y := by
        rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun y hy ↦ ?_) hnull
        by_cases h0 : g₀ y = 0
        · exfalso; apply hy; rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]; symm
          exact Finset.sum_eq_zero fun X hX ↦ Set.indicator_of_notMem
            (show y ∉ g₀ ⁻¹' {X} from fun h ↦ (Finset.mem_filter.1 hX).2.1 (by
              have : g₀ y = X := h; rw [← this, h0])) _
        · by_cases hpos : 0 < μ₂ (g₀ ⁻¹' {g₀ y})
          · exfalso; apply hy
            have hmem : g₀ y ∈ S₀ := Finset.mem_filter.2 ⟨g₀.mem_range_self y, h0, hpos⟩
            rw [Finset.sum_eq_single (g₀ y)]
            · rw [Set.indicator_of_mem (show y ∈ g₀ ⁻¹' {g₀ y} from rfl)]
            · intro X _ hXne
              exact Set.indicator_of_notMem (show y ∉ g₀ ⁻¹' {X} from fun h ↦ hXne h.symm) _
            · intro hnot; exact (hnot hmem).elim
          · exact Set.mem_biUnion (Finset.mem_filter.2
              ⟨g₀.mem_range_self y, h0, nonpos_iff_eq_zero.1 (not_lt.1 hpos)⟩) (Set.mem_singleton _)
      rw [lintegral_congr_ae hae,
        lintegral_finsetSum _ fun X hX ↦ measurable_const.indicator (hg₀_fin X hX).1]
      exact Finset.sum_congr rfl fun X hX ↦ lintegral_indicator_const (hg₀_fin X hX).1 _
    rcases S₀.eq_empty_or_nonempty with hS0e | hS0ne
    · rw [hg₀_eq, hS0e, Finset.sum_empty, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq_pos)]
      exact bot_le
    set M₀ : ℝ≥0∞ := eLpNorm g₀ (ENNReal.ofReal q) μ₂
    have hM₀_sum_lt : ∑ X ∈ S₀, ‖X‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X}) < ∞ :=
      ENNReal.sum_lt_top.2 fun X hX ↦ ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq_pos.le eNorm_ne_top) (hg₀_fin X hX).2.1
    have hM₀_pos : 0 < M₀ := by
      obtain ⟨X₀, hX₀⟩ := hS0ne; rw [hg₀_eq]
      refine ENNReal.rpow_pos ?_ hM₀_sum_lt.ne
      have hterm : 0 < ‖X₀‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X₀}) := ENNReal.mul_pos
        (ENNReal.rpow_pos (eNorm_pos.2 (Finset.mem_filter.1 hX₀).2.1) eNorm_ne_top).ne'
        (hg₀_fin X₀ hX₀).2.2.1.ne'
      exact hterm.trans_le (Finset.single_le_sum (f := fun X ↦ ‖X‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X}))
        (fun _ _ ↦ bot_le) hX₀)
    have hM₀_lt : M₀ < ∞ := by
      rw [hg₀_eq]; exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq_pos.le) hM₀_sum_lt.ne
    set Mr : ℝ := M₀.toReal; have hMr_pos : 0 < Mr := ENNReal.toReal_pos hM₀_pos.ne' hM₀_lt.ne
    let N : ℕ := S₀.card
    let eS : Fin N ≃ {X // X ∈ S₀} := S₀.equivFin.symm
    let Xn (n : Fin N) : γb.Carrier := (eS n).1
    let Fn (n : Fin N) : Set M₂ := g₀ ⁻¹' {Xn n}
    have hFn_m (n : Fin N) : MeasurableSet (Fn n) := (hg₀_fin (Xn n) (eS n).2).1
    have hFn_fin (n : Fin N) : μ₂ (Fn n) < ∞ := (hg₀_fin (Xn n) (eS n).2).2.1
    have hFn_pos (n : Fin N) : 0 < μ₂ (Fn n) := (hg₀_fin (Xn n) (eS n).2).2.2.1
    have hFn_disj : Pairwise fun i j : Fin N ↦ Disjoint (Fn i) (Fn j) := by
      intro i j hij; rw [Set.disjoint_left]; intro y hyi hyj
      exact hij (eS.injective (Subtype.ext (by
        have h1 : g₀ y = Xn i := hyi; have h2 : g₀ y = Xn j := hyj; exact h1.symm.trans h2)))
    choose rn un vn c₀n hun hvn hc₀n hc₀_norm hdual_eq using
      fun n : Fin N ↦ exists_dual_test_of_hasFiniteRange (hg₀_fin (Xn n) (eS n).2).2.2.2 hb1
    let αn (n : Fin N) : ℝ := ‖Xn n‖ ^ (q - 1) / Mr ^ (q - 1)
    have hαn_pos (n : Fin N) : 0 < αn n :=
      div_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 (Finset.mem_filter.1 (eS n).2).2.1) _)
        (Real.rpow_pos_of_pos hMr_pos _)
    let cn (n : Fin N) (l : Fin (rn n)) : ℝ := αn n * c₀n n l
    have hcn_pos (n : Fin N) (l : Fin (rn n)) : 0 < cn n l := mul_pos (hαn_pos n) (hc₀n n l)
    have hcn_lp (n : Fin N) :
        (∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b') ≤ ENNReal.ofReal (αn n) := by
      have hsum : ∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b' =
          ENNReal.ofReal (αn n) ^ b' * ∑ l : Fin (rn n), ENNReal.ofReal (c₀n n l) ^ b' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [ENNReal.ofReal_mul (hαn_pos n).le, ENNReal.mul_rpow_of_nonneg _ _ hb'_pos.le]
      rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hb'_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hb'_pos.ne', ENNReal.rpow_one]
      exact (mul_le_mul_right (hc₀_norm n) _).trans_eq (mul_one _)
    have hW_norm : (∑ n : Fin N,
        ((∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b')) ^ q' * μ₂ (Fn n)) ^
          (1 / q') ≤ 1 := by
      refine (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hq'_pos.le)).trans_eq (ENNReal.one_rpow _)
      have hle1 : ∑ n : Fin N,
          ((∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b')) ^ q' * μ₂ (Fn n) ≤
          ∑ n : Fin N, ENNReal.ofReal (αn n) ^ q' * μ₂ (Fn n) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_left (ENNReal.rpow_le_rpow (hcn_lp n) hq'_pos.le) _
      refine hle1.trans_eq ?_
      have hterm (n : Fin N) : ENNReal.ofReal (αn n) ^ q' * μ₂ (Fn n) =
          (M₀ ^ q)⁻¹ * (‖Xn n‖ₑ ^ q * μ₂ (Fn n)) := by
        have hq'id : (q - 1) * q' = q := by dsimp only [q']; field_simp [(sub_pos.2 hq1).ne']
        have hαpow : ENNReal.ofReal (αn n) ^ q' = ‖Xn n‖ₑ ^ q * (M₀ ^ q)⁻¹ := by
          dsimp only [αn]
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hMr_pos _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hq1.le),
            ← ENNReal.ofReal_rpow_of_nonneg hMr_pos.le (sub_nonneg.2 hq1.le),
            ofReal_norm, ENNReal.ofReal_toReal hM₀_lt.ne,
            ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le, ENNReal.inv_rpow,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hq'id]
        rw [hαpow]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_eq : ∑ n : Fin N, ‖Xn n‖ₑ ^ q * μ₂ (Fn n) = M₀ ^ q := by
        rw [hg₀_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        rw [← Finset.sum_attach S₀ (fun X ↦ ‖X‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X}))]
        exact eS.sum_comp (fun X : {X // X ∈ S₀} ↦ ‖X.1‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X.1}))
      rw [hsum_eq]
      exact ENNReal.inv_mul_cancel (ENNReal.rpow_pos hM₀_pos hM₀_lt.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hM₀_lt.ne).ne
    -- Apply `schatten_bochner_pairing_bound` to `T f`.
    have hpair_Tf : ‖∑ n : Fin N, ∑ l : Fin (rn n),
        (cn n l : ℂ) * ∫ y in Fn n, ⟪un n l, T f y (vn n l)⟫_ℂ ∂μ₂‖ₑ ≤ RHS :=
      schatten_bochner_pairing_bound hp₀ hp₁ hq₀ hq₁ ha₀ ha₁ hb₀ hb₁ hp hq1 ha hb1 hθ
        hpeq hqeq haeq hbeq hC₀ hC₁ T hT_inner_meas hT₀ hT₁ f hFn_m hFn_fin hFn_disj
        un vn hun hvn cn hcn_pos hW_norm
    -- Exact identity: pairing against `g₀` equals `M₀`.
    have hpair_g₀ : ∑ n : Fin N, ∑ l : Fin (rn n),
        (cn n l : ℂ) * ∫ y in Fn n, ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ =
        (Mr : ℂ) := by
      have hterm_n (n : Fin N) :
          ∑ l : Fin (rn n), (cn n l : ℂ) *
              ∫ y in Fn n, ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ =
            ((‖Xn n‖ ^ q / Mr ^ (q - 1) * (μ₂ (Fn n)).toReal : ℝ) : ℂ) := by
        have hint (l : Fin (rn n)) :
            ∫ y in Fn n, ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ =
              ((μ₂ (Fn n)).toReal : ℂ) * ⟪un n l, (Xn n).toContinuousLinearMap (vn n l)⟫_ℂ := by
          have heq : EqOn (fun y ↦ ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ)
              (fun _ ↦ ⟪un n l, (Xn n).toContinuousLinearMap (vn n l)⟫_ℂ) (Fn n) := fun y hy ↦ by
            have : g₀ y = Xn n := hy; dsimp only; rw [this]
          rw [setIntegral_congr_fun (hFn_m n) heq, setIntegral_const,
            Measure.real_def, Complex.real_smul]
        simp_rw [hint, cn, Complex.ofReal_mul]
        calc ∑ l : Fin (rn n), (αn n : ℂ) * (c₀n n l : ℂ) *
              (((μ₂ (Fn n)).toReal : ℂ) * ⟪un n l, (Xn n).toContinuousLinearMap (vn n l)⟫_ℂ)
            = (αn n : ℂ) * ((μ₂ (Fn n)).toReal : ℂ) *
                ∑ l : Fin (rn n),
                  (c₀n n l : ℂ) * ⟪un n l, (Xn n).toContinuousLinearMap (vn n l)⟫_ℂ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = (αn n : ℂ) * ((μ₂ (Fn n)).toReal : ℂ) * (‖Xn n‖ : ℂ) := by
              rw [hdual_eq n]; congr 1
              rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply]
          _ = _ := by
              norm_cast; dsimp only [αn]
              rw [mul_right_comm, div_mul_eq_mul_div, ← Real.rpow_add_one
                (norm_ne_zero_iff.2 (Finset.mem_filter.1 (eS n).2).2.1), sub_add_cancel]
      simp_rw [hterm_n, ← Complex.ofReal_sum]; congr 1
      have hsum_real : ∑ n : Fin N, ‖Xn n‖ ^ q * (μ₂ (Fn n)).toReal = Mr ^ q := by
        have henn : ENNReal.ofReal (∑ n : Fin N, ‖Xn n‖ ^ q * (μ₂ (Fn n)).toReal) = M₀ ^ q := by
          rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            ENNReal.toReal_nonneg]
          have h1 : ∑ n : Fin N, ENNReal.ofReal (‖Xn n‖ ^ q * (μ₂ (Fn n)).toReal) =
              ∑ n : Fin N, ‖Xn n‖ₑ ^ q * μ₂ (Fn n) :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
                ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm,
                ENNReal.ofReal_toReal (hFn_fin n).ne]
          rw [h1, hg₀_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
            ← Finset.sum_attach S₀ (fun X ↦ ‖X‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X}))]
          exact eS.sum_comp (fun X : {X // X ∈ S₀} ↦ ‖X.1‖ₑ ^ q * μ₂ (g₀ ⁻¹' {X.1}))
        have h1 := congrArg ENNReal.toReal henn
        rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg),
          ← ENNReal.toReal_rpow] at h1
        exact h1
      calc ∑ n : Fin N, ‖Xn n‖ ^ q / Mr ^ (q - 1) * (μ₂ (Fn n)).toReal
          = (∑ n : Fin N, ‖Xn n‖ ^ q * (μ₂ (Fn n)).toReal) / Mr ^ (q - 1) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ by ring
        _ = Mr ^ q / Mr ^ (q - 1) := by rw [hsum_real]
        _ = Mr ^ (q - (q - 1)) := (Real.rpow_sub hMr_pos q (q - 1)).symm
        _ = Mr := by rw [sub_sub_cancel, Real.rpow_one]
    -- Bound pairing of `(G - ⇑g₀)` by `eLpNorm (G - ⇑g₀) q μ₂`.
    have hpair_diff : ‖∑ n : Fin N, ∑ l : Fin (rn n),
        (cn n l : ℂ) * ∫ y in Fn n, ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂‖ₑ ≤
        eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ := by
      have hInt_diff (n : Fin N) (l : Fin (rn n)) :
          IntegrableOn
            (fun y ↦ ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ) (Fn n) μ₂ := by
        have hcont : Continuous fun X : γb.Carrier ↦
            ⟪un n l, (OperatorGauge.Carrier.toContinuousLinearMapL γb X) (vn n l)⟫_ℂ :=
          continuous_const.inner (((ContinuousLinearMap.apply ℂ H (vn n l)).continuous).comp
            (OperatorGauge.Carrier.toContinuousLinearMapL γb).continuous)
        refine ⟨((hcont.comp_aestronglyMeasurable
          (hG_meas.sub g₀.aestronglyMeasurable)).congr (Eventually.of_forall fun y ↦ by
            simp [OperatorGauge.Carrier.toContinuousLinearMapL_apply])).restrict, ?_⟩
        rw [HasFiniteIntegral]
        have hpw_le (y : M₂) : ‖⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ‖ₑ ≤
            ‖G y - g₀ y‖ₑ := by
          have h1 : ‖⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ‖ ≤
              ‖(G y - g₀ y).toContinuousLinearMap‖ := by
            calc ‖⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ‖
                ≤ ‖un n l‖ * ‖(G y - g₀ y).toContinuousLinearMap (vn n l)‖ := norm_inner_le_norm _ _
              _ ≤ ‖un n l‖ * (‖(G y - g₀ y).toContinuousLinearMap‖ * ‖vn n l‖) := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ = ‖(G y - g₀ y).toContinuousLinearMap‖ := by simp [(hun n).1 l, (hvn n).1 l]
          rw [← ofReal_norm, OperatorGauge.Carrier.enorm_eq_gauge]
          exact (ENNReal.ofReal_le_ofReal h1).trans (by rw [ofReal_norm]; exact γb.enorm_le _)
        have hfin_err : (∫⁻ y in Fn n, ‖G y - g₀ y‖ₑ ^ q ∂μ₂) ^ (1 / q) < ∞ := by
          have hle1 : (∫⁻ y in Fn n, ‖G y - g₀ y‖ₑ ^ q ∂μ₂) ^ (1 / q) ≤
              eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
              ENNReal.ofReal_ne_top (hG_meas.sub g₀.aestronglyMeasurable),
              ENNReal.toReal_ofReal hq_pos.le]
            exact ENNReal.rpow_le_rpow
              (setLIntegral_le_lintegral (Fn n) _) (one_div_nonneg.2 hq_pos.le)
          exact hle1.trans_lt
            (hG_sub_g₀.trans_lt (ENNReal.div_lt_top ENNReal.coe_ne_top (by norm_num)))
        exact (lintegral_mono hpw_le).trans_lt ((setLIntegral_le_rpow_mul_measure (hFn_pos n)
          (hFn_fin n) hq1 _).trans_lt (ENNReal.mul_lt_top hfin_err
            (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq'_pos.le) (hFn_fin n).ne)))
      have hrew_n (n : Fin N) :
          ∑ l : Fin (rn n), (cn n l : ℂ) *
              ∫ y in Fn n, ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ =
            ∫ y in Fn n, ∑ l : Fin (rn n),
              (cn n l : ℂ) * ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ := by
        rw [integral_finsetSum _ fun l _ ↦ (hInt_diff n l).const_mul _]
        exact Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).symm
      simp_rw [hrew_n]
      calc ‖∑ n : Fin N, ∫ y in Fn n, ∑ l : Fin (rn n),
              (cn n l : ℂ) * ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂‖ₑ
          ≤ ∑ n : Fin N, ((∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b')) *
              ∫⁻ y in Fn n, ‖G y - g₀ y‖ₑ ∂μ₂ := by
            refine (eNorm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦ ?_
            refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
            have hcn_lt : (∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b') < ∞ :=
              (hcn_lp n).trans_lt ENNReal.ofReal_lt_top
            rw [← lintegral_const_mul' _ _ hcn_lt.ne]
            refine lintegral_mono fun y ↦ ?_
            have h1 := enorm_sum_mul_inner_le_schatten_mul_lp (G y - g₀ y).toContinuousLinearMap
              (hun n) (hvn n) (fun l ↦ (cn n l : ℂ)) hb1.le
            rw [ite_eq_left hb1] at h1
            refine h1.trans_eq ?_
            rw [mul_comm, OperatorGauge.Carrier.enorm_eq_gauge,
              OperatorIdealFamily.operatorGauge_apply]
            congr 1
            congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hcn_pos n l).le]
        _ ≤ ∑ n : Fin N, (((∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b')) *
              μ₂ (Fn n) ^ (1 / q')) * (∫⁻ y in Fn n, ‖G y - g₀ y‖ₑ ^ q ∂μ₂) ^ (1 / q) :=
            Finset.sum_le_sum fun n _ ↦
              (mul_le_mul_right (setLIntegral_le_rpow_mul_measure (hFn_pos n) (hFn_fin n) hq1 _)
                _).trans_eq (by ring)
        _ ≤ (∑ n : Fin N, (((∑ l : Fin (rn n), ENNReal.ofReal (cn n l) ^ b') ^ (1 / b')) *
              μ₂ (Fn n) ^ (1 / q')) ^ q') ^ (1 / q') *
            (∑ n : Fin N, ((∫⁻ y in Fn n, ‖G y - g₀ y‖ₑ ^ q ∂μ₂) ^ (1 / q)) ^ q) ^ (1 / q) :=
            ENNReal.inner_le_Lp_mul_Lq Finset.univ _ _ (holderConjugate_div_interp hq1)
        _ ≤ 1 * eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ := by
            gcongr
            · refine (ENNReal.rpow_le_rpow (Finset.sum_congr rfl fun n _ ↦ ?_).le
                (one_div_nonneg.2 hq'_pos.le)).trans hW_norm
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le, ← ENNReal.rpow_mul (μ₂ (Fn n)),
                one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one]
            · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
                ENNReal.ofReal_ne_top (hG_meas.sub g₀.aestronglyMeasurable),
                ENNReal.toReal_ofReal hq_pos.le]
              gcongr
              simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
              rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ hFn_disj hij) (fun n _ ↦ hFn_m n)]
              exact setLIntegral_le_lintegral _ _
        _ = _ := one_mul _
    -- Combine: `M₀ = ‖pair_g₀‖ₑ = ‖pair_Tf - pair_diff‖ₑ ≤ ‖pair_Tf‖ₑ + ‖pair_diff‖ₑ`.
    have hsplit_pair :
        (Mr : ℂ) =
          (∑ n : Fin N, ∑ l : Fin (rn n),
            (cn n l : ℂ) * ∫ y in Fn n, ⟪un n l, T f y (vn n l)⟫_ℂ ∂μ₂) -
          (∑ n : Fin N, ∑ l : Fin (rn n),
            (cn n l : ℂ) *
              ∫ y in Fn n, ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂) := by
      rw [← hpair_g₀, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← mul_sub]; congr 1
      have hInt_g₀ : IntegrableOn (fun y ↦ ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ)
          (Fn n) μ₂ := by
        have heq : EqOn (fun y ↦ ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ)
            (fun _ ↦ ⟪un n l, (Xn n).toContinuousLinearMap (vn n l)⟫_ℂ) (Fn n) := fun y hy ↦ by
          have : g₀ y = Xn n := hy; dsimp only; rw [this]
        exact (integrableOn_const (hs := (hFn_fin n).ne)).congr_fun heq.symm (hFn_m n)
      have hInt_G : IntegrableOn (fun y ↦ ⟪un n l, (G y).toContinuousLinearMap (vn n l)⟫_ℂ)
          (Fn n) μ₂ := by
        have hcont : Continuous fun X : γb.Carrier ↦
            ⟪un n l, (OperatorGauge.Carrier.toContinuousLinearMapL γb X) (vn n l)⟫_ℂ :=
          continuous_const.inner (((ContinuousLinearMap.apply ℂ H (vn n l)).continuous).comp
            (OperatorGauge.Carrier.toContinuousLinearMapL γb).continuous)
        refine ⟨((hcont.comp_aestronglyMeasurable hG_meas).congr (Eventually.of_forall fun y ↦ by
          simp [OperatorGauge.Carrier.toContinuousLinearMapL_apply])).restrict, ?_⟩
        rw [HasFiniteIntegral]
        have hpw_le (y : M₂) : ‖⟪un n l, (G y).toContinuousLinearMap (vn n l)⟫_ℂ‖ₑ ≤ ‖G y‖ₑ := by
          have h1 : ‖⟪un n l, (G y).toContinuousLinearMap (vn n l)⟫_ℂ‖ ≤
              ‖(G y).toContinuousLinearMap‖ := by
            calc ‖⟪un n l, (G y).toContinuousLinearMap (vn n l)⟫_ℂ‖
                ≤ ‖un n l‖ * ‖(G y).toContinuousLinearMap (vn n l)‖ := norm_inner_le_norm _ _
              _ ≤ ‖un n l‖ * (‖(G y).toContinuousLinearMap‖ * ‖vn n l‖) := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ = ‖(G y).toContinuousLinearMap‖ := by simp [(hun n).1 l, (hvn n).1 l]
          rw [← ofReal_norm, OperatorGauge.Carrier.enorm_eq_gauge]
          exact (ENNReal.ofReal_le_ofReal h1).trans (by rw [ofReal_norm]; exact γb.enorm_le _)
        have hfin_G : (∫⁻ y in Fn n, ‖G y‖ₑ ^ q ∂μ₂) ^ (1 / q) < ∞ := by
          have hle1 :
              (∫⁻ y in Fn n, ‖G y‖ₑ ^ q ∂μ₂) ^ (1 / q) ≤ eLpNorm G (ENNReal.ofReal q) μ₂ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
              ENNReal.ofReal_ne_top hG_meas, ENNReal.toReal_ofReal hq_pos.le]
            exact ENNReal.rpow_le_rpow
              (setLIntegral_le_lintegral (Fn n) _) (one_div_nonneg.2 hq_pos.le)
          exact hle1.trans_lt hG_memLp.eLpNorm_lt_top
        exact (lintegral_mono hpw_le).trans_lt ((setLIntegral_le_rpow_mul_measure (hFn_pos n)
          (hFn_fin n) hq1 _).trans_lt (ENNReal.mul_lt_top hfin_G
            (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq'_pos.le) (hFn_fin n).ne)))
      have hTf_eq_G : ∫ y in Fn n, ⟪un n l, T f y (vn n l)⟫_ℂ ∂μ₂ =
          ∫ y in Fn n, ⟪un n l, (G y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ :=
        setIntegral_congr_ae (hFn_m n) (hG_ae.mono fun y hy _ ↦ by rw [hy])
      have hsub_eq : ∫ y in Fn n, ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ =
          ∫ y in Fn n, ⟪un n l, (G y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ -
            ∫ y in Fn n, ⟪un n l, (g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂ := by
        rw [← integral_sub hInt_G hInt_g₀]
        refine setIntegral_congr_fun (hFn_m n) fun y _ ↦ ?_
        rw [OperatorGauge.Carrier.toContinuousLinearMap_sub, sub_apply, inner_sub_right]
      rw [hTf_eq_G, hsub_eq, sub_sub_cancel]
    have hM₀_enorm : M₀ = ‖(Mr : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hMr_pos.le,
        ENNReal.ofReal_toReal hM₀_lt.ne]
    calc M₀ = ‖(Mr : ℂ)‖ₑ := hM₀_enorm
      _ ≤ ‖∑ n : Fin N, ∑ l : Fin (rn n),
            (cn n l : ℂ) * ∫ y in Fn n, ⟪un n l, T f y (vn n l)⟫_ℂ ∂μ₂‖ₑ +
          ‖∑ n : Fin N, ∑ l : Fin (rn n),
            (cn n l : ℂ) *
              ∫ y in Fn n, ⟪un n l, (G y - g₀ y).toContinuousLinearMap (vn n l)⟫_ℂ ∂μ₂‖ₑ := by
          rw [hsplit_pair]; exact eNorm_sub_le
      _ ≤ RHS + eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ := add_le_add hpair_Tf hpair_diff
  have hG_split : (G : M₂ → γb.Carrier) = ⇑g₀ + (G - ⇑g₀) := by ext y; simp
  calc eLpNorm G (ENNReal.ofReal q) μ₂
      = eLpNorm (⇑g₀ + (G - ⇑g₀)) (ENNReal.ofReal q) μ₂ := by rw [← hG_split]
    _ ≤ eLpNorm g₀ (ENNReal.ofReal q) μ₂ + eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ :=
        eLpNorm_add_le hq_ge1
    _ ≤ (RHS + eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂) +
          eLpNorm (G - ⇑g₀) (ENNReal.ofReal q) μ₂ :=
        add_le_add hg₀_bound le_rfl
    _ ≤ RHS + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
        rw [add_assoc]; exact add_le_add le_rfl (add_le_add hG_sub_g₀ hG_sub_g₀)
    _ = RHS + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]

/-- **Fixed-`L²` Bochner–Schatten Riesz–Thorin interpolation.** Specialization of
`TauCeti.schatten_bochner_riesz_thorin` to `p₀ = p₁ = q₀ = q₁ = 2`, interpolating a `ℂ`-linear map
bounded from `L²(μ₁; S^{a₀}) → L²(μ₂; S^{b₀})` and `L²(μ₁; S^{a₁}) → L²(μ₂; S^{b₁})` to
`L²(μ₁; S^a) → L²(μ₂; S^b)`. -/
theorem schatten_bochner_riesz_thorin_L2 {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
    {μ₁ : Measure M₁} {μ₂ : Measure M₂} {a₀ a₁ b₀ b₁ a b θ C₀ C₁ : ℝ}
    (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hb_gt : θ ∈ Ioo (0 : ℝ) 1 → 1 < b)
    (haeq : 1 / a = (1 - θ) / a₀ + θ / a₁) (hbeq : 1 / b = (1 - θ) / b₀ + θ / b₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (T : finiteRankSimpleFuncs μ₁ H →ₗ[ℂ] (M₂ → (H →L[ℂ] H)))
    (hT_meas : ∀ g : finiteRankSimpleFuncs μ₁ H,
      ∃ G : M₂ → ((OperatorIdealFamily.schatten ℂ b hb).operatorGauge H H).Carrier,
        AEStronglyMeasurable G μ₂ ∧ ∀ᵐ y ∂μ₂, (G y).toContinuousLinearMap = T g y)
    (hT₀ : ∀ g : finiteRankSimpleFuncs μ₁ H,
      (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₀ hb₀).gauge (T g y) ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal C₀ *
          (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₀ ha₀).gauge (g.1 x) ^ (2 : ℝ) ∂μ₁) ^
            ((1 : ℝ) / 2))
    (hT₁ : ∀ g : finiteRankSimpleFuncs μ₁ H,
      (∫⁻ y, (OperatorIdealFamily.schatten ℂ b₁ hb₁).gauge (T g y) ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal C₁ *
          (∫⁻ x, (OperatorIdealFamily.schatten ℂ a₁ ha₁).gauge (g.1 x) ^ (2 : ℝ) ∂μ₁) ^
            ((1 : ℝ) / 2))
    (f : finiteRankSimpleFuncs μ₁ H) :
    (∫⁻ y, (OperatorIdealFamily.schatten ℂ b hb).gauge (T f y) ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (C₀ ^ (1 - θ) * C₁ ^ θ) *
        (∫⁻ x, (OperatorIdealFamily.schatten ℂ a ha).gauge (f.1 x) ^ (2 : ℝ) ∂μ₁) ^ ((1 : ℝ) / 2) :=
  schatten_bochner_riesz_thorin (p₀ := 2) (p₁ := 2) (q₀ := 2) (q₁ := 2) (p := 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha₀ ha₁ hb₀ hb₁
    (by norm_num) (by norm_num) ha hb hθ (fun _ ↦ by norm_num) hb_gt
    (by ring) (by ring) haeq hbeq hC₀ hC₁ T hT_meas hT₀ hT₁ f

end SchattenBochnerInterpolation

end TauCeti
