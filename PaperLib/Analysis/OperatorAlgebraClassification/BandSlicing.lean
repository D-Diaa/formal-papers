/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

import PaperLib.Analysis.OperatorAlgebraClassification.TraceDilation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Band Slicing for Contractions

Given a finite-dimensional complex Hilbert space `E`, a positive trace-one operator
`G : E →L[ℂ] E`, positive operators `H₀, Y₀ : E →L[ℂ] E`, and finitely many contractions
`L : Fin m → E →L[ℂ] E` nearly preserving `G` in trace norm (`‖L_j^* G L_j - G‖₁ ≤ ε_L`),
this module proves Connes's geometric spectral band-slicing lemma: there exist a level `s > 0`
and an orthonormal system `w : Fin k' → E` (`0 < k' ≤ dim E`) spanning a spectral band
`1_{[s, (1 + ε_spec) s)}(G)` that simultaneously bounds `H₀`, `Y₀`, and the band-leakage energy
`Tr(Q_l L_j^* (1 - Q_l) G (1 - Q_l) L_j Q_l)` relative to `s * k'`, with all constants
independent of `dim E`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

namespace BandSlicingDetail

open TraceDilationDetail

private lemma archimedean_pow_gt {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : 1 < r) (x : ℝ) :
    ∃ N : ℕ, x < t₀ * r ^ N := by
  have hr0 : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((x / t₀ - 1) / (r - 1))
  refine ⟨N, ?_⟩
  have hbern : 1 + (N : ℝ) * (r - 1) ≤ r ^ N := by
    simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) N
  have h1 : x / t₀ < 1 + (N : ℝ) * (r - 1) := by rw [div_lt_iff₀ hr0] at hN; linarith
  calc x = t₀ * (x / t₀) := by field_simp
    _ < t₀ * (1 + (N : ℝ) * (r - 1)) := mul_lt_mul_of_pos_left h1 ht₀
    _ ≤ t₀ * r ^ N := mul_le_mul_of_nonneg_left hbern ht₀.le

private lemma band_interval_exists {t₀ r x : ℝ} (ht₀ : 0 < t₀) (hr : 1 < r) (hx : t₀ ≤ x) :
    ∃ k : ℕ, t₀ * r ^ k ≤ x ∧ x < t₀ * r ^ (k + 1) := by
  have hmono : ∀ a b : ℕ, a ≤ b → t₀ * r ^ a ≤ t₀ * r ^ b := fun a b hab ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hab) ht₀.le
  obtain ⟨N, hN⟩ := archimedean_pow_gt ht₀ hr x
  let S := (Finset.range (N + 1)).filter (fun k ↦ t₀ * r ^ k ≤ x)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N),
    by simpa using hx⟩⟩
  refine ⟨S.max' hS_ne, (Finset.mem_filter.mp (S.max'_mem hS_ne)).2, ?_⟩
  by_contra hle; push Not at hle
  have hlt_N : S.max' hS_ne + 1 ≤ N := by
    by_contra hgt
    have := hmono N (S.max' hS_ne) (by omega)
    linarith [(Finset.mem_filter.mp (S.max'_mem hS_ne)).2]
  exact Nat.not_succ_le_self _ (S.le_max' _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlt_N), hle⟩))

private lemma band_interval_count_le {L M : ℕ} {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : 1 < r)
    (x : ℝ) :
    (Finset.univ.filter (fun l : Fin L ↦
      t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M))).card ≤ M := by
  by_cases hx : x < t₀
  · have hemp : Finset.univ.filter (fun l : Fin L ↦
        t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _ ⟨hl, _⟩
      have hpow : 1 ≤ r ^ (l : ℕ) := one_le_pow₀ hr.le
      nlinarith
    rw [hemp, Finset.card_empty]; exact Nat.zero_le M
  push Not at hx
  have hmono : ∀ a b : ℕ, a ≤ b → t₀ * r ^ a ≤ t₀ * r ^ b := fun a b hab ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hab) ht₀.le
  obtain ⟨k, hk1, hk2⟩ := band_interval_exists ht₀ hr hx
  let S := Finset.univ.filter (fun l : Fin L ↦
    t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M))
  have hsub : S.image (fun l : Fin L ↦ (l : ℕ)) ⊆ Finset.Icc (k + 1 - M) k := by
    intro m hm
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hl1, hl2⟩ := (Finset.mem_filter.mp hl).2
    have h1 : (l : ℕ) ≤ k := by
      by_contra hgt; push Not at hgt
      have := hmono (k + 1) l hgt; linarith
    have h2 : k + 1 - M ≤ (l : ℕ) := by
      by_contra hlt; push Not at hlt
      have := hmono ((l : ℕ) + M) k (by omega); linarith
    exact Finset.mem_Icc.mpr ⟨h2, h1⟩
  calc S.card = (S.image (fun l : Fin L ↦ (l : ℕ))).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Icc (k + 1 - M) k).card := Finset.card_le_card hsub
    _ = k + 1 - (k + 1 - M) := Nat.card_Icc _ _
    _ ≤ M := by omega

private lemma band_interval_count_eq {L M : ℕ} {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : 1 < r)
    {x : ℝ} (hx_lo : t₀ * r ^ M ≤ x) (hx_hi : x < t₀ * r ^ L) :
    (Finset.univ.filter (fun l : Fin L ↦
      t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M))).card = M := by
  have hmono : ∀ a b : ℕ, a ≤ b → t₀ * r ^ a ≤ t₀ * r ^ b := fun a b hab ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hab) ht₀.le
  let S_k := (Finset.range L).filter (fun k ↦ t₀ * r ^ k ≤ x)
  have hSk_ne : S_k.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    by_contra hLM; push Not at hLM
    have := hmono L M hLM; linarith), hx_lo⟩⟩
  let k := S_k.max' hSk_ne
  have hk_lt : k < L := Finset.mem_range.mp (Finset.mem_filter.mp (S_k.max'_mem hSk_ne)).1
  have hk1 : t₀ * r ^ k ≤ x := (Finset.mem_filter.mp (S_k.max'_mem hSk_ne)).2
  have hk_ge_M : M ≤ k := S_k.le_max' M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    by_contra hLM; push Not at hLM; have := hmono L M hLM; linarith), hx_lo⟩)
  have hk2 : x < t₀ * r ^ (k + 1) := by
    by_contra hle; push Not at hle
    have hk1_lt : k + 1 < L := by
      by_contra hge
      have hk_eq : L = k + 1 := by omega
      rw [hk_eq] at hx_hi; linarith
    exact Nat.not_succ_le_self k (S_k.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk1_lt, hle⟩))
  let S := Finset.univ.filter (fun l : Fin L ↦
    t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M))
  have him : S.image (fun l : Fin L ↦ (l : ℕ)) = Finset.Icc (k + 1 - M) k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, S]
    constructor
    · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
      have h1 : (l : ℕ) ≤ k := by
        by_contra hgt; push Not at hgt
        have := hmono (k + 1) l hgt; linarith
      have h2 : k + 1 - M ≤ (l : ℕ) := by
        by_contra hlt; push Not at hlt
        have := hmono ((l : ℕ) + M) k (by omega); linarith
      exact ⟨h2, h1⟩
    · rintro ⟨hm1, hm2⟩
      exact ⟨⟨m, lt_of_le_of_lt hm2 hk_lt⟩,
        ⟨(hmono m k hm2).trans hk1, hk2.trans_le (hmono (k + 1) (m + M) (by omega))⟩, rfl⟩
  rw [← Finset.card_image_of_injective S Fin.val_injective, him, Nat.card_Icc]
  omega

private lemma band_pair_diff_count_le {L M : ℕ} {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : 1 < r)
    {x y : ℝ} (hy_lo : x * r⁻¹ ≤ y) (hy_hi : y ≤ x * r) :
    (Finset.univ.filter (fun l : Fin L ↦
      (t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M)) ∧
        ¬ (t₀ * r ^ (l : ℕ) ≤ y ∧ y < t₀ * r ^ ((l : ℕ) + M)))).card ≤ 1 := by
  by_cases hx : x < t₀
  · have hemp : Finset.univ.filter (fun l : Fin L ↦
        (t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M)) ∧
          ¬ (t₀ * r ^ (l : ℕ) ≤ y ∧ y < t₀ * r ^ ((l : ℕ) + M))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _ ⟨⟨hl, _⟩, _⟩
      have hpow : 1 ≤ r ^ (l : ℕ) := one_le_pow₀ hr.le
      nlinarith
    rw [hemp, Finset.card_empty]; exact zero_le_one
  push Not at hx
  have hmono : ∀ a b : ℕ, a ≤ b → t₀ * r ^ a ≤ t₀ * r ^ b := fun a b hab ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hab) ht₀.le
  have hr_pos : 0 < r := by linarith
  obtain ⟨k, hk1, hk2⟩ := band_interval_exists ht₀ hr hx
  let S := Finset.univ.filter (fun l : Fin L ↦
    (t₀ * r ^ (l : ℕ) ≤ x ∧ x < t₀ * r ^ ((l : ℕ) + M)) ∧
      ¬ (t₀ * r ^ (l : ℕ) ≤ y ∧ y < t₀ * r ^ ((l : ℕ) + M)))
  have hsub_single : ∃ m₀ : ℕ, ∀ l ∈ S, (l : ℕ) = m₀ := by
    by_cases hxy : x ≤ y
    · refine ⟨k + 1 - M, fun l hl ↦ ?_⟩
      obtain ⟨⟨hl1, hl2⟩, hny⟩ := (Finset.mem_filter.mp hl).2
      have hl_le : (l : ℕ) ≤ k := by
        by_contra hgt; push Not at hgt; have := hmono (k + 1) l hgt; linarith
      have hl_ge : k + 1 - M ≤ (l : ℕ) := by
        by_contra hlt; push Not at hlt; have := hmono ((l : ℕ) + M) k (by omega); linarith
      have hy_not_lt : ¬ y < t₀ * r ^ ((l : ℕ) + M) := fun hlt ↦ hny ⟨hl1.trans hxy, hlt⟩
      push Not at hy_not_lt
      have hup : y < t₀ * r ^ (k + 2) := calc
        y ≤ x * r := hy_hi
        _ < (t₀ * r ^ (k + 1)) * r := mul_lt_mul_of_pos_right hk2 hr_pos
        _ = t₀ * r ^ (k + 2) := by rw [pow_succ]; ring
      have hl_lt : (l : ℕ) + M < k + 2 := by
        by_contra hge; push Not at hge
        have := hmono (k + 2) ((l : ℕ) + M) hge; linarith
      omega
    · push Not at hxy
      refine ⟨k, fun l hl ↦ ?_⟩
      obtain ⟨⟨hl1, hl2⟩, hny⟩ := (Finset.mem_filter.mp hl).2
      have hl_le : (l : ℕ) ≤ k := by
        by_contra hgt; push Not at hgt; have := hmono (k + 1) l hgt; linarith
      have hy_not_ge : ¬ t₀ * r ^ (l : ℕ) ≤ y := fun hge ↦ hny ⟨hge, hxy.trans hl2⟩
      push Not at hy_not_ge
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hlo : t₀ * r ^ (k - 1) ≤ y := by
          have hk_eq : k = (k - 1) + 1 := by omega
          calc t₀ * r ^ (k - 1) = (t₀ * r ^ k) * r⁻¹ := by
                conv_lhs => rw [← mul_one (t₀ * r ^ (k - 1))]
                conv_rhs => rw [hk_eq, pow_succ]
                field_simp [hr_pos.ne']
            _ ≤ x * r⁻¹ := mul_le_mul_of_nonneg_right hk1 (inv_nonneg.mpr hr_pos.le)
            _ ≤ y := hy_lo
        have hlt_pow : (l : ℕ) > k - 1 := by
          by_contra hle; push Not at hle
          have := hmono l (k - 1) hle; linarith
        omega
  obtain ⟨m₀, hm₀⟩ := hsub_single
  calc S.card = (S.image (fun l : Fin L ↦ (l : ℕ))).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ({m₀} : Finset ℕ).card := Finset.card_le_card fun m hm ↦ by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_singleton.mpr (hm₀ l hl)
    _ = 1 := Finset.card_singleton m₀

private lemma sum_filter_mem {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (f : α → β) :
    ∑ x ∈ S, f x = ∑ x : α, if x ∈ S then f x else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma band_sum_trace_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n L_cnt M : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ E) (B : Fin L_cnt → Finset (Fin n))
    (hcount_le : ∀ i : Fin n, (Finset.univ.filter (fun l ↦ i ∈ B l)).card ≤ M)
    {H₀ : E →L[ℂ] E} (hH_term_nn : ∀ i : Fin n, 0 ≤ (⟪e i, H₀ (e i)⟫_ℂ).re)
    {M_H : ℝ} (hH₀_tr : (LinearMap.trace ℂ E H₀.toLinearMap).re ≤ M_H) :
    ∑ l : Fin L_cnt, ∑ i ∈ B l, (⟪e i, H₀ (e i)⟫_ℂ).re ≤ (M : ℝ) * M_H := by
  have hswap : ∑ l : Fin L_cnt, ∑ i ∈ B l, (⟪e i, H₀ (e i)⟫_ℂ).re =
      ∑ i : Fin n, ((Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l)).card : ℝ) *
        (⟪e i, H₀ (e i)⟫_ℂ).re := by
    calc ∑ l : Fin L_cnt, ∑ i ∈ B l, (⟪e i, H₀ (e i)⟫_ℂ).re
        = ∑ l : Fin L_cnt, ∑ i : Fin n,
            (if i ∈ B l then (⟪e i, H₀ (e i)⟫_ℂ).re else 0) :=
          Finset.sum_congr rfl fun l _ ↦ sum_filter_mem (B l) _
      _ = ∑ i : Fin n, ∑ l : Fin L_cnt,
            (if i ∈ B l then (⟪e i, H₀ (e i)⟫_ℂ).re else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ _l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l),
            (⟪e i, H₀ (e i)⟫_ℂ).re :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hH_tr_e : ∑ i : Fin n, (⟪e i, H₀ (e i)⟫_ℂ).re ≤ M_H := by
    have h1 := congrArg Complex.re (LinearMap.trace_eq_sum_inner H₀.toLinearMap e)
    rw [Complex.re_sum] at h1
    have h1' : ∑ i : Fin n, (⟪e i, H₀ (e i)⟫_ℂ).re =
        (LinearMap.trace ℂ E H₀.toLinearMap).re := h1.symm
    exact h1'.le.trans hH₀_tr
  calc ∑ i : Fin n, ((Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l)).card : ℝ) *
          (⟪e i, H₀ (e i)⟫_ℂ).re
      ≤ ∑ i : Fin n, (M : ℝ) * (⟪e i, H₀ (e i)⟫_ℂ).re := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hH_term_nn i)
        exact_mod_cast hcount_le i
    _ = (M : ℝ) * ∑ i : Fin n, (⟪e i, H₀ (e i)⟫_ℂ).re := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * M_H := mul_le_mul_of_nonneg_left hH_tr_e (Nat.cast_nonneg M)

end BandSlicingDetail

open BandSlicingDetail TraceDilationDetail

/-- **Connes's geometric spectral band-slicing theorem**:
On a finite-dimensional Hilbert space `E` (`0 < dim E`), given a positive trace-one operator
`G : E →L[ℂ] E`, positive operators `H₀, Y₀ : E →L[ℂ] E`, and `m` contractions
`L j : E →L[ℂ] E` (`‖L j‖ ≤ 1`) nearly preserving `G` in trace norm, there exist a level
`s ≥ t₀` and an orthonormal family `w : Fin k' → E` (`0 < k' ≤ dim E`) of eigenvectors of `G`
with eigenvalues in `[s, (1 + ε_spec) s)` simultaneously satisfying small relative `H₀`, `Y₀`,
and band-leakage bounds. -/
theorem exists_spectral_band_slicing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    (hdim : 0 < Module.finrank ℂ E)
    {G H₀ Y₀ : E →L[ℂ] E}
    (hG_nn : 0 ≤ G) (hG_tr : (LinearMap.trace ℂ E G.toLinearMap).re = 1)
    (hH₀_nn : 0 ≤ H₀) (hY₀_nn : 0 ≤ Y₀)
    {m M : ℕ} (hM_pos : 0 < M)
    (L : Fin m → E →L[ℂ] E) (hL_norm : ∀ j, ‖L j‖ ≤ 1)
    {M_H η_Y ε_L M_H' η_band_Y η_band_L ε_spec η_tail : ℝ}
    (_hMH_nn : 0 ≤ M_H) (_hηY_nn : 0 ≤ η_Y) (_hεL_nn : 0 ≤ ε_L)
    (hMH'_pos : 0 < M_H') (hηbY_pos : 0 < η_band_Y) (hηbL_pos : 0 < η_band_L)
    (hε_spec : 0 < ε_spec) (hη_tail : 0 < η_tail) (hη_tail_lt : η_tail < 1)
    (hH₀_tr : (LinearMap.trace ℂ E H₀.toLinearMap).re ≤ M_H)
    (hY₀_tr : (LinearMap.trace ℂ E Y₀.toLinearMap).re ≤ η_Y)
    (hL_tr : ∀ j : Fin m, ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star (L j) * G * L j - G)).toLinearMap).re ≤ ε_L)
    (hbudget : ((1 + ε_spec) / (1 - η_tail)) *
      (M_H / M_H' + η_Y / η_band_Y +
        ((m : ℝ) / η_band_L) *
          ((1 + ε_spec) / (M : ℝ) +
            2 * (1 - ((1 + ε_spec) ^ ((M : ℝ)⁻¹))⁻¹)⁻¹ *
              Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) < 1) :
    let n : ℕ := Module.finrank ℂ E
    let t₀ : ℝ := η_tail / ((n : ℝ) * (1 + ε_spec))
    ∃ (s : ℝ) (k' : ℕ) (w : Fin k' → E) (d : Fin k' → ℝ),
      t₀ ≤ s ∧ s ≤ 1 ∧ 0 < k' ∧ k' ≤ n ∧
      (∀ α β : Fin k', ⟪w α, w β⟫_ℂ = if α = β then 1 else 0) ∧
      (∀ α : Fin k', G (w α) = (d α : ℂ) • w α ∧ s ≤ d α ∧ d α < (1 + ε_spec) * s) ∧
      (∑ α : Fin k', (⟪w α, H₀ (w α)⟫_ℂ).re ≤ M_H' * s * (k' : ℝ)) ∧
      (∑ α : Fin k', (⟪w α, Y₀ (w α)⟫_ℂ).re ≤ η_band_Y * s * (k' : ℝ)) ∧
      (∑ j : Fin m, ∑ α : Fin k',
        (⟪L j (w α) - ∑ β : Fin k', ⟪w β, L j (w α)⟫_ℂ • w β,
          G (L j (w α) - ∑ β : Fin k', ⟪w β, L j (w α)⟫_ℂ • w β)⟫_ℂ).re ≤
        η_band_L * s * (k' : ℝ)) := by
  intro n t₀
  have hG_sa : IsSelfAdjoint G :=
    ((ContinuousLinearMap.isPositive_iff' G).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hG_nn)).1
  have hG_sym : G.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG_sa
  let e : OrthonormalBasis (Fin n) ℂ E :=
    hG_sym.eigenvectorBasis (rfl : Module.finrank ℂ E = n)
  let lam : Fin n → ℝ := hG_sym.eigenvalues (rfl : Module.finrank ℂ E = n)
  have hG_eig : ∀ i : Fin n, G (e i) = (lam i : ℂ) • e i := fun i ↦ by
    change G.toLinearMap (e i) = algebraMap ℝ ℂ (lam i) • e i
    rw [algebraMap_smul]
    exact hG_sym.apply_eigenvectorBasis rfl i
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    have h1 : ⟪e i, G (e i)⟫_ℂ = (lam i : ℂ) := by
      rw [hG_eig i, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i]; simp
    have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hG_nn).inner_nonneg_right (e i)
    rw [h1, Complex.nonneg_iff] at hpos
    exact hpos.1
  have hlam_sum : ∑ i : Fin n, lam i = 1 := by
    have h1 := LinearMap.trace_eq_sum_inner G.toLinearMap e
    have h2 : ∑ i : Fin n, ⟪e i, G (e i)⟫_ℂ = ∑ i : Fin n, (lam i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hG_eig i, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i]; simp
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    change (LinearMap.trace ℂ E G.toLinearMap).re = _ at h3
    linarith
  have hlam_le1 : ∀ i : Fin n, lam i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)).trans_eq hlam_sum
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hdim
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let r : ℝ := (1 + ε_spec) ^ ((M : ℝ)⁻¹)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by linarith) (inv_pos.mpr hM_posR)
  have hr_pow_M : r ^ M = 1 + ε_spec := by
    have h1 : r ^ (M : ℝ) = 1 + ε_spec := by
      dsimp [r]; rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hM_posR.ne', Real.rpow_one]
    simpa [Real.rpow_natCast] using h1
  have hr_pos : 0 < r := by linarith
  obtain ⟨L_cnt, hL_cnt⟩ := archimedean_pow_gt ht₀_pos hr_gt1 1
  let s : Fin L_cnt → ℝ := fun l ↦ t₀ * r ^ (l : ℕ)
  have hs_pos : ∀ l : Fin L_cnt, 0 < s l := fun l ↦ mul_pos ht₀_pos (pow_pos hr_pos _)
  have hs_ge_t₀ : ∀ l : Fin L_cnt, t₀ ≤ s l := fun l ↦ by
    dsimp [s]; nlinarith [one_le_pow₀ hr_gt1.le (n := (l : ℕ))]
  have hr_mul_s : ∀ l : Fin L_cnt, (1 + ε_spec) * s l = t₀ * r ^ ((l : ℕ) + M) :=
    fun l ↦ by dsimp [s]; rw [pow_add, hr_pow_M]; ring
  let B : Fin L_cnt → Finset (Fin n) := fun l ↦
    Finset.univ.filter (fun i : Fin n ↦ s l ≤ lam i ∧ lam i < (1 + ε_spec) * s l)
  have hB_mem : ∀ l i, i ∈ B l ↔ s l ≤ lam i ∧ lam i < (1 + ε_spec) * s l :=
    fun l i ↦ by simp [B]
  have hcount_le : ∀ i : Fin n,
      (Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l)).card ≤ M := fun i ↦ by
    have heq : Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l) =
        Finset.univ.filter (fun l : Fin L_cnt ↦
          t₀ * r ^ (l : ℕ) ≤ lam i ∧ lam i < t₀ * r ^ ((l : ℕ) + M)) := by
      ext l; simp [hB_mem, s, hr_mul_s]
    rw [heq]
    exact band_interval_count_le ht₀_pos hr_gt1 (lam i)
  have hcount_eq : ∀ i : Fin n, (1 + ε_spec) * t₀ ≤ lam i →
      (Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l)).card = M := fun i hi ↦ by
    have heq : Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l) =
        Finset.univ.filter (fun l : Fin L_cnt ↦
          t₀ * r ^ (l : ℕ) ≤ lam i ∧ lam i < t₀ * r ^ ((l : ℕ) + M)) := by
      ext l; simp [hB_mem, s, hr_mul_s]
    rw [heq]
    refine band_interval_count_eq ht₀_pos hr_gt1 ?_ ((hlam_le1 i).trans_lt hL_cnt)
    rwa [← hr_pow_M, mul_comm] at hi
  let p : Fin L_cnt → ℝ := fun l ↦ s l * ((B l).card : ℝ)
  have hp_sum_ge : (M : ℝ) * (1 - η_tail) / (1 + ε_spec) ≤ ∑ l : Fin L_cnt, p l := by
    have hswap : ∑ l : Fin L_cnt, p l =
        ∑ i : Fin n, ∑ _l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l), s _l := by
      calc ∑ l : Fin L_cnt, s l * ((B l).card : ℝ)
          = ∑ l : Fin L_cnt, ∑ _i ∈ B l, s l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ l : Fin L_cnt, ∑ i : Fin n, (if i ∈ B l then s l else 0) :=
            Finset.sum_congr rfl fun l _ ↦ sum_filter_mem (B l) _
        _ = ∑ i : Fin n, ∑ l : Fin L_cnt, (if i ∈ B l then s l else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    have hsplit_ge : (M : ℝ) * (1 + ε_spec)⁻¹ *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i), lam i) ≤
        ∑ l : Fin L_cnt, p l := by
      rw [hswap]
      have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i),
            (M : ℝ) * ((1 + ε_spec)⁻¹ * lam i) ≤
          ∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l), s l := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i),
              (M : ℝ) * ((1 + ε_spec)⁻¹ * lam i)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i),
                ∑ l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l), s l := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_ge : (1 + ε_spec) * t₀ ≤ lam i := (Finset.mem_filter.mp hi).2
              calc (M : ℝ) * ((1 + ε_spec)⁻¹ * lam i)
                  = ∑ _l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l),
                      ((1 + ε_spec)⁻¹ * lam i) := by
                    rw [Finset.sum_const, hcount_eq i hi_ge, nsmul_eq_mul]
                _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l), s l := by
                    refine Finset.sum_le_sum fun l hl ↦ ?_
                    have hlt := ((hB_mem l i).mp (Finset.mem_filter.mp hl).2).2
                    rw [inv_mul_le_iff₀ (by linarith)]; linarith
          _ ≤ ∑ i : Fin n,
                ∑ l ∈ Finset.univ.filter (fun l : Fin L_cnt ↦ i ∈ B l), s l :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                Finset.sum_nonneg fun l _ ↦ (hs_pos l).le
      simpa [← Finset.mul_sum, mul_assoc] using hsub
    have hkeep_ge : 1 - η_tail ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i), lam i := by
      let S_drop := Finset.univ.filter (fun i : Fin n ↦ ¬ ((1 + ε_spec) * t₀ ≤ lam i))
      have hdrop : ∑ i ∈ S_drop, lam i ≤ η_tail := by
        calc ∑ i ∈ S_drop, lam i
            ≤ ∑ _i ∈ S_drop, ((1 + ε_spec) * t₀) := Finset.sum_le_sum fun i hi ↦ by
                have := (Finset.mem_filter.mp hi).2; push Not at this; linarith
          _ ≤ ∑ _i : Fin n, ((1 + ε_spec) * t₀) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
                positivity
          _ = (n : ℝ) * ((1 + ε_spec) * t₀) := by simp
          _ = η_tail := by dsimp [t₀]; field_simp
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i) lam
      linarith [hlam_sum]
    calc (M : ℝ) * (1 - η_tail) / (1 + ε_spec)
        = (M : ℝ) * (1 + ε_spec)⁻¹ * (1 - η_tail) := by ring
      _ ≤ (M : ℝ) * (1 + ε_spec)⁻¹ *
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 + ε_spec) * t₀ ≤ lam i), lam i) :=
          mul_le_mul_of_nonneg_left hkeep_ge (by positivity)
      _ ≤ ∑ l : Fin L_cnt, p l := hsplit_ge
  have hp_sum_pos : 0 < ∑ l : Fin L_cnt, p l := by
    have h1 : 0 < (M : ℝ) * (1 - η_tail) / (1 + ε_spec) := by
      have : 0 < 1 - η_tail := by linarith
      positivity
    linarith
  have hH₀_term_nn : ∀ i : Fin n, 0 ≤ (⟪e i, H₀ (e i)⟫_ℂ).re := fun i ↦
    (Complex.nonneg_iff.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hH₀_nn).inner_nonneg_right (e i))).1
  have hY₀_term_nn : ∀ i : Fin n, 0 ≤ (⟪e i, Y₀ (e i)⟫_ℂ).re := fun i ↦
    (Complex.nonneg_iff.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hY₀_nn).inner_nonneg_right (e i))).1
  let A_H : Fin L_cnt → ℝ := fun l ↦ ∑ i ∈ B l, (⟪e i, H₀ (e i)⟫_ℂ).re
  let A_Y : Fin L_cnt → ℝ := fun l ↦ ∑ i ∈ B l, (⟪e i, Y₀ (e i)⟫_ℂ).re
  let A_L : Fin L_cnt → ℝ := fun l ↦ ∑ j : Fin m, ∑ i' ∈ B l,
    (⟪L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i,
      G (L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i)⟫_ℂ).re
  have hAH_sum : ∑ l : Fin L_cnt, A_H l ≤ (M : ℝ) * M_H :=
    band_sum_trace_le e B hcount_le hH₀_term_nn hH₀_tr
  have hAY_sum : ∑ l : Fin L_cnt, A_Y l ≤ (M : ℝ) * η_Y :=
    band_sum_trace_le e B hcount_le hY₀_term_nn hY₀_tr
  have hAL_expand : ∀ l j i',
      (⟪L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i,
        G (L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i)⟫_ℂ).re =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ B l),
        lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 := fun l j i' ↦ by
    set v : E := L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i
    have hv_in : ∀ i : Fin n,
        ⟪e i, v⟫_ℂ = if i ∈ B l then 0 else ⟪e i, L j (e i')⟫_ℂ := fun i ↦ by
      dsimp only [v]
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ i₁ ∈ B l, ⟪e i, ⟪e i₁, L j (e i')⟫_ℂ • e i₁⟫_ℂ =
          if i ∈ B l then ⟪e i, L j (e i')⟫_ℂ else 0 := by
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
        split_ifs with hi
        · rw [Finset.sum_eq_single i]
          · simp
          · intro i₁ _ hne; simp [hne.symm]
          · intro hni; exact absurd hi hni
        · refine Finset.sum_eq_zero fun i₁ hi₁ ↦ ?_
          have hne : i ≠ i₁ := fun h ↦ hi (h ▸ hi₁)
          simp [hne]
      rw [hsum]; split_ifs <;> ring
    have hvG : ⟪v, G v⟫_ℂ = ((∑ i : Fin n, lam i * ‖⟪e i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← e.sum_repr' v]
      rw [map_sum, sum_inner]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, hG_eig i, inner_smul_left, inner_smul_right, inner_smul_right,
          orthonormal_iff_ite.mp e.orthonormal i i]
        simp only [↓reduceIte, mul_one]
        rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; ring
      · intro b _ hba
        rw [map_smul, hG_eig b, inner_smul_left, inner_smul_right, inner_smul_right,
          orthonormal_iff_ite.mp e.orthonormal i b]
        simp [hba.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hvG, Complex.ofReal_re,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ B l)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ B l), lam i * ‖⟪e i, v⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hv_in i, (Finset.mem_filter.mp hi).2]
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hv_in i, (Finset.mem_filter.mp hi).2]
  have hAL_sum : ∑ l : Fin L_cnt, A_L l ≤
      (m : ℝ) * ((1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
        (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) := by
    have hper_j : ∀ j : Fin m,
        (∑ l : Fin L_cnt, ∑ i' ∈ B l,
          (⟪L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i,
            G (L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i)⟫_ℂ).re) ≤
        (1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
          (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)) := fun j ↦ by
      have hswap : (∑ l : Fin L_cnt, ∑ i' ∈ B l,
            (⟪L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i,
              G (L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i)⟫_ℂ).re) =
          ∑ i' : Fin n, ∑ i : Fin n,
            ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) *
              lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 := by
        simp_rw [hAL_expand]
        calc ∑ l : Fin L_cnt, ∑ i' ∈ B l,
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ B l),
                lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2
            = ∑ l : Fin L_cnt, ∑ i' : Fin n, ∑ i : Fin n,
                (if i' ∈ B l ∧ i ∉ B l then lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [sum_filter_mem (B l)]
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              by_cases hi' : i' ∈ B l <;> simp [hi', Finset.sum_filter]
          _ = ∑ i' : Fin n, ∑ i : Fin n, ∑ l : Fin L_cnt,
                (if i' ∈ B l ∧ i ∉ B l then lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 else 0) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hswap]
      have hterm_bnd : ∀ i' i : Fin n,
          ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) *
            lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 ≤
          ((1 + ε_spec) * lam i' + (M : ℝ) * (1 - r⁻¹)⁻¹ * |lam i - lam i'|) *
            ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 := fun i' i ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hc1_nn : 0 ≤ (1 + ε_spec) * lam i' := mul_nonneg (by linarith) (hlam_nn i')
        have hinv_pos : 0 < 1 - r⁻¹ := by rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hr_gt1
        by_cases hclose : lam i' * r⁻¹ ≤ lam i ∧ lam i ≤ lam i' * r
        · have hcnt_le1 :
              (Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card ≤ 1 := by
            have heq : Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l) =
                Finset.univ.filter (fun l : Fin L_cnt ↦
                  (t₀ * r ^ (l : ℕ) ≤ lam i' ∧ lam i' < t₀ * r ^ ((l : ℕ) + M)) ∧
                  ¬ (t₀ * r ^ (l : ℕ) ≤ lam i ∧ lam i < t₀ * r ^ ((l : ℕ) + M))) := by
              ext l; simp [hB_mem, s, hr_mul_s]
            rw [heq]
            exact band_pair_diff_count_le ht₀_pos hr_gt1 hclose.1 hclose.2
          have hcntR :
              ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcnt_le1
          have hr_le : r ≤ 1 + ε_spec := by
            dsimp [r]
            have h1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM_pos)
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) h1).trans_eq (Real.rpow_one _)
          calc ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) * lam i
              ≤ 1 * (lam i' * r) := mul_le_mul hcntR hclose.2 (hlam_nn i) zero_le_one
            _ ≤ 1 * (lam i' * (1 + ε_spec)) := by
                rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left hr_le (hlam_nn i')
            _ = (1 + ε_spec) * lam i' := by ring
            _ ≤ (1 + ε_spec) * lam i' + (M : ℝ) * (1 - r⁻¹)⁻¹ * |lam i - lam i'| := by
                linarith [mul_nonneg (mul_nonneg hM_posR.le (inv_nonneg.mpr hinv_pos.le))
                  (abs_nonneg (lam i - lam i'))]
        · have hcnt_leM :
              (Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card ≤ M := by
            have hsub : Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l) ⊆
                Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l) := by
              intro l hl; simp_all
            exact (Finset.card_le_card hsub).trans (hcount_le i')
          have hcntR :
              ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) ≤ M := by
            exact_mod_cast hcnt_leM
          have hfar : (1 - r⁻¹) * lam i ≤ |lam i - lam i'| := by
            rw [not_and_or] at hclose
            rcases hclose with hlt | hgt
            · push Not at hlt
              have h1 : lam i * r < lam i' := (lt_div_iff₀ hr_pos).mp (by rwa [div_eq_mul_inv])
              have h2 : (r - 1) * lam i ≤ lam i' - lam i := by linarith
              have h3 : 1 - r⁻¹ ≤ r - 1 := by
                have hdiff : (r - 1) - (1 - r⁻¹) = (r - 1) ^ 2 / r := by field_simp
                have hnn : 0 ≤ (r - 1) ^ 2 / r := by positivity
                linarith
              calc (1 - r⁻¹) * lam i ≤ (r - 1) * lam i := mul_le_mul_of_nonneg_right h3 (hlam_nn i)
                _ ≤ lam i' - lam i := h2
                _ ≤ |lam i - lam i'| := by rw [abs_sub_comm]; exact le_abs_self _
            · push Not at hgt
              have h1 : lam i' < lam i * r⁻¹ := by
                have := (lt_div_iff₀ hr_pos).mpr hgt
                rwa [div_eq_mul_inv] at this
              calc (1 - r⁻¹) * lam i = lam i - lam i * r⁻¹ := by ring
                _ ≤ lam i - lam i' := by linarith
                _ ≤ |lam i - lam i'| := le_abs_self _
          have hlam_bnd : lam i ≤ (1 - r⁻¹)⁻¹ * |lam i - lam i'| :=
            (le_inv_mul_iff₀ hinv_pos).mpr (by linarith [hfar])
          calc ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) * lam i
              ≤ (M : ℝ) * ((1 - r⁻¹)⁻¹ * |lam i - lam i'|) :=
                mul_le_mul hcntR hlam_bnd (hlam_nn i) hM_posR.le
            _ ≤ (1 + ε_spec) * lam i' + (M : ℝ) * (1 - r⁻¹)⁻¹ * |lam i - lam i'| := by
                linarith
      have hcomm_abs :
          (∑ i' : Fin n, ∑ i : Fin n, |lam i - lam i'| * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2) =
            ∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 :=
        Finset.sum_comm
      calc ∑ i' : Fin n, ∑ i : Fin n,
            ((Finset.univ.filter (fun l : Fin L_cnt ↦ i' ∈ B l ∧ i ∉ B l)).card : ℝ) *
              lam i * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2
          ≤ ∑ i' : Fin n, ∑ i : Fin n,
              ((1 + ε_spec) * lam i' + (M : ℝ) * (1 - r⁻¹)⁻¹ * |lam i - lam i'|) *
                ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun i _ ↦ hterm_bnd i' i
        _ = (1 + ε_spec) * ∑ i' : Fin n, lam i' * ∑ i : Fin n, ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 +
              (M : ℝ) * (1 - r⁻¹)⁻¹ *
                ∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 := by
            rw [← hcomm_abs]
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        _ ≤ (1 + ε_spec) * 1 + (M : ℝ) * (1 - r⁻¹)⁻¹ *
              (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)) := by
            refine add_le_add ?_ ?_
            · have hsum_col :
                  ∑ i' : Fin n, lam i' * ∑ i : Fin n, ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2 ≤ 1 := by
                calc ∑ i' : Fin n, lam i' * ∑ i : Fin n, ‖⟪e i, L j (e i')⟫_ℂ‖ ^ 2
                    ≤ ∑ i' : Fin n, lam i' * 1 := by
                      refine Finset.sum_le_sum fun i' _ ↦
                        mul_le_mul_of_nonneg_left ?_ (hlam_nn i')
                      rw [e.sum_sq_norm_inner_right]
                      have h1 : ‖L j (e i')‖ ≤ 1 :=
                        ((L j).le_opNorm _).trans (by rw [e.norm_eq_one i']; linarith [hL_norm j])
                      nlinarith [norm_nonneg (L j (e i'))]
                  _ = 1 := by simp [hlam_sum]
              exact mul_le_mul_of_nonneg_left hsum_col (by linarith)
            · have hinv_nn : 0 ≤ (M : ℝ) * (1 - r⁻¹)⁻¹ := by
                have hinv_pos : 0 < 1 - r⁻¹ := by rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hr_gt1
                positivity
              exact mul_le_mul_of_nonneg_left
                (abs_diff_lam_norm_inner_sq_le e lam hlam_nn hlam_sum hG_eig hG_sa (L j)
                  (hL_norm j) (hL_tr j))
                hinv_nn
        _ = (1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
              (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)) := by ring
    dsimp only [A_L]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ l : Fin L_cnt, ∑ i' ∈ B l,
          (⟪L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i,
            G (L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i)⟫_ℂ).re
        ≤ ∑ _j : Fin m, ((1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
            (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) :=
          Finset.sum_le_sum fun j _ ↦ hper_j j
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpigeon : ∃ l : Fin L_cnt,
      A_H l / M_H' + A_Y l / η_band_Y + A_L l / η_band_L < p l := by
    by_contra hall; push Not at hall
    have hsum_ge : ∑ l : Fin L_cnt, p l ≤
        ∑ l : Fin L_cnt, (A_H l / M_H' + A_Y l / η_band_Y + A_L l / η_band_L) :=
      Finset.sum_le_sum fun l _ ↦ hall l
    have hsum_le : ∑ l : Fin L_cnt, (A_H l / M_H' + A_Y l / η_band_Y + A_L l / η_band_L) <
        ∑ l : Fin L_cnt, p l := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.sum_div]
      have h1 : (∑ l : Fin L_cnt, A_H l) / M_H' + (∑ l : Fin L_cnt, A_Y l) / η_band_Y +
          (∑ l : Fin L_cnt, A_L l) / η_band_L ≤
          ((M : ℝ) * M_H) / M_H' + ((M : ℝ) * η_Y) / η_band_Y +
            ((m : ℝ) * ((1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
              (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)))) / η_band_L :=
        add_le_add (add_le_add (div_le_div_of_nonneg_right hAH_sum hMH'_pos.le)
          (div_le_div_of_nonneg_right hAY_sum hηbY_pos.le))
          (div_le_div_of_nonneg_right hAL_sum hηbL_pos.le)
      have hR_pos : 0 < (M : ℝ) * (1 - η_tail) / (1 + ε_spec) := by
        have : 0 < 1 - η_tail := by linarith
        positivity
      have hdiv_lt : (((M : ℝ) * M_H) / M_H' + ((M : ℝ) * η_Y) / η_band_Y +
          ((m : ℝ) * ((1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
            (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)))) / η_band_L) /
          ((M : ℝ) * (1 - η_tail) / (1 + ε_spec)) < 1 := by
        have heq : ((((M : ℝ) * M_H) / M_H' + ((M : ℝ) * η_Y) / η_band_Y +
            ((m : ℝ) * ((1 + ε_spec) + (M : ℝ) * (1 - r⁻¹)⁻¹ *
              (2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)))) / η_band_L) /
            ((M : ℝ) * (1 - η_tail) / (1 + ε_spec))) =
            ((1 + ε_spec) / (1 - η_tail)) *
              (M_H / M_H' + η_Y / η_band_Y +
                ((m : ℝ) / η_band_L) *
                  ((1 + ε_spec) / (M : ℝ) +
                    2 * (1 - ((1 + ε_spec) ^ ((M : ℝ)⁻¹))⁻¹)⁻¹ *
                      Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) := by
          have h1e : 1 + ε_spec ≠ 0 := by linarith
          have h1t : 1 - η_tail ≠ 0 := by linarith
          dsimp only [r]
          field_simp [hM_posR.ne', h1e, h1t, hMH'_pos.ne', hηbY_pos.ne', hηbL_pos.ne']
        rw [heq]; exact hbudget
      have hmul_lt := (div_lt_one hR_pos).mp hdiv_lt
      linarith [hp_sum_ge]
    linarith
  obtain ⟨l, hl⟩ := hpigeon
  have hAH_nn : 0 ≤ A_H l := Finset.sum_nonneg fun i _ ↦ hH₀_term_nn i
  have hAY_nn : 0 ≤ A_Y l := Finset.sum_nonneg fun i _ ↦ hY₀_term_nn i
  have hAL_nn : 0 ≤ A_L l := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i' _ ↦
    (Complex.nonneg_iff.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hG_nn).inner_nonneg_right _)).1
  have hp_pos : 0 < p l := by
    have h1 : 0 ≤ A_H l / M_H' + A_Y l / η_band_Y + A_L l / η_band_L := by positivity
    linarith
  have hk'_pos : 0 < (B l).card := by
    by_contra h0; push Not at h0
    have hc0 : (B l).card = 0 := Nat.eq_zero_of_le_zero h0
    simp [p, hc0] at hp_pos
  have hs_l_le1 : s l ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hk'_pos
    exact ((hB_mem l i₀).mp hi₀).1.trans (hlam_le1 i₀)
  let emb : Fin (B l).card ↪ Fin n :=
    ⟨fun α ↦ (B l).orderEmbOfFin rfl α, ((B l).orderEmbOfFin rfl).injective⟩
  have hB_eq_map : B l = Finset.map emb Finset.univ := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
    constructor
    · intro hi
      have hrange : Set.range ((B l).orderEmbOfFin rfl) = (B l : Set (Fin n)) := by simp
      rw [← Finset.mem_coe, ← hrange] at hi
      exact hi
    · rintro ⟨α, rfl⟩
      exact Finset.orderEmbOfFin_mem (B l) rfl α
  refine ⟨s l, (B l).card, fun α ↦ e (emb α), fun α ↦ lam (emb α),
    hs_ge_t₀ l, hs_l_le1, hk'_pos, (Finset.card_le_univ (B l)).trans_eq (Fintype.card_fin n),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro α β
    rw [orthonormal_iff_ite.mp e.orthonormal]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp [hαβ, emb.injective.ne hαβ]
  · intro α
    have hi : emb α ∈ B l := Finset.orderEmbOfFin_mem (B l) rfl α
    exact ⟨hG_eig (emb α), ((hB_mem l (emb α)).mp hi).1, ((hB_mem l (emb α)).mp hi).2⟩
  · have hsum_eq : ∑ α : Fin (B l).card, (⟪e (emb α), H₀ (e (emb α))⟫_ℂ).re = A_H l := by
      dsimp only [A_H]
      rw [← Finset.sum_map Finset.univ emb (fun i ↦ (⟪e i, H₀ (e i)⟫_ℂ).re)]
      exact Finset.sum_congr hB_eq_map.symm fun _ _ ↦ rfl
    rw [hsum_eq]
    have h1 : A_H l / M_H' ≤ p l := by
      have : 0 ≤ A_Y l / η_band_Y + A_L l / η_band_L := by positivity
      linarith
    have h2 := (div_le_iff₀ hMH'_pos).mp h1
    dsimp only [p] at h2; linarith
  · have hsum_eq : ∑ α : Fin (B l).card, (⟪e (emb α), Y₀ (e (emb α))⟫_ℂ).re = A_Y l := by
      dsimp only [A_Y]
      rw [← Finset.sum_map Finset.univ emb (fun i ↦ (⟪e i, Y₀ (e i)⟫_ℂ).re)]
      exact Finset.sum_congr hB_eq_map.symm fun _ _ ↦ rfl
    rw [hsum_eq]
    have h1 : A_Y l / η_band_Y ≤ p l := by
      have : 0 ≤ A_H l / M_H' + A_L l / η_band_L := by positivity
      linarith
    have h2 := (div_le_iff₀ hηbY_pos).mp h1
    dsimp only [p] at h2; linarith
  · have hsum_eq : (∑ j : Fin m, ∑ α : Fin (B l).card,
        (⟪L j (e (emb α)) - ∑ β : Fin (B l).card, ⟪e (emb β), L j (e (emb α))⟫_ℂ • e (emb β),
          G (L j (e (emb α)) -
            ∑ β : Fin (B l).card, ⟪e (emb β), L j (e (emb α))⟫_ℂ • e (emb β))⟫_ℂ).re) = A_L l := by
      dsimp only [A_L]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∀ α : Fin (B l).card,
          ∑ β : Fin (B l).card, ⟪e (emb β), L j (e (emb α))⟫_ℂ • e (emb β) =
          ∑ i ∈ B l, ⟪e i, L j (e (emb α))⟫_ℂ • e i := fun α ↦ by
        rw [← Finset.sum_map Finset.univ emb (fun i ↦ ⟪e i, L j (e (emb α))⟫_ℂ • e i)]
        exact Finset.sum_congr hB_eq_map.symm fun _ _ ↦ rfl
      simp_rw [hinner]
      rw [← Finset.sum_map Finset.univ emb (fun i' ↦
        (⟪L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i,
          G (L j (e i') - ∑ i ∈ B l, ⟪e i, L j (e i')⟫_ℂ • e i)⟫_ℂ).re)]
      exact Finset.sum_congr hB_eq_map.symm fun _ _ ↦ rfl
    rw [hsum_eq]
    have h1 : A_L l / η_band_L ≤ p l := by
      have : 0 ≤ A_H l / M_H' + A_Y l / η_band_Y := by positivity
      linarith
    have h2 := (div_le_iff₀ hηbL_pos).mp h1
    dsimp only [p] at h2; linarith

end VonNeumannAlgebra
