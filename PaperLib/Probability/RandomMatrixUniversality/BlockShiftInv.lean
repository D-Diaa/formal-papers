/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockResCap
public import PaperLib.Probability.RandomMatrixUniversality.BlockLocalCmp

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Shift Invariance for `M_res = N^{5τ}` and Moving Density Center

Combines `BlockLocalCmp.exists_N0_goeCondBlock_localShift_uniform_sub_le`,
`BlockResCap.abs_integral_blockResProd_sub_cap_le`, and quantitative `ρ`-perturbation bounds for
`lorentzTerm` and `blockResProd` to establish `exists_N0_goeCondBlock_localShift_Mres_le`:
for any `E₀'` within `C_E * N^{-1 + 4τ}` of `E ∈ (-2, 2)` and any `E_sh` within `C₁ / N` of
`E₀'`, the conditional GOE block expectations at `E_sh` and `E₀'` differ by at most `ε`
for large `N` (with `ρ₀ = stdSemicircleDensity E`, `M_res ≥ 1`,
`y ∈ extRigidEvent N a K τ`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology BigOperators

namespace ProbabilityTheory

/-! ### 1. Lipschitz bounds for `smoothCap`, finite products, and `lorentzTerm` in `ρ` -/

theorem smoothCap_sub_le {M : ℝ} (hM : 0 < M) (a b : ℝ) :
    |smoothCap M a - smoothCap M b| ≤ |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (smoothCap M) (smoothCapDeriv M) hab
      (continuous_smoothCap hM.ne').continuousOn
      fun t _ ↦ hasDerivAt_smoothCap hM.ne' t
    have hbd := smoothCapDeriv_bounds M c
    have habs : |smoothCapDeriv M c| ≤ 1 := abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩
    have heq : smoothCap M a - smoothCap M b = -(smoothCapDeriv M c * (b - a)) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hc]; field_simp [hne]; ring
    rw [heq, abs_neg, abs_mul, abs_sub_comm a b]
    calc |smoothCapDeriv M c| * |b - a|
        ≤ 1 * |b - a| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |b - a| := one_mul _
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (smoothCap M) (smoothCapDeriv M) hba
      (continuous_smoothCap hM.ne').continuousOn
      fun t _ ↦ hasDerivAt_smoothCap hM.ne' t
    have hbd := smoothCapDeriv_bounds M c
    have habs : |smoothCapDeriv M c| ≤ 1 := abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩
    have heq : smoothCap M a - smoothCap M b = smoothCapDeriv M c * (a - b) := by
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      rw [hc]; field_simp [hne]
    rw [heq, abs_mul]
    calc |smoothCapDeriv M c| * |a - b|
        ≤ 1 * |a - b| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |a - b| := one_mul _

theorem abs_finsetProd_sub_le {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ B) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ (s.card - 1) * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi]
    simp only [Nat.add_sub_cancel]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hgi := hg i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ B :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, 0 ≤ g j ∧ g j ≤ B :=
      fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have ih' := ih hfs hgs
    have hprod_nn : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦ (hfs j hj).1
    have hprod_le : ∏ j ∈ s, f j ≤ B ^ s.card := by
      calc ∏ j ∈ s, f j
          ≤ ∏ _j ∈ s, B :=
            Finset.prod_le_prod₀ (fun j hj ↦ (hfs j hj).1) (fun j hj ↦ (hfs j hj).2)
        _ = B ^ s.card := by simp
    have hsplit : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    have h1 : |(f i - g i) * ∏ j ∈ s, f j| ≤ B ^ s.card * |f i - g i| := by
      rw [abs_mul, abs_of_nonneg hprod_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
    have h2 : |g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| ≤
        B ^ s.card * ∑ j ∈ s, |f j - g j| := by
      rw [abs_mul, abs_of_nonneg hgi.1]
      rcases Finset.eq_empty_or_nonempty s with rfl | hne
      · simp
      · have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hne
        have hpow : B * B ^ (s.card - 1) = B ^ s.card := by
          conv_rhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
        calc g i * |∏ j ∈ s, f j - ∏ j ∈ s, g j|
            ≤ B * (B ^ (s.card - 1) * ∑ j ∈ s, |f j - g j|) :=
              mul_le_mul hgi.2 ih' (abs_nonneg _) hB
          _ = (B * B ^ (s.card - 1)) * ∑ j ∈ s, |f j - g j| := by ring
          _ = B ^ s.card * ∑ j ∈ s, |f j - g j| := by rw [hpow]
    calc |f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j|
        = |(f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| := by
          rw [hsplit]
      _ ≤ |(f i - g i) * ∏ j ∈ s, f j| + |g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| :=
          abs_add_le _ _
      _ ≤ B ^ s.card * |f i - g i| + B ^ s.card * ∑ j ∈ s, |f j - g j| := add_le_add h1 h2
      _ = B ^ s.card * (|f i - g i| + ∑ j ∈ s, |f j - g j|) := by ring

theorem abs_blockResProd_sub_of_im_le {ρ₀ ρ₁ η M D : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hη : 0 ≤ η) (hM : 0 < M)
    (N K k : ℕ) (x : Fin k → ℝ) (E' : ℝ) (u : Fin K → ℝ)
    (hD : ∀ r : Fin k,
      |imResBlk ρ₁ N K (x r) η E' u - imResBlk ρ₀ N K (x r) η E' u| ≤ D) :
    |blockResProd ρ₁ N K k x η M E' u - blockResProd ρ₀ N K k x η M E' u| ≤
      (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * D := by
  by_cases hk : k = 0
  · subst hk; simp [blockResProd_def]
  · have hB_nn : 0 ≤ (4 / 3 : ℝ) * M := by positivity
    rw [blockResProd_def, blockResProd_def]
    have hprod := abs_finsetProd_sub_le (Finset.univ : Finset (Fin k)) hB_nn
      (fun r _ ↦ ⟨smoothCap_nonneg hM (imResBlk_nonneg hρ₁ hη N K (x r) E' u),
        smoothCap_le hM _⟩)
      (fun r _ ↦ ⟨smoothCap_nonneg hM (imResBlk_nonneg hρ₀ hη N K (x r) E' u),
        smoothCap_le hM _⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    have hsum : ∑ r : Fin k, |smoothCap M (imResBlk ρ₁ N K (x r) η E' u) -
        smoothCap M (imResBlk ρ₀ N K (x r) η E' u)| ≤ (k : ℝ) * D := by
      calc ∑ r : Fin k, |smoothCap M (imResBlk ρ₁ N K (x r) η E' u) -
            smoothCap M (imResBlk ρ₀ N K (x r) η E' u)|
          ≤ ∑ r : Fin k, |imResBlk ρ₁ N K (x r) η E' u -
              imResBlk ρ₀ N K (x r) η E' u| :=
            Finset.sum_le_sum fun r _ ↦ smoothCap_sub_le hM _ _
        _ ≤ ∑ _r : Fin k, D := Finset.sum_le_sum fun r _ ↦ hD r
        _ = (k : ℝ) * D := by simp
    calc |∏ r : Fin k, smoothCap M (imResBlk ρ₁ N K (x r) η E' u) -
          ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E' u)|
        ≤ ((4 / 3 : ℝ) * M) ^ (k - 1) *
            ∑ r : Fin k, |smoothCap M (imResBlk ρ₁ N K (x r) η E' u) -
              smoothCap M (imResBlk ρ₀ N K (x r) η E' u)| := hprod
      _ ≤ ((4 / 3 : ℝ) * M) ^ (k - 1) * ((k : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * D := by ring

theorem abs_lorentzTerm_rho_sub_le {ρ₀ ρ₁ η : ℝ} (hρ₀ : 0 ≤ ρ₀) (hη : 0 < η)
    (N : ℕ) (x_val E' t : ℝ) :
    |lorentzTerm ρ₁ N x_val η E' t - lorentzTerm ρ₀ N x_val η E' t| ≤
      |ρ₁ - ρ₀| / η + (ρ₀ / η ^ 2) * (N : ℝ) * |ρ₁ - ρ₀| * |t - E'| := by
  set A₀ : ℝ := x_val - (N : ℝ) * ρ₀ * (t - E')
  set A₁ : ℝ := x_val - (N : ℝ) * ρ₁ * (t - E')
  set D₀ : ℝ := A₀ ^ 2 + η ^ 2
  set D₁ : ℝ := A₁ ^ 2 + η ^ 2
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity
  have hD₁ : 0 < D₁ := by dsimp only [D₁]; positivity
  have hD₀_ge : η ^ 2 ≤ D₀ := by dsimp only [D₀]; linarith [sq_nonneg A₀]
  have hD₁_ge : η ^ 2 ≤ D₁ := by dsimp only [D₁]; linarith [sq_nonneg A₁]
  have hhalf : ∀ A : ℝ, 2 * η * |A| ≤ A ^ 2 + η ^ 2 := fun A ↦ by
    have h : 0 ≤ (|A| - η) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at h
    linarith
  have hsplit : lorentzTerm ρ₁ N x_val η E' t - lorentzTerm ρ₀ N x_val η E' t =
      (ρ₁ - ρ₀) * η / D₁ +
        ρ₀ * η * ((A₀ - A₁) * (A₀ + A₁)) / (D₁ * D₀) := by
    rw [lorentzTerm_def, lorentzTerm_def]
    change ρ₁ * η / D₁ - ρ₀ * η / D₀ = _
    have hD_diff : D₀ - D₁ = (A₀ - A₁) * (A₀ + A₁) := by dsimp only [D₀, D₁]; ring
    rw [← hD_diff]
    field_simp [hD₀.ne', hD₁.ne']
    ring
  have h1 : |(ρ₁ - ρ₀) * η / D₁| ≤ |ρ₁ - ρ₀| / η := by
    rw [abs_div, abs_mul, abs_of_pos hD₁, abs_of_pos hη]
    calc |ρ₁ - ρ₀| * η / D₁
        ≤ |ρ₁ - ρ₀| * η / η ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hη.le) (sq_pos_of_pos hη) hD₁_ge
      _ = |ρ₁ - ρ₀| / η := by field_simp [hη.ne']
  have hAdiff : A₀ - A₁ = (N : ℝ) * (ρ₁ - ρ₀) * (t - E') := by
    dsimp only [A₀, A₁]; ring
  have hA_sum : η * |A₀ + A₁| / (D₁ * D₀) ≤ 1 / η ^ 2 := by
    have hA0 : η * |A₀| / (D₁ * D₀) ≤ 1 / (2 * η ^ 2) := by
      have h0 : 2 * η * |A₀| ≤ D₀ := hhalf A₀
      have h1' : η * |A₀| ≤ D₀ / 2 := by linarith
      calc η * |A₀| / (D₁ * D₀)
          ≤ (D₀ / 2) / (D₁ * D₀) := div_le_div_of_nonneg_right h1' (mul_pos hD₁ hD₀).le
        _ = 1 / (2 * D₁) := by field_simp [hD₀.ne']
        _ ≤ 1 / (2 * η ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hD₁_ge])
    have hA1 : η * |A₁| / (D₁ * D₀) ≤ 1 / (2 * η ^ 2) := by
      have h0 : 2 * η * |A₁| ≤ D₁ := hhalf A₁
      have h1' : η * |A₁| ≤ D₁ / 2 := by linarith
      calc η * |A₁| / (D₁ * D₀)
          ≤ (D₁ / 2) / (D₁ * D₀) := div_le_div_of_nonneg_right h1' (mul_pos hD₁ hD₀).le
        _ = 1 / (2 * D₀) := by field_simp [hD₁.ne']
        _ ≤ 1 / (2 * η ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hD₀_ge])
    calc η * |A₀ + A₁| / (D₁ * D₀)
        ≤ η * (|A₀| + |A₁|) / (D₁ * D₀) := by
          gcongr; exact abs_add_le A₀ A₁
      _ = η * |A₀| / (D₁ * D₀) + η * |A₁| / (D₁ * D₀) := by ring
      _ ≤ 1 / (2 * η ^ 2) + 1 / (2 * η ^ 2) := add_le_add hA0 hA1
      _ = 1 / η ^ 2 := by field_simp [hη.ne']; ring
  have h2 : |ρ₀ * η * ((A₀ - A₁) * (A₀ + A₁)) / (D₁ * D₀)| ≤
      (ρ₀ / η ^ 2) * (N : ℝ) * |ρ₁ - ρ₀| * |t - E'| := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos hD₁ hD₀), abs_of_nonneg hρ₀,
      abs_of_pos hη, hAdiff, abs_mul, abs_mul, Nat.abs_cast]
    calc ρ₀ * η * ((N : ℝ) * |ρ₁ - ρ₀| * |t - E'| * |A₀ + A₁|) / (D₁ * D₀)
        = ρ₀ * (N : ℝ) * |ρ₁ - ρ₀| * |t - E'| *
            (η * |A₀ + A₁| / (D₁ * D₀)) := by ring
      _ ≤ ρ₀ * (N : ℝ) * |ρ₁ - ρ₀| * |t - E'| * (1 / η ^ 2) := by gcongr
      _ = (ρ₀ / η ^ 2) * (N : ℝ) * |ρ₁ - ρ₀| * |t - E'| := by ring
  calc |lorentzTerm ρ₁ N x_val η E' t - lorentzTerm ρ₀ N x_val η E' t|
      = |(ρ₁ - ρ₀) * η / D₁ +
          ρ₀ * η * ((A₀ - A₁) * (A₀ + A₁)) / (D₁ * D₀)| := by rw [hsplit]
    _ ≤ |(ρ₁ - ρ₀) * η / D₁| +
          |ρ₀ * η * ((A₀ - A₁) * (A₀ + A₁)) / (D₁ * D₀)| := abs_add_le _ _
    _ ≤ |ρ₁ - ρ₀| / η +
          (ρ₀ / η ^ 2) * (N : ℝ) * |ρ₁ - ρ₀| * |t - E'| := add_le_add h1 h2

/-! ### 2. Bulk `stdSemicircleDensity` perturbation and conditional block `ρ`-stability -/

theorem abs_stdSemicircleDensity_sub_le {E E' : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (hc : |E' - E| ≤ min (2 + E) (2 - E) / 2) :
    let c_E : ℝ := min (2 + E) (2 - E) / 2
    Real.sqrt (2 * c_E) / (2 * Real.pi) ≤ stdSemicircleDensity E' ∧
    |stdSemicircleDensity E' - stdSemicircleDensity E| ≤
      (1 / (Real.pi * Real.sqrt (2 * c_E))) * |E' - E| := by
  intro c_E
  have hc_pos : 0 < c_E := by
    dsimp only [c_E]
    have h1 : 0 < 2 + E := by linarith [hE.1]
    have h2 : 0 < 2 - E := by linarith [hE.2]
    exact div_pos (lt_min h1 h2) zero_lt_two
  have hmem : ∀ s ∈ Icc (E - c_E) (E + c_E), s ∈ Icc (-2 + c_E) (2 - c_E) := fun s hs ↦ by
    have hmin1 : c_E ≤ (2 + E) / 2 := by
      dsimp only [c_E]; linarith [min_le_left (2 + E) (2 - E)]
    have hmin2 : c_E ≤ (2 - E) / 2 := by
      dsimp only [c_E]; linarith [min_le_right (2 + E) (2 - E)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hE'_mem : E' ∈ Icc (E - c_E) (E + c_E) := by
    have h1 := abs_le.mp hc
    dsimp only [c_E] at h1 ⊢
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hE_mem : E ∈ Icc (E - c_E) (E + c_E) := ⟨by linarith, by linarith⟩
  have hbd_all := stdSemicircleDensity_deriv_bounds_of_margin hc_pos
  have hlow : Real.sqrt (2 * c_E) / (2 * Real.pi) ≤ stdSemicircleDensity E' :=
    (hbd_all E' (hmem E' hE'_mem)).1
  refine ⟨hlow, ?_⟩
  set L : ℝ := 1 / (Real.pi * Real.sqrt (2 * c_E))
  have hmv : ∀ a b : ℝ, a < b →
      a ∈ Icc (E - c_E) (E + c_E) → b ∈ Icc (E - c_E) (E + c_E) →
      |stdSemicircleDensity b - stdSemicircleDensity a| ≤ L * |b - a| := by
    intro a b hab ha hb
    have hseg : Icc a b ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦ by
      have ht_m := hmem t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      exact ⟨by linarith [ht_m.1], by linarith [ht_m.2]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope stdSemicircleDensity
      stdSemicircleDensityDeriv hab continuous_stdSemicircleDensity.continuousOn
      fun t ht ↦ hasDerivAt_stdSemicircleDensity (hseg ⟨ht.1.le, ht.2.le⟩)
    have hξ_mem : ξ ∈ Icc (-2 + c_E) (2 - c_E) :=
      hmem ξ ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩
    have hder := (hbd_all ξ hξ_mem).2.2.1
    have heq : stdSemicircleDensity b - stdSemicircleDensity a =
        stdSemicircleDensityDeriv ξ * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hslope]; field_simp [hne]
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right hder (abs_nonneg _)
  rcases lt_trichotomy E E' with hlt | rfl | hgt
  · exact hmv E E' hlt hE_mem hE'_mem
  · simp
  · rw [abs_sub_comm E' E, abs_sub_comm (stdSemicircleDensity E') (stdSemicircleDensity E)]
    exact hmv E' E hgt hE'_mem hE_mem

private lemma exists_nat_rpow_neg_le_ls {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := -α) (by linarith) (max 0 C / ε)
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1 := hN₀ N ((le_max_right _ _).trans hN)
  have hpow_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  have hpow_inv : (N : ℝ) ^ α = ((N : ℝ) ^ (-α))⁻¹ := by
    rw [← Real.rpow_neg hN_pos.le, neg_neg]
  calc C * (N : ℝ) ^ α ≤ max 0 C * (N : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = max 0 C / (N : ℝ) ^ (-α) := by rw [hpow_inv, div_eq_mul_inv]
    _ ≤ ε := by
        rw [div_le_iff₀ hpow_pos]
        rw [div_le_iff₀ hε] at h1
        linarith

theorem abs_integral_blockResProd_rho_sub_le {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100)
    {k : ℕ} (_hk : 1 ≤ k) {R η M C₀ C₁ C_E ε : ℝ}
    (_hR : 0 ≤ R) (hη : 0 < η) (hM : 0 < M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCE : 0 ≤ C_E) (hε : 0 < ε) {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ {E₀' : ℝ}, |E₀' - E| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
        ∀ (j₀ : Fin K),
          |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀'| ≤
            C₀ * (N : ℝ) ^ (-(3 / 4 : ℝ)) →
        ∀ {E' : ℝ}, |E' - E₀'| ≤ C₁ / (N : ℝ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        |(∫ u, blockResProd (stdSemicircleDensity E) N K k x η M E' u
            ∂(goeCondBlockMeasure ha hN y)) -
         (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M E' u
            ∂(goeCondBlockMeasure ha hN y))| ≤ ε := by
  set ρ_E : ℝ := stdSemicircleDensity E
  have hρE : 0 < ρ_E := stdSemicircleDensity_pos_iff.mpr hE
  set c_E : ℝ := min (2 + E) (2 - E) / 2
  have hcE_pos : 0 < c_E := by
    dsimp only [c_E]
    exact div_pos (lt_min (by linarith [hE.1]) (by linarith [hE.2])) zero_lt_two
  set L_ρ : ℝ := 1 / (Real.pi * Real.sqrt (2 * c_E))
  set C_B : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  set C_lip : ℝ := 2 * Real.pi / Real.sqrt (κ' / 2)
  set C_u : ℝ := 3 * C_B + C_lip + C₀ + C₁
  set C_im : ℝ := (L_ρ * C_E) * (1 / η + (ρ_E / η ^ 2) * C_u)
  set C_prod : ℝ := (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_im
  set B_res : ℝ := ((4 / 3 : ℝ) * M) ^ k
  obtain ⟨N_rig, hN_rig⟩ := uniform_condBlock_rigidity hκ' hτ_pos hτ_le
  obtain ⟨N_cE, _, hN_cE⟩ := exists_nat_rpow_neg_le_ls
    (C := C_E) (α := -(1 : ℝ) + 4 * τ) (ε := c_E) (by linarith) hcE_pos
  obtain ⟨N_kap, _, hN_kap⟩ := exists_nat_rpow_neg_le_ls
    (C := 2) (α := -(1 : ℝ)) (ε := κ') (by norm_num) hκ'.1
  obtain ⟨N_p1, _, hN_p1⟩ := exists_nat_rpow_neg_le_ls
    (C := C_prod) (α := -(2 / 5 : ℝ)) (ε := ε / 2) (by norm_num) (by positivity)
  obtain ⟨N_p2, _, hN_p2⟩ := exists_nat_rpow_neg_le_ls
    (C := 2 * B_res) (α := -(95 : ℝ)) (ε := ε / 2) (by norm_num) (by positivity)
  refine ⟨max 16 (max N_rig (max N_cE (max N_kap (max N_p1 N_p2)))), le_max_left _ _, ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_hi E₀' hE0' j₀ hj₀ E' hE' x _hx y hy
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_rig' := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_cE' := hN_cE N (((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hN_ge))
  have hN_kap' := hN_kap N ((((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge)
  have hN_p1' := hN_p1 N (((((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)).trans hN_ge)
  have hN_p2' := hN_p2 N (((((le_max_right _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)).trans hN_ge)
  have hE0'_cE : |E₀' - E| ≤ c_E := hE0'.trans hN_cE'
  obtain ⟨hρE'_lo, hρ_sub⟩ := abs_stdSemicircleDensity_sub_le hE hE0'_cE
  have hρE' : 0 < stdSemicircleDensity E₀' := lt_of_lt_of_le (by positivity) hρE'_lo
  set ρ' : ℝ := stdSemicircleDensity E₀'
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  let μ := goeCondBlockMeasure ha hN y
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  let f : (Fin K → ℝ) → ℝ := blockResProd ρ_E N K k x η M E'
  let g : (Fin K → ℝ) → ℝ := blockResProd ρ' N K k x η M E'
  have hf_cont : Continuous f :=
    (continuous_blockResProd ρ_E N K k x hη.ne' hM.ne').comp
      (continuous_const.prodMk continuous_id)
  have hg_cont : Continuous g :=
    (continuous_blockResProd ρ' N K k x hη.ne' hM.ne').comp
      (continuous_const.prodMk continuous_id)
  have hf_bd : ∀ u, |f u| ≤ B_res :=
    fun u ↦ abs_blockResProd_le hρE.le hη.le hM N K k x E' u
  have hg_bd : ∀ u, |g u| ≤ B_res :=
    fun u ↦ abs_blockResProd_le hρE'.le hη.le hM N K k x E' u
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable B_res (ae_of_all _ hf_bd)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable B_res (ae_of_all _ hg_bd)
  let S_bad : Set (Fin K → ℝ) := {u : Fin K → ℝ | ∃ j : Fin K,
    3 * bulkRigidityScale N κ' τ < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}
  have hSbad_meas : MeasurableSet S_bad := by
    have heq : S_bad = ⋃ j : Fin K, {u : Fin K → ℝ | 3 * bulkRigidityScale N κ' τ <
        |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
      ext u; simp [S_bad]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply j).sub measurable_const))
  have hSbad_le : μ.real S_bad ≤ (N : ℝ) ^ (-(95 : ℝ)) :=
    hN_rig N a K ha hN hN_rig' ha_lo (by exact_mod_cast haK_hi) hK_hi y hy
  have hκ2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  have hκN2 : 2 ≤ κ' * (N : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hN_pos] at hN_kap'
    linarith
  have haK := le_of_lt hN
  have hgood : ∀ u ∉ S_bad, |f u - g u| ≤ C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
    intro u hu
    have hu_rig : ∀ j : Fin K,
        |u j - classicalIncLoc N (blockIdx haK j)| ≤ 3 * bulkRigidityScale N κ' τ := by
      intro j; by_contra hgt; exact hu ⟨j, not_le.mp hgt⟩
    have hγ_sub : ∀ j : Fin K,
        |classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)| ≤
          C_lip * (K : ℝ) / (N : ℝ) := fun j ↦ by
      have ha_blk : (κ' / 2) * (N : ℝ) ≤ ((blockIdx haK (min j j₀)).val + 1 : ℝ) := by
        have h1 : (a : ℝ) + 1 ≤ ((blockIdx haK (min j j₀)).val + 1 : ℝ) := by
          simp only [blockIdx_def]; exact_mod_cast Nat.succ_le_succ (Nat.le_add_right a _)
        have h2 : (κ' / 2) * (N : ℝ) ≤ κ' * (N : ℝ) := by nlinarith [hκ'.1, hN_pos]
        linarith
      have hb_blk : ((blockIdx haK (max j j₀)).val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
        have hle_aK : (blockIdx haK (max j j₀)).val + 1 ≤ a + K := by
          simp only [blockIdx_def]; omega
        have h1 : ((blockIdx haK (max j j₀)).val + 1 : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
          exact_mod_cast hle_aK
        have h2 : (1 - κ') * (N : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
          nlinarith [hκ'.1, hN_pos]
        linarith
      rcases le_total j j₀ with hle | hge
      · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hmin_eq : min j j₀ = j := min_eq_left hle
        have hmax_eq : max j j₀ = j₀ := max_eq_right hle
        rw [hmin_eq] at ha_blk; rw [hmax_eq] at hb_blk
        have hsp := classicalIncLoc_sub_le_bulk hN1 hκ2_mem hle' ha_blk hb_blk
        have hmono : classicalIncLoc N (blockIdx haK j) ≤
            classicalIncLoc N (blockIdx haK j₀) :=
          (strictMono_classicalIncLoc N).monotone hle'
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
        have hdiff_le :
            (((blockIdx haK j₀).val - (blockIdx haK j).val : ℕ) : ℝ) ≤ (K : ℝ) := by
          simp only [blockIdx_def]; exact_mod_cast (by omega : a + j₀.val - (a + j.val) ≤ K)
        exact hsp.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) hN_pos.le)
      · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hge a
        have hmin_eq : min j j₀ = j₀ := min_eq_right hge
        have hmax_eq : max j j₀ = j := max_eq_left hge
        rw [hmin_eq] at ha_blk; rw [hmax_eq] at hb_blk
        have hsp := classicalIncLoc_sub_le_bulk hN1 hκ2_mem hle' ha_blk hb_blk
        have hmono : classicalIncLoc N (blockIdx haK j₀) ≤
            classicalIncLoc N (blockIdx haK j) :=
          (strictMono_classicalIncLoc N).monotone hle'
        rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
        have hdiff_le :
            (((blockIdx haK j).val - (blockIdx haK j₀).val : ℕ) : ℝ) ≤ (K : ℝ) := by
          simp only [blockIdx_def]; exact_mod_cast (by omega : a + j.val - (a + j₀.val) ≤ K)
        exact hsp.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) hN_pos.le)
    have hpow_34 : ∀ j : Fin K, |u j - E'| ≤ C_u * (N : ℝ) ^ (-(3 / 4 : ℝ)) := fun j ↦ by
      have hbr_le : bulkRigidityScale N κ' τ ≤ C_B * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [bulkRigidityScale_def]
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hκ'.1]) _))
      have hK_div : (K : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc (K : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right hK_hi hN_pos.le
          _ = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
              congr 1; norm_num
      have hN1_34 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      have htri : |u j - E'| ≤
          |u j - classicalIncLoc N (blockIdx haK j)| +
          |classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)| +
          |classicalIncLoc N (blockIdx haK j₀) - E₀'| + |E' - E₀'| := by
        have heq : u j - E' = (u j - classicalIncLoc N (blockIdx haK j)) +
            (classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)) +
            (classicalIncLoc N (blockIdx haK j₀) - E₀') - (E' - E₀') := by ring
        rw [heq]
        have h1 := abs_sub ((u j - classicalIncLoc N (blockIdx haK j)) +
            (classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)) +
            (classicalIncLoc N (blockIdx haK j₀) - E₀')) (E' - E₀')
        have h2 := abs_add_le ((u j - classicalIncLoc N (blockIdx haK j)) +
            (classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)))
            (classicalIncLoc N (blockIdx haK j₀) - E₀')
        have h3 := abs_add_le (u j - classicalIncLoc N (blockIdx haK j))
            (classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀))
        linarith
      have h_rig' : |u j - classicalIncLoc N (blockIdx haK j)| ≤
          3 * C_B * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        (hu_rig j).trans (by linarith)
      have h_lip' :
          |classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)| ≤
            C_lip * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc |classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)|
            ≤ C_lip * ((K : ℝ) / (N : ℝ)) := by rw [← mul_div_assoc]; exact hγ_sub j
          _ ≤ C_lip * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hK_div (by positivity)
      have h_j0' :
          |classicalIncLoc N (blockIdx haK j₀) - E₀'| ≤ C₀ * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        hj₀
      have h_E' : |E' - E₀'| ≤ C₁ * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        hE'.trans (by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          gcongr)
      calc |u j - E'| ≤ 3 * C_B * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
            C_lip * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
            C₀ * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C₁ * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
        _ = C_u * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by dsimp only [C_u]; ring
    have hLρ_nn : 0 ≤ L_ρ := by dsimp only [L_ρ]; positivity
    have hCB_nn : 0 ≤ C_B :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hκ'.1]) _)
    have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
    have hCu_nn : 0 ≤ C_u :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCB_nn) hClip_nn) hC₀) hC₁
    have hCim_nn : 0 ≤ C_im :=
      mul_nonneg (mul_nonneg hLρ_nn hCE)
        (add_nonneg (div_nonneg one_pos.le hη.le)
          (mul_nonneg (div_nonneg hρE.le (sq_nonneg η)) hCu_nn))
    have hCprod_nn : 0 ≤ C_prod :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by positivity) _)) hCim_nn
    have him_diff : ∀ r : Fin k,
        |imResBlk ρ' N K (x r) η E' u - imResBlk ρ_E N K (x r) η E' u| ≤
          C_im * (N : ℝ) ^ (-(2 / 5 : ℝ)) := fun r ↦ by
      rw [imResBlk_def, imResBlk_def, ← Finset.sum_sub_distrib]
      have hLρ_nonneg : 0 ≤ 1 / (Real.pi * Real.sqrt (2 * (min (2 + E) (2 - E) / 2))) := by
        positivity
      have hρ_le : |ρ' - ρ_E| ≤ (L_ρ * C_E) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
        (hρ_sub.trans (mul_le_mul_of_nonneg_left hE0' hLρ_nonneg)).trans_eq
          (by dsimp only [c_E, L_ρ]; ring)
      have hstep2 : ∀ j ∈ blkInSet K,
          |ρ' - ρ_E| / η + (ρ_E / η ^ 2) * (N : ℝ) * |ρ' - ρ_E| * |u j - E'| ≤
          |ρ' - ρ_E| / η + (ρ_E / η ^ 2) * (N : ℝ) * |ρ' - ρ_E| *
            (C_u * (N : ℝ) ^ (-(3 / 4 : ℝ))) := fun j _ ↦
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpow_34 j) (by positivity))
      have hcard : ((blkInSet K).card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hc1 : (blkInSet K).card ≤ K := by
          simpa using Finset.card_le_univ (blkInSet K)
        exact le_trans (by exact_mod_cast hc1) hK_hi
      have hN134 : (N : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
        conv_lhs => left; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hmid_le :
          |ρ' - ρ_E| / η + (ρ_E / η ^ 2) * C_u * (N : ℝ) ^ (1 / 4 : ℝ) * |ρ' - ρ_E| ≤
          (L_ρ * C_E) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) / η +
            (ρ_E / η ^ 2) * C_u * (N : ℝ) ^ (1 / 4 : ℝ) *
              ((L_ρ * C_E) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) :=
        add_le_add (div_le_div_of_nonneg_right hρ_le hη.le)
          (mul_le_mul_of_nonneg_left hρ_le
            (mul_nonneg (mul_nonneg (div_nonneg hρE.le (sq_nonneg η)) hCu_nn)
              (Real.rpow_nonneg hN_pos.le _)))
      have hpowA : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
          (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have hpowB : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
          (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc |∑ j ∈ blkInSet K, (lorentzTerm ρ' N (x r) η E' (u j) -
              lorentzTerm ρ_E N (x r) η E' (u j))|
          ≤ ∑ j ∈ blkInSet K, |lorentzTerm ρ' N (x r) η E' (u j) -
              lorentzTerm ρ_E N (x r) η E' (u j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ blkInSet K, (|ρ' - ρ_E| / η +
              (ρ_E / η ^ 2) * (N : ℝ) * |ρ' - ρ_E| * |u j - E'|) :=
            Finset.sum_le_sum fun j _ ↦ abs_lorentzTerm_rho_sub_le hρE.le hη N (x r) E' (u j)
        _ ≤ ∑ _j ∈ blkInSet K, (|ρ' - ρ_E| / η +
              (ρ_E / η ^ 2) * (N : ℝ) * |ρ' - ρ_E| * (C_u * (N : ℝ) ^ (-(3 / 4 : ℝ)))) :=
            Finset.sum_le_sum hstep2
        _ = ((blkInSet K).card : ℝ) * (|ρ' - ρ_E| / η + (ρ_E / η ^ 2) * C_u *
              ((N : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) * |ρ' - ρ_E|) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((L_ρ * C_E) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) / η +
              (ρ_E / η ^ 2) * C_u * (N : ℝ) ^ (1 / 4 : ℝ) *
                ((L_ρ * C_E) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))) := by
            rw [hN134]
            exact mul_le_mul hcard hmid_le (by positivity) (Real.rpow_nonneg hN_pos.le _)
        _ = (L_ρ * C_E) *
              ((1 / η) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) +
              (ρ_E / η ^ 2) * C_u * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
                (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))) := by ring
        _ ≤ (L_ρ * C_E) * ((1 / η) * (N : ℝ) ^ (-(2 / 5 : ℝ)) +
              (ρ_E / η ^ 2) * C_u * (N : ℝ) ^ (-(2 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hpowA (by positivity))
                (mul_le_mul_of_nonneg_left hpowB
                  (mul_nonneg (div_nonneg hρE.le (sq_nonneg η)) hCu_nn)))
              (mul_nonneg hLρ_nn hCE)
        _ = C_im * (N : ℝ) ^ (-(2 / 5 : ℝ)) := by dsimp only [C_im]; ring
    simpa only [f, g, abs_sub_comm (f u) (g u)] using
      (abs_blockResProd_sub_of_im_le hρE.le hρE'.le hη.le hM N K k x E' u him_diff).trans_eq
        (by dsimp only [C_prod]; ring)
  have hpt : ∀ u, |f u - g u| ≤
      C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) +
        (2 * B_res) * S_bad.indicator (fun _ ↦ (1 : ℝ)) u := fun u ↦ by
    by_cases hu : u ∈ S_bad
    · rw [Set.indicator_of_mem hu, mul_one]
      have htri : |f u - g u| ≤ |f u| + |g u| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f u) (-g u)
      have hLρ_nn : 0 ≤ L_ρ := by dsimp only [L_ρ]; positivity
      have hCB_nn : 0 ≤ C_B :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hκ'.1]) _)
      have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
      have hCu_nn : 0 ≤ C_u :=
        add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCB_nn) hClip_nn) hC₀) hC₁
      have hCim_nn : 0 ≤ C_im :=
        mul_nonneg (mul_nonneg hLρ_nn hCE)
          (add_nonneg (div_nonneg one_pos.le hη.le)
            (mul_nonneg (div_nonneg hρE.le (sq_nonneg η)) hCu_nn))
      have hCprod_nn : 0 ≤ C_prod :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by positivity) _)) hCim_nn
      have hpos : 0 ≤ C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) :=
        mul_nonneg hCprod_nn (by positivity)
      linarith [htri, hf_bd u, hg_bd u]
    · rw [Set.indicator_of_notMem hu, mul_zero, add_zero]
      exact hgood u hu
  have hrhs_int : Integrable (fun u ↦ C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) +
      (2 * B_res) * S_bad.indicator (fun _ ↦ (1 : ℝ)) u) μ :=
    (integrable_const _).add (((integrable_indicator_iff hSbad_meas).mpr
      (integrable_const _).integrableOn).const_mul _)
  calc |∫ u, f u ∂μ - ∫ u, g u ∂μ|
      = |∫ u, (f u - g u) ∂μ| := by rw [integral_sub hf_int hg_int]
    _ ≤ ∫ u, |f u - g u| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ u, (C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) +
          (2 * B_res) * S_bad.indicator (fun _ ↦ (1 : ℝ)) u) ∂μ :=
        integral_mono (hf_int.sub hg_int).abs hrhs_int hpt
    _ = C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) + (2 * B_res) * μ.real S_bad := by
        rw [integral_add (integrable_const _) (((integrable_indicator_iff hSbad_meas).mpr
          (integrable_const _).integrableOn).const_mul _),
          integral_const, integral_const_mul, integral_indicator hSbad_meas,
          setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
          probReal_univ, one_mul, measureReal_def]
    _ ≤ C_prod * (N : ℝ) ^ (-(2 / 5 : ℝ)) +
          (2 * B_res) * (N : ℝ) ^ (-(95 : ℝ)) := by gcongr
    _ ≤ ε / 2 + ε / 2 := add_le_add hN_p1' hN_p2'
    _ = ε := add_halves ε

/-! ### 3. Main Link 1 theorem: `exists_N0_goeCondBlock_localShift_Mres_le` -/

theorem exists_N0_goeCondBlock_localShift_Mres_le {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100)
    {k : ℕ} (hk : 1 ≤ k) {R η C₀ C₁ C_E ε : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCE : 0 ≤ C_E) (hε : 0 < ε) {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ (M_res : ℝ), (N : ℝ) ^ (5 * τ) ≤ M_res →
        ∀ {E₀' : ℝ}, |E₀' - E| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
        ∀ (j₀ : Fin K), K / 4 ≤ j₀.val → j₀.val + K / 4 < K →
        |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀'| ≤ C₀ / (N : ℝ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {E_sh : ℝ}, |E_sh - E₀'| ≤ C₁ / (N : ℝ) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        |(∫ u, blockResProd (stdSemicircleDensity E) N K k x η M_res E_sh u
            ∂(goeCondBlockMeasure ha hN y)) -
         (∫ u, blockResProd (stdSemicircleDensity E) N K k x η M_res E₀' u
            ∂(goeCondBlockMeasure ha hN y))| ≤ ε := by
  set ρ_E : ℝ := stdSemicircleDensity E
  have hρE : 0 < ρ_E := stdSemicircleDensity_pos_iff.mpr hE
  set c_E : ℝ := min (2 + E) (2 - E) / 2
  have hcE_pos : 0 < c_E := by
    dsimp only [c_E]
    exact div_pos (lt_min (by linarith [hE.1]) (by linarith [hE.2])) zero_lt_two
  set c_ρ : ℝ := Real.sqrt (2 * c_E) / (2 * Real.pi)
  have hcρ_pos : 0 < c_ρ := by positivity
  obtain ⟨N_cap, C_cap, _, _hCcap_pos, hcap⟩ :=
    abs_integral_blockResProd_sub_cap_le hκ' hτ_pos hτ_le hk hρE hη hR.le
  set M₀ : ℝ := max 1 (5 * C_cap / ε)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  have hcap_bd : C_cap / M₀ ≤ ε / 5 := by
    have hge : 5 * C_cap / ε ≤ M₀ := le_max_right _ _
    rw [div_le_iff₀ hM₀_pos]
    have := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ ε / 5)
    have heq : (ε / 5) * (5 * C_cap / ε) = C_cap := by field_simp [hε.ne']
    linarith
  obtain ⟨N_loc, C_loc, _, hCloc_pos, hloc⟩ :=
    exists_N0_goeCondBlock_localShift_uniform_sub_le hκ' hτ_pos hτ_le hk
      hcρ_pos hR hη hM₀_pos hC₀ hC₁
  obtain ⟨N_rho, _, hrho⟩ := abs_integral_blockResProd_rho_sub_le hκ' hτ_pos hτ_le hk
    hR.le hη hM₀_pos hC₀ hC₁ hCE (by positivity : 0 < ε / 5) hE
  obtain ⟨N_cE, _, hcE⟩ := exists_nat_rpow_neg_le_ls
    (C := C_E) (α := -(1 : ℝ) + 4 * τ) (ε := c_E) (by linarith) hcE_pos
  obtain ⟨N_sep, _, hsep_small⟩ := exists_nat_rpow_neg_le_ls
    (C := R / ρ_E + C₀ + C₁) (α := -(1 / 4 : ℝ)) (ε := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨N_log_raw, hNlog_raw⟩ := exists_nat_gt (Real.exp ((5 * C_loc / ε) ^ 2))
  set N_log : ℕ := max 3 N_log_raw
  obtain ⟨N_M_raw, hNM_raw⟩ := exists_nat_gt (M₀ ^ (5 * τ)⁻¹)
  set N_M : ℕ := max 1 N_M_raw
  refine ⟨max 5308416 (max N_cap (max N_loc (max N_rho (max N_cE (max N_sep (max N_log N_M)))))),
    (by norm_num : 16 ≤ 5308416).trans (le_max_left _ _), ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi M_res hM_res
    E₀' hE0' j₀ hj₀_lo hj₀_hi hj₀ x hx E_sh hE_sh y hy
  have hN48 : 5308416 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_cap : N_cap ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_loc : N_loc ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_rho : N_rho ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_cE : N_cE ≤ N :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_sep : N_sep ≤ N :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_log : N_log ≤ N :=
    (((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_M : N_M ≤ N :=
    (((((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hM₀_le_Mres : M₀ ≤ M_res := by
    have h1 : M₀ ^ (5 * τ)⁻¹ ≤ (N : ℝ) :=
      hNM_raw.le.trans (by exact_mod_cast (le_max_right 1 N_M_raw).trans hN_M)
    have h2 : (M₀ ^ (5 * τ)⁻¹) ^ (5 * τ) ≤ (N : ℝ) ^ (5 * τ) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul hM₀_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
    exact h2.trans hM_res
  have hcρ_le : c_ρ ≤ stdSemicircleDensity E₀' :=
    (abs_stdSemicircleDensity_sub_le hE (hE0'.trans (hcE N hN_cE))).1
  have hsep_N :
      (R / ρ_E + C₀ + C₁) / (N : ℝ) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hpow :
        (N : ℝ) ^ (-(1 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc (R / ρ_E + C₀ + C₁) / (N : ℝ)
        = (R / ρ_E + C₀ + C₁) * (N : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ = ((R / ρ_E + C₀ + C₁) * (N : ℝ) ^ (-(1 / 4 : ℝ))) *
            (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hpow]; ring
      _ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hsep_small N hN_sep) (by positivity)
  have hK4_lo : (7 / 64 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ ((K / 4 : ℕ) : ℝ) := by
    have hK24 : (24 : ℝ) ≤ (K : ℝ) := by
      have h48 : (48 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow4 : (48 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : 5308416 ≤ N)
        calc (48 : ℝ) = ((48 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
      linarith
    have hK24_nat : 24 ≤ K := by exact_mod_cast hK24
    have hk_le : 7 * K ≤ 32 * (K / 4) := by omega
    have : 7 * (K : ℝ) ≤ 32 * ((K / 4 : ℕ) : ℝ) := by exact_mod_cast hk_le
    linarith
  have hgap_L : (5 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockIdx (le_of_lt hN) j₀) -
        classicalIncLoc N (blockLeftIdx ha hN).1 := by
    have hle : (blockLeftIdx ha hN).1 ≤ blockIdx (le_of_lt hN) j₀ := by
      rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have hsub := classicalIncLoc_sub_ge hN1 hle
    have hdiff : K / 4 ≤ (blockIdx (le_of_lt hN) j₀).val - (blockLeftIdx ha hN).1.val := by
      rw [blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have hrp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    calc (5 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        ≤ (21 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 3 * ((7 / 64 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by rw [← hrp]; ring
      _ ≤ Real.pi * ((K / 4 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hpi hK4_lo (by positivity) (by positivity))
            hN_pos.le
      _ ≤ Real.pi *
            (((blockIdx (le_of_lt hN) j₀).val -
              (blockLeftIdx ha hN).1.val : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hdiff) Real.pi_pos.le) hN_pos.le
      _ ≤ _ := hsub
  have hgap_R : (5 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 -
        classicalIncLoc N (blockIdx (le_of_lt hN) j₀) := by
    have hle : blockIdx (le_of_lt hN) j₀ ≤ (blockRightIdx hN).1 := by
      rw [Fin.le_def, blockRightIdx_def, blockIdx_def]; dsimp; omega
    have hsub := classicalIncLoc_sub_ge hN1 hle
    have hdiff : K / 4 ≤ (blockRightIdx hN).1.val - (blockIdx (le_of_lt hN) j₀).val := by
      rw [blockRightIdx_def, blockIdx_def]; dsimp; omega
    have hrp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    calc (5 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        ≤ (21 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 3 * ((7 / 64 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by rw [← hrp]; ring
      _ ≤ Real.pi * ((K / 4 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hpi hK4_lo (by positivity) (by positivity))
            hN_pos.le
      _ ≤ Real.pi *
            (((blockRightIdx hN).1.val -
              (blockIdx (le_of_lt hN) j₀).val : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hdiff) Real.pi_pos.le) hN_pos.le
      _ ≤ _ := hsub
  have hsep_E0' : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ_E) ≤
      min (E₀' - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E₀') := by
    have hsum_le : C₀ / (N : ℝ) + R / ((N : ℝ) * ρ_E) ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hle :
          C₀ / (N : ℝ) + R / ((N : ℝ) * ρ_E) ≤ (R / ρ_E + C₀ + C₁) / (N : ℝ) := by
        have h1 :
            C₀ / (N : ℝ) + R / ((N : ℝ) * ρ_E) = (R / ρ_E + C₀) / (N : ℝ) := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      exact hle.trans hsep_N
    have h1 := (abs_le.mp hj₀).1
    have h2 := (abs_le.mp hj₀).2
    refine le_min ?_ ?_ <;> linarith [hgap_L, hgap_R, hsum_le]
  have hsep_Esh : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ_E) ≤
      min (E_sh - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E_sh) := by
    have hsum_le : C₀ / (N : ℝ) + C₁ / (N : ℝ) + R / ((N : ℝ) * ρ_E) ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have heq : C₀ / (N : ℝ) + C₁ / (N : ℝ) + R / ((N : ℝ) * ρ_E) =
          (R / ρ_E + C₀ + C₁) / (N : ℝ) := by ring
      linarith [hsep_N]
    have h1 := (abs_le.mp hj₀).1
    have h2 := (abs_le.mp hj₀).2
    have h3 := (abs_le.mp hE_sh).1
    have h4 := (abs_le.mp hE_sh).2
    refine le_min ?_ ?_ <;> linarith [hgap_L, hgap_R, hsum_le]
  have hcap_Esh : |(∫ u, blockResProd ρ_E N K k x η M_res E_sh u
          ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, blockResProd ρ_E N K k x η M₀ E_sh u
          ∂(goeCondBlockMeasure ha hN y))| ≤ ε / 5 :=
    (hcap N a K ha hN hN_cap ha_lo haK_hi hK_hi hy x hx hM₀_pos hM₀_le_Mres hsep_Esh).trans
      hcap_bd
  have hcap_E0' : |(∫ u, blockResProd ρ_E N K k x η M_res E₀' u
          ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, blockResProd ρ_E N K k x η M₀ E₀' u
          ∂(goeCondBlockMeasure ha hN y))| ≤ ε / 5 :=
    (hcap N a K ha hN hN_cap ha_lo haK_hi hK_hi hy x hx hM₀_pos hM₀_le_Mres hsep_E0').trans
      hcap_bd
  have hj₀_34 : |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀'| ≤
      C₀ * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact hj₀.trans (by rw [div_eq_mul_inv, ← Real.rpow_neg_one]; gcongr; norm_num)
  have hrho_Esh : |(∫ u, blockResProd ρ_E N K k x η M₀ E_sh u
          ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E_sh u
          ∂(goeCondBlockMeasure ha hN y))| ≤ ε / 5 :=
    hrho N a K ha hN hN_rho ha_lo haK_hi hK_hi hE0' j₀ hj₀_34 hE_sh x hx hy
  have hrho_E0' : |(∫ u, blockResProd ρ_E N K k x η M₀ E₀' u
          ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E₀' u
          ∂(goeCondBlockMeasure ha hN y))| ≤ ε / 5 :=
    hrho N a K ha hN hN_rho ha_lo haK_hi hK_hi hE0' j₀ hj₀_34
      (by simp only [sub_self, abs_zero]; positivity) x hx hy
  have hloc_bd : |(∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E_sh u
          ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E₀' u
          ∂(goeCondBlockMeasure ha hN y))| ≤ ε / 5 := by
    have hlog_gt : Real.exp ((5 * C_loc / ε) ^ 2) < (N : ℝ) :=
      lt_of_lt_of_le hNlog_raw (by exact_mod_cast (le_max_right 3 N_log_raw).trans hN_log)
    have hlog_ge : (5 * C_loc / ε) ^ 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hlog_gt
      rw [Real.log_exp] at h
      exact h.le
    have hsqrt_ge : 5 * C_loc / ε ≤ Real.sqrt (Real.log (N : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
      lt_of_lt_of_le (by positivity) hsqrt_ge
    have hdiv : C_loc / Real.sqrt (Real.log (N : ℝ)) ≤ ε / 5 := by
      rw [div_le_iff₀ hsqrt_pos]
      have := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ ε / 5)
      have heq : (ε / 5) * (5 * C_loc / ε) = C_loc := by field_simp [hε.ne']
      linarith
    exact (hloc N a K ha hN hN_loc ha_lo haK_hi hK_lo hK_hi hcρ_le j₀ hj₀_lo hj₀_hi hj₀
      x hx hE_sh hy).trans hdiv
  have htri1 := abs_sub_le
    (∫ u, blockResProd ρ_E N K k x η M_res E_sh u ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M₀ E_sh u ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M_res E₀' u ∂(goeCondBlockMeasure ha hN y))
  have htri2 := abs_sub_le
    (∫ u, blockResProd ρ_E N K k x η M₀ E_sh u ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E_sh u
      ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M_res E₀' u ∂(goeCondBlockMeasure ha hN y))
  have htri3 := abs_sub_le
    (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E_sh u
      ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E₀' u
      ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M_res E₀' u ∂(goeCondBlockMeasure ha hN y))
  have htri4 := abs_sub_le
    (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E₀' u
      ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M₀ E₀' u ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M_res E₀' u ∂(goeCondBlockMeasure ha hN y))
  rw [abs_sub_comm (∫ u, blockResProd (stdSemicircleDensity E₀') N K k x η M₀ E₀' u
      ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M₀ E₀' u ∂(goeCondBlockMeasure ha hN y))] at htri4
  rw [abs_sub_comm (∫ u, blockResProd ρ_E N K k x η M₀ E₀' u
      ∂(goeCondBlockMeasure ha hN y))
    (∫ u, blockResProd ρ_E N K k x η M_res E₀' u ∂(goeCondBlockMeasure ha hN y))] at htri4
  linarith

end ProbabilityTheory
