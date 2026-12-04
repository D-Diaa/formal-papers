module

public import PaperLib.Analysis.Fourier.CanonicalProduct

import PaperLib.Analysis.Fourier.PaleyWienerEntire
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# The 1D Beurling–Seip Nonharmonic Exponential Riesz-Sequence Theorem

This module proves the one-dimensional Beurling–Seip nonharmonic exponential Riesz-sequence
theorem and its subcritical failure (sharpness) theorem on bounded intervals $[a, b] \subset
\mathbb{R}$ under standard Lean axioms, complementing the oversampled Duffin–Schaeffer frame
theorem (`PaperLib.Analysis.Fourier.DuffinSchaeffer`) and building on the bounded-interval
exponential families and centered canonical infinite products in
`PaperLib.Analysis.Fourier.CanonicalProduct`.

Given parameters $\alpha > 0$, $L \ge 0$, and $\varepsilon > 0$, recall that a real sequence
$(x_j)_{j \in \mathbb{Z}}$ satisfies `Fourier.IsUniformDensitySeq α L ε x` if $|x_j - x_k| \ge
\alpha$ for all $j \ne k$ and $|x_j - j\varepsilon| \le L$ for all $j \in \mathbb{Z}$ (uniform
density $D = 1/\varepsilon$):
1. **Sub-Nyquist Paley–Wiener biorthogonal dual family**: when $\varepsilon > 1$, rescaling $w =
   (z - x_n)/\varepsilon$ leaves bandwidth room $\eta = \pi - \pi/\varepsilon > 0$; multiplying
   `Fourier.canonicalProduct` by $(\mathrm{sinc}((\eta / P)(z - x_n)))^P$ ($P = M + 2$) produces
   entire functions $H_n$ of exponential type $\le \pi$ with $|H_n(x)| \le C_1 (1 + |x - x_n|)^{-2}$
   on $\mathbb{R}$ and $H_n(x_j) = \delta_{j,n}$. By the converse Paley–Wiener theorem and
   Plancherel's identity, their inverse Fourier transforms form a Bessel biorthogonal family in
   $L^2([-\pi, \pi], \mathbb{C})$, yielding uniform Riesz-sequence bounds
   (`exists_rieszSequence_bounds_expIccPiLp_of_isUniformDensitySeq`,
   `exists_rieszSequence_bounds_expIccLp_of_isUniformDensitySeq`, and
   `exists_l2_integral_bounds_of_isUniformDensitySeq`).
2. **Subcritical failure / sharpness**: when $0 < \varepsilon < 1$ (or $b - a < 2\pi/\varepsilon$),
   removing $x_0$ produces a nonzero element of $L^2([-\pi, \pi], \mathbb{C})$ whose
   Fourier–Laplace transform vanishes on an $(\alpha, L + \varepsilon, \varepsilon)$-uniform-density
   sequence of subcritical exponential type $\pi < \pi/\varepsilon$, contradicting Beurling
   uniqueness (`not_isRieszSequence_expIccPiLp_of_isUniformDensitySeq_of_lt_one`,
   `not_isRieszSequence_expIccLp_of_isUniformDensitySeq_of_lt`).

## Main declarations

* `Fourier.exists_rieszSequence_bounds_expIccPiLp_of_isUniformDensitySeq`,
  `Fourier.exists_rieszSequence_bounds_expIccLp_of_isUniformDensitySeq`,
  `Fourier.exists_l2_integral_bounds_of_isUniformDensitySeq`
* `Fourier.not_isRieszSequence_expIccPiLp_of_isUniformDensitySeq_of_lt_one`,
  `Fourier.not_isRieszSequence_expIccLp_of_isUniformDensitySeq_of_lt`
* `Fourier.isUniformDensitySeq_two_lattice`,
  `Fourier.exists_rieszSequence_bounds_two_lattice`,
  `Fourier.not_isRieszSequence_expIccPiLp_half_lattice`
-/

public noncomputable section

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate lp

namespace Fourier

/-! ### 1. Beurling–Seip nonharmonic Riesz-sequence theorem on `[-π, π]` and `[a, b]` -/

section BeurlingSeipRiesz

private lemma isUniformDensitySeq_rescale_gt_one {α L ε : ℝ} (hε : 1 < ε)
    {x : ℤ → ℝ} (hx : IsUniformDensitySeq α L ε x) (n : ℤ) :
    let d : ℤ → ℝ := fun j ↦ (x (n + j) - x n) / ε
    (∀ j : ℤ, j ≠ 0 → α / ε ≤ |d j|) ∧
      (∀ j : ℤ, j ≠ 0 → |d j - (j : ℝ)| ≤ 2 * L / ε) := by
  intro d
  have hε0 : 0 < ε := by linarith
  refine ⟨fun j hj ↦ ?_, fun j _ ↦ ?_⟩
  · have hne : n + j ≠ n := fun h ↦ hj (by omega)
    have hsep := hx.sep hne
    dsimp only [d]
    rw [abs_div, abs_of_pos hε0]
    exact div_le_div_of_nonneg_right hsep hε0.le
  · have h1 := hx.dev (n + j)
    have h2 := hx.dev n
    have heq : (x (n + j) - x n) / ε - (j : ℝ) =
        ((x (n + j) - ((n + j : ℤ) : ℝ) * ε) - (x n - (n : ℝ) * ε)) / ε := by
      push_cast; field_simp [hε0.ne']; ring
    dsimp only [d]
    rw [heq, abs_div, abs_of_pos hε0]
    calc |(x (n + j) - ((n + j : ℤ) : ℝ) * ε) - (x n - (n : ℝ) * ε)| / ε
        ≤ (|x (n + j) - ((n + j : ℤ) : ℝ) * ε| + |x n - (n : ℝ) * ε|) / ε :=
          div_le_div_of_nonneg_right (abs_sub _ _) hε0.le
      _ ≤ (L + L) / ε := div_le_div_of_nonneg_right (add_le_add h1 h2) hε0.le
      _ = 2 * L / ε := by ring

private lemma rpow_neg_four_eq_inv_sq_sq (u : ℝ) :
    (1 + ‖u‖) ^ (-4 : ℝ) = (((1 + ‖u‖) ^ 2)⁻¹) ^ 2 := by
  have hpos : 0 < 1 + ‖u‖ := by positivity
  rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num]

private lemma rint_pos : 0 < ∫ u : ℝ, (1 + ‖u‖) ^ (-4 : ℝ) := by
  have hint4 : Integrable (fun u : ℝ ↦ (1 + ‖u‖) ^ (-4 : ℝ)) volume :=
    integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 4)
  have hlow : (2 : ℝ)⁻¹ ^ (4 : ℕ) ≤ ∫ u : ℝ, (1 + ‖u‖) ^ (-4 : ℝ) := by
    have hint_icc : IntegrableOn (fun u : ℝ ↦ (1 + ‖u‖) ^ (-4 : ℝ)) (Set.Icc 0 1) volume :=
      hint4.integrableOn
    have h1 : ∫ _ in Set.Icc (0 : ℝ) 1, ((2 : ℝ)⁻¹ ^ (4 : ℕ)) ≤
        ∫ u in Set.Icc (0 : ℝ) 1, (1 + ‖u‖) ^ (-4 : ℝ) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_icc
        measurableSet_Icc fun u hu ↦ ?_
      have hu1 : 1 + ‖u‖ ≤ 2 := by
        rw [Real.norm_of_nonneg hu.1]; linarith [hu.2]
      have hpos : 0 < 1 + ‖u‖ := by positivity
      rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos hu1) 4
    have h2 : ∫ u in Set.Icc (0 : ℝ) 1, (1 + ‖u‖) ^ (-4 : ℝ) ≤
        ∫ u : ℝ, (1 + ‖u‖) ^ (-4 : ℝ) :=
      setIntegral_le_integral hint4 (.of_forall fun u ↦ Real.rpow_nonneg (by positivity) _)
    have hconst : ∫ _ in Set.Icc (0 : ℝ) 1, ((2 : ℝ)⁻¹ ^ (4 : ℕ)) = (2 : ℝ)⁻¹ ^ (4 : ℕ) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
      simp
    linarith
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (4 : ℕ) by positivity]

private lemma schur_row_sum_bound {L ε C_int R_int C_gram S_tail B_dual : ℝ}
    {N_schur : ℕ} (hε0 : 0 < ε) (hC_gram_nn : 0 ≤ C_gram) (hC_int_sq_nn : 0 ≤ C_int ^ 2 * R_int)
    (hN_def : (N_schur : ℝ) = (Nat.ceil (4 * L / ε) : ℝ) + 2)
    (hS_tail_def : S_tail = ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hB_dual_def : B_dual = (2 * Real.pi)⁻¹ * ((2 * (N_schur : ℝ) + 1) * (C_int ^ 2 * R_int) +
      8 * C_gram * (2 / ε) ^ 2 * (2 * S_tail)))
    {x : ℤ → ℝ} (hx_dev : ∀ j : ℤ, |x j - (j : ℝ) * ε| ≤ L)
    {g : ℤ → Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))}
    (hg_norm_sq : ∀ n : ℤ, ‖g n‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * (C_int ^ 2 * R_int))
    (hg_off_diag : ∀ m n : ℤ, m ≠ n →
      ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ (2 * Real.pi)⁻¹ * (8 * C_gram * (|x m - x n| ^ 2)⁻¹))
    (S : Finset ℤ) (m : ℤ) :
    ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ B_dual := by
  classical
  let S_near : Finset ℤ := S.filter (fun n ↦ |(m - n : ℤ)| ≤ (N_schur : ℤ))
  let S_far : Finset ℤ := S.filter (fun n ↦ ¬ |(m - n : ℤ)| ≤ (N_schur : ℤ))
  have hsum_split : ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ =
      (∑ n ∈ S_near, ‖(⟪g m, g n⟫_ℂ : ℂ)‖) + ∑ n ∈ S_far, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ :=
    (Finset.sum_filter_add_sum_filter_not S (fun n ↦ |(m - n : ℤ)| ≤ (N_schur : ℤ))
      (fun n ↦ ‖(⟪g m, g n⟫_ℂ : ℂ)‖)).symm
  have hnear_sub : S_near ⊆ Finset.Icc (m - (N_schur : ℤ)) (m + (N_schur : ℤ)) := fun n hn ↦ by
    have hle := abs_le.mp (Finset.mem_filter.mp hn).2
    rw [Finset.mem_Icc]
    omega
  have hnear_card : (S_near.card : ℝ) ≤ 2 * (N_schur : ℝ) + 1 := by
    have hc : S_near.card ≤ (Finset.Icc (m - (N_schur : ℤ)) (m + (N_schur : ℤ))).card :=
      Finset.card_le_card hnear_sub
    rw [Int.card_Icc] at hc
    have hc' : S_near.card ≤ 2 * N_schur + 1 := by omega
    exact_mod_cast hc'
  have hnear_bd : ∑ n ∈ S_near, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * ((2 * (N_schur : ℝ) + 1) * (C_int ^ 2 * R_int)) := by
    let D_diag : ℝ := (2 * Real.pi)⁻¹ * (C_int ^ 2 * R_int)
    have hD_diag_nn : 0 ≤ D_diag := mul_nonneg (by positivity) hC_int_sq_nn
    have hpt : ∀ n ∈ S_near, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ D_diag := fun n _ ↦ by
      have hcs : ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ ‖g m‖ * ‖g n‖ := norm_inner_le_norm (g m) (g n)
      have hm := Real.sqrt_le_sqrt (hg_norm_sq m)
      have hn := Real.sqrt_le_sqrt (hg_norm_sq n)
      rw [Real.sqrt_sq (norm_nonneg _)] at hm hn
      calc ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ ‖g m‖ * ‖g n‖ := hcs
        _ ≤ Real.sqrt D_diag * Real.sqrt D_diag :=
            mul_le_mul hm hn (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = D_diag := Real.mul_self_sqrt hD_diag_nn
    calc ∑ n ∈ S_near, ‖(⟪g m, g n⟫_ℂ : ℂ)‖
        ≤ ∑ _ ∈ S_near, D_diag := Finset.sum_le_sum hpt
      _ = (S_near.card : ℝ) * D_diag := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N_schur : ℝ) + 1) * D_diag :=
          mul_le_mul_of_nonneg_right hnear_card hD_diag_nn
      _ = (2 * Real.pi)⁻¹ * ((2 * (N_schur : ℝ) + 1) * (C_int ^ 2 * R_int)) := by
          dsimp only [D_diag]; ring
  have hfar_bd : ∑ n ∈ S_far, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2 * (2 * S_tail)) := by
    have hsum_rpow : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
      have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      simpa using (summable_nat_add_iff 1).mpr hs
    have hsep_far : ∀ n ∈ S_far,
        m ≠ n ∧ ((|(m - n : ℤ)| : ℝ) / 2) * ε ≤ |x m - x n| := fun n hn ↦ by
      have hgt : (N_schur : ℤ) < |(m - n : ℤ)| := lt_of_not_ge (Finset.mem_filter.mp hn).2
      have hne : m ≠ n := by intro heq; subst heq; simp at hgt; omega
      have hN_ge : 4 * L / ε ≤ (N_schur : ℝ) := by
        have hc : 4 * L / ε ≤ (Nat.ceil (4 * L / ε) : ℝ) := Nat.le_ceil _
        linarith
      have h4L_le : 4 * L / ε ≤ (|(m - n : ℤ)| : ℝ) := by
        have h1 : (N_schur : ℝ) < (|(m - n : ℤ)| : ℝ) := by exact_mod_cast hgt
        linarith
      have h2L : 2 * L ≤ ((|(m - n : ℤ)| : ℝ) / 2) * ε := by
        have h1 : (4 * L / ε) * (ε / 2) ≤ (|(m - n : ℤ)| : ℝ) * (ε / 2) :=
          mul_le_mul_of_nonneg_right h4L_le (by positivity)
        have h2 : (4 * L / ε) * (ε / 2) = 2 * L := by field_simp [hε0.ne']; ring
        linarith
      have htri : (|(m - n : ℤ)| : ℝ) * ε - |x m - x n| ≤ 2 * L := by
        have heq : (m - n : ℝ) * ε - (x m - x n) =
            ((m : ℝ) * ε - x m) - ((n : ℝ) * ε - x n) := by ring
        have h1 : |(m - n : ℝ) * ε| - |x m - x n| ≤ |(m - n : ℝ) * ε - (x m - x n)| :=
          abs_sub_abs_le_abs_sub _ _
        have h2 : |(m - n : ℝ) * ε - (x m - x n)| ≤ 2 * L := by
          rw [heq]
          calc |((m : ℝ) * ε - x m) - ((n : ℝ) * ε - x n)|
              ≤ |(m : ℝ) * ε - x m| + |(n : ℝ) * ε - x n| := abs_sub _ _
            _ = |x m - (m : ℝ) * ε| + |x n - (n : ℝ) * ε| := by
                rw [abs_sub_comm (x m), abs_sub_comm (x n)]
            _ ≤ L + L := add_le_add (hx_dev m) (hx_dev n)
            _ = 2 * L := by ring
        have h3 : |(m - n : ℝ) * ε| = (|(m - n : ℤ)| : ℝ) * ε := by
          rw [abs_mul, abs_of_pos hε0]
          push_cast
          rfl
        linarith
      exact ⟨hne, by linarith⟩
    let S_pos : Finset ℤ := S_far.filter (fun n ↦ m < n)
    let S_neg : Finset ℤ := S_far.filter (fun n ↦ ¬ m < n)
    have hsum_pn : ∑ n ∈ S_far, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) =
        (∑ n ∈ S_pos, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ)) +
          ∑ n ∈ S_neg, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not S_far (fun n ↦ m < n)
        (fun n ↦ (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ))).symm
    have hterm_bd : ∀ n ∈ S_far, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤
        (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2) * (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) :=
      fun n hn ↦ by
        obtain ⟨hne, hdx⟩ := hsep_far n hn
        have hk_pos : (0 : ℝ) < (|(m - n : ℤ)| : ℝ) := by
          exact_mod_cast abs_pos.mpr (sub_ne_zero.mpr hne)
        have hinv_sq : (|x m - x n| ^ 2)⁻¹ ≤ (2 / ε) ^ 2 * (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) := by
          have h1 : ((|(m - n : ℤ)| : ℝ) / 2 * ε) ^ 2 ≤ |x m - x n| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdx 2
          have hinv := inv_anti₀ (by positivity) h1
          have hrpow : (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) = ((|(m - n : ℤ)| : ℝ) ^ 2)⁻¹ := by
            rw [Real.rpow_neg hk_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
          have hrw : (((|(m - n : ℤ)| : ℝ) / 2 * ε) ^ 2)⁻¹ =
              (2 / ε) ^ 2 * (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) := by
            rw [hrpow]
            field_simp [hk_pos.ne', hε0.ne']
          exact hinv.trans_eq hrw
        calc ‖(⟪g m, g n⟫_ℂ : ℂ)‖
            ≤ (2 * Real.pi)⁻¹ * (8 * C_gram * (|x m - x n| ^ 2)⁻¹) := hg_off_diag m n hne
          _ ≤ (2 * Real.pi)⁻¹ * (8 * C_gram * ((2 / ε) ^ 2 * (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv_sq (mul_nonneg (by norm_num) hC_gram_nn))
                (by positivity)
          _ = (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2) * (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) :=
              by ring
    have hpos_sum : ∑ n ∈ S_pos, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) ≤ S_tail := by
      let φ : ℤ → ℕ := fun n ↦ Int.toNat (n - m - 1)
      have hφ_inj : Set.InjOn φ S_pos := fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hn₁).2
        have h2 := (Finset.mem_filter.mp hn₂).2
        dsimp only [φ] at heq; omega
      have hsum_eq : ∑ n ∈ S_pos, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) =
          ∑ k ∈ S_pos.image φ, ((k : ℝ) + 1) ^ (-2 : ℝ) := by
        rw [Finset.sum_image hφ_inj]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hgt := (Finset.mem_filter.mp hn).2
        have hcast : ((φ n : ℕ) : ℝ) + 1 = (|(m - n : ℤ)| : ℝ) := by
          dsimp only [φ]
          have hgt' : m < n := hgt
          have h2 : |(m - n : ℤ)| = -(m - n) := abs_of_neg (sub_neg.mpr hgt')
          have h3 : ((Int.toNat (n - m - 1) : ℤ) + 1 : ℤ) = |(m - n : ℤ)| := by omega
          exact_mod_cast h3
        rw [hcast]
      rw [hsum_eq, hS_tail_def]
      exact hsum_rpow.sum_le_tsum (S_pos.image φ) fun _ _ ↦ by positivity
    have hneg_sum : ∑ n ∈ S_neg, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) ≤ S_tail := by
      let φ : ℤ → ℕ := fun n ↦ Int.toNat (m - n - 1)
      have hφ_inj : Set.InjOn φ S_neg := fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hn₁).2
        have h2 := (Finset.mem_filter.mp hn₂).2
        have hne1 := (hsep_far n₁ (Finset.mem_filter.mp hn₁).1).1
        have hne2 := (hsep_far n₂ (Finset.mem_filter.mp hn₂).1).1
        dsimp only [φ] at heq; omega
      have hsum_eq : ∑ n ∈ S_neg, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) =
          ∑ k ∈ S_neg.image φ, ((k : ℝ) + 1) ^ (-2 : ℝ) := by
        rw [Finset.sum_image hφ_inj]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnotgt := (Finset.mem_filter.mp hn).2
        have hne := (hsep_far n (Finset.mem_filter.mp hn).1).1
        have hlt : n < m := lt_of_le_of_ne (not_lt.mp hnotgt) (Ne.symm hne)
        have hcast : ((φ n : ℕ) : ℝ) + 1 = (|(m - n : ℤ)| : ℝ) := by
          dsimp only [φ]
          have h2 : |(m - n : ℤ)| = m - n := abs_of_pos (sub_pos.mpr hlt)
          have h3 : ((Int.toNat (m - n - 1) : ℤ) + 1 : ℤ) = |(m - n : ℤ)| := by omega
          exact_mod_cast h3
        rw [hcast]
      rw [hsum_eq, hS_tail_def]
      exact hsum_rpow.sum_le_tsum (S_neg.image φ) fun _ _ ↦ by positivity
    calc ∑ n ∈ S_far, ‖(⟪g m, g n⟫_ℂ : ℂ)‖
        ≤ ∑ n ∈ S_far, (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2) *
            (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hterm_bd
      _ = (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2) *
            ∑ n ∈ S_far, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ) := by rw [← Finset.mul_sum]
      _ = (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2) *
            ((∑ n ∈ S_pos, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ)) +
              ∑ n ∈ S_neg, (|(m - n : ℤ)| : ℝ) ^ (-2 : ℝ)) := by rw [hsum_pn]
      _ ≤ (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2) * (S_tail + S_tail) :=
          mul_le_mul_of_nonneg_left (add_le_add hpos_sum hneg_sum) (by positivity)
      _ = (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2 * (2 * S_tail)) := by ring
  calc ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖
      = (∑ n ∈ S_near, ‖(⟪g m, g n⟫_ℂ : ℂ)‖) + ∑ n ∈ S_far, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ := hsum_split
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * (N_schur : ℝ) + 1) * (C_int ^ 2 * R_int)) +
          (2 * Real.pi)⁻¹ * (8 * C_gram * (2 / ε) ^ 2 * (2 * S_tail)) :=
        add_le_add hnear_bd hfar_bd
    _ = B_dual := by rw [hB_dual_def]; ring

private lemma schur_bessel_of_row_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {g : ℤ → H} {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ S : Finset ℤ, ∀ m ∈ S, ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ B) :
    InnerProductSpace.IsBesselFamily ℂ g B := by
  have hfin_synth : ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      ‖∑ n ∈ S, c n • g n‖ ^ 2 ≤ B * ∑ n ∈ S, ‖c n‖ ^ 2 := fun S c ↦ by
    have hre : ‖∑ n ∈ S, c n • g n‖ ^ 2 =
        RCLike.re ⟪∑ m ∈ S, c m • g m, ∑ n ∈ S, c n • g n⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    have hexpand : ‖∑ n ∈ S, c n • g n‖ ^ 2 ≤
        ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ := by
      rw [hre, sum_inner]
      calc (∑ m ∈ S, ⟪c m • g m, ∑ n ∈ S, c n • g n⟫_ℂ).re
          ≤ ‖∑ m ∈ S, ⟪c m • g m, ∑ n ∈ S, c n • g n⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖∑ m ∈ S, ∑ n ∈ S, (star (c m) * c n) * ⟪g m, g n⟫_ℂ‖ := by
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [inner_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, Complex.star_def]; ring
        _ ≤ ∑ m ∈ S, ‖∑ n ∈ S, (star (c m) * c n) * ⟪g m, g n⟫_ℂ‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ S, ∑ n ∈ S, ‖(star (c m) * c n) * ⟪g m, g n⟫_ℂ‖ :=
            Finset.sum_le_sum fun m _ ↦ norm_sum_le _ _
        _ = ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, norm_mul, norm_star]
    have hamgm : ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤
        (1 / 2) * ∑ m ∈ S, ∑ n ∈ S, (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hsq : ‖c m‖ * ‖c n‖ ≤ (1 / 2) * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) := by
        nlinarith [sq_nonneg (‖c m‖ - ‖c n‖)]
      calc ‖c m‖ * ‖c n‖ * ‖(⟪g m, g n⟫_ℂ : ℂ)‖
          ≤ ((1 / 2) * (‖c m‖ ^ 2 + ‖c n‖ ^ 2)) * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ = (1 / 2) * ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ‖(⟪g m, g n⟫_ℂ : ℂ)‖) := by ring
    have hsplit : (1 / 2) * ∑ m ∈ S, ∑ n ∈ S, (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ =
        (1 / 2) * ((∑ m ∈ S, ‖c m‖ ^ 2 * ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖) +
          ∑ n ∈ S, ‖c n‖ ^ 2 * ∑ m ∈ S, ‖(⟪g n, g m⟫_ℂ : ℂ)‖) := by
      have h1 : ∀ m n : ℤ,
          (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ =
            ‖c m‖ ^ 2 * ‖(⟪g m, g n⟫_ℂ : ℂ)‖ + ‖c n‖ ^ 2 * ‖(⟪g n, g m⟫_ℂ : ℂ)‖ := fun m n ↦ by
        have hsymm : ‖(⟪g m, g n⟫_ℂ : ℂ)‖ = ‖(⟪g n, g m⟫_ℂ : ℂ)‖ := by
          rw [← inner_conj_symm, RCLike.norm_conj]
        rw [add_mul, hsymm]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S) (t := S) (f := fun m n ↦ ‖c n‖ ^ 2 * ‖(⟪g n, g m⟫_ℂ : ℂ)‖)]
      simp_rw [← Finset.mul_sum]
    have hbd_rows : (1 / 2) * ((∑ m ∈ S, ‖c m‖ ^ 2 * ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖) +
          ∑ n ∈ S, ‖c n‖ ^ 2 * ∑ m ∈ S, ‖(⟪g n, g m⟫_ℂ : ℂ)‖) ≤
        B * ∑ n ∈ S, ‖c n‖ ^ 2 := by
      have h1 : ∑ m ∈ S, ‖c m‖ ^ 2 * ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤
          ∑ m ∈ S, ‖c m‖ ^ 2 * B :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hrow S m hm) (sq_nonneg _)
      have h2 : ∑ n ∈ S, ‖c n‖ ^ 2 * ∑ m ∈ S, ‖(⟪g n, g m⟫_ℂ : ℂ)‖ ≤
          ∑ n ∈ S, ‖c n‖ ^ 2 * B :=
        Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hrow S n hn) (sq_nonneg _)
      have h3 : ∑ m ∈ S, ‖c m‖ ^ 2 * B = B * ∑ m ∈ S, ‖c m‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
      linarith
    exact hexpand.trans (hamgm.trans (hsplit.symm ▸ hbd_rows))
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨hB, fun x ↦ ?_⟩
  have hfin : ∀ S : Finset ℤ, ∑ n ∈ S, ‖(⟪g n, x⟫_ℂ : ℂ)‖ ^ 2 ≤ B * ‖x‖ ^ 2 := fun S ↦ by
    let c : ℤ → ℂ := fun n ↦ ⟪g n, x⟫_ℂ
    set y : H := ∑ n ∈ S, c n • g n
    have hy_inner : ⟪y, x⟫_ℂ = ((∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [y]
      rw [sum_inner]
      have hterm : ∀ n ∈ S, ⟪c n • g n, x⟫_ℂ = ((‖c n‖ ^ 2 : ℝ) : ℂ) := fun n _ ↦ by
        rw [inner_smul_left]
        dsimp only [c]
        rw [← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
      rw [Finset.sum_congr rfl hterm]
      push_cast; rfl
    have hnorm_sum : ∑ n ∈ S, ‖c n‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
      calc ∑ n ∈ S, ‖c n‖ ^ 2 = ‖((∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        _ = ‖⟪y, x⟫_ℂ‖ := by rw [hy_inner]
        _ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
    have hsq : (∑ n ∈ S, ‖c n‖ ^ 2) ^ 2 ≤ (‖y‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnorm_sum 2
    have hy_sq : ‖y‖ ^ 2 ≤ B * ∑ n ∈ S, ‖c n‖ ^ 2 := hfin_synth S c
    by_cases h0 : ∑ n ∈ S, ‖c n‖ ^ 2 = 0
    · rw [h0]; positivity
    · have hpos : 0 < ∑ n ∈ S, ‖c n‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
      have hmul : (∑ n ∈ S, ‖c n‖ ^ 2) * (∑ n ∈ S, ‖c n‖ ^ 2) ≤
          (∑ n ∈ S, ‖c n‖ ^ 2) * (B * ‖x‖ ^ 2) := by
        calc (∑ n ∈ S, ‖c n‖ ^ 2) * (∑ n ∈ S, ‖c n‖ ^ 2)
            = (∑ n ∈ S, ‖c n‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (‖y‖ * ‖x‖) ^ 2 := hsq
          _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
          _ ≤ (B * ∑ n ∈ S, ‖c n‖ ^ 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hy_sq (sq_nonneg _)
          _ = (∑ n ∈ S, ‖c n‖ ^ 2) * (B * ‖x‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul hpos
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

private lemma off_diag_gram_integral_bound {C_int x₁ x₂ : ℝ} (hC_int_nn : 0 ≤ C_int)
    (hdx_pos : 0 < |x₁ - x₂|) {h₁ h₂ : ℝ → ℂ}
    (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume)
    (hb₁ : ∀ t : ℝ, ‖h₁ t‖ ≤ C_int * ((1 + |t - x₁|) ^ 2)⁻¹)
    (hb₂ : ∀ t : ℝ, ‖h₂ t‖ ≤ C_int * ((1 + |t - x₂|) ^ 2)⁻¹) :
    ‖∫ t : ℝ, h₂ t * star (h₁ t)‖ ≤
      8 * (C_int ^ 2 * ∫ t : ℝ, (1 + ‖t‖) ^ (-2 : ℝ)) * (|x₁ - x₂| ^ 2)⁻¹ := by
  have hint_prod : Integrable (fun t : ℝ ↦ h₂ t * star (h₁ t)) volume :=
    hh₂.integrable_mul hh₁.star
  have hinv_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |x₁ - x₂| / 2 ≤ max a b →
      ((1 + a) ^ 2)⁻¹ * ((1 + b) ^ 2)⁻¹ ≤
        4 * (|x₁ - x₂| ^ 2)⁻¹ * (((1 + a) ^ 2)⁻¹ + ((1 + b) ^ 2)⁻¹) := by
    intro a b ha hb hmax
    by_cases hA : |x₁ - x₂| / 2 ≤ a
    · have hA1 : |x₁ - x₂| / 2 ≤ 1 + a := by linarith
      have hsq : (|x₁ - x₂| / 2) ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ (by positivity) hA1 2
      have hinvA : ((1 + a) ^ 2)⁻¹ ≤ 4 * (|x₁ - x₂| ^ 2)⁻¹ := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        have h4 : (4 * (|x₁ - x₂| ^ 2)⁻¹)⁻¹ = (|x₁ - x₂| / 2) ^ 2 := by
          field_simp [hdx_pos.ne']; ring
        rw [h4]; exact hsq
      calc ((1 + a) ^ 2)⁻¹ * ((1 + b) ^ 2)⁻¹
          ≤ (4 * (|x₁ - x₂| ^ 2)⁻¹) * ((1 + b) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hinvA (by positivity)
        _ ≤ 4 * (|x₁ - x₂| ^ 2)⁻¹ * (((1 + a) ^ 2)⁻¹ + ((1 + b) ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [inv_nonneg.mpr (sq_nonneg (1 + a))]
    · have hB : |x₁ - x₂| / 2 ≤ b := by
        have hlt : a < |x₁ - x₂| / 2 := lt_of_not_ge hA
        rcases le_max_iff.mp hmax with h1 | h2
        · exact absurd h1 (not_le.mpr hlt)
        · exact h2
      have hB1 : |x₁ - x₂| / 2 ≤ 1 + b := by linarith
      have hsq : (|x₁ - x₂| / 2) ^ 2 ≤ (1 + b) ^ 2 := pow_le_pow_left₀ (by positivity) hB1 2
      have hinvB : ((1 + b) ^ 2)⁻¹ ≤ 4 * (|x₁ - x₂| ^ 2)⁻¹ := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        have h4 : (4 * (|x₁ - x₂| ^ 2)⁻¹)⁻¹ = (|x₁ - x₂| / 2) ^ 2 := by
          field_simp [hdx_pos.ne']; ring
        rw [h4]; exact hsq
      calc ((1 + a) ^ 2)⁻¹ * ((1 + b) ^ 2)⁻¹
          ≤ ((1 + a) ^ 2)⁻¹ * (4 * (|x₁ - x₂| ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinvB (by positivity)
        _ = 4 * (|x₁ - x₂| ^ 2)⁻¹ * ((1 + a) ^ 2)⁻¹ := by ring
        _ ≤ 4 * (|x₁ - x₂| ^ 2)⁻¹ * (((1 + a) ^ 2)⁻¹ + ((1 + b) ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [inv_nonneg.mpr (sq_nonneg (1 + b))]
  have hbound_pt : ∀ t : ℝ,
      ‖h₂ t * star (h₁ t)‖ ≤
        4 * C_int ^ 2 * (|x₁ - x₂| ^ 2)⁻¹ *
          (((1 + |t - x₂|) ^ 2)⁻¹ + ((1 + |t - x₁|) ^ 2)⁻¹) := fun t ↦ by
    rw [norm_mul, norm_star]
    have hmax : |x₁ - x₂| / 2 ≤ max |t - x₂| |t - x₁| := by
      have htri : |x₁ - x₂| ≤ |t - x₂| + |t - x₁| := by
        rw [show x₁ - x₂ = (t - x₂) - (t - x₁) by ring]
        exact abs_sub _ _
      linarith [le_max_left |t - x₂| |t - x₁|, le_max_right |t - x₂| |t - x₁|]
    have hab_le := hinv_le |t - x₂| |t - x₁| (abs_nonneg _) (abs_nonneg _) hmax
    calc ‖h₂ t‖ * ‖h₁ t‖
        ≤ (C_int * ((1 + |t - x₂|) ^ 2)⁻¹) * (C_int * ((1 + |t - x₁|) ^ 2)⁻¹) :=
          mul_le_mul (hb₂ t) (hb₁ t) (norm_nonneg _) (mul_nonneg hC_int_nn (by positivity))
      _ = C_int ^ 2 * (((1 + |t - x₂|) ^ 2)⁻¹ * ((1 + |t - x₁|) ^ 2)⁻¹) := by ring
      _ ≤ C_int ^ 2 * (4 * (|x₁ - x₂| ^ 2)⁻¹ *
            (((1 + |t - x₂|) ^ 2)⁻¹ + ((1 + |t - x₁|) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left hab_le (sq_nonneg _)
      _ = 4 * C_int ^ 2 * (|x₁ - x₂| ^ 2)⁻¹ *
            (((1 + |t - x₂|) ^ 2)⁻¹ + ((1 + |t - x₁|) ^ 2)⁻¹) := by ring
  have hint2 : Integrable (fun u : ℝ ↦ ((1 + |u|) ^ 2)⁻¹) volume := by
    have h := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
      (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
    refine h.congr (.of_forall fun u ↦ ?_)
    have hpos : 0 < 1 + ‖u‖ := by positivity
    dsimp only
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs]
  have hint_shift : ∀ c : ℝ,
      (∫ t : ℝ, ((1 + |t - c|) ^ 2)⁻¹) = ∫ u : ℝ, (1 + ‖u‖) ^ (-2 : ℝ) := fun c ↦ by
    have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) c
    rw [hsub]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hpos : 0 < 1 + ‖u‖ := by positivity
    dsimp only
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs]
  have hint_sum_int : Integrable (fun t : ℝ ↦
      4 * C_int ^ 2 * (|x₁ - x₂| ^ 2)⁻¹ *
        (((1 + |t - x₂|) ^ 2)⁻¹ + ((1 + |t - x₁|) ^ 2)⁻¹)) volume :=
    ((hint2.comp_sub_right x₂).add (hint2.comp_sub_right x₁)).const_mul _
  calc ‖∫ t : ℝ, h₂ t * star (h₁ t)‖
      ≤ ∫ t : ℝ, ‖h₂ t * star (h₁ t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, 4 * C_int ^ 2 * (|x₁ - x₂| ^ 2)⁻¹ *
          (((1 + |t - x₂|) ^ 2)⁻¹ + ((1 + |t - x₁|) ^ 2)⁻¹) :=
        integral_mono hint_prod.norm hint_sum_int hbound_pt
    _ = 4 * C_int ^ 2 * (|x₁ - x₂| ^ 2)⁻¹ *
          ((∫ t : ℝ, ((1 + |t - x₂|) ^ 2)⁻¹) + ∫ t : ℝ, ((1 + |t - x₁|) ^ 2)⁻¹) := by
        rw [integral_const_mul, integral_add (hint2.comp_sub_right x₂) (hint2.comp_sub_right x₁)]
    _ = 8 * (C_int ^ 2 * ∫ t : ℝ, (1 + ‖t‖) ^ (-2 : ℝ)) * (|x₁ - x₂| ^ 2)⁻¹ := by
        rw [hint_shift x₂, hint_shift x₁]; ring

/-- Given `ε > 1` and `(α, L, ε)`-uniform-density `x : ℤ → ℝ`, there exists `B_dual > 0`
depending only on `(α, L, ε)` such that every `x` admits a biorthogonal dual family
`g : ℤ → L²([-π, π], ℂ)` which is itself a `B_dual`-Bessel family and satisfies
`⟪expIccPiLp (x j), g n⟫_ℂ = δ_{j,n}`. -/
private lemma exists_bessel_biorthogonal_dual_family_expIccPiLp {α L ε : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hε : 1 < ε) :
    ∃ B_dual : ℝ, 0 < B_dual ∧ ∀ x : ℤ → ℝ, IsUniformDensitySeq α L ε x →
      ∃ g : ℤ → Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)),
        InnerProductSpace.IsBesselFamily ℂ g B_dual ∧
        (∀ j n : ℤ, ⟪expIccPiLp (x j), g n⟫_ℂ = if j = n then 1 else 0) := by
  classical
  have hε0 : 0 < ε := by linarith
  let α₀ : ℝ := α / ε
  let L₀ : ℝ := 2 * L / ε
  have hα₀ : 0 < α₀ := div_pos hα hε0
  have hL₀ : 0 ≤ L₀ := div_nonneg (mul_nonneg zero_le_two hL) hε0.le
  obtain ⟨C₀, M, hC₀_pos, hG_bd⟩ := exists_canonicalProduct_poly_exp_bound hα₀ hL₀
  let P : ℕ := M + 2
  have hP_ge2 : 2 ≤ P := Nat.le_add_left 2 M
  let η : ℝ := Real.pi * (1 - 1 / ε)
  have hη_pos : 0 < η := by
    have h1 : 1 / ε < 1 := (div_lt_one hε0).mpr hε
    have h2 : 0 < 1 - 1 / ε := sub_pos.mpr h1
    exact mul_pos Real.pi_pos h2
  let ρ : ℝ := η / (P : ℝ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hρ_pos : 0 < ρ := div_pos hη_pos hP_pos
  let Cs_ρ : ℝ := 2 * (min ρ 1)⁻¹
  have hCs_ρ_pos : 0 < Cs_ρ := by positivity
  let C_int : ℝ := C₀ * max (1 / ε) 1 ^ M * Cs_ρ ^ P
  have hC_int_pos : 0 < C_int := by positivity
  let R_int : ℝ := ∫ u : ℝ, (1 + ‖u‖) ^ (-4 : ℝ)
  have hR_int_pos : 0 < R_int := rint_pos
  let N_schur : ℕ := Nat.ceil (4 * L / ε) + 2
  let S_tail : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ)
  have hS_tail_nn : 0 ≤ S_tail := tsum_nonneg fun _ ↦ by positivity
  let C_gram : ℝ := C_int ^ 2 * ∫ t : ℝ, (1 + ‖t‖) ^ (-2 : ℝ)
  have hC_gram_nn : 0 ≤ C_gram :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
  let B_dual : ℝ :=
    (2 * Real.pi)⁻¹ * ((2 * (N_schur : ℝ) + 1) * (C_int ^ 2 * R_int) +
      8 * C_gram * (2 / ε) ^ 2 * (2 * S_tail))
  have hB_dual_pos : 0 < B_dual := by
    have hN_pos : (0 : ℝ) < 2 * (N_schur : ℝ) + 1 := by positivity
    have hC_int_sq : 0 < C_int ^ 2 * R_int := mul_pos (sq_pos_of_pos hC_int_pos) hR_int_pos
    positivity
  refine ⟨B_dual, hB_dual_pos, fun x hx ↦ ?_⟩
  let dn : ℤ → ℤ → ℝ := fun n j ↦ (x (n + j) - x n) / ε
  have hdn_sep : ∀ n j : ℤ, j ≠ 0 → α₀ ≤ |dn n j| := fun n ↦
    (isUniformDensitySeq_rescale_gt_one hε hx n).1
  have hdn_dev : ∀ n j : ℤ, j ≠ 0 → |dn n j - (j : ℝ)| ≤ L₀ := fun n ↦
    (isUniformDensitySeq_rescale_gt_one hε hx n).2
  let Hn : ℤ → ℂ → ℂ := fun n z ↦
    canonicalProduct (dn n) ((z - (x n : ℂ)) / (ε : ℂ)) *
      (PaperLib.Complex.sinc ((ρ : ℂ) * (z - (x n : ℂ)))) ^ P
  have hHn_diff : ∀ n : ℤ, Differentiable ℂ (Hn n) := fun n ↦ by
    have h1 : Differentiable ℂ (fun z : ℂ ↦ canonicalProduct (dn n) ((z - (x n : ℂ)) / (ε : ℂ))) :=
      (differentiable_canonicalProduct hL₀ (hdn_dev n)).comp
        ((differentiable_id.sub_const _).div_const _)
    have h2 : Differentiable ℂ
        (fun z : ℂ ↦ (PaperLib.Complex.sinc ((ρ : ℂ) * (z - (x n : ℂ)))) ^ P) :=
      ((PaperLib.Complex.differentiable_sinc.comp
        ((differentiable_id.sub_const _).const_mul (ρ : ℂ))).pow P)
    exact h1.mul h2
  have hHn_eval : ∀ j n : ℤ, Hn n (x j : ℂ) = if j = n then 1 else 0 := fun j n ↦ by
    by_cases hjn : j = n
    · subst hjn
      simp [Hn, sub_self, canonicalProduct_zero, PaperLib.Complex.sinc_zero]
    · simp only [hjn, ↓reduceIte, Hn]
      have hne0 : j - n ≠ 0 := sub_ne_zero.mpr hjn
      have hdn_ne : dn n (j - n) ≠ 0 := fun h0 ↦ by
        have := hdn_sep n (j - n) hne0
        rw [h0, abs_zero] at this
        linarith
      have harg : ((x j : ℂ) - (x n : ℂ)) / (ε : ℂ) = (dn n (j - n) : ℂ) := by
        dsimp only [dn]
        have heq : n + (j - n) = j := by ring
        rw [heq]
        push_cast
        rfl
      rw [harg, canonicalProduct_eq_zero_of_ne_zero hne0 hdn_ne, zero_mul]
  have hHn_shifted_bd : ∀ (n : ℤ) (w : ℂ),
      ‖Hn n (w + (x n : ℂ))‖ ≤
        C_int * ((1 + ‖w‖) ^ 2)⁻¹ * Real.exp (Real.pi * |w.im|) := fun n w ↦ by
    have heq_w : (w + (x n : ℂ) - (x n : ℂ)) = w := add_sub_cancel_right w (x n : ℂ)
    have hG := hG_bd (dn n) (hdn_sep n) (hdn_dev n) (w / (ε : ℂ))
    have hnorm_wε : 1 + ‖w / (ε : ℂ)‖ ≤ max (1 / ε) 1 * (1 + ‖w‖) := by
      have hm : (1 : ℝ) ≤ max (1 / ε) 1 := le_max_right _ _
      have hεm : 1 / ε ≤ max (1 / ε) 1 := le_max_left _ _
      have hdiv : ‖w / (ε : ℂ)‖ = ε⁻¹ * ‖w‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε0.le, div_eq_mul_inv, mul_comm]
      rw [hdiv]
      nlinarith [norm_nonneg w, show (1 / ε : ℝ) = ε⁻¹ from one_div ε]
    have him_wε : Real.pi * |(w / (ε : ℂ)).im| = (Real.pi / ε) * |w.im| := by
      have him : (w / (ε : ℂ)).im = w.im / ε := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
      rw [him, abs_div, abs_of_pos hε0]
      ring
    have hG_pow : (1 + ‖w / (ε : ℂ)‖) ^ M ≤ max (1 / ε) 1 ^ M * (1 + ‖w‖) ^ M := by
      calc (1 + ‖w / (ε : ℂ)‖) ^ M
          ≤ (max (1 / ε) 1 * (1 + ‖w‖)) ^ M := pow_le_pow_left₀ (by positivity) hnorm_wε M
        _ = max (1 / ε) 1 ^ M * (1 + ‖w‖) ^ M := mul_pow _ _ M
    have hG' : ‖canonicalProduct (dn n) (w / (ε : ℂ))‖ ≤
        (C₀ * max (1 / ε) 1 ^ M) * (1 + ‖w‖) ^ M *
          Real.exp ((Real.pi / ε) * |w.im|) := by
      rw [him_wε] at hG
      refine hG.trans ?_
      calc C₀ * (1 + ‖w / (ε : ℂ)‖) ^ M * Real.exp ((Real.pi / ε) * |w.im|)
          ≤ C₀ * (max (1 / ε) 1 ^ M * (1 + ‖w‖) ^ M) *
              Real.exp ((Real.pi / ε) * |w.im|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG_pow hC₀_pos.le) (Real.exp_pos _).le
        _ = (C₀ * max (1 / ε) 1 ^ M) * (1 + ‖w‖) ^ M *
              Real.exp ((Real.pi / ε) * |w.im|) := by ring
    have hsinc_one : ‖PaperLib.Complex.sinc ((ρ : ℂ) * w)‖ ≤
        Cs_ρ * (1 + ‖w‖)⁻¹ * Real.exp (ρ * |w.im|) := by
      have h1 := Complex.norm_sinc_le_exp_im ((ρ : ℂ) * w)
      have him : |((ρ : ℂ) * w).im| = ρ * |w.im| := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos hρ_pos]
      have hm_pos : 0 < min ρ 1 := lt_min hρ_pos zero_lt_one
      have hm_le : min ρ 1 * (1 + ‖w‖) ≤ 1 + ‖(ρ : ℂ) * w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        have hmin1 : min ρ 1 ≤ 1 := min_le_right _ _
        have hminρ : min ρ 1 ≤ ρ := min_le_left _ _
        nlinarith [norm_nonneg w]
      have hinv : (1 + ‖(ρ : ℂ) * w‖)⁻¹ ≤ (min ρ 1)⁻¹ * (1 + ‖w‖)⁻¹ := by
        rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + ‖(ρ : ℂ) * w‖)]
        calc (1 : ℝ)
            = (min ρ 1)⁻¹ * (1 + ‖w‖)⁻¹ * (min ρ 1 * (1 + ‖w‖)) := by
              field_simp [hm_pos.ne', (by positivity : 1 + ‖w‖ ≠ 0)]
          _ ≤ (min ρ 1)⁻¹ * (1 + ‖w‖)⁻¹ * (1 + ‖(ρ : ℂ) * w‖) := by gcongr
      by_cases hw1 : ‖(ρ : ℂ) * w‖ ≤ 1
      · have hle1 : (1 : ℝ) ≤ Cs_ρ * (1 + ‖w‖)⁻¹ := by
          have h12 : (1 : ℝ) ≤ 2 * (1 + ‖(ρ : ℂ) * w‖)⁻¹ := by
            rw [le_mul_inv_iff₀ (by positivity)]; linarith
          calc (1 : ℝ) ≤ 2 * (1 + ‖(ρ : ℂ) * w‖)⁻¹ := h12
            _ ≤ 2 * ((min ρ 1)⁻¹ * (1 + ‖w‖)⁻¹) := by gcongr
            _ = Cs_ρ * (1 + ‖w‖)⁻¹ := by dsimp only [Cs_ρ]; ring
        rw [him] at h1
        calc ‖PaperLib.Complex.sinc ((ρ : ℂ) * w)‖ ≤ 1 * Real.exp (ρ * |w.im|) := by
              simpa using h1
          _ ≤ (Cs_ρ * (1 + ‖w‖)⁻¹) * Real.exp (ρ * |w.im|) := by gcongr
      · have hgt1 : 1 < ‖(ρ : ℂ) * w‖ := lt_of_not_ge hw1
        have hw0 : (ρ : ℂ) * w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have h2 := Complex.norm_sinc_le_inv_mul_exp_im hw0
        rw [him] at h2
        have hinv2 : ‖(ρ : ℂ) * w‖⁻¹ ≤ 2 * (1 + ‖(ρ : ℂ) * w‖)⁻¹ := by
          rw [← one_div, div_le_iff₀ (by positivity : 0 < ‖(ρ : ℂ) * w‖), ← div_eq_mul_inv,
            div_mul_eq_mul_div, one_le_div (by positivity : 0 < 1 + ‖(ρ : ℂ) * w‖)]
          linarith
        calc ‖PaperLib.Complex.sinc ((ρ : ℂ) * w)‖
            ≤ ‖(ρ : ℂ) * w‖⁻¹ * Real.exp (ρ * |w.im|) := h2
          _ ≤ (2 * (1 + ‖(ρ : ℂ) * w‖)⁻¹) * Real.exp (ρ * |w.im|) := by gcongr
          _ ≤ (2 * ((min ρ 1)⁻¹ * (1 + ‖w‖)⁻¹)) * Real.exp (ρ * |w.im|) := by gcongr
          _ = Cs_ρ * (1 + ‖w‖)⁻¹ * Real.exp (ρ * |w.im|) := by dsimp only [Cs_ρ]; ring
    have hsinc_pow : ‖(PaperLib.Complex.sinc ((ρ : ℂ) * w)) ^ P‖ ≤
        Cs_ρ ^ P * ((1 + ‖w‖) ^ P)⁻¹ * Real.exp (η * |w.im|) := by
      rw [norm_pow]
      calc ‖PaperLib.Complex.sinc ((ρ : ℂ) * w)‖ ^ P
          ≤ (Cs_ρ * (1 + ‖w‖)⁻¹ * Real.exp (ρ * |w.im|)) ^ P :=
            pow_le_pow_left₀ (norm_nonneg _) hsinc_one P
        _ = Cs_ρ ^ P * ((1 + ‖w‖)⁻¹ ^ P) * (Real.exp (ρ * |w.im|)) ^ P := by ring
        _ = Cs_ρ ^ P * ((1 + ‖w‖) ^ P)⁻¹ * Real.exp (η * |w.im|) := by
            rw [← inv_pow, ← Real.exp_nat_mul]
            congr 2
            have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
            dsimp only [ρ]
            field_simp [hP_ne]
    have hpow_cancel : (1 + ‖w‖) ^ M * ((1 + ‖w‖) ^ P)⁻¹ = ((1 + ‖w‖) ^ 2)⁻¹ := by
      have h1w : (1 + ‖w‖) ≠ 0 := by positivity
      dsimp only [P]
      rw [pow_add]
      field_simp [h1w]
    have hexp_sum : Real.exp ((Real.pi / ε) * |w.im|) * Real.exp (η * |w.im|) =
        Real.exp (Real.pi * |w.im|) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [η]
      ring
    dsimp only [Hn]
    rw [heq_w, norm_mul]
    calc ‖canonicalProduct (dn n) (w / (ε : ℂ))‖ * ‖(PaperLib.Complex.sinc ((ρ : ℂ) * w)) ^ P‖
        ≤ ((C₀ * max (1 / ε) 1 ^ M) * (1 + ‖w‖) ^ M * Real.exp ((Real.pi / ε) * |w.im|)) *
            (Cs_ρ ^ P * ((1 + ‖w‖) ^ P)⁻¹ * Real.exp (η * |w.im|)) :=
          mul_le_mul hG' hsinc_pow (norm_nonneg _) (by positivity)
      _ = (C₀ * max (1 / ε) 1 ^ M * Cs_ρ ^ P) *
            ((1 + ‖w‖) ^ M * ((1 + ‖w‖) ^ P)⁻¹) *
            (Real.exp ((Real.pi / ε) * |w.im|) * Real.exp (η * |w.im|)) := by ring
      _ = C_int * ((1 + ‖w‖) ^ 2)⁻¹ * Real.exp (Real.pi * |w.im|) := by
          rw [hpow_cancel, hexp_sum]
  have hHn_real_bd : ∀ (n : ℤ) (t : ℝ),
      ‖Hn n (t : ℂ)‖ ≤ C_int * ((1 + |t - x n|) ^ 2)⁻¹ := fun n t ↦ by
    have h := hHn_shifted_bd n ((t - x n : ℝ) : ℂ)
    have harg : ((t - x n : ℝ) : ℂ) + (x n : ℂ) = (t : ℂ) := by push_cast; ring
    rw [harg] at h
    simpa only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs] using h
  have hHn_global_bd : ∀ n : ℤ, ∃ Cn ≥ 0, ∀ z : ℂ,
      ‖Hn n z‖ ≤ Cn * Real.exp (Real.pi * |z.im|) := fun n ↦ by
    refine ⟨C_int * Real.exp (Real.pi * |(x n : ℝ)|), by positivity, fun z ↦ ?_⟩
    have h1 := hHn_shifted_bd n (z - (x n : ℂ))
    have hinv_le1 : ((1 + ‖z - (x n : ℂ)‖) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (z - (x n : ℂ))]))
    have him : (z - (x n : ℂ)).im = z.im := by simp
    rw [sub_add_cancel, him] at h1
    have h2 : C_int * ((1 + ‖z - (x n : ℂ)‖) ^ 2)⁻¹ * Real.exp (Real.pi * |z.im|) ≤
        C_int * 1 * Real.exp (Real.pi * |z.im|) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le1 hC_int_pos.le) (Real.exp_pos _).le
    have h3 : C_int * 1 * Real.exp (Real.pi * |z.im|) ≤
        C_int * Real.exp (Real.pi * |(x n : ℝ)|) * Real.exp (Real.pi * |z.im|) := by
      rw [mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact le_mul_of_one_le_right hC_int_pos.le
        (Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _)))
    exact h1.trans (h2.trans h3)
  have hdom_sq_int : Integrable (fun u : ℝ ↦ (C_int * ((1 + ‖u‖) ^ 2)⁻¹) ^ 2) volume := by
    have hint4 : Integrable (fun u : ℝ ↦ (1 + ‖u‖) ^ (-4 : ℝ)) volume :=
      integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 4)
    refine (hint4.const_mul (C_int ^ 2)).congr (.of_forall fun u ↦ ?_)
    dsimp only
    rw [rpow_neg_four_eq_inv_sq_sq, ← mul_pow]
  have hHn_memLp : ∀ n : ℤ, MemLp (fun t : ℝ ↦ Hn n (t : ℂ)) 2 volume ∧
      ∫ t : ℝ, ‖Hn n (t : ℂ)‖ ^ 2 ≤ C_int ^ 2 * R_int := fun n ↦ by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Hn n (t : ℂ)) volume :=
      ((hHn_diff n).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    have hshift_int : Integrable (fun u : ℝ ↦ ‖Hn n ((u + x n : ℝ) : ℂ)‖ ^ 2) volume := by
      have hmeas_s : AEStronglyMeasurable (fun u : ℝ ↦ Hn n ((u + x n : ℝ) : ℂ)) volume :=
        ((hHn_diff n).continuous.comp
          (Complex.continuous_ofReal.comp
            (continuous_id.add continuous_const))).aestronglyMeasurable
      refine hdom_sq_int.mono' (hmeas_s.norm.pow 2) (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hHn_real_bd n (u + x n)
      rw [add_sub_cancel_right] at h1
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq_int : Integrable (fun t : ℝ ↦ ‖Hn n (t : ℂ)‖ ^ 2) volume := by
      simpa only [Function.comp_def, sub_add_cancel] using hshift_int.comp_sub_right (x n)
    have hmem : MemLp (fun t : ℝ ↦ Hn n (t : ℂ)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int
    have hint_eq : ∫ t : ℝ, ‖Hn n (t : ℂ)‖ ^ 2 =
        ∫ u : ℝ, ‖Hn n ((u + x n : ℝ) : ℂ)‖ ^ 2 :=
      (integral_add_right_eq_self (fun t : ℝ ↦ ‖Hn n (t : ℂ)‖ ^ 2) (x n)).symm
    have hint_le : ∫ u : ℝ, ‖Hn n ((u + x n : ℝ) : ℂ)‖ ^ 2 ≤ C_int ^ 2 * R_int := by
      have hrw : C_int ^ 2 * R_int = ∫ u : ℝ, (C_int * ((1 + ‖u‖) ^ 2)⁻¹) ^ 2 := by
        dsimp only [R_int]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [rpow_neg_four_eq_inv_sq_sq, ← mul_pow]
      rw [hrw]
      refine integral_mono hshift_int hdom_sq_int fun u ↦ ?_
      have h1 := hHn_real_bd n (u + x n)
      rw [add_sub_cancel_right] at h1
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact ⟨hmem, hint_eq.symm ▸ hint_le⟩
  let gHat : ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    MeasureTheory.angularFourierL2 ((hHn_memLp n).1.toLp (fun t : ℝ ↦ Hn n (t : ℂ)))
  have hgHat_supp : ∀ n : ℤ, ∀ᵐ k ∂volume, Real.pi < |k| → (gHat n : ℝ → ℂ) k = 0 := fun n ↦ by
    have hbl := MeasureTheory.isBandLimited_of_differentiable_exp_bound Real.pi_pos.le
      (hHn_diff n) (hHn_memLp n).1 (hHn_global_bd n).choose_spec.2
    rw [MeasureTheory.isBandLimited_iff_lp (hHn_memLp n).1, Lp.isBandLimited_iff] at hbl
    have hcoe := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
      (Lp.bochnerPlancherelEquiv ℝ ℂ ((hHn_memLp n).1.toLp (fun t : ℝ ↦ Hn n (t : ℂ))))
    filter_upwards [hbl, hcoe] with k hk1 hk2 hlt
    have hdef : gHat n = MeasureTheory.angularFourierL2
        ((hHn_memLp n).1.toLp (fun t : ℝ ↦ Hn n (t : ℂ))) := rfl
    rw [hdef, MeasureTheory.angularFourierL2_apply, hk2, Pi.smul_apply, smul_eq_mul,
      hk1 (by simpa [Real.norm_eq_abs] using hlt), mul_zero]
  let gFun : ℤ → ℝ → ℂ := fun n t ↦ star ((gHat n : ℝ → ℂ) t)
  have hg_memLp : ∀ n : ℤ,
      MemLp (gFun n) 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun n ↦ by
    have hmeas : AEStronglyMeasurable (gFun n) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (gHat n)).restrict
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hsq : Integrable (fun t : ℝ ↦ ‖(gHat n : ℝ → ℂ) t‖ ^ 2)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      (Lp.memLp (gHat n)).norm.integrable_sq.restrict
    refine hsq.congr (.of_forall fun t ↦ ?_)
    dsimp only [gFun]; rw [norm_star]
  let g : ℤ → Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun n ↦
    (hg_memLp n).toLp (gFun n)
  have hg_inner : ∀ m n : ℤ,
      ⟪g m, g n⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Hn m (t : ℂ) * star (Hn n (t : ℂ)) :=
    fun m n ↦ by
      have hg_icc : ⟪g m, g n⟫_ℂ = ⟪gHat n, gHat m⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        have h1 : ∫ t in Set.Icc (-Real.pi) Real.pi, ⟪(g m) t, (g n) t⟫_ℂ =
            ∫ t in Set.Icc (-Real.pi) Real.pi, ⟪(gHat n) t, (gHat m) t⟫_ℂ := by
          refine integral_congr_ae ?_
          filter_upwards [(hg_memLp m).coeFn_toLp, (hg_memLp n).coeFn_toLp] with t hm hn
          rw [hm, hn, RCLike.inner_apply, RCLike.inner_apply]
          simp [gFun, mul_comm]
        rw [h1, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae ?_
        filter_upwards [hgHat_supp n, hgHat_supp m] with k hkn hkm
        by_cases hk_mem : k ∈ Set.Icc (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem hk_mem]
        · rw [Set.indicator_of_notMem hk_mem]
          rw [Set.mem_Icc, ← abs_le, not_le] at hk_mem
          rw [hkn hk_mem, hkm hk_mem, inner_zero_left]
      have hplanch_inner : ⟪gHat n, gHat m⟫_ℂ =
          ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            ⟪(hHn_memLp n).1.toLp (fun t : ℝ ↦ Hn n (t : ℂ)),
              (hHn_memLp m).1.toLp (fun t : ℝ ↦ Hn m (t : ℂ))⟫_ℂ := by
        dsimp only [gHat]
        rw [MeasureTheory.angularFourierL2_apply, MeasureTheory.angularFourierL2_apply,
          inner_smul_left, inner_smul_right,
          (Lp.bochnerPlancherelEquiv ℝ ℂ).inner_map_map]
        simp only [← mul_assoc]
        congr 1
        have h1 : (starRingEnd ℂ) ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
            (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) := by
          have hreal : (starRingEnd ℂ) ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) =
              (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_inv, Complex.conj_ofReal]
          rw [hreal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt Real.two_pi_pos.le]
          push_cast; rfl
        exact h1
      rw [hg_icc, hplanch_inner, L2.inner_def]
      have hcast : ((2 * Real.pi : ℝ)⁻¹ : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
      rw [hcast]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(hHn_memLp n).1.coeFn_toLp, (hHn_memLp m).1.coeFn_toLp] with t htn htm
      rw [htn, htm, RCLike.inner_apply, Complex.star_def]
  have hg_norm_sq : ∀ n : ℤ, ‖g n‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * (C_int ^ 2 * R_int) := fun n ↦ by
    have hre : ‖g n‖ ^ 2 = RCLike.re ⟪g n, g n⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (g n)).symm
    rw [hre, hg_inner n n, show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by
        push_cast; rfl, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint_re : (∫ t : ℝ, Hn n (t : ℂ) * star (Hn n (t : ℂ))).re =
        ∫ t : ℝ, ‖Hn n (t : ℂ)‖ ^ 2 := by
      have hcongr : (fun t : ℝ ↦ Hn n (t : ℂ) * star (Hn n (t : ℂ))) =
          fun t : ℝ ↦ ((‖Hn n (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        ext t
        rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
      rw [hcongr]
      have hint_ofReal : (∫ t : ℝ, ((‖Hn n (t : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ t : ℝ, ‖Hn n (t : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (hHn_memLp n).1.norm.integrable_sq
      rw [hint_ofReal]
      exact Complex.ofReal_re (∫ t : ℝ, ‖Hn n (t : ℂ)‖ ^ 2)
    rw [hint_re]
    exact (hHn_memLp n).2
  have hg_off_diag : ∀ m n : ℤ, m ≠ n →
      ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤
        (2 * Real.pi)⁻¹ * (8 * C_gram * (|x m - x n| ^ 2)⁻¹) := fun m n hmn ↦ by
    have hdx_pos : 0 < |x n - x m| := by rw [abs_sub_comm]; exact hα.trans_le (hx.sep hmn)
    have hnorm_int := off_diag_gram_integral_bound hC_int_pos.le hdx_pos
      (hHn_memLp n).1 (hHn_memLp m).1 (hHn_real_bd n) (hHn_real_bd m)
    rw [abs_sub_comm (x n) (x m)] at hnorm_int
    change ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ _
    rw [hg_inner m n, norm_mul, norm_inv]
    have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    rw [h2pi_norm]
    exact mul_le_mul_of_nonneg_left hnorm_int (by positivity)
  have hrow_sum : ∀ S : Finset ℤ, ∀ m ∈ S, ∑ n ∈ S, ‖(⟪g m, g n⟫_ℂ : ℂ)‖ ≤ B_dual :=
    fun S m _ ↦ schur_row_sum_bound hε0 hC_gram_nn
      (mul_nonneg (sq_nonneg C_int) hR_int_pos.le)
      (by dsimp only [N_schur]; push_cast; rfl) rfl rfl hx.dev hg_norm_sq hg_off_diag S m
  have hg_bessel : InnerProductSpace.IsBesselFamily ℂ g B_dual :=
    schur_bessel_of_row_sum hB_dual_pos.le hrow_sum
  refine ⟨g, hg_bessel, fun j n ↦ ?_⟩
  rw [inner_expIccPiLp_eq_integral]
  have hint1 : ∫ t in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (x j : ℂ) * (t : ℂ)) * (g n) t =
      ∫ t in Set.Icc (-Real.pi) Real.pi,
        (starRingEnd ℂ) ((gHat n : ℝ → ℂ) t * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ))) := by
    refine integral_congr_ae ?_
    filter_upwards [(hg_memLp n).coeFn_toLp] with t ht
    rw [ht]
    dsimp only [gFun]
    rw [Complex.star_def, map_mul, ← Complex.exp_conj, mul_comm ((starRingEnd ℂ) ((gHat n) t))]
    congr 2
    simp [Complex.conj_ofReal]
  have hint2 : ∫ t in Set.Icc (-Real.pi) Real.pi,
        ((gHat n : ℝ → ℂ) t * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ))) =
      Hn n (x j : ℂ) := by
    have hinv := MeasureTheory.eq_angularInvFourier_of_differentiable_exp_bound
      Real.pi_pos.le (hHn_diff n) (hHn_memLp n).1 (hHn_global_bd n).choose_spec.2 (x j : ℂ)
    rw [MeasureTheory.angularInvFourier_apply] at hinv
    change Hn n (x j : ℂ) = ∫ k : ℝ, (gHat n : ℝ → ℂ) k *
      Complex.exp (Complex.I * (k : ℂ) * (x j : ℂ)) at hinv
    rw [hinv, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hgHat_supp n] with k hk
    by_cases hk_mem : k ∈ Set.Icc (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hk_mem]
      congr 2; ring
    · rw [Set.indicator_of_notMem hk_mem]
      rw [Set.mem_Icc, ← abs_le, not_le] at hk_mem
      rw [hk hk_mem, zero_mul]
  rw [hint1, integral_conj, hint2, hHn_eval j n]
  split_ifs <;> simp

/-- **Beurling–Seip Nonharmonic Exponential Riesz-Sequence Theorem on `[-π, π]`**: for any
`0 < α`, `0 ≤ L`, and `ε > 1`, there exist uniform Riesz-sequence bounds `0 < A ≤ B` depending
only on `(α, L, ε)` such that for every `(α, L, ε)`-uniform-density sequence `x : ℤ → ℝ`, the
exponential family `(expIccPiLp (x j))_{j ∈ ℤ}` is an `(A, B)`-Riesz sequence in
`L²([-π, π], ℂ)`. -/
theorem exists_rieszSequence_bounds_expIccPiLp_of_isUniformDensitySeq {α L ε : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hε : 1 < ε) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : ℤ → ℝ, IsUniformDensitySeq α L ε x →
      InnerProductSpace.IsRieszSequence ℂ (fun j ↦ expIccPiLp (x j)) A B := by
  obtain ⟨B_dual, hB_dual_pos, hdual⟩ :=
    exists_bessel_biorthogonal_dual_family_expIccPiLp hα hL hε
  let B : ℝ := 4 * Real.pi * (1 / α + α * Real.pi ^ 2)
  have hB_pos : 0 < B := by positivity
  let A : ℝ := min B_dual⁻¹ B
  have hA_pos : 0 < A := lt_min (inv_pos.mpr hB_dual_pos) hB_pos
  have hAB : A ≤ B := min_le_right _ _
  refine ⟨A, B, hA_pos, hAB, fun x hx ↦ ?_⟩
  have hbes := isBesselFamily_expIccPiLp_of_separated hα (fun j k hjk ↦ hx.sep hjk)
  obtain ⟨g, hg_bessel, hbiorth⟩ := hdual x hx
  refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA_pos, hAB, fun s c ↦ ?_⟩
  have hsynth_sq :
      ‖∑ j ∈ s, c j • expIccPiLp (x j)‖ ^ 2 ≤ B * ∑ j ∈ s, ‖c j‖ ^ 2 := by
    let c₀ : lp (fun _ : ℤ ↦ ℂ) 2 := ∑ j ∈ s, lp.single 2 j (c j)
    have hc₀_norm : ‖c₀‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_sum_single (E := fun _ : ℤ ↦ ℂ) (p := 2) (by rw [h2]; positivity) c s
      rw [h2] at hn
      simpa [c₀, Real.rpow_two] using hn
    have hsyn : hbes.synthesisCLM c₀ = ∑ j ∈ s, c j • expIccPiLp (x j) :=
      hbes.synthesisCLM_sum_single s c
    rw [← hsyn, ← hc₀_norm]
    calc ‖hbes.synthesisCLM c₀‖ ^ 2
        ≤ (‖hbes.synthesisCLM‖ * ‖c₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbes.synthesisCLM.le_opNorm c₀) 2
      _ ≤ (√B * ‖c₀‖) ^ 2 := by gcongr; exact hbes.norm_synthesisCLM_le
      _ = B * ‖c₀‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hbes.nonneg]
  refine ⟨?_, hsynth_sq⟩
  set f : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    ∑ j ∈ s, c j • expIccPiLp (x j)
  have hcoeff_sum : ∀ n ∈ s, c n = ⟪g n, f⟫_ℂ := fun n hn ↦ by
    dsimp only [f]
    rw [inner_sum]
    have hterm : ∀ j ∈ s, ⟪g n, c j • expIccPiLp (x j)⟫_ℂ = if j = n then c n else 0 :=
      fun j _ ↦ by
        rw [inner_smul_right, ← inner_conj_symm, hbiorth j n]
        split_ifs with hjn
        · subst hjn; simp
        · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s n, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  have hsum_le : ∑ n ∈ s, ‖c n‖ ^ 2 ≤ B_dual * ‖f‖ ^ 2 := by
    calc ∑ n ∈ s, ‖c n‖ ^ 2
        = ∑ n ∈ s, ‖⟪g n, f⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun n hn ↦ by rw [hcoeff_sum n hn]
      _ ≤ ∑' n : ℤ, ‖⟪g n, f⟫_ℂ‖ ^ 2 :=
          (hg_bessel.summable f).sum_le_tsum s fun _ _ ↦ sq_nonneg _
      _ ≤ B_dual * ‖f‖ ^ 2 := hg_bessel.tsum_le f
  have hlow_raw : B_dual⁻¹ * ∑ n ∈ s, ‖c n‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    (inv_mul_le_iff₀ hB_dual_pos).mpr hsum_le
  exact (mul_le_mul_of_nonneg_right (min_le_left B_dual⁻¹ B)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hlow_raw

/-- **Beurling–Seip Nonharmonic Exponential Riesz-Sequence Theorem on `[a, b]`**: for any
bounded interval `[a, b]` with `a < b` and parameters `0 < α`, `0 ≤ L`, and `ε > 2π / (b - a)`,
there exist uniform Riesz-sequence bounds `0 < A ≤ B` depending only on `(a, b, α, L, ε)` such
that for every `(α, L, ε)`-uniform-density sequence `x : ℤ → ℝ`, `(expIccLp a b (x j))_{j ∈ ℤ}`
is an `(A, B)`-Riesz sequence in `L²([a, b], ℂ)`. -/
theorem exists_rieszSequence_bounds_expIccLp_of_isUniformDensitySeq {a b α L ε : ℝ}
    (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L) (hε : 2 * Real.pi / (b - a) < ε) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : ℤ → ℝ, IsUniformDensitySeq α L ε x →
      InnerProductSpace.IsRieszSequence ℂ (fun j ↦ expIccLp a b (x j)) A B := by
  set κ : ℝ := (b - a) / (2 * Real.pi)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hκ_pos : 0 < κ := div_pos hba Real.two_pi_pos
  have hε_scaled : 1 < κ * ε := by
    have h1 := mul_lt_mul_of_pos_left hε hκ_pos
    have h2 : κ * (2 * Real.pi / (b - a)) = 1 := by
      dsimp only [κ]; field_simp [hba.ne', Real.two_pi_pos.ne']
    linarith
  obtain ⟨A₀, B₀, hA₀, hA₀B₀, hriesz⟩ :=
    exists_rieszSequence_bounds_expIccPiLp_of_isUniformDensitySeq
      (α := κ * α) (L := κ * L) (ε := κ * ε) (mul_pos hκ_pos hα) (mul_nonneg hκ_pos.le hL)
      hε_scaled
  refine ⟨κ * A₀, κ * B₀, mul_pos hκ_pos hA₀, mul_le_mul_of_nonneg_left hA₀B₀ hκ_pos.le,
    fun x hx ↦ ?_⟩
  have hx' : IsUniformDensitySeq (κ * α) (κ * L) (κ * ε) (fun j ↦ κ * x j) := by
    rw [isUniformDensitySeq_iff]
    refine ⟨fun j k hjk ↦ ?_, fun j ↦ ?_⟩
    · rw [← mul_sub, abs_mul, abs_of_pos hκ_pos]
      exact mul_le_mul_of_nonneg_left (hx.sep hjk) hκ_pos.le
    · rw [← mul_assoc, mul_comm (j : ℝ) κ, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hκ_pos]
      exact mul_le_mul_of_nonneg_left (hx.dev j) hκ_pos.le
  refine (isRieszSequence_expIccLp_iff_expIccPiLp hab x (κ * A₀) (κ * B₀)).mpr ?_
  have hinv_A : (2 * Real.pi / (b - a)) * (κ * A₀) = A₀ := by
    dsimp only [κ]; field_simp [hba.ne', Real.two_pi_pos.ne']
  have hinv_B : (2 * Real.pi / (b - a)) * (κ * B₀) = B₀ := by
    dsimp only [κ]; field_simp [hba.ne', Real.two_pi_pos.ne']
  rw [hinv_A, hinv_B]
  exact hriesz _ hx'

/-- **Beurling–Seip $L^2([a, b])$ trigonometric-polynomial inequality**: for `a < b`, `0 < α`,
`0 ≤ L`, and `ε > 2π / (b - a)`, there exist uniform constants `0 < A ≤ B` such that every finite
linear combination `∑ j ∈ s, c j * exp (i x_j t)` with `(α, L, ε)`-uniform-density `(x_j)`
obeys `A * ∑ j ∈ s, ‖c j‖ ^ 2 ≤ ∫ t in [a, b], ‖∑ j ∈ s, c j * exp (i x_j t)‖ ^ 2` and the
corresponding upper bound with `B`. -/
theorem exists_l2_integral_bounds_of_isUniformDensitySeq {a b α L ε : ℝ}
    (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L) (hε : 2 * Real.pi / (b - a) < ε) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : ℤ → ℝ, IsUniformDensitySeq α L ε x →
      ∀ (s : Finset ℤ) (c : ℤ → ℂ),
        A * ∑ j ∈ s, ‖c j‖ ^ 2 ≤
          (∫ t in Set.Icc a b,
            ‖∑ j ∈ s, c j * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ))‖ ^ 2) ∧
          (∫ t in Set.Icc a b,
            ‖∑ j ∈ s, c j * Complex.exp (Complex.I * (x j : ℂ) * (t : ℂ))‖ ^ 2) ≤
            B * ∑ j ∈ s, ‖c j‖ ^ 2 := by
  obtain ⟨A, B, hA, hAB, hriesz⟩ :=
    exists_rieszSequence_bounds_expIccLp_of_isUniformDensitySeq hab hα hL hε
  refine ⟨A, B, hA, hAB, fun x hx s c ↦ ?_⟩
  rw [← norm_sum_expIccLp_sq a b x s c]
  exact ((InnerProductSpace.isRieszSequence_iff_finset.mp (hriesz x hx)).2.2 s c)

end BeurlingSeipRiesz

/-! ### 2. Subcritical failure (sharpness) and concrete witnesses -/

section SubcriticalAndWitnesses

/-- **Subcritical Riesz-sequence failure on `[-π, π]`**: if `0 < α`, `0 ≤ L`, and `0 < ε < 1`,
then no `(α, L, ε)`-uniform-density sequence `x : ℤ → ℝ` can generate a Riesz sequence in
`L²([-π, π], ℂ)` for any positive bounds `A, B`. -/
theorem not_isRieszSequence_expIccPiLp_of_isUniformDensitySeq_of_lt_one {α L ε : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1) {x : ℤ → ℝ}
    (hx : IsUniformDensitySeq α L ε x) (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (fun j ↦ expIccPiLp (x j)) A B := by
  intro hr
  have hmin := hr.isMinimalFamily
  have hdens : IsUniformDensitySeq α (L + ε) ε (fun k : ℤ ↦ x (if k < 0 then k else k + 1)) := by
    rw [isUniformDensitySeq_iff]
    refine ⟨fun j k hjk ↦ ?_, fun k ↦ ?_⟩
    · refine hx.sep ?_
      split_ifs with hj hk <;> omega
    · by_cases hk : k < 0
      · simp only [hk, ↓reduceIte]
        exact (hx.dev k).trans (by linarith)
      · simp only [hk, ↓reduceIte]
        calc |x (k + 1) - (k : ℝ) * ε|
            = |(x (k + 1) - ((k + 1 : ℤ) : ℝ) * ε) + ε| := by push_cast; ring_nf
          _ ≤ |x (k + 1) - ((k + 1 : ℤ) : ℝ) * ε| + |ε| := abs_add_le _ _
          _ ≤ L + ε := by
              rw [abs_of_pos hε0]
              linarith [hx.dev (k + 1)]
  have hnot_mem := InnerProductSpace.isMinimalFamily_iff.mp hmin 0
  have hzero : ∃ u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)), u ≠ 0 ∧
      ∀ j : ℤ, j ≠ 0 → ⟪expIccPiLp (x j), u⟫_ℂ = 0 := by
    let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :=
      (Submodule.span ℂ ((fun j ↦ expIccPiLp (x j)) '' {j : ℤ | j ≠ 0})).topologicalClosure
    let w : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      V.starProjection (expIccPiLp (x 0))
    let u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := expIccPiLp (x 0) - w
    refine ⟨u, ?_, fun j hj ↦ ?_⟩
    · intro hu0
      have heq : expIccPiLp (x 0) = w := sub_eq_zero.mp hu0
      exact hnot_mem (heq ▸ Submodule.starProjection_apply_mem V (expIccPiLp (x 0)))
    · have hmem : expIccPiLp (x j) ∈ V :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      have horth :=
        Submodule.starProjection_inner_eq_zero (expIccPiLp (x 0)) (expIccPiLp (x j)) hmem
      exact inner_eq_zero_symm.mp horth
  obtain ⟨u, hu_ne0, hu_orth⟩ := hzero
  let Fu : ℂ → ℂ := fun z ↦
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (-Complex.I * z * (t : ℂ)) * u t
  let Mu : ℝ := ∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖
  have hu_int : Integrable (u : ℝ → ℂ) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    exact (Lp.memLp u).integrable one_le_two
  have hFu_diff : Differentiable ℂ Fu := fun z₀ ↦ by
    let μ := (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)
    let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * u t
    let F' : ℂ → ℝ → ℂ := fun z t ↦
      (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * z * (t : ℂ)) * u t
    let bound : ℝ → ℝ := fun t ↦ Real.pi * Real.exp (Real.pi * (|z₀.im| + 1)) * ‖u t‖
    have h_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
      Eventually.of_forall fun _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)
    have h_int : Integrable (F z₀) μ := by
      refine (hu_int.norm.const_mul (Real.exp (Real.pi * |z₀.im|))).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, Complex.norm_exp, show (-Complex.I * z₀ * (t : ℂ)).re = z₀.im * t by simp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      calc z₀.im * t ≤ |z₀.im * t| := le_abs_self _
        _ = |z₀.im| * |t| := abs_mul _ _
        _ ≤ |z₀.im| * Real.pi := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
        _ = Real.pi * |z₀.im| := mul_comm _ _
    have h_meas' : AEStronglyMeasurable (F' z₀) μ :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)
    have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z hz
      have hz_im : |z.im| ≤ |z₀.im| + 1 := by
        have h1 : |z.im - z₀.im| ≤ 1 := by
          calc |z.im - z₀.im| = |(z - z₀).im| := by simp
            _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
            _ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le
        calc |z.im| = |(z.im - z₀.im) + z₀.im| := by ring_nf
          _ ≤ |z.im - z₀.im| + |z₀.im| := abs_add_le _ _
          _ ≤ |z₀.im| + 1 := by linarith
      have h1 : ‖-Complex.I * (t : ℂ)‖ ≤ Real.pi := by
        simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ht
      have h2 : ‖Complex.exp (-Complex.I * z * (t : ℂ))‖ ≤ Real.exp (Real.pi * (|z₀.im| + 1)) := by
        rw [Complex.norm_exp, show (-Complex.I * z * (t : ℂ)).re = z.im * t by simp]
        refine Real.exp_le_exp.mpr ?_
        calc z.im * t ≤ |z.im * t| := le_abs_self _
          _ = |z.im| * |t| := abs_mul _ _
          _ ≤ (|z₀.im| + 1) * Real.pi :=
              mul_le_mul hz_im (abs_le.mpr ht) (abs_nonneg _) (by positivity)
          _ = Real.pi * (|z₀.im| + 1) := mul_comm _ _
      dsimp only [F', bound]
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (norm_nonneg _) Real.pi_pos.le) (norm_nonneg _)
    have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w t) (F' z t) z :=
      Eventually.of_forall fun t z _ ↦ by
        have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w * (t : ℂ))
            (-Complex.I * (t : ℂ)) z := by
          simpa [mul_assoc, mul_comm] using
            ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (t : ℂ)
        simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using hlin.cexp.mul_const (u t)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one) h_meas h_int h_meas' h_bound (hu_int.norm.const_mul _)
      h_diff).2.differentiableAt
  have hFu_bd : ∀ z : ℂ, ‖Fu z‖ ≤ Mu * Real.exp (Real.pi * |z.im|) := fun z ↦ by
    have hpt : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi),
        ‖Complex.exp (-Complex.I * z * (t : ℂ)) * u t‖ ≤ Real.exp (Real.pi * |z.im|) * ‖u t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, Complex.norm_exp, show (-Complex.I * z * (t : ℂ)).re = z.im * t by simp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      calc z.im * t ≤ |z.im * t| := le_abs_self _
        _ = |z.im| * |t| := abs_mul _ _
        _ ≤ |z.im| * Real.pi := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
        _ = Real.pi * |z.im| := mul_comm _ _
    calc ‖Fu z‖
        ≤ ∫ t in Set.Icc (-Real.pi) Real.pi, ‖Complex.exp (-Complex.I * z * (t : ℂ)) * u t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (Real.pi * |z.im|) * ‖u t‖ :=
          integral_mono_ae ((hu_int.norm.const_mul _).mono'
            (((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)).norm)
            (hpt.mono fun _ h ↦ by simpa using h)) (hu_int.norm.const_mul _) hpt
      _ = Mu * Real.exp (Real.pi * |z.im|) := by
          dsimp only [Mu]; rw [integral_const_mul, mul_comm]
  have hFu_zero : ∀ k : ℤ, Fu ((if k < 0 then x k else x (k + 1)) : ℂ) = 0 := fun k ↦ by
    have hne : (if k < 0 then k else k + 1) ≠ 0 := by split_ifs <;> omega
    have h := hu_orth (if k < 0 then k else k + 1) hne
    rw [inner_expIccPiLp_eq_integral] at h
    simpa [Fu, apply_ite] using h
  have hFu_eq0 := eq_zero_of_differentiable_exp_type_of_isUniformDensitySeq hα (by linarith) hε0
    Real.pi_pos.le ((lt_div_iff₀ hε0).mpr (by nlinarith [Real.pi_pos])) hdens hFu_diff hFu_bd
    (fun k ↦ by
      have h := hFu_zero k
      split_ifs at h ⊢ <;> exact h)
  have hframe := exists_frame_bounds_duffinSchaeffer hα hL hε0 hε1
  obtain ⟨A', B', hA', -, hfr⟩ := hframe
  have htot := (hfr x hx).eq_zero_of_forall_inner_eq_zero fun j ↦ by
    rw [inner_expIccPiLp_eq_integral]
    exact hFu_eq0 (x j : ℂ)
  exact hu_ne0 htot

/-- **Subcritical Riesz-sequence failure on `[a, b]`**: if `a < b`, `0 < α`, `0 ≤ L`, and
`0 < ε < 2π / (b - a)`, then no `(α, L, ε)`-uniform-density sequence `x : ℤ → ℝ` can generate a
Riesz sequence `(expIccLp a b (x j))_{j ∈ ℤ}` in `L²([a, b], ℂ)`. -/
theorem not_isRieszSequence_expIccLp_of_isUniformDensitySeq_of_lt {a b α L ε : ℝ}
    (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε : ε < 2 * Real.pi / (b - a))
    {x : ℤ → ℝ} (hx : IsUniformDensitySeq α L ε x) (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (fun j ↦ expIccLp a b (x j)) A B := by
  intro hr
  set κ : ℝ := (b - a) / (2 * Real.pi)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hκ_pos : 0 < κ := div_pos hba Real.two_pi_pos
  have hε_lt1 : κ * ε < 1 := by
    have h1 := mul_lt_mul_of_pos_left hε hκ_pos
    have h2 : κ * (2 * Real.pi / (b - a)) = 1 := by
      dsimp only [κ]; field_simp [hba.ne', Real.two_pi_pos.ne']
    linarith
  have hx' : IsUniformDensitySeq (κ * α) (κ * L) (κ * ε) (fun j ↦ κ * x j) := by
    rw [isUniformDensitySeq_iff]
    refine ⟨fun j k hjk ↦ ?_, fun j ↦ ?_⟩
    · rw [← mul_sub, abs_mul, abs_of_pos hκ_pos]
      exact mul_le_mul_of_nonneg_left (hx.sep hjk) hκ_pos.le
    · rw [← mul_assoc, mul_comm (j : ℝ) κ, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hκ_pos]
      exact mul_le_mul_of_nonneg_left (hx.dev j) hκ_pos.le
  have hr' := (isRieszSequence_expIccLp_iff_expIccPiLp hab x A B).mp hr
  exact not_isRieszSequence_expIccPiLp_of_isUniformDensitySeq_of_lt_one
    (mul_pos hκ_pos hα) (mul_nonneg hκ_pos.le hL) (mul_pos hκ_pos hε0) hε_lt1 hx' _ _ hr'

/-- Positive witness: the sparse lattice `j ↦ 2 * j` is a `(2, 0, 2)`-uniform-density sequence. -/
theorem isUniformDensitySeq_two_lattice :
    IsUniformDensitySeq 2 0 2 (fun j : ℤ ↦ (2 : ℝ) * (j : ℝ)) := by
  rw [isUniformDensitySeq_iff]
  refine ⟨fun j k hjk ↦ ?_, fun j ↦ by simp [mul_comm]⟩
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hjk)
  calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
    _ ≤ 2 * |(j : ℝ) - (k : ℝ)| := by gcongr
    _ = |(2 : ℝ) * (j : ℝ) - (2 : ℝ) * (k : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Positive witness: `(expIccPiLp (2 * j))_{j ∈ ℤ}` forms a Riesz sequence in `L²([-π, π], ℂ)`. -/
theorem exists_rieszSequence_bounds_two_lattice :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun j : ℤ ↦ expIccPiLp ((2 : ℝ) * (j : ℝ))) A B := by
  obtain ⟨A, B, -, -, h⟩ := exists_rieszSequence_bounds_expIccPiLp_of_isUniformDensitySeq
    (α := 2) (L := 0) (ε := 2) (by norm_num) le_rfl (by norm_num)
  exact ⟨A, B, h _ isUniformDensitySeq_two_lattice⟩

/-- Negative witness: the oversampled half-integer lattice `(expIccPiLp (j / 2))_{j ∈ ℤ}` is not
a Riesz sequence in `L²([-π, π], ℂ)` for any `A, B : ℝ`. -/
theorem not_isRieszSequence_expIccPiLp_half_lattice (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (fun j : ℤ ↦ expIccPiLp ((j : ℝ) * (1 / 2))) A B :=
  not_isRieszSequence_expIccPiLp_of_isUniformDensitySeq_of_lt_one (α := 1 / 2) (L := 0)
    (ε := 1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num) isUniformDensitySeq_half_lattice
    A B

end SubcriticalAndWitnesses

end Fourier
