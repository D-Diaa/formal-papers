module

public import PaperLib.NumberTheory.SumTwoSquares.EulerProduct
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletZeroFree
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Zero-Free Regions, Strip Bounds, and Holomorphic Square Root for $\zeta_1 \cdot L(\cdot, \chi_4)$

Provides open and slit complex rectangles, the combined Vinogradov--Korobov zero-free region and
vertical strip growth bounds for $\zeta_1(s) = (s - 1)\zeta(s)$ and $L(s, \chi_4)$, a fixed-radius
zero-free closed ball around $s = 1$, and a holomorphic square-root branch of
$\zeta_1(s) L(s, \chi_4)$ on zero-free rectangles.

## Main declarations

- `SumTwoSquares.openRect`, `SumTwoSquares.slitOpenRect`: open and branch-cut rectangles in
  $\mathbb{C}$, with openness, convexity, and star-convexity APIs.
- `SumTwoSquares.exists_zeta_chi4_zero_free_region`,
  `SumTwoSquares.exists_zeta_chi4_zero_free_closedBall`,
  `SumTwoSquares.exists_norm_zeta₁_chi4_le_strip`: combined zero-free region, fixed-radius zero-free
  ball around $1$, and vertical strip growth bounds for $\zeta_1$ and $L(\cdot, \chi_4)$.
- `SumTwoSquares.exists_holomorphic_sqrt_zeta_chi4`: holomorphic branch of
  $\sqrt{\zeta_1(s) L(s, \chi_4)}$ on `openRect (1 - c) 3 (T + 1)` positive at $s = 2$.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Interval Topology

namespace SumTwoSquares

/-! ### Open rectangles and slit rectangles -/

/-- The open rectangle `{s : ℂ | σ₁ < s.re ∧ s.re < σ₂ ∧ |s.im| < T}`. -/
def openRect (σ₁ σ₂ T : ℝ) : Set ℂ :=
  {s : ℂ | σ₁ < s.re ∧ s.re < σ₂ ∧ |s.im| < T}

theorem openRect_def (σ₁ σ₂ T : ℝ) :
    openRect σ₁ σ₂ T = {s : ℂ | σ₁ < s.re ∧ s.re < σ₂ ∧ |s.im| < T} := rfl

@[simp, grind =]
theorem mem_openRect {σ₁ σ₂ T : ℝ} {s : ℂ} :
    s ∈ openRect σ₁ σ₂ T ↔ σ₁ < s.re ∧ s.re < σ₂ ∧ |s.im| < T := Iff.rfl

/-- Every `openRect σ₁ σ₂ T` is open in `ℂ`. -/
theorem isOpen_openRect (σ₁ σ₂ T : ℝ) : IsOpen (openRect σ₁ σ₂ T) := by
  rw [openRect_def]
  simpa only [Set.ofPred_and, Function.comp_apply] using
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))

/-- Every `openRect σ₁ σ₂ T` is convex over `ℝ`. -/
theorem convex_openRect (σ₁ σ₂ T : ℝ) : Convex ℝ (openRect σ₁ σ₂ T) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  rw [mem_openRect] at hs₁ hs₂ ⊢
  have hre : (a • s₁ + b • s₂).re = a * s₁.re + b * s₂.re := by simp
  have him : (a • s₁ + b • s₂).im = a * s₁.im + b * s₂.im := by simp
  have htri : |a * s₁.im + b * s₂.im| ≤ a * |s₁.im| + b * |s₂.im| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * s₁.im) (b * s₂.im)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hs₂
  · refine ⟨?_, ?_, ?_⟩
    · rw [hre]; linarith [mul_lt_mul_of_pos_left hs₁.1 ha_pos,
        mul_le_mul_of_nonneg_left hs₂.1.le hb,
        show a * σ₁ + b * σ₁ = σ₁ by linear_combination σ₁ * hab]
    · rw [hre]; linarith [mul_lt_mul_of_pos_left hs₁.2.1 ha_pos,
        mul_le_mul_of_nonneg_left hs₂.2.1.le hb,
        show a * σ₂ + b * σ₂ = σ₂ by linear_combination σ₂ * hab]
    · rw [him]; linarith [mul_lt_mul_of_pos_left hs₁.2.2 ha_pos,
        mul_le_mul_of_nonneg_left hs₂.2.2.le hb,
        show a * T + b * T = T by linear_combination T * hab]

/-- The open rectangle slit along the branch ray `(-∞, 1]`. -/
def slitOpenRect (σ₁ σ₂ T : ℝ) : Set ℂ :=
  openRect σ₁ σ₂ T \ {s : ℂ | s.im = 0 ∧ s.re ≤ 1}

theorem slitOpenRect_def (σ₁ σ₂ T : ℝ) :
    slitOpenRect σ₁ σ₂ T = openRect σ₁ σ₂ T \ {s : ℂ | s.im = 0 ∧ s.re ≤ 1} := rfl

@[simp, grind =]
theorem mem_slitOpenRect {σ₁ σ₂ T : ℝ} {s : ℂ} :
    s ∈ slitOpenRect σ₁ σ₂ T ↔
      (σ₁ < s.re ∧ s.re < σ₂ ∧ |s.im| < T) ∧ ¬(s.im = 0 ∧ s.re ≤ 1) := Iff.rfl

/-- Every `slitOpenRect σ₁ σ₂ T` is open in `ℂ`. -/
theorem isOpen_slitOpenRect (σ₁ σ₂ T : ℝ) : IsOpen (slitOpenRect σ₁ σ₂ T) :=
  (isOpen_openRect σ₁ σ₂ T).sdiff
    ((isClosed_singleton.preimage continuous_im).inter (isClosed_Iic.preimage continuous_re))

/-- `slitOpenRect σ₁ σ₂ T` is star-convex about any real point `(w₀ : ℂ)` lying in it
(i.e. `σ₁ < w₀`, `1 < w₀`, `w₀ < σ₂`, `0 < T`). -/
theorem starConvex_slitOpenRect {σ₁ σ₂ T w₀ : ℝ} (hσ₁ : σ₁ < w₀) (h1 : 1 < w₀)
    (hσ₂ : w₀ < σ₂) (hT : 0 < T) : StarConvex ℝ (w₀ : ℂ) (slitOpenRect σ₁ σ₂ T) := by
  intro s hs a b ha hb hab
  have hw₀ : (w₀ : ℂ) ∈ openRect σ₁ σ₂ T := by rw [mem_openRect]; simpa using ⟨hσ₁, hσ₂, hT⟩
  rw [mem_slitOpenRect] at hs ⊢
  refine ⟨mem_openRect.mp ((convex_openRect σ₁ σ₂ T) hw₀ (mem_openRect.mpr hs.1) ha hb hab), ?_⟩
  rintro ⟨him, hre⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp only [one_smul, zero_smul, add_zero, ofReal_re] at hre; linarith
  · have him' : (a • (w₀ : ℂ) + b • s).im = b * s.im := by simp
    have hsim : s.im = 0 := (mul_eq_zero.mp (him' ▸ him)).resolve_left hb_pos.ne'
    have hsre : 1 < s.re := by by_contra hle; push Not at hle; exact hs.2 ⟨hsim, hle⟩
    have hre' : (a • (w₀ : ℂ) + b • s).re = a * w₀ + b * s.re := by simp
    nlinarith [le_mul_of_one_le_right ha h1.le, lt_mul_of_one_lt_right hb_pos hsre]

/-! ### Combined zero-free region and strip bounds for `riemannZeta₁` and `chi4` -/

private lemma chi4_exists_zero_free_box (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → chi4.LFunction s ≠ 0 := by
  set S : Finset ℂ := DirichletCharacter.dirichletZeroFinset chi4 (-T) T
  rcases S.eq_empty_or_nonempty with hE | hneS
  · refine ⟨1 / 2, by norm_num, le_rfl, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact chi4.LFunction_ne_zero_of_one_le_re (Or.inl chi4_ne_one) h1 h0
    · have hmem : s ∈ S := (DirichletCharacter.mem_dirichletZeroFinset chi4_ne_one).mpr
        ⟨h0, by linarith, by linarith, (abs_le.mp him).1, (abs_le.mp him).2⟩
      rw [hE] at hmem; exact Finset.notMem_empty s hmem
  · set M : Finset ℝ := S.image (fun ρ ↦ 1 - ρ.re)
    have hm_pos : 0 < M.min' (hneS.image _) := by
      rcases Finset.mem_image.mp (M.min'_mem (hneS.image _)) with ⟨ρ, hρ, hEq⟩
      linarith [((DirichletCharacter.mem_dirichletZeroFinset chi4_ne_one).mp hρ).2.2.1]
    refine ⟨min (1 / 2) (M.min' (hneS.image _) / 2), by positivity, min_le_left _ _,
      fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact chi4.LFunction_ne_zero_of_one_le_re (Or.inl chi4_ne_one) h1 h0
    · have hmem : s ∈ S := (DirichletCharacter.mem_dirichletZeroFinset chi4_ne_one).mpr
        ⟨h0, by linarith [min_le_left (1 / 2 : ℝ) (M.min' (hneS.image _) / 2)], by linarith,
          (abs_le.mp him).1, (abs_le.mp him).2⟩
      have hm_le : M.min' (hneS.image _) ≤ 1 - s.re :=
        M.min'_le _ (Finset.mem_image.mpr ⟨s, hmem, rfl⟩)
      have hmin_r : min (1 / 2) (M.min' (hneS.image _) / 2) ≤ M.min' (hneS.image _) / 2 :=
        min_le_right _ _
      linarith only [hre, hm_le, hm_pos, hmin_r]

private lemma one_lt_log_abs_im_add_three (t : ℝ) : 1 < Real.log (|t| + 3) := by
  have h3 : (1 : ℝ) < Real.log 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
  exact h3.trans_le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

private lemma log_mul_log_log_le {L α : ℝ} (hL1 : 1 ≤ L) (hα : 3 / 4 ≤ α) :
    L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ) ≤ 4 * L ^ α := by
  have hL_pos : 0 < L := by positivity
  have hL4_pos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
  have hlog_le : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hL4_pos; rw [Real.log_rpow hL_pos] at h1; linarith
  have hpow13 : (Real.log L) ^ (1 / 3 : ℝ) ≤ 4 * L ^ (1 / 12 : ℝ) := by
    calc (Real.log L) ^ (1 / 3 : ℝ)
        ≤ (4 * L ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg hL1) hlog_le (by norm_num)
      _ = (4 : ℝ) ^ (1 / 3 : ℝ) * (L ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) hL4_pos.le
      _ ≤ (4 : ℝ) ^ (1 : ℝ) * L ^ ((1 / 4 : ℝ) * (1 / 3 : ℝ)) := by
          rw [← Real.rpow_mul hL_pos.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (Real.rpow_nonneg hL_pos.le _)
      _ = 4 * L ^ (1 / 12 : ℝ) := by rw [Real.rpow_one]; norm_num
  calc L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ)
      ≤ L ^ (2 / 3 : ℝ) * (4 * L ^ (1 / 12 : ℝ)) := by gcongr
    _ = 4 * L ^ (3 / 4 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hL_pos]; norm_num
    _ ≤ 4 * L ^ α := by have := Real.rpow_le_rpow_of_exponent_le hL1 hα; gcongr

/-- **Combined Vinogradov--Korobov zero-free region** for `riemannZeta₁` and `L(·, χ₄)`:
there exist `c₀ > 0` and `0 < α < 1` such that neither `riemannZeta₁ s` nor `chi4.LFunction s`
vanishes on `1 - c₀ / (Real.log (|s.im| + 3)) ^ α ≤ s.re`. -/
theorem exists_zeta_chi4_zero_free_region :
    ∃ c₀ > (0 : ℝ), ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ s : ℂ, 1 - c₀ / (Real.log (|s.im| + 3)) ^ α ≤ s.re →
        riemannZeta₁ s ≠ 0 ∧ chi4.LFunction s ≠ 0 := by
  obtain ⟨c_ζ, α₁, hc_ζ, _, hα₁_lt1, hzf_ζ⟩ := RiemannZeta.exists_vinogradov_zero_free_region
  obtain ⟨A₁, hA₁, H₂, hH₂, hzf_χ⟩ :=
    DirichletCharacter.exists_primitive_primePow_zero_free_nonreal_or_im_ge
      2 Nat.prime_two (DirichletCharacter.hasPrimePowCharSumBound_of_prime Nat.prime_two)
  obtain ⟨δ_box, hδ_pos, _, hbox_χ⟩ := chi4_exists_zero_free_box (max 1 H₂)
  set α : ℝ := max α₁ (3 / 4 : ℝ)
  set c₀ : ℝ := min c_ζ (min (A₁ / 8) δ_box)
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc₀_pos : 0 < c₀ := lt_min hc_ζ (lt_min (by positivity) hδ_pos)
  refine ⟨c₀, hc₀_pos, α, hα_pos, max_lt hα₁_lt1 (by norm_num), fun s hs_re ↦ ⟨?_, ?_⟩⟩
  · have hlog1 := (one_lt_log_abs_im_add_three s.im).le
    have hc_le : c₀ / (Real.log (|s.im| + 3)) ^ α ≤ c_ζ / (Real.log (|s.im| + 3)) ^ α₁ :=
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left hc_ζ.le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left α₁ (3 / 4))))
    have hζ := hzf_ζ s (by linarith)
    by_cases hs1 : s = 1
    · subst hs1; rw [riemannZeta₁_one]; exact one_ne_zero
    · exact fun h0 ↦ hζ ((RiemannZeta.riemannZeta₁_eq_zero_iff hs1).mp h0)
  · have hlog1 := (one_lt_log_abs_im_add_three s.im).le
    by_cases him : |s.im| ≤ max 1 H₂
    · have hc_le : c₀ / (Real.log (|s.im| + 3)) ^ α ≤ δ_box :=
        (div_le_div_of_nonneg_left hc₀_pos.le zero_lt_one (Real.one_le_rpow hlog1 hα_pos.le)).trans
          (by rw [div_one]; exact (min_le_right _ _).trans (min_le_right _ _))
      exact hbox_χ s him (by linarith)
    · push Not at him
      have him1 : 1 ≤ |s.im| := (le_max_left 1 H₂).trans him.le
      have hH_eq : max ((2 ^ 2 : ℕ) : ℝ) (|s.im| + 3) = |s.im| + 3 := by
        rw [max_eq_right]; norm_num; linarith
      have hH_ge : H₂ ≤ max ((2 ^ 2 : ℕ) : ℝ) (|s.im| + 3) := by
        rw [hH_eq]; exact le_trans (le_max_right 1 H₂) (by linarith)
      set H : ℝ := max ((2 ^ 2 : ℕ) : ℝ) (|s.im| + 3)
      have hL_lt1 : 1 < Real.log H := by
        simpa [Real.log_exp] using
          Real.log_lt_log (Real.exp_pos 1)
            (by linarith [Real.exp_one_lt_d9, hH₂.trans hH_ge] : Real.exp 1 < H)
      have hdenom := log_mul_log_log_le hL_lt1.le (le_max_right α₁ (3 / 4))
      have hpow_pos : 0 < (Real.log H) ^ α := Real.rpow_pos_of_pos (by positivity) _
      have hratio_lt : c₀ / (Real.log (|s.im| + 3)) ^ α <
          A₁ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) := by
        rw [← hH_eq]
        have h1 : c₀ / (Real.log H) ^ α ≤ (A₁ / 8) / (Real.log H) ^ α :=
          div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hpow_pos.le
        have h2 : (A₁ / 8) / (Real.log H) ^ α < (A₁ / 4) / (Real.log H) ^ α :=
          div_lt_div_of_pos_right (by linarith) hpow_pos
        have h3 : (A₁ / 4) / (Real.log H) ^ α ≤
            A₁ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) := by
          rw [show (A₁ / 4) / (Real.log H) ^ α = A₁ / (4 * (Real.log H) ^ α) by ring]
          have hpos_den :
              0 < (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hL_lt1) _)
              (Real.rpow_pos_of_pos (Real.log_pos hL_lt1) _)
          exact div_le_div_of_nonneg_left hA₁.le hpos_den hdenom
        linarith
      dsimp only [H] at hratio_lt
      exact hzf_χ 2 chi4 chi4_isPrimitive (by norm_num) s hH_ge (Or.inr him1) (by linarith)

/-- Fixed-radius zero-free closed ball around `s = 1` for both `riemannZeta₁` and `L(·, χ₄)`. -/
theorem exists_zeta_chi4_zero_free_closedBall :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧
      ∀ s ∈ Metric.closedBall (1 : ℂ) (2 * ρ₀),
        riemannZeta₁ s ≠ 0 ∧ chi4.LFunction s ≠ 0 := by
  obtain ⟨c₀, hc₀, α, hα_pos, _, hzf⟩ := exists_zeta_chi4_zero_free_region
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set ρ₀ : ℝ := min (1 / 4 : ℝ) (c₀ / (2 * (Real.log 4) ^ α))
  refine ⟨ρ₀, by positivity, min_le_left _ _, fun s hs ↦ ?_⟩
  have hdist : ‖s - 1‖ ≤ 2 * ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hρ_le : 2 * ρ₀ ≤ 1 / 2 := by linarith [min_le_left (1 / 4 : ℝ) (c₀ / (2 * (Real.log 4) ^ α))]
  have him_le : |s.im| ≤ 1 / 2 :=
    (by simpa using Complex.abs_im_le_norm (s - 1) : |s.im| ≤ ‖s - 1‖).trans (by linarith)
  have hre_ge : 1 - 2 * ρ₀ ≤ s.re := by
    have h2 := Complex.re_le_norm (1 - s)
    rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h2; linarith
  have hpow_le := Real.rpow_le_rpow (zero_le_one.trans (one_lt_log_abs_im_add_three s.im).le)
    (Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith : |s.im| + 3 ≤ 4)) hα_pos.le
  have h2ρ_le : 2 * ρ₀ ≤ c₀ / (Real.log (|s.im| + 3)) ^ α :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      (by rw [show 2 * (c₀ / (2 * (Real.log 4) ^ α)) = c₀ / (Real.log 4) ^ α by ring]
          exact div_le_div_of_nonneg_left hc₀.le
            (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_log_abs_im_add_three s.im)) _)
            hpow_le)
  exact hzf s (by linarith)

/-- **Vertical strip bounds** for `riemannZeta₁` and `L(·, χ₄)` in the Vinogradov strip
`1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10) ≤ s.re ≤ 2`. -/
theorem exists_norm_zeta₁_chi4_le_strip :
    ∃ c₁ > (0 : ℝ), c₁ ≤ 1 / 8 ∧ ∃ C > (0 : ℝ),
      ∀ s : ℂ, 1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re → s.re ≤ 2 →
        ‖riemannZeta₁ s‖ ≤ C * (|s.im| + 3) * Real.log (|s.im| + 3) ∧
          ‖chi4.LFunction s‖ ≤ C * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3) := by
  obtain ⟨T₀, hT₀, C_ζ, hC_ζ, hstrip_ζ⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_log_vinogradov_strip
  obtain ⟨B, hB, C_L, hC_L, H₁, hH₁, hstrip_L⟩ :=
    DirichletCharacter.exists_norm_LFunction_le_richert_primePow Nat.prime_two
  set c₁ : ℝ := min (1 / 8 : ℝ) ((1 / (4 * B)) ^ (2 / 3 : ℝ))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le : c₁ ≤ 1 / 8 := min_le_left _ _
  have hBc₁ : B * c₁ ^ (3 / 2 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow hc₁_pos.le (min_le_right (1 / 8) ((1 / (4 * B)) ^ (2 / 3 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
    calc B * c₁ ^ (3 / 2 : ℝ) ≤ B * (1 / (4 * B)) := by gcongr
      _ = 1 / 4 := by field_simp [hB.ne']
  set T_cut : ℝ := max T₀ H₁
  have hcomp : IsCompact (Set.Icc (7 / 8 : ℝ) 2 ×ℂ Set.Icc (-T_cut) T_cut) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M_ζ, hM_ζ⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  obtain ⟨M_L, hM_L⟩ := hcomp.exists_bound_of_continuousOn
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).continuous.continuousOn
  set C : ℝ := max 1 (max C_ζ (max C_L (max M_ζ M_L)))
  refine ⟨c₁, hc₁_pos, hc₁_le, C, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hlog3_gt1 := one_lt_log_abs_im_add_three s.im
  have hpow910_ge1 : 1 ≤ (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hlog3_gt1.le (by norm_num)
  have hs_78 : (7 / 8 : ℝ) ≤ s.re := by
    have hc_div : c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ 1 / 8 :=
      (div_le_div_of_nonneg_left hc₁_pos.le zero_lt_one hpow910_ge1).trans
        (by rw [div_one]; exact hc₁_le)
    linarith
  by_cases him : |s.im| ≤ T_cut
  · have hmem : s ∈ Set.Icc (7 / 8 : ℝ) 2 ×ℂ Set.Icc (-T_cut) T_cut :=
      Complex.mem_reProdIm.mpr ⟨⟨hs_78, hs_hi⟩, abs_le.mp him⟩
    have him3_ge1 : (1 : ℝ) ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
    have hpow14 : (1 : ℝ) ≤ (|s.im| + 3) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow him3_ge1 (by norm_num)
    refine ⟨?_, ?_⟩
    · calc ‖riemannZeta₁ s‖ ≤ M_ζ := hM_ζ s hmem
        _ ≤ C := (le_max_left M_ζ M_L).trans ((le_max_right C_L _).trans
            ((le_max_right C_ζ _).trans (le_max_right 1 _)))
        _ = C * 1 * 1 := by ring
        _ ≤ C * (|s.im| + 3) * Real.log (|s.im| + 3) := by gcongr
    · calc ‖chi4.LFunction s‖ ≤ M_L := hM_L s hmem
        _ ≤ C := (le_max_right M_ζ M_L).trans ((le_max_right C_L _).trans
            ((le_max_right C_ζ _).trans (le_max_right 1 _)))
        _ = C * 1 * 1 := by ring
        _ ≤ C * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3) := by gcongr
  · push Not at him
    have him_T₀ : T₀ ≤ |s.im| := (le_max_left T₀ H₁).trans him.le
    have him_H₁ : H₁ ≤ |s.im| := (le_max_right T₀ H₁).trans him.le
    have him_pos : 0 < |s.im| := by linarith
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him_pos; linarith
    have hlog_im_ge1 : 1 ≤ Real.log |s.im| := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9, hT₀.trans him_T₀] : Real.exp 1 ≤ |s.im|)
    have hlog_mono := Real.log_le_log him_pos (by linarith : |s.im| ≤ |s.im| + 3)
    have hpow_cmp : (Real.log |s.im|) ^ (4 / 5 : ℝ) ≤ (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) :=
      (Real.rpow_le_rpow (by linarith) hlog_mono (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hlog3_gt1.le (by norm_num))
    have hs_vino : 1 - (Real.log |s.im|) ^ (-(4 / 5 : ℝ)) ≤ s.re := by
      have hdiv : c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤
          1 / (Real.log |s.im|) ^ (4 / 5 : ℝ) :=
        (div_le_div_of_nonneg_right (hc₁_le.trans (by norm_num)) (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos (by linarith) _) hpow_cmp)
      rw [Real.rpow_neg (by linarith), ← one_div]; linarith
    have hζ_norm := (hstrip_ζ s him_T₀ hs_vino hs_hi).trans
      (mul_le_mul_of_nonneg_left hlog_mono hC_ζ.le)
    have hζ₁_eq : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
        one_mul]
    have hs_sub1 : ‖s - 1‖ ≤ |s.im| + 3 := by
      have htri := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : |s.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [sub_re, one_re, sub_im, one_im, sub_zero] at htri; linarith
    have hC_ζ_le : C_ζ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC_L_le : C_L ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨?_, ?_⟩
    · rw [hζ₁_eq, norm_mul]
      calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ (|s.im| + 3) * (C_ζ * Real.log (|s.im| + 3)) :=
            mul_le_mul hs_sub1 hζ_norm (norm_nonneg _) (by positivity)
        _ ≤ C * (|s.im| + 3) * Real.log (|s.im| + 3) := by
            rw [mul_left_comm, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ζ_le (by positivity))
              (zero_lt_one.trans hlog3_gt1).le
    · have hH_eq : max ((2 ^ 2 : ℕ) : ℝ) (|s.im| + 3) = |s.im| + 3 := by
        rw [max_eq_right]; norm_num; linarith [hH₁.trans him_H₁]
      have hL_bd := hstrip_L 2 chi4 chi4_isPrimitive (by norm_num) s hs_78 hs_hi
        (by rw [hH_eq]; linarith)
      rw [hH_eq] at hL_bd
      have hmax_le : max 0 (1 - s.re) ≤ c₁ := max_le hc₁_pos.le (by
        have h1 : c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ c₁ :=
          (div_le_div_of_nonneg_left hc₁_pos.le zero_lt_one hpow910_ge1).trans (div_one c₁).le
        linarith)
      have hexp_le : B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) hmax_le (by norm_num))
          hB.le).trans hBc₁
      calc ‖chi4.LFunction s‖
          ≤ C_L * (|s.im| + 3) ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) *
              Real.log (|s.im| + 3) := hL_bd
        _ ≤ C_L * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3) := by
            gcongr; linarith [abs_nonneg s.im]
        _ ≤ C * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_L_le (by positivity))
              (zero_lt_one.trans hlog3_gt1).le

/-! ### Holomorphic square root of `riemannZeta₁ * chi4.LFunction` -/

private lemma riemannZeta₁_mul_chi4_two_pos :
    0 < (riemannZeta₁ 2 * chi4.LFunction 2).re ∧ (riemannZeta₁ 2 * chi4.LFunction 2).im = 0 := by
  have hζ₁_two : riemannZeta₁ 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [← one_mul (riemannZeta₁ 2), show (1 : ℂ) = (2 - 1)⁻¹ by norm_num,
      ← riemannZeta_eq_inv_sub_mul (by norm_num : (2 : ℂ) ≠ 1), riemannZeta_two]
    push_cast; ring
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (ZMod.χ₄ n : ℝ) / (n : ℝ) ^ 2
  have hterm_eq : ∀ n : ℕ, LSeries.term (fun k ↦ chi4 k) 2 n = (f n : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, f]
    · have hχ_n : chi4 ↑n = (ZMod.χ₄ ↑n : ℂ) := rfl
      rw [LSeries.term_of_ne_zero hn, hχ_n]
      simp only [f, hn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_intCast]
      congr 1
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hsum_c := chi4.LSeriesSummable_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  have hsum_r : Summable f :=
    (Complex.reCLM.summable hsum_c).congr fun n ↦ by
      rw [Complex.reCLM_apply, hterm_eq n, Complex.ofReal_re]
  have hL_real : chi4.LFunction 2 = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [chi4.LFunction_eq_LSeries (by norm_num : (1 : ℝ) < (2 : ℂ).re), LSeries,
      Complex.ofReal_tsum]
    exact tsum_congr hterm_eq
  have hsum_z : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    simpa only [one_div, ← Real.rpow_two] using
      (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
  have hsum_tail : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 - 1 := by
    have hz := zeta_eq_tsum_one_div_nat_cpow (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    rw [riemannZeta_two] at hz
    have hre_z : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
      have h := congrArg Complex.re hz
      rw [Complex.re_tsum (Complex.ofRealCLM.summable hsum_z |>.congr fun n ↦ by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_div]; rfl)] at h
      have h1 : (∑' n : ℕ, ((1 : ℂ) / (n : ℂ) ^ (2 : ℂ)).re) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
        tsum_congr fun n ↦ by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
            ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
            ← Complex.ofReal_div, Complex.ofReal_re]
      rw [h1] at h
      have hpi : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by norm_cast
      linarith
    have hsplit : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 =
        0 + 1 + ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      rw [hsum_z.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_z).tsum_eq_zero_add]
      norm_num; congr 1; ext b; ring
    linarith
  have hf_sum : ∑' n : ℕ, f n = 1 + ∑' n : ℕ, f (n + 2) := by
    rw [hsum_r.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_r).tsum_eq_zero_add]
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by simp [f]
    rw [hf0, hf1, zero_add]
  have htail_le : |∑' n : ℕ, f (n + 2)| ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsum2 : Summable (fun n : ℕ ↦ f (n + 2)) := (summable_nat_add_iff 2).mpr hsum_r
    calc |∑' n : ℕ, f (n + 2)| ≤ ∑' n : ℕ, |f (n + 2)| := norm_tsum_le_tsum_norm hsum2.norm
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
          refine hsum2.norm.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 2).mpr hsum_z)
          dsimp only [f]; rw [ite_eq_right (by omega), abs_div, abs_sq]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          have hnb := chi4.norm_le_one (n + 2)
          simpa [chi4_apply] using hnb
      _ = Real.pi ^ 2 / 6 - 1 := hsum_tail
  have hpi_bd : Real.pi ^ 2 / 6 < 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2; have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hL2_pos : 0 < 1 + ∑' n : ℕ, f (n + 2) := by
    have hlo : -(Real.pi ^ 2 / 6 - 1) ≤ ∑' n : ℕ, f (n + 2) := (abs_le.mp htail_le).1
    linarith only [hlo, hpi_bd]
  rw [hζ₁_two, hL_real, hf_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (by positivity) hL2_pos, rfl⟩

/-- **Holomorphic square-root branch** of `riemannZeta₁ s * chi4.LFunction s`:
there exist `c₀ > 0` and `0 < α < 1` such that for every `T ≥ 2` and
`0 < c ≤ c₀ / (Real.log (T + 4)) ^ α`, there is a holomorphic function `h` on
`openRect (1 - c) 3 (T + 1)` with `h s ^ 2 = riemannZeta₁ s * chi4.LFunction s` and `h 2 > 0`. -/
theorem exists_holomorphic_sqrt_zeta_chi4 :
    ∃ c₀ > (0 : ℝ), ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ T : ℝ, 2 ≤ T → ∀ c : ℝ, 0 < c → c ≤ c₀ / (Real.log (T + 4)) ^ α →
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (openRect (1 - c) 3 (T + 1)) ∧
          (∀ s ∈ openRect (1 - c) 3 (T + 1),
            h s ^ 2 = riemannZeta₁ s * chi4.LFunction s) ∧
          0 < (h 2).re ∧ (h 2).im = 0 := by
  obtain ⟨c₀, hc₀, α, hα_pos, hα_lt1, hzf⟩ := exists_zeta_chi4_zero_free_region
  refine ⟨c₀, hc₀, α, hα_pos, hα_lt1, fun T hT c hc_pos hc_le ↦ ?_⟩
  set g : ℂ → ℂ := fun s ↦ riemannZeta₁ s * chi4.LFunction s
  set U : Set ℂ := openRect (1 - c) 3 (T + 1)
  have h2_mem : (2 : ℂ) ∈ U := by
    rw [mem_openRect]; refine ⟨?_, by norm_num, ?_⟩ <;> simp <;> linarith
  have hU_sc : IsSimplyConnected U := by
    have : ContractibleSpace U := (convex_openRect (1 - c) 3 (T + 1)).contractibleSpace ⟨2, h2_mem⟩
    exact SimplyConnectedSpace.ofContractible _
  have hg_diff : DifferentiableOn ℂ g U :=
    (differentiable_riemannZeta₁.mul
      (DirichletCharacter.differentiable_LFunction chi4_ne_one)).differentiableOn
  have hg_ne : (0 : ℂ) ∉ g '' U := by
    rintro ⟨s, hs, hs0⟩
    rw [mem_openRect] at hs
    have hpow_le := Real.rpow_le_rpow
      (zero_le_one.trans (one_lt_log_abs_im_add_three s.im).le)
      (Real.log_le_log (by linarith [abs_nonneg s.im])
        (by linarith [hs.2.2] : |s.im| + 3 ≤ T + 4))
      hα_pos.le
    have hlog_pos := lt_trans zero_lt_one (one_lt_log_abs_im_add_three s.im)
    have hc_le_s : c ≤ c₀ / (Real.log (|s.im| + 3)) ^ α :=
      hc_le.trans (div_le_div_of_nonneg_left hc₀.le (Real.rpow_pos_of_pos hlog_pos _) hpow_le)
    obtain ⟨hζ_ne, hL_ne⟩ := hzf s (by linarith only [hs.1, hc_le_s])
    exact mul_ne_zero hζ_ne hL_ne hs0
  obtain ⟨h₀, hh₀_diff, hh₀_sq⟩ := TauCeti.exists_differentiableOn_pow_eq hU_sc
    (isOpen_openRect (1 - c) 3 (T + 1)) hg_diff hg_ne two_ne_zero
  obtain ⟨hg2_re, hg2_im⟩ := riemannZeta₁_mul_chi4_two_pos
  set r : ℝ := Real.sqrt (g 2).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hg2_re
  have hr_sq : (r : ℂ) ^ 2 = g 2 := by
    rw [show g 2 = ((g 2).re : ℂ) from Complex.ext rfl hg2_im, ← Complex.ofReal_pow,
      Real.sq_sqrt hg2_re.le]
  have hh₀_2 : h₀ 2 ^ 2 = g 2 := hh₀_sq h2_mem
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hh₀_2.trans hr_sq.symm) with hpos | hneg
  · exact ⟨h₀, hh₀_diff, fun s hs ↦ hh₀_sq hs,
      by rw [hpos, Complex.ofReal_re]; exact hr_pos, by rw [hpos, Complex.ofReal_im]⟩
  · exact ⟨fun s ↦ -h₀ s, hh₀_diff.neg, fun s hs ↦ by simp only [neg_sq]; exact hh₀_sq hs,
      by dsimp only; rw [hneg, neg_neg, Complex.ofReal_re]; exact hr_pos,
      by dsimp only; rw [hneg, neg_neg, Complex.ofReal_im]⟩

end SumTwoSquares
