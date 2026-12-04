module

public import PaperLib.Geometry.StrebelDessinModuli.KoebeArea

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Extremal Disc-Packing Maximizer for Strebel Differentials on the Riemann Sphere

Defines the normalized competing family `AdmissibleDiscs A` of pairwise disjoint univalent
holomorphic disc embeddings centered at a finite pole set `A : Finset ℂ` (containing `0, 1`) and
at `∞` on `OnePoint ℂ`, together with the Strebel reduced-modulus energy functional
`strebelEnergy`, and proves the existence of a maximizer (`exists_maximizer_admissibleDiscs`) via
the Koebe `1/4` bounds (`KoebeArea`), Montel's selection theorem (`TauCeti.montel`), and Hurwitz's
theorem (`TauCeti.hurwitz_injOn`, `TauCeti.hurwitz_eventually_exists_eq_zero`).

## Main declarations

* `TauCeti.RiemannSurface.AdmissibleDiscs`: pairwise disjoint univalent holomorphic disc embeddings
  around each finite pole `a ∈ A` and `∞`.
* `TauCeti.RiemannSurface.strebelEnergy`: the weighted logarithmic derivative functional
  `∑ a ∈ A, (L_fin a) ^ 2 * log ‖deriv (Φ.φ a) 0‖ + L_inf ^ 2 * log ‖deriv Φ.g 0‖`.
* `TauCeti.RiemannSurface.exists_maximizer_admissibleDiscs`: existence of a global maximizer of
  `strebelEnergy` over `AdmissibleDiscs A` when `0 ∈ A`, `1 ∈ A`, `L_fin > 0` on `A`, and
  `L_inf > 0`.
-/

public noncomputable section

open Complex Metric Set Filter Topology Function

namespace TauCeti.RiemannSurface

/-! ### 1. Admissible Disc Families and Strebel Energy Functional -/

/-- A normalized competing family of pairwise disjoint univalent holomorphic disc embeddings on
`OnePoint ℂ` centered at `a ∈ A` and at `∞` (represented by `z ↦ (g z)⁻¹`). -/
structure AdmissibleDiscs (A : Finset ℂ) where
  /-- Univalent holomorphic disc map centered at `a ∈ A`. -/
  φ : ℂ → ℂ → ℂ
  /-- Univalent holomorphic disc map centered at `0` for `z ↦ (g z)⁻¹` around `∞`. -/
  g : ℂ → ℂ
  /-- Holomorphy of `φ a` on the open unit disc for each `a ∈ A`. -/
  φ_diff : ∀ a ∈ A, DifferentiableOn ℂ (φ a) (ball (0 : ℂ) 1)
  /-- Injectivity of `φ a` on the open unit disc for each `a ∈ A`. -/
  φ_inj : ∀ a ∈ A, InjOn (φ a) (ball (0 : ℂ) 1)
  /-- Center normalization `φ a 0 = a` for each `a ∈ A`. -/
  φ_zero : ∀ a ∈ A, φ a 0 = a
  /-- Holomorphy of `g` on the open unit disc. -/
  g_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)
  /-- Injectivity of `g` on the open unit disc. -/
  g_inj : InjOn g (ball (0 : ℂ) 1)
  /-- Center normalization `g 0 = 0` (sending `0` to `∞`). -/
  g_zero : g 0 = 0
  /-- Pairwise disjointness of the finite disc images `φ a '' ball 0 1`. -/
  disj_fin : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    Disjoint (φ a '' ball (0 : ℂ) 1) (φ b '' ball (0 : ℂ) 1)
  /-- Disjointness of each finite disc image from the disc at `∞` (`φ a z₁ ≠ (g z₂)⁻¹`). -/
  disj_inf : ∀ a ∈ A, ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
    φ a z₁ * g z₂ ≠ 1

/-- The weighted logarithmic conformal-radius functional maximized by Strebel ring domains:
`∑ a ∈ A, (L_fin a) ^ 2 * log ‖deriv (Φ.φ a) 0‖ + L_inf ^ 2 * log ‖deriv Φ.g 0‖`. -/
@[expose] def strebelEnergy (A : Finset ℂ) (L_fin : ℂ → ℝ) (L_inf : ℝ)
    (Φ : AdmissibleDiscs A) : ℝ :=
  (∑ a ∈ A, (L_fin a) ^ 2 * Real.log ‖deriv (Φ.φ a) 0‖) +
    L_inf ^ 2 * Real.log ‖deriv Φ.g 0‖

/-- Definitional expansion of `strebelEnergy`. -/
theorem strebelEnergy_def (A : Finset ℂ) (L_fin : ℂ → ℝ) (L_inf : ℝ) (Φ : AdmissibleDiscs A) :
    strebelEnergy A L_fin L_inf Φ =
      (∑ a ∈ A, (L_fin a) ^ 2 * Real.log ‖deriv (Φ.φ a) 0‖) +
        L_inf ^ 2 * Real.log ‖deriv Φ.g 0‖ := rfl

/-- Nonvanishing of `deriv (Φ.φ a) 0` for every finite pole `a ∈ A`. -/
theorem AdmissibleDiscs.deriv_φ_zero_ne {A : Finset ℂ} (Φ : AdmissibleDiscs A) {a : ℂ}
    (ha : a ∈ A) : deriv (Φ.φ a) 0 ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn (Φ.φ_diff a ha) isOpen_ball (Φ.φ_inj a ha)
    (mem_ball_self one_pos)

/-- Nonvanishing of `deriv Φ.g 0`. -/
theorem AdmissibleDiscs.deriv_g_zero_ne {A : Finset ℂ} (Φ : AdmissibleDiscs A) :
    deriv Φ.g 0 ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn Φ.g_diff isOpen_ball Φ.g_inj (mem_ball_self one_pos)

/-! ### 2. Nonemptiness and Uniform Koebe Bounds -/

private theorem exists_admissibleDiscs (A : Finset ℂ) : Nonempty (AdmissibleDiscs A) := by
  classical
  -- Find a positive separation `d` between distinct points of `A`.
  let S : Finset (ℂ × ℂ) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
  have hsep : ∃ d > 0, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 * d < ‖a - b‖ := by
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p ↦ ‖p.1 - p.2‖) hS
      have hne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      have hpos : 0 < ‖p₀.1 - p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      refine ⟨‖p₀.1 - p₀.2‖ / 3, by positivity, fun a ha b hb hab ↦ ?_⟩
      have hmem : (a, b) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      have hle := hmin (a, b) hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, one_pos, fun a ha b hb hab ↦ ?_⟩
      exfalso
      have hmem : (a, b) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      rw [hS] at hmem
      exact Finset.notMem_empty _ hmem
  obtain ⟨d, hd, hsep_d⟩ := hsep
  set M : ℝ := (∑ a ∈ A, ‖a‖) + d + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ a ∈ A, ‖a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have ha_lt_M : ∀ a ∈ A, ‖a‖ + d < M := fun a ha ↦ by
    have hle : ‖a‖ ≤ ∑ x ∈ A, ‖x‖ :=
      Finset.single_le_sum (fun x _ ↦ norm_nonneg x) ha
    linarith
  let φ : ℂ → ℂ → ℂ := fun a z ↦ a + (d : ℂ) * z
  let g : ℂ → ℂ := fun z ↦ ((2 * M)⁻¹ : ℂ) * z
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h2MC : ((2 * M)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne'))
  refine ⟨⟨φ, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a _
    exact (differentiableOn_const a).add
      ((differentiableOn_const (d : ℂ)).mul differentiableOn_id)
  · intro a _ z₁ _ z₂ _ heq
    exact mul_left_cancel₀ hdC (add_left_cancel heq)
  · intro a _; simp [φ]
  · exact (differentiableOn_const _).mul differentiableOn_id
  · intro z₁ _ z₂ _ heq
    exact mul_left_cancel₀ h2MC heq
  · simp [g]
  · intro a ha b hb hab
    rw [Set.disjoint_iff]
    rintro w ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩
    have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
    have hsub : a - b = (d : ℂ) * (z₂ - z₁) := by linear_combination -heq
    have hle : ‖a - b‖ ≤ 2 * d := by
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
      have htri : ‖z₂ - z₁‖ ≤ ‖z₂‖ + ‖z₁‖ := norm_sub_le z₂ z₁
      nlinarith
    linarith [hsep_d a ha b hb hab]
  · intro a ha z₁ hz₁ z₂ hz₂ hprod
    have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
    have hφ_lt : ‖φ a z₁‖ < M := by
      calc ‖a + (d : ℂ) * z₁‖ ≤ ‖a‖ + ‖(d : ℂ) * z₁‖ := norm_add_le _ _
        _ = ‖a‖ + d * ‖z₁‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
        _ ≤ ‖a‖ + d := by nlinarith
        _ < M := ha_lt_M a ha
    have hg_lt : ‖g z₂‖ < (2 * M)⁻¹ := by
      have hnorm : ‖((2 * M)⁻¹ : ℂ)‖ = (2 * M)⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hM.le]
      calc ‖((2 * M)⁻¹ : ℂ) * z₂‖ = (2 * M)⁻¹ * ‖z₂‖ := by rw [norm_mul, hnorm]
        _ < (2 * M)⁻¹ * 1 := by gcongr
        _ = (2 * M)⁻¹ := mul_one _
    have hlt1 : ‖φ a z₁ * g z₂‖ < 1 := by
      calc ‖φ a z₁ * g z₂‖ = ‖φ a z₁‖ * ‖g z₂‖ := norm_mul _ _
        _ ≤ M * (2 * M)⁻¹ := mul_le_mul hφ_lt.le hg_lt.le (norm_nonneg _) hM.le
        _ = 2⁻¹ := by field_simp [hM.ne']
        _ < 1 := by norm_num
    rw [hprod, norm_one] at hlt1
    exact lt_irrefl 1 hlt1

private theorem norm_deriv_φ_le {A : Finset ℂ} (h0 : (0 : ℂ) ∈ A) (h1 : (1 : ℂ) ∈ A)
    (Φ : AdmissibleDiscs A) {a : ℂ} (ha : a ∈ A) :
    ‖deriv (Φ.φ a) 0‖ ≤ 4 * (‖a‖ + 1) := by
  by_cases ha0 : a = 0
  · have hnot : (1 : ℂ) ∉ Φ.φ a '' ball (0 : ℂ) 1 := by
      rintro ⟨z, hz, hfz⟩
      have hdisj := Φ.disj_fin a ha 1 h1 (by rw [ha0]; exact zero_ne_one)
      exact Set.disjoint_left.mp hdisj ⟨z, hz, hfz⟩
        ⟨0, mem_ball_self one_pos, Φ.φ_zero 1 h1⟩
    have hb := norm_deriv_le_four_mul_dist_of_notMem (Φ.φ_diff a ha) (Φ.φ_inj a ha) hnot
    rw [Φ.φ_zero a ha, ha0, sub_zero, norm_one] at hb
    rw [ha0, norm_zero, zero_add]
    exact hb
  · have hnot : (0 : ℂ) ∉ Φ.φ a '' ball (0 : ℂ) 1 := by
      rintro ⟨z, hz, hfz⟩
      have hdisj := Φ.disj_fin a ha 0 h0 ha0
      exact Set.disjoint_left.mp hdisj ⟨z, hz, hfz⟩
        ⟨0, mem_ball_self one_pos, Φ.φ_zero 0 h0⟩
    have hb := norm_deriv_le_four_mul_dist_of_notMem (Φ.φ_diff a ha) (Φ.φ_inj a ha) hnot
    rw [Φ.φ_zero a ha, zero_sub, norm_neg] at hb
    linarith

private theorem norm_deriv_g_le {A : Finset ℂ} (h1 : (1 : ℂ) ∈ A) (Φ : AdmissibleDiscs A) :
    ‖deriv Φ.g 0‖ ≤ 4 := by
  have hnot : (1 : ℂ) ∉ Φ.g '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hgz⟩
    have hne := Φ.disj_inf 1 h1 0 (mem_ball_self one_pos) z hz
    rw [Φ.φ_zero 1 h1, hgz, one_mul] at hne
    exact hne rfl
  have hb := norm_deriv_le_four_mul_dist_of_notMem Φ.g_diff Φ.g_inj hnot
  simpa [Φ.g_zero] using hb

private theorem strebelEnergy_bddAbove {A : Finset ℂ} (h0 : (0 : ℂ) ∈ A)
    (h1 : (1 : ℂ) ∈ A) (L_fin : ℂ → ℝ) (L_inf : ℝ) :
    BddAbove (Set.range (strebelEnergy A L_fin L_inf)) := by
  refine ⟨(∑ a ∈ A, (L_fin a) ^ 2 * Real.log (4 * (‖a‖ + 1))) +
    L_inf ^ 2 * Real.log 4, ?_⟩
  rintro _ ⟨Φ, rfl⟩
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun a ha ↦ ?_
    have hpos : 0 < ‖deriv (Φ.φ a) 0‖ := norm_pos_iff.mpr (Φ.deriv_φ_zero_ne ha)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (norm_deriv_φ_le h0 h1 Φ ha)) (sq_nonneg _)
  · have hpos : 0 < ‖deriv Φ.g 0‖ := norm_pos_iff.mpr Φ.deriv_g_zero_ne
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (norm_deriv_g_le h1 Φ)) (sq_nonneg _)

/-! ### 3. Lower Conformal-Radius Bound and Uniform Disc Bounds -/

private theorem lower_deriv_bound_of_energy_ge {A : Finset ℂ} (h0 : (0 : ℂ) ∈ A)
    (h1 : (1 : ℂ) ∈ A) {L_fin : ℂ → ℝ} {L_inf : ℝ}
    (hL_fin : ∀ a ∈ A, 0 < L_fin a) (hL_inf : 0 < L_inf) (E₀ : ℝ) :
    ∃ c₀ > 0, ∀ Φ : AdmissibleDiscs A, E₀ ≤ strebelEnergy A L_fin L_inf Φ →
      (∀ a ∈ A, c₀ ≤ ‖deriv (Φ.φ a) 0‖) ∧ c₀ ≤ ‖deriv Φ.g 0‖ := by
  classical
  set M_top : ℝ :=
    (∑ a ∈ A, (L_fin a) ^ 2 * Real.log (4 * (‖a‖ + 1))) + L_inf ^ 2 * Real.log 4
  have hlog_φ_le : ∀ (Φ : AdmissibleDiscs A) (a : ℂ) (ha : a ∈ A),
      (L_fin a) ^ 2 * Real.log ‖deriv (Φ.φ a) 0‖ ≤
        (L_fin a) ^ 2 * Real.log (4 * (‖a‖ + 1)) := fun Φ a ha ↦
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (norm_pos_iff.mpr (Φ.deriv_φ_zero_ne ha)) (norm_deriv_φ_le h0 h1 Φ ha))
      (sq_nonneg _)
  have hlog_g_le : ∀ Φ : AdmissibleDiscs A,
      L_inf ^ 2 * Real.log ‖deriv Φ.g 0‖ ≤ L_inf ^ 2 * Real.log 4 := fun Φ ↦
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (norm_pos_iff.mpr Φ.deriv_g_zero_ne) (norm_deriv_g_le h1 Φ)) (sq_nonneg _)
  -- Minimum positive squared weight over all poles.
  have hA_ne : A.Nonempty := ⟨0, h0⟩
  obtain ⟨a_min, ha_min, hmin_w⟩ := A.exists_min_image (fun a ↦ (L_fin a) ^ 2) hA_ne
  set w_min : ℝ := min ((L_fin a_min) ^ 2) (L_inf ^ 2)
  have hw_min_pos : 0 < w_min := lt_min (sq_pos_of_pos (hL_fin a_min ha_min)) (sq_pos_of_pos hL_inf)
  have hgap_nn : 0 ≤ max 0 (M_top - E₀) := le_max_left _ _
  -- Lower bound `log ‖deriv ... 0‖` for each pole using the sum gap `M_top - E₀`.
  set B_low : ℝ := Real.log 4 - max 0 (M_top - E₀) / w_min
  -- For `φ a`, upper bound is `log (4 * (‖a‖ + 1)) ≥ log 4`, so `log ‖φ' a 0‖ ≥ B_low`
  -- whenever `log (4 * (‖a‖ + 1)) - log ‖φ' a 0‖ ≤ (M_top - E₀) / (L_fin a)²`.
  refine ⟨Real.exp B_low, Real.exp_pos B_low, fun Φ hE ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
  · have hsum_diff :
        (L_fin a) ^ 2 * (Real.log (4 * (‖a‖ + 1)) - Real.log ‖deriv (Φ.φ a) 0‖) ≤
          M_top - strebelEnergy A L_fin L_inf Φ := by
      have hterm_nn : ∀ b ∈ A, 0 ≤
          (L_fin b) ^ 2 * (Real.log (4 * (‖b‖ + 1)) - Real.log ‖deriv (Φ.φ b) 0‖) :=
        fun b hb ↦ by linarith [hlog_φ_le Φ b hb]
      have hg_nn : 0 ≤ L_inf ^ 2 * (Real.log 4 - Real.log ‖deriv Φ.g 0‖) := by
        linarith [hlog_g_le Φ]
      have hsingle :
          (L_fin a) ^ 2 * (Real.log (4 * (‖a‖ + 1)) - Real.log ‖deriv (Φ.φ a) 0‖) ≤
            ∑ b ∈ A, (L_fin b) ^ 2 *
              (Real.log (4 * (‖b‖ + 1)) - Real.log ‖deriv (Φ.φ b) 0‖) :=
        Finset.single_le_sum hterm_nn ha
      have htot : M_top - strebelEnergy A L_fin L_inf Φ =
          (∑ b ∈ A, (L_fin b) ^ 2 *
              (Real.log (4 * (‖b‖ + 1)) - Real.log ‖deriv (Φ.φ b) 0‖)) +
            L_inf ^ 2 * (Real.log 4 - Real.log ‖deriv Φ.g 0‖) := by
        simp only [M_top, strebelEnergy, mul_sub, Finset.sum_sub_distrib]
        ring
      linarith
    have hw_le : w_min ≤ (L_fin a) ^ 2 := (min_le_left _ _).trans (hmin_w a ha)
    have hwa_pos : 0 < (L_fin a) ^ 2 := sq_pos_of_pos (hL_fin a ha)
    have hdiff_le : Real.log (4 * (‖a‖ + 1)) - Real.log ‖deriv (Φ.φ a) 0‖ ≤
        max 0 (M_top - E₀) / w_min := by
      have h1 : Real.log (4 * (‖a‖ + 1)) - Real.log ‖deriv (Φ.φ a) 0‖ ≤
          (M_top - E₀) / (L_fin a) ^ 2 := by
        rw [le_div_iff₀ hwa_pos]; linarith
      have h2 : (M_top - E₀) / (L_fin a) ^ 2 ≤ max 0 (M_top - E₀) / (L_fin a) ^ 2 :=
        div_le_div_of_nonneg_right (le_max_right _ _) hwa_pos.le
      have h3 : max 0 (M_top - E₀) / (L_fin a) ^ 2 ≤ max 0 (M_top - E₀) / w_min :=
        div_le_div_of_nonneg_left hgap_nn hw_min_pos hw_le
      exact h1.trans (h2.trans h3)
    have hlog4_le : Real.log 4 ≤ Real.log (4 * (‖a‖ + 1)) :=
      Real.log_le_log (by norm_num) (by linarith [norm_nonneg a])
    have hlog_ge : B_low ≤ Real.log ‖deriv (Φ.φ a) 0‖ := by linarith
    rw [← Real.exp_log (norm_pos_iff.mpr (Φ.deriv_φ_zero_ne ha))]
    exact Real.exp_le_exp.mpr hlog_ge
  · have hsum_diff : L_inf ^ 2 * (Real.log 4 - Real.log ‖deriv Φ.g 0‖) ≤
        M_top - strebelEnergy A L_fin L_inf Φ := by
      have hterm_nn : ∀ b ∈ A, 0 ≤
          (L_fin b) ^ 2 * (Real.log (4 * (‖b‖ + 1)) - Real.log ‖deriv (Φ.φ b) 0‖) :=
        fun b hb ↦ by linarith [hlog_φ_le Φ b hb]
      have hsum_nn : 0 ≤ ∑ b ∈ A,
          (L_fin b) ^ 2 * (Real.log (4 * (‖b‖ + 1)) - Real.log ‖deriv (Φ.φ b) 0‖) :=
        Finset.sum_nonneg hterm_nn
      have htot : M_top - strebelEnergy A L_fin L_inf Φ =
          (∑ b ∈ A, (L_fin b) ^ 2 *
              (Real.log (4 * (‖b‖ + 1)) - Real.log ‖deriv (Φ.φ b) 0‖)) +
            L_inf ^ 2 * (Real.log 4 - Real.log ‖deriv Φ.g 0‖) := by
        simp only [M_top, strebelEnergy, mul_sub, Finset.sum_sub_distrib]
        ring
      linarith
    have hw_le : w_min ≤ L_inf ^ 2 := min_le_right _ _
    have hwi_pos : 0 < L_inf ^ 2 := sq_pos_of_pos hL_inf
    have hdiff_le : Real.log 4 - Real.log ‖deriv Φ.g 0‖ ≤ max 0 (M_top - E₀) / w_min := by
      have h1 : Real.log 4 - Real.log ‖deriv Φ.g 0‖ ≤ (M_top - E₀) / L_inf ^ 2 := by
        rw [le_div_iff₀ hwi_pos]; linarith
      have h2 : (M_top - E₀) / L_inf ^ 2 ≤ max 0 (M_top - E₀) / L_inf ^ 2 :=
        div_le_div_of_nonneg_right (le_max_right _ _) hwi_pos.le
      have h3 : max 0 (M_top - E₀) / L_inf ^ 2 ≤ max 0 (M_top - E₀) / w_min :=
        div_le_div_of_nonneg_left hgap_nn hw_min_pos hw_le
      exact h1.trans (h2.trans h3)
    have hlog_ge : B_low ≤ Real.log ‖deriv Φ.g 0‖ := by linarith
    rw [← Real.exp_log (norm_pos_iff.mpr Φ.deriv_g_zero_ne)]
    exact Real.exp_le_exp.mpr hlog_ge

private theorem uniform_bound_of_lower_deriv {A : Finset ℂ} (h0 : (0 : ℂ) ∈ A)
    (Φ : AdmissibleDiscs A) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hφ0 : c₀ ≤ ‖deriv (Φ.φ 0) 0‖) (hg0 : c₀ ≤ ‖deriv Φ.g 0‖) :
    (∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 1, ‖Φ.φ a z‖ ≤ 4 / c₀) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ‖Φ.g z‖ ≤ 4 / c₀) := by
  have hcov_g : ball (0 : ℂ) (c₀ / 4) ⊆ Φ.g '' ball (0 : ℂ) 1 := by
    have hsub := ball_subset_image_of_injOn Φ.g_diff Φ.g_inj
    rw [Φ.g_zero] at hsub
    exact (ball_subset_ball (by linarith)).trans hsub
  have hcov_0 : ball (0 : ℂ) (c₀ / 4) ⊆ Φ.φ 0 '' ball (0 : ℂ) 1 := by
    have hsub := ball_subset_image_of_injOn (Φ.φ_diff 0 h0) (Φ.φ_inj 0 h0)
    rw [Φ.φ_zero 0 h0] at hsub
    exact (ball_subset_ball (by linarith)).trans hsub
  refine ⟨fun a ha z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hzero : Φ.φ a z = 0
    · rw [hzero, norm_zero]; positivity
    · have hnot : (Φ.φ a z)⁻¹ ∉ ball (0 : ℂ) (c₀ / 4) := by
        intro hmem
        obtain ⟨z₂, hz₂, hgz₂⟩ := hcov_g hmem
        exact Φ.disj_inf a ha z hz z₂ hz₂ (by rw [hgz₂, mul_inv_cancel₀ hzero])
      rw [mem_ball_zero_iff, norm_inv, not_lt] at hnot
      have hpos : 0 < ‖Φ.φ a z‖ := norm_pos_iff.mpr hzero
      rw [le_div_iff₀ hc₀]
      have hmul := mul_le_mul_of_nonneg_left hnot hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith
  · by_cases hzero : Φ.g z = 0
    · rw [hzero, norm_zero]; positivity
    · have hnot : (Φ.g z)⁻¹ ∉ ball (0 : ℂ) (c₀ / 4) := by
        intro hmem
        obtain ⟨z₁, hz₁, hφz₁⟩ := hcov_0 hmem
        exact Φ.disj_inf 0 h0 z₁ hz₁ z hz (by rw [hφz₁, inv_mul_cancel₀ hzero])
      rw [mem_ball_zero_iff, norm_inv, not_lt] at hnot
      have hpos : 0 < ‖Φ.g z‖ := norm_pos_iff.mpr hzero
      rw [le_div_iff₀ hc₀]
      have hmul := mul_le_mul_of_nonneg_left hnot hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith

/-! ### 4. Existence of a Global Maximizer via Montel and Hurwitz -/

/-- **Existence of an extremal disc packing**: given a finite set `A : Finset ℂ` containing `0`
and `1` and strictly positive weights `L_fin` on `A` and `L_inf > 0`, there exists
`Φ_* : AdmissibleDiscs A` maximizing `strebelEnergy A L_fin L_inf` over `AdmissibleDiscs A`. -/
theorem exists_maximizer_admissibleDiscs (A : Finset ℂ) (h0 : (0 : ℂ) ∈ A)
    (h1 : (1 : ℂ) ∈ A) (L_fin : ℂ → ℝ) (hL_fin : ∀ a ∈ A, 0 < L_fin a)
    (L_inf : ℝ) (hL_inf : 0 < L_inf) :
    ∃ Φ_star : AdmissibleDiscs A,
      ∀ Φ : AdmissibleDiscs A,
        strebelEnergy A L_fin L_inf Φ ≤ strebelEnergy A L_fin L_inf Φ_star := by
  classical
  obtain ⟨Φ₀⟩ := exists_admissibleDiscs A
  let S : Set ℝ := Set.range (strebelEnergy A L_fin L_inf)
  have hS_ne : S.Nonempty := ⟨strebelEnergy A L_fin L_inf Φ₀, ⟨Φ₀, rfl⟩⟩
  have hS_bdd : BddAbove S := strebelEnergy_bddAbove h0 h1 L_fin L_inf
  set E_sup : ℝ := sSup S
  -- Pick a maximizing sequence `Φ_seq : ℕ → AdmissibleDiscs A`.
  have hex_seq : ∀ n : ℕ, ∃ Φ : AdmissibleDiscs A,
      E_sup - ((n : ℝ) + 1)⁻¹ < strebelEnergy A L_fin L_inf Φ := fun n ↦ by
    have hlt : E_sup - ((n : ℝ) + 1)⁻¹ < E_sup := by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    obtain ⟨y, ⟨Φ, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨Φ, hy⟩
  choose Φ_seq hΦ_seq using hex_seq
  have hE_ge : ∀ n : ℕ, E_sup - 1 ≤ strebelEnergy A L_fin L_inf (Φ_seq n) := fun n ↦ by
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [hΦ_seq n]
  have hE_le : ∀ n : ℕ, strebelEnergy A L_fin L_inf (Φ_seq n) ≤ E_sup := fun n ↦
    le_csSup hS_bdd ⟨Φ_seq n, rfl⟩
  -- Uniform lower derivative bound `c₀ > 0` and uniform disc bound `4 / c₀`.
  obtain ⟨c₀, hc₀, hlow⟩ := lower_deriv_bound_of_energy_ge h0 h1 hL_fin hL_inf (E_sup - 1)
  have hlow_n : ∀ n, (∀ a ∈ A, c₀ ≤ ‖deriv ((Φ_seq n).φ a) 0‖) ∧
      c₀ ≤ ‖deriv (Φ_seq n).g 0‖ := fun n ↦ hlow (Φ_seq n) (hE_ge n)
  have hbdd_n : ∀ n,
      (∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 1, ‖(Φ_seq n).φ a z‖ ≤ 4 / c₀) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖(Φ_seq n).g z‖ ≤ 4 / c₀) := fun n ↦
    uniform_bound_of_lower_deriv h0 (Φ_seq n) hc₀ ((hlow_n n).1 0 h0) (hlow_n n).2
  -- Package all components into `Option A → ℂ` and extract one Montel subsequence.
  let F : ℕ → ℂ → (Option A → ℂ) := fun n z o ↦
    match o with
    | none => (Φ_seq n).g z
    | some a => (Φ_seq n).φ a.1 z
  have hF_diff : ∀ n, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1) := fun n ↦ by
    rw [differentiableOn_pi]
    intro o
    cases o with
    | none => exact (Φ_seq n).g_diff
    | some a => exact (Φ_seq n).φ_diff a.1 a.2
  have hF_lb : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 4 / c₀) fun n z hz ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro o
      cases o with
      | none => exact (hbdd_n n).2 z hz
      | some a => exact (hbdd_n n).1 a.1 a.2 z hz
  obtain ⟨σ, G, hσ, hG_diff, hG_conv⟩ := TauCeti.montel isOpen_ball hF_diff hF_lb
  -- Extract coordinate limits `φ_star` and `g_star`.
  let φ_star : ℂ → ℂ → ℂ := fun a z ↦
    if ha : a ∈ A then G z (some ⟨a, ha⟩) else a
  let g_star : ℂ → ℂ := fun z ↦ G z none
  have hconv_coord : ∀ o : Option A,
      TendstoLocallyUniformlyOn (fun n z ↦ F (σ n) z o) (fun z ↦ G z o)
        atTop (ball (0 : ℂ) 1) :=
    fun o ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option A ↦ ℂ)
      o).uniformContinuous.comp_tendstoLocallyUniformlyOn hG_conv
  have hconv_g : TendstoLocallyUniformlyOn (fun n ↦ (Φ_seq (σ n)).g) g_star
      atTop (ball (0 : ℂ) 1) :=
    hconv_coord none
  have hconv_φ : ∀ a ∈ A, TendstoLocallyUniformlyOn (fun n ↦ (Φ_seq (σ n)).φ a)
      (φ_star a) atTop (ball (0 : ℂ) 1) := fun a ha ↦ by
    have hc := hconv_coord (some ⟨a, ha⟩)
    refine hc.congr_right fun z _ ↦ ?_
    simp [φ_star, ha]
  have hφ_diff : ∀ a ∈ A, DifferentiableOn ℂ (φ_star a) (ball (0 : ℂ) 1) := fun a ha ↦
    (hconv_φ a ha).differentiableOn (Eventually.of_forall fun n ↦ (Φ_seq (σ n)).φ_diff a ha)
      isOpen_ball
  have hg_diff : DifferentiableOn ℂ g_star (ball (0 : ℂ) 1) :=
    hconv_g.differentiableOn (Eventually.of_forall fun n ↦ (Φ_seq (σ n)).g_diff) isOpen_ball
  -- Pointwise limits at `0` and derivative limits at `0`.
  have hφ_zero : ∀ a ∈ A, φ_star a 0 = a := fun a ha ↦ by
    have ht := (hconv_φ a ha).tendsto_at (mem_ball_self one_pos)
    have hconst : Tendsto (fun n : ℕ ↦ (Φ_seq (σ n)).φ a 0) atTop (𝓝 a) := by
      simp_rw [(Φ_seq _).φ_zero a ha]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hconst
  have hg_zero : g_star 0 = 0 := by
    have ht := hconv_g.tendsto_at (mem_ball_self one_pos)
    have hconst : Tendsto (fun n : ℕ ↦ (Φ_seq (σ n)).g 0) atTop (𝓝 (0 : ℂ)) := by
      simp_rw [(Φ_seq _).g_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hconst
  have hderiv_φ_tend : ∀ a ∈ A,
      Tendsto (fun n ↦ deriv ((Φ_seq (σ n)).φ a) 0)
        atTop (𝓝 (deriv (φ_star a) 0)) := fun a ha ↦
    ((hconv_φ a ha).deriv (Eventually.of_forall fun n ↦ (Φ_seq (σ n)).φ_diff a ha)
      isOpen_ball).tendsto_at (mem_ball_self one_pos)
  have hderiv_g_tend :
      Tendsto (fun n ↦ deriv (Φ_seq (σ n)).g 0) atTop (𝓝 (deriv g_star 0)) :=
    (hconv_g.deriv (Eventually.of_forall fun n ↦ (Φ_seq (σ n)).g_diff)
      isOpen_ball).tendsto_at (mem_ball_self one_pos)
  have hderiv_φ_ge : ∀ a ∈ A, c₀ ≤ ‖deriv (φ_star a) 0‖ := fun a ha ↦
    ge_of_tendsto ((hderiv_φ_tend a ha).norm)
      (Eventually.of_forall fun n ↦ (hlow_n (σ n)).1 a ha)
  have hderiv_g_ge : c₀ ≤ ‖deriv g_star 0‖ :=
    ge_of_tendsto hderiv_g_tend.norm (Eventually.of_forall fun n ↦ (hlow_n (σ n)).2)
  -- Nonconstancy and injectivity via Hurwitz's theorem.
  have hφ_nonconst : ∀ a ∈ A, ¬ ∃ v, ∀ z ∈ ball (0 : ℂ) 1, φ_star a z = v := by
    rintro a ha ⟨v, hv⟩
    have hev : φ_star a =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ v :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hv
    have hd0 : deriv (φ_star a) 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    have := hderiv_φ_ge a ha
    rw [hd0, norm_zero] at this
    linarith
  have hg_nonconst : ¬ ∃ v, ∀ z ∈ ball (0 : ℂ) 1, g_star z = v := by
    rintro ⟨v, hv⟩
    have hev : g_star =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ v :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hv
    have hd0 : deriv g_star 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hd0, norm_zero] at hderiv_g_ge
    linarith
  have hφ_inj : ∀ a ∈ A, InjOn (φ_star a) (ball (0 : ℂ) 1) := fun a ha ↦
    (TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦ (Φ_seq (σ n)).φ_diff a ha) (hconv_φ a ha)
      (Frequently.of_forall fun n ↦ (Φ_seq (σ n)).φ_inj a ha)).resolve_right
      (hφ_nonconst a ha)
  have hg_inj : InjOn g_star (ball (0 : ℂ) 1) :=
    (TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦ (Φ_seq (σ n)).g_diff) hconv_g
      (Frequently.of_forall fun n ↦ (Φ_seq (σ n)).g_inj)).resolve_right hg_nonconst
  -- Pairwise disjointness of the limiting discs via Hurwitz's theorem for zeros.
  have hdisj_fin : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (φ_star a '' ball (0 : ℂ) 1) (φ_star b '' ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    rw [Set.disjoint_iff]
    rintro w ⟨⟨z₁, hz₁, h1eq⟩, ⟨z₂, hz₂, h2eq⟩⟩
    have hconst_conv : TendstoLocallyUniformlyOn
        (fun n (_ : ℂ) ↦ (Φ_seq (σ n)).φ b z₂) (fun _ ↦ w) atTop (ball (0 : ℂ) 1) := by
      have ht : Tendsto (fun n ↦ (Φ_seq (σ n)).φ b z₂) atTop (𝓝 w) :=
        h2eq ▸ (hconv_φ b hb).tendsto_at hz₂
      exact (ht.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
    have hsub_conv : TendstoLocallyUniformlyOn
        (fun n z ↦ (Φ_seq (σ n)).φ a z - (Φ_seq (σ n)).φ b z₂)
        (fun z ↦ φ_star a z - w) atTop (ball (0 : ℂ) 1) :=
      (hconv_φ a ha).sub hconst_conv
    have hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, φ_star a z - w = 0 := fun hall ↦
      hφ_nonconst a ha ⟨w, fun z hz ↦ sub_eq_zero.mp (hall z hz)⟩
    have hex := TauCeti.hurwitz_eventually_exists_eq_zero isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦ ((Φ_seq (σ n)).φ_diff a ha).sub (differentiableOn_const _))
      hsub_conv hz₁ (sub_eq_zero.mpr h1eq) hnc one_pos
    obtain ⟨n, z₁', hz₁', hzero⟩ := hex.exists
    have hmem1 : (Φ_seq (σ n)).φ b z₂ ∈ (Φ_seq (σ n)).φ a '' ball (0 : ℂ) 1 :=
      ⟨z₁', hz₁'.1, sub_eq_zero.mp hzero⟩
    have hmem2 : (Φ_seq (σ n)).φ b z₂ ∈ (Φ_seq (σ n)).φ b '' ball (0 : ℂ) 1 :=
      ⟨z₂, hz₂, rfl⟩
    exact Set.disjoint_left.mp ((Φ_seq (σ n)).disj_fin a ha b hb hab) hmem1 hmem2
  have hdisj_inf : ∀ a ∈ A, ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      φ_star a z₁ * g_star z₂ ≠ 1 := by
    intro a ha z₁ hz₁ z₂ hz₂ hprod
    have hgz₂_ne : g_star z₂ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
    have hconst_g : TendstoLocallyUniformlyOn
        (fun n (_ : ℂ) ↦ (Φ_seq (σ n)).g z₂) (fun _ ↦ g_star z₂)
        atTop (ball (0 : ℂ) 1) :=
      ((hconv_g.tendsto_at hz₂).tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
    have hconst_1 : TendstoLocallyUniformlyOn
        (fun (_ : ℕ) (_ : ℂ) ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) atTop (ball (0 : ℂ) 1) :=
      (tendsto_const_nhds.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
    have hmul_conv : TendstoLocallyUniformlyOn
        (fun n z ↦ (Φ_seq (σ n)).φ a z * (Φ_seq (σ n)).g z₂ - 1)
        (fun z ↦ φ_star a z * g_star z₂ - 1) atTop (ball (0 : ℂ) 1) := by
      have hmul : TendstoLocallyUniformlyOn
          (fun n z ↦ (Φ_seq (σ n)).φ a z * (Φ_seq (σ n)).g z₂)
          (fun z ↦ φ_star a z * g_star z₂) atTop (ball (0 : ℂ) 1) := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
        intro K hK hKc
        have huφ := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
          (hconv_φ a ha) K hK hKc
        set C : ℝ := 4 / c₀
        rw [Metric.tendstoUniformlyOn_iff] at huφ ⊢
        intro ε hε
        have hgt := Metric.tendsto_atTop.mp (hconv_g.tendsto_at hz₂)
          (ε / (2 * (C + 1))) (by positivity)
        have hφt := huφ (ε / (2 * (‖g_star z₂‖ + 1))) (by positivity)
        obtain ⟨N₁, hN₁⟩ := hgt
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hφt
        refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn w hw ↦ ?_⟩
        have h1 : ‖(Φ_seq (σ n)).g z₂ - g_star z₂‖ < ε / (2 * (C + 1)) := by
          simpa [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
        have h2 : ‖(Φ_seq (σ n)).φ a w - φ_star a w‖ <
            ε / (2 * (‖g_star z₂‖ + 1)) := by
          simpa [dist_eq_norm, norm_sub_rev] using hN₂ n ((le_max_right _ _).trans hn) w hw
        have hφn_le : ‖(Φ_seq (σ n)).φ a w‖ ≤ C := (hbdd_n (σ n)).1 a ha w (hK hw)
        have hsplit : φ_star a w * g_star z₂ - (Φ_seq (σ n)).φ a w * (Φ_seq (σ n)).g z₂ =
            (φ_star a w - (Φ_seq (σ n)).φ a w) * g_star z₂ +
              (Φ_seq (σ n)).φ a w * (g_star z₂ - (Φ_seq (σ n)).g z₂) := by ring
        rw [dist_eq_norm, hsplit]
        have hle1 : ‖(φ_star a w - (Φ_seq (σ n)).φ a w) * g_star z₂‖ < ε / 2 := by
          rw [norm_mul, norm_sub_rev]
          calc ‖(Φ_seq (σ n)).φ a w - φ_star a w‖ * ‖g_star z₂‖
              ≤ ‖(Φ_seq (σ n)).φ a w - φ_star a w‖ * (‖g_star z₂‖ + 1) := by
                gcongr; linarith
            _ < (ε / (2 * (‖g_star z₂‖ + 1))) * (‖g_star z₂‖ + 1) := by gcongr
            _ = ε / 2 := by field_simp [show (‖g_star z₂‖ + 1) ≠ 0 by positivity]
        have hle2 :
            ‖(Φ_seq (σ n)).φ a w * (g_star z₂ - (Φ_seq (σ n)).g z₂)‖ < ε / 2 := by
          rw [norm_mul, norm_sub_rev]
          calc ‖(Φ_seq (σ n)).φ a w‖ * ‖(Φ_seq (σ n)).g z₂ - g_star z₂‖
              ≤ (C + 1) * ‖(Φ_seq (σ n)).g z₂ - g_star z₂‖ := by gcongr; linarith
            _ < (C + 1) * (ε / (2 * (C + 1))) := by gcongr
            _ = ε / 2 := by field_simp [show (C + 1) ≠ 0 by positivity]
        exact (norm_add_le _ _).trans_lt (by linarith)
      exact hmul.sub hconst_1
    have hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, φ_star a z * g_star z₂ - 1 = 0 := fun hall ↦
      hφ_nonconst a ha ⟨(g_star z₂)⁻¹, fun z hz ↦ by
        have h1 : φ_star a z * g_star z₂ = 1 := sub_eq_zero.mp (hall z hz)
        exact eq_inv_of_mul_eq_one_left h1⟩
    have hex := TauCeti.hurwitz_eventually_exists_eq_zero isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦
        (((Φ_seq (σ n)).φ_diff a ha).mul (differentiableOn_const _)).sub
          (differentiableOn_const _))
      hmul_conv hz₁ (sub_eq_zero.mpr hprod) hnc one_pos
    obtain ⟨n, z₁', hz₁', hzero⟩ := hex.exists
    exact (Φ_seq (σ n)).disj_inf a ha z₁' hz₁'.1 z₂ hz₂ (sub_eq_zero.mp hzero)
  -- Assemble the maximizing `AdmissibleDiscs A` and prove it achieves `E_sup`.
  let Φ_star : AdmissibleDiscs A :=
    ⟨φ_star, g_star, hφ_diff, hφ_inj, hφ_zero, hg_diff, hg_inj, hg_zero,
      hdisj_fin, hdisj_inf⟩
  have hE_tend_sup : Tendsto (fun n ↦ strebelEnergy A L_fin L_inf (Φ_seq (σ n)))
      atTop (𝓝 E_sup) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ E_sup - ((σ n : ℝ) + 1)⁻¹) (h := fun _ ↦ E_sup)
      ?_ tendsto_const_nhds
      (fun n ↦ (hΦ_seq (σ n)).le) (fun n ↦ hE_le (σ n))
    have hinv : Tendsto (fun n : ℕ ↦ ((σ n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).atTop_add tendsto_const_nhds))
    simpa using tendsto_const_nhds.sub hinv
  have hE_tend_star : Tendsto (fun n ↦ strebelEnergy A L_fin L_inf (Φ_seq (σ n)))
      atTop (𝓝 (strebelEnergy A L_fin L_inf Φ_star)) := by
    refine Tendsto.add ?_ ?_
    · have hsum_tend : ∀ S : Finset ℂ, S ⊆ A →
          Tendsto (fun n ↦ ∑ a ∈ S,
              (L_fin a) ^ 2 * Real.log ‖deriv ((Φ_seq (σ n)).φ a) 0‖)
            atTop (𝓝 (∑ a ∈ S,
              (L_fin a) ^ 2 * Real.log ‖deriv (φ_star a) 0‖)) := fun S hSA ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          have haA : a ∈ A := hSA (Finset.mem_insert_self a S)
          have hSA' : S ⊆ A := (Finset.subset_insert a S).trans hSA
          simp_rw [Finset.sum_insert ha]
          have hd_pos : 0 < ‖deriv (φ_star a) 0‖ := hc₀.trans_le (hderiv_φ_ge a haA)
          exact (tendsto_const_nhds.mul
            ((Real.continuousAt_log hd_pos.ne').tendsto.comp (hderiv_φ_tend a haA).norm)).add
            (ih hSA')
      exact hsum_tend A Subset.rfl
    · have hd_pos : 0 < ‖deriv g_star 0‖ := hc₀.trans_le hderiv_g_ge
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log hd_pos.ne').tendsto.comp hderiv_g_tend.norm)
  have hE_eq : strebelEnergy A L_fin L_inf Φ_star = E_sup :=
    tendsto_nhds_unique hE_tend_star hE_tend_sup
  exact ⟨Φ_star, fun Φ ↦ hE_eq.symm ▸ le_csSup hS_bdd ⟨Φ, rfl⟩⟩

end TauCeti.RiemannSurface
