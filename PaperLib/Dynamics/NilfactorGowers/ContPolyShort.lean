module

public import PaperLib.Dynamics.NilfactorGowers.ContPolyCurve

import PaperLib.Dynamics.NilfactorGowers.ShortStepPiece

/-!
# Exponentially Decaying $L^p$ Short-Step Square-Function Bounds on $\mathbb{R}^d$

This module combines the uniform $L^q$ and exponentially decaying $L^2$ Littlewood–Paley piece
bounds from `ShortStepPiece` via Marcinkiewicz interpolation and Littlewood–Paley telescoping to
establish the exponentially decaying $L^p(\mathbb{R}^d)$ short-step square-function theorems
`exists_contPolyAvg_shortStep_sq_le_memLp` and `exists_contPolyMult_shortStep_sq_le`
($1 \le d$, $1 < p < \infty$).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox
  PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 1. Piece-by-Piece Interpolation Across All $1 < p < \infty$ -/

private lemma rpow_sqrt_triple {C₂ r : ℝ} (hC : 0 < C₂) (hr : 0 < r) (l n : ℕ) {θ : ℝ} :
    (Real.sqrt (C₂ * (2 : ℝ) ^ (-(l : ℝ)) * r ^ n)) ^ θ =
      (Real.sqrt C₂) ^ θ * (2 : ℝ) ^ (-(θ / 2) * (l : ℝ)) * ((Real.sqrt r) ^ θ) ^ n := by
  rw [Real.sqrt_mul (mul_nonneg hC.le (by positivity)), Real.sqrt_mul hC.le,
    Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  have h2 : (Real.sqrt ((2 : ℝ) ^ (-(l : ℝ)))) ^ θ = (2 : ℝ) ^ (-(θ / 2) * (l : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have h3 : (Real.sqrt (r ^ n)) ^ θ = ((Real.sqrt r) ^ θ) ^ n := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast r n,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le, ← Real.rpow_natCast _ n, ← Real.rpow_mul hr.le]
    congr 1; ring
  rw [h2, h3]

private lemma exists_shortStep_gaussDiff_sq_lp_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp1 : 1 < p) :
    ∃ (A c₀ ρ : ℝ), 0 < A ∧ 0 < c₀ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (l K : ℕ) (m : ℤ) (F : (Fin d → ℝ) → ℂ), Measurable F →
        MemLp F (ENNReal.ofReal p) volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
            ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) F) x‖ ^ 2))
          (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (A * (2 : ℝ) ^ (-c₀ * (l : ℝ)) * ρ ^ shortGap d l m) *
            eLpNorm F (ENNReal.ofReal p) volume := by
  obtain ⟨C₂, hC₂_pos, htwo⟩ := exists_shortStep_gaussDiff_sq_two_le hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (2 : ℝ) ^ (-(1 / (d : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  have hT_eq : ∀ (l K : ℕ) (m : ℤ) {q : ℝ} (hq : 0 < q) {g : (Fin d → ℝ) → ℂ} (hg : Measurable g),
      eLpNorm (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K),
          ∑ j ∈ Finset.range (2 ^ l),
            ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2)))
        (ENNReal.ofReal q) volume =
      eLpNorm (fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2))
        (ENNReal.ofReal q) volume := fun l K m {q} hq {g} hg ↦ by
    have hm : Measurable fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun j _ ↦
          (measurable_shortStepAvg d k l j (measurable_gaussDiff _ hg)).norm.pow_const 2)
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
        hm.ennreal_ofReal.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
        hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have htwo_ofReal : ∀ (l K : ℕ) (m : ℤ) (g : (Fin d → ℝ) → ℂ), Measurable g →
      MemLp g (ENNReal.ofReal 2) volume →
      eLpNorm (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K),
          ∑ j ∈ Finset.range (2 ^ l),
            ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2)))
        (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal (Real.sqrt (C₂ * (2 : ℝ) ^ (-(l : ℝ)) * r ^ shortGap d l m)) *
          eLpNorm g (ENNReal.ofReal 2) volume := fun l K m g hg hgLp ↦ by
    rw [hT_eq l K m two_pos hg]
    rw [show ENNReal.ofReal 2 = 2 by norm_num] at hgLp ⊢
    exact htwo l K m g hg hgLp
  rcases lt_trichotomy p 2 with hp_lt2 | rfl | hp_gt2
  · set p₀ : ℝ := (1 + p) / 2
    have hp₀1 : 1 < p₀ := by dsimp only [p₀]; linarith
    have hlt₀ : p₀ < p := by dsimp only [p₀]; linarith
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_shortStep_gaussDiff_sq_lq_le hd hp₀1 (by linarith)
    set θ : ℝ := 2 * (p - p₀) / (p * (2 - p₀))
    have hθ_pos : 0 < θ :=
      div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))
    set ρ : ℝ := (Real.sqrt r) ^ θ
    have hρ1 : ρ < 1 := Real.rpow_lt_one (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_lt' one_pos]; simpa using hr_lt1) hθ_pos
    set Ki : ℝ := (p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ (2 : ℝ) / (2 - p)) ^ (1 / p)
    set A : ℝ := Ki * M₀ ^ (p₀ * (2 - p) / (p * (2 - p₀))) * (Real.sqrt C₂) ^ θ
    have hA_pos : 0 < A := by
      have h1 : 0 < p - p₀ := by linarith
      have h2 : 0 < 2 - p := by linarith
      have h3 : 0 < p := by linarith
      have hKi : 0 < Ki := by dsimp only [Ki]; positivity
      have hC2r : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂_pos
      positivity
    refine ⟨A, θ / 2, ρ, hA_pos, half_pos hθ_pos, by positivity, hρ1, fun l K m F hF _ ↦ ?_⟩
    let T : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞ := fun g x ↦
      ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2))
    have hT_m : ∀ g, Measurable g → Measurable (T g) := fun g hg ↦
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun j _ ↦ (measurable_shortStepAvg d k l j
          (measurable_gaussDiff _ hg)).norm.pow_const 2)).ennreal_ofReal
    have hint := eLpNorm_le_interp_strong_type (by linarith : 0 < p₀) hlt₀ hp_lt2 hM₀_pos
      (Real.sqrt_pos.mpr (by positivity : 0 < C₂ * (2 : ℝ) ^ (-(l : ℝ)) * r ^ shortGap d l m))
      T hT_m (fun _ _ hg₁ hg₂ hL₁ hL₂ ↦
        shortStep_gaussDiff_piece_subadd m hp₀1 (by norm_num) hg₁ hg₂ hL₁ hL₂)
      (fun g hg hgLp ↦ by rw [hT_eq l K m (by linarith) hg]; exact hM₀ l K m g hg hgLp)
      (htwo_ofReal l K m) hF
    rw [hT_eq l K m (by linarith) hF] at hint
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
    have hsp := rpow_sqrt_triple hC₂_pos hr_pos l (shortGap d l m) (θ := θ)
    dsimp only [A, Ki, ρ]; rw [show 2 * (p - p₀) / (p * (2 - p₀)) = θ from rfl, hsp]; ring
  · refine ⟨Real.sqrt C₂, 1 / 2, Real.sqrt r, Real.sqrt_pos.mpr hC₂_pos, by norm_num,
      Real.sqrt_nonneg _, by rw [Real.sqrt_lt' one_pos]; simpa using hr_lt1,
      fun l K m F hF hFLp ↦ ?_⟩
    rw [show ENNReal.ofReal 2 = 2 by norm_num] at hFLp ⊢
    refine (htwo l K m F hF hFLp).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
    have hsp := rpow_sqrt_triple hC₂_pos hr_pos l (shortGap d l m) (θ := 1)
    simpa only [Real.rpow_one, neg_div] using hsp
  · set p₁ : ℝ := p + 1
    have hlt₁ : p < p₁ := by dsimp only [p₁]; linarith
    have hp₁1 : 1 < p₁ := by dsimp only [p₁]; linarith
    have hp₁2 : p₁ ≠ 2 := by dsimp only [p₁]; linarith
    obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_shortStep_gaussDiff_sq_lq_le hd hp₁1 hp₁2
    set θ : ℝ := 2 * (p₁ - p) / (p * (p₁ - 2))
    have hθ_pos : 0 < θ :=
      div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))
    set ρ : ℝ := (Real.sqrt r) ^ θ
    have hρ1 : ρ < 1 := Real.rpow_lt_one (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_lt' one_pos]; simpa using hr_lt1) hθ_pos
    set Ki : ℝ := (p * (2 : ℝ) ^ (2 : ℝ) / (p - 2) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) ^ (1 / p)
    set A : ℝ := Ki * (Real.sqrt C₂) ^ θ * M₁ ^ (p₁ * (p - 2) / (p * (p₁ - 2)))
    have hA_pos : 0 < A := by
      have h1 : 0 < p - 2 := by linarith
      have h2 : 0 < p₁ - p := by linarith
      have h3 : 0 < p := by linarith
      have hKi : 0 < Ki := by dsimp only [Ki]; positivity
      have hC2r : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂_pos
      positivity
    refine ⟨A, θ / 2, ρ, hA_pos, half_pos hθ_pos, by positivity, hρ1, fun l K m F hF _ ↦ ?_⟩
    let T : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞ := fun g x ↦
      ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2))
    have hT_m : ∀ g, Measurable g → Measurable (T g) := fun g hg ↦
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun j _ ↦ (measurable_shortStepAvg d k l j
          (measurable_gaussDiff _ hg)).norm.pow_const 2)).ennreal_ofReal
    have hint := eLpNorm_le_interp_strong_type two_pos hp_gt2 hlt₁
      (Real.sqrt_pos.mpr (by positivity : 0 < C₂ * (2 : ℝ) ^ (-(l : ℝ)) * r ^ shortGap d l m))
      hM₁_pos T hT_m (fun _ _ hg₁ hg₂ hL₁ hL₂ ↦
        shortStep_gaussDiff_piece_subadd m (by norm_num) hp₁1 hg₁ hg₂ hL₁ hL₂)
      (htwo_ofReal l K m)
      (fun g hg hgLp ↦ by rw [hT_eq l K m (by linarith) hg]; exact hM₁ l K m g hg hgLp) hF
    rw [hT_eq l K m (by linarith) hF] at hint
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
    have hsp := rpow_sqrt_triple hC₂_pos hr_pos l (shortGap d l m) (θ := θ)
    dsimp only [A, Ki, ρ]; rw [show 2 * (p₁ - p) / (p * (p₁ - 2)) = θ from rfl, hsp]; ring

/-! ### 2. Telescoping and Main Short-Step Square-Function Theorems -/

private lemma geom_sum_le_inv (N : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ n ∈ Finset.range (N + 1), ρ ^ n ≤ 1 / (1 - ρ) := by
  rw [geom_sum_eq hρ1.ne]
  have heq : (ρ ^ (N + 1) - 1) / (ρ - 1) = (1 - ρ ^ (N + 1)) / (1 - ρ) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 (N + 1)]) (sub_pos.mpr hρ1).le

private lemma sum_rho_shortGap_le (d l N : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ρ ^ shortGap d l m ≤
      (2 / (1 - ρ)) * ((d * l + 1 : ℕ) : ℝ) := by
  classical
  set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpos : ∑ m ∈ I.filter (fun m : ℤ ↦ 0 ≤ m), ρ ^ shortGap d l m ≤ 1 / (1 - ρ) := by
    have heq : ∑ m ∈ I.filter (fun m : ℤ ↦ 0 ≤ m), ρ ^ shortGap d l m =
        ∑ n ∈ Finset.range (N + 1), ρ ^ n := by
      refine (Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_).symm
      · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro a _ b _ hab; exact Int.ofNat.inj hab
      · intro m hm; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro n _; congr 1; rw [shortGap_def]; split_ifs <;> omega
    rw [heq]; exact geom_sum_le_inv N hρ0 hρ1
  have hmid : ∑ m ∈ I.filter (fun m : ℤ ↦ m < 0 ∧ -((d * l : ℕ) : ℤ) ≤ m), ρ ^ shortGap d l m ≤
      ((d * l : ℕ) : ℝ) := by
    have hsub : I.filter (fun m : ℤ ↦ m < 0 ∧ -((d * l : ℕ) : ℤ) ≤ m) ⊆
        Finset.Ico (-((d * l : ℕ) : ℤ)) 0 := fun m hm ↦ by
      rw [Finset.mem_filter] at hm; rw [Finset.mem_Ico]; exact ⟨hm.2.2, hm.2.1⟩
    calc ∑ m ∈ I.filter (fun m : ℤ ↦ m < 0 ∧ -((d * l : ℕ) : ℤ) ≤ m), ρ ^ shortGap d l m
        = ∑ _m ∈ I.filter (fun m : ℤ ↦ m < 0 ∧ -((d * l : ℕ) : ℤ) ≤ m), (1 : ℝ) :=
          Finset.sum_congr rfl fun m hm ↦ by
            rw [Finset.mem_filter] at hm
            rw [show shortGap d l m = 0 by rw [shortGap_def]; split_ifs <;> omega, pow_zero]
      _ ≤ ((Finset.Ico (-((d * l : ℕ) : ℤ)) 0).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card hsub
      _ = ((d * l : ℕ) : ℝ) := by rw [Int.card_Ico]; norm_cast; omega
  have hneg : ∑ m ∈ I.filter (fun m : ℤ ↦ m < -((d * l : ℕ) : ℤ)), ρ ^ shortGap d l m ≤
      1 / (1 - ρ) := by
    set s := I.filter (fun m : ℤ ↦ m < -((d * l : ℕ) : ℤ))
    let φ : ℤ → ℕ := fun m ↦ m.natAbs - d * l
    have hinj : Set.InjOn φ s := fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only [φ] at hab; omega
    have hsub : s.image φ ⊆ Finset.range (N + 1) := fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_range]; dsimp only [φ]; omega
    have hcongr : ∑ m ∈ s, ρ ^ shortGap d l m = ∑ m ∈ s, ρ ^ φ m :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        rw [show shortGap d l m = φ m by rw [shortGap_def]; dsimp only [φ]; split_ifs <;> omega]
    calc ∑ m ∈ s, ρ ^ shortGap d l m
        = ∑ t ∈ s.image φ, ρ ^ t := by rw [hcongr, Finset.sum_image hinj]
      _ ≤ ∑ t ∈ Finset.range (N + 1), ρ ^ t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ pow_nonneg hρ0 t
      _ ≤ 1 / (1 - ρ) := geom_sum_le_inv N hρ0 hρ1
  have hsplit : ∑ m ∈ I, ρ ^ shortGap d l m =
      ∑ m ∈ I.filter (fun m : ℤ ↦ 0 ≤ m), ρ ^ shortGap d l m +
      ∑ m ∈ I.filter (fun m : ℤ ↦ m < 0 ∧ -((d * l : ℕ) : ℤ) ≤ m), ρ ^ shortGap d l m +
      ∑ m ∈ I.filter (fun m : ℤ ↦ m < -((d * l : ℕ) : ℤ)), ρ ^ shortGap d l m := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun m : ℤ ↦ 0 ≤ m)]
    have hnot : I.filter (fun m : ℤ ↦ ¬ 0 ≤ m) = I.filter (fun m : ℤ ↦ m < 0) :=
      Finset.filter_congr fun _ _ ↦ not_le
    rw [hnot, ← Finset.sum_filter_add_sum_filter_not (I.filter (fun m : ℤ ↦ m < 0))
      (fun m : ℤ ↦ -((d * l : ℕ) : ℤ) ≤ m), add_assoc]
    congr 1; congr 1
    · rw [Finset.filter_filter]
    · rw [Finset.filter_filter]
      exact Finset.sum_congr (Finset.filter_congr fun m _ ↦ by omega) fun _ _ ↦ rfl
  have h1le : (1 : ℝ) ≤ 2 / (1 - ρ) := by rw [le_div_iff₀ h1m]; linarith
  rw [hsplit]
  calc _ ≤ 1 / (1 - ρ) + ((d * l : ℕ) : ℝ) + 1 / (1 - ρ) :=
        add_le_add (add_le_add hpos hmid) hneg
    _ = 2 / (1 - ρ) + ((d * l : ℕ) : ℝ) := by ring
    _ ≤ 2 / (1 - ρ) + (2 / (1 - ρ)) * ((d * l : ℕ) : ℝ) :=
        add_le_add_right (le_mul_of_one_le_left (Nat.cast_nonneg _) h1le) _
    _ = (2 / (1 - ρ)) * ((d * l + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Exponentially decaying $L^p(\mathbb{R}^d)$ bound for the level-$l$ continuous short-step
square function of `contPolyAvg` on general measurable $F \in L^p(\mathbb{R}^d)$
($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyAvg_shortStep_sq_le_memLp {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (l K : ℕ) (F : (Fin d → ℝ) → ℂ), Measurable F → MemLp F p volume →
        eLpNorm (fun x : Fin d → ℝ ↦
          Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
            ‖contPolyAvg d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) F x -
             contPolyAvg d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) F x‖ ^ 2))
          p volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm F p volume := by
  have hp_gt1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  obtain ⟨A, c₀, ρ, hA_pos, hc₀_pos, hρ0, hρ1, hpiece⟩ :=
    exists_shortStep_gaussDiff_sq_lp_le hd hp_gt1
  set c : ℝ := c₀ / 2
  have hc_pos : 0 < c := half_pos hc₀_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Mlin : ℝ := max 1 ((d : ℝ) / (c * Real.log 2))
  have hMlin_pos : 0 < Mlin := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  set C : ℝ := A * (2 / (1 - ρ)) * Mlin
  refine ⟨C, c, by positivity, hc_pos, fun l K F hF hFLp ↦ ?_⟩
  rw [hp_eq] at hFLp ⊢
  set q : ℝ := p.toReal
  have hq_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hp_gt1
  have hq_le1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := hq_gt1.le
  set M_idx : ℕ := K * 2 ^ l
  let kIdx : Fin M_idx → ℕ := fun a ↦ l + a.1 / 2 ^ l
  let jIdx : Fin M_idx → ℕ := fun a ↦ a.1 % 2 ^ l
  let D : Fin M_idx → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ :=
    fun a g x ↦ shortStepAvg d (kIdx a) l (jIdx a) g x
  have hD_m : ∀ (a : Fin M_idx) {g : (Fin d → ℝ) → ℂ}, Measurable g → Measurable (D a g) :=
    fun a {_} hg ↦ measurable_shortStepAvg d _ _ _ hg
  have hD_add_ae : ∀ (a : Fin M_idx) {g₁ g₂ : (Fin d → ℝ) → ℂ},
      Measurable g₁ → Measurable g₂ →
      MemLp g₁ (ENNReal.ofReal q) volume → MemLp g₂ (ENNReal.ofReal q) volume →
      ∀ᵐ x : Fin d → ℝ, D a (g₁ + g₂) x = D a g₁ x + D a g₂ x := fun a {_ _} hg₁ hg₂ h1 h2 ↦ by
    have hr := contPolyAvg_add_ae d (shortRight (kIdx a) l (jIdx a)) hq_le1 ENNReal.ofReal_ne_top
      hq_le1 ENNReal.ofReal_ne_top hg₁ hg₂ h1 h2
    have hl := contPolyAvg_add_ae d (shortLeft (kIdx a) l (jIdx a)) hq_le1 ENNReal.ofReal_ne_top
      hq_le1 ENNReal.ofReal_ne_top hg₁ hg₂ h1 h2
    filter_upwards [hr, hl] with x hxr hxl
    simp only [D, shortStepAvg_apply, Pi.add_apply] at hxr hxl ⊢; rw [hxr, hxl]; ring
  have hD_le : ∀ (a : Fin M_idx) {g : (Fin d → ℝ) → ℂ}, Measurable g →
      eLpNorm (D a g) (ENNReal.ofReal q) volume ≤ 2 * eLpNorm g (ENNReal.ofReal q) volume :=
    fun a {g} hg ↦ by
      have hDeq : D a g = contPolyAvg d (shortRight (kIdx a) l (jIdx a)) g -
          contPolyAvg d (shortLeft (kIdx a) l (jIdx a)) g :=
        funext fun x ↦ shortStepAvg_apply d _ _ _ g x
      calc eLpNorm (D a g) (ENNReal.ofReal q) volume
          ≤ eLpNorm (contPolyAvg d (shortRight (kIdx a) l (jIdx a)) g)
              (ENNReal.ofReal q) volume +
            eLpNorm (contPolyAvg d (shortLeft (kIdx a) l (jIdx a)) g)
              (ENNReal.ofReal q) volume := by
            rw [hDeq]; exact eLpNorm_sub_le hq_le1
        _ ≤ eLpNorm g (ENNReal.ofReal q) volume + eLpNorm g (ENNReal.ofReal q) volume :=
            add_le_add (eLpNorm_contPolyAvg_le d _ hq_le1 ENNReal.ofReal_ne_top hg)
              (eLpNorm_contPolyAvg_le d _ hq_le1 ENNReal.ofReal_ne_top hg)
        _ = 2 * eLpNorm g (ENNReal.ofReal q) volume := (two_mul _).symm
  have hflat : ∀ x : Fin d → ℝ,
      Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖contPolyAvg d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) F x -
         contPolyAvg d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) F x‖ ^ 2) =
      Real.sqrt (∑ a : Fin M_idx, ‖D a F x‖ ^ 2) := fun x ↦ by
    dsimp only [D, kIdx, jIdx]; rw [flat_sum_sq_eq (l := l) (K := K)]
    simp only [shortStepAvg_apply, shortRight_def, shortLeft_def]
    rfl
  simp_rw [hflat]
  set B_l : ℝ := A * (2 : ℝ) ^ (-c₀ * (l : ℝ)) * ((2 / (1 - ρ)) * ((d * l + 1 : ℕ) : ℝ))
  have hB_le : B_l ≤ C * (2 : ℝ) ^ (-c * (l : ℝ)) := by
    have hpoly : ((d * l + 1 : ℕ) : ℝ) ≤ Mlin * (2 : ℝ) ^ (c * (l : ℝ)) := by
      have hexp : 1 + c * Real.log 2 * (l : ℝ) ≤ (2 : ℝ) ^ (c * (l : ℝ)) := by
        rw [Real.rpow_def_of_pos two_pos]
        linarith [Real.add_one_le_exp (Real.log 2 * (c * (l : ℝ)))]
      have h1 : (1 : ℝ) ≤ Mlin := le_max_left _ _
      have hd_le : (d : ℝ) ≤ Mlin * (c * Real.log 2) := by
        have hrm := le_max_right (1 : ℝ) ((d : ℝ) / (c * Real.log 2))
        linarith [(div_le_iff₀ (mul_pos hc_pos hlog2)).mp hrm]
      have hlin : ((d * l + 1 : ℕ) : ℝ) ≤ Mlin * (1 + c * Real.log 2 * (l : ℝ)) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l]
      exact hlin.trans (mul_le_mul_of_nonneg_left hexp hMlin_pos.le)
    have hpow : (2 : ℝ) ^ (-c₀ * (l : ℝ)) * (2 : ℝ) ^ (c * (l : ℝ)) = (2 : ℝ) ^ (-c * (l : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; dsimp only [c]; ring
    calc B_l = A * (2 / (1 - ρ)) * ((2 : ℝ) ^ (-c₀ * (l : ℝ)) * ((d * l + 1 : ℕ) : ℝ)) := by
            dsimp only [B_l]; ring
      _ ≤ A * (2 / (1 - ρ)) * ((2 : ℝ) ^ (-c₀ * (l : ℝ)) * (Mlin * (2 : ℝ) ^ (c * (l : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by positivity))
              (by positivity)
      _ = C * (2 : ℝ) ^ (-c * (l : ℝ)) := by
            dsimp only [C]
            rw [show (2 : ℝ) ^ (-c₀ * (l : ℝ)) * (Mlin * (2 : ℝ) ^ (c * (l : ℝ))) =
              Mlin * ((2 : ℝ) ^ (-c₀ * (l : ℝ)) * (2 : ℝ) ^ (c * (l : ℝ))) by ring, hpow]; ring
  suffices hmain : eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a F x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal B_l * eLpNorm F (ENNReal.ofReal q) volume from
    hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hB_le) _)
  have hbound_N : ∀ N : ℕ,
      eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a F x‖ ^ 2)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal B_l * eLpNorm F (ENNReal.ofReal q) volume +
        ∑ a : Fin M_idx,
          (2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
              (ENNReal.ofReal q) volume +
           2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
              (ENNReal.ofReal q) volume) := by
    intro N
    set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let FN : Fin M_idx → (Fin d → ℝ) → ℂ := fun a x ↦
      ∑ m ∈ I, gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F x
    have hFN_tele : ∀ (a : Fin M_idx) (x : Fin d → ℝ),
        FN a x = anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F x -
          anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F x := by
      intro a x
      let g : ℕ → ℂ := fun r ↦ anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 + (r : ℤ)) F x
      have htele : ∑ r ∈ Finset.range (2 * N + 1), (g r - g (r + 1)) = g 0 - g (2 * N + 1) := by
        simpa using Finset.sum_range_sub' g (2 * N + 1)
      let φ : ℕ → ℤ := fun r ↦ -(N : ℤ) + (r : ℤ)
      have hbij : ∑ m ∈ I, gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F x =
          ∑ r ∈ Finset.range (2 * N + 1), (g r - g (r + 1)) := by
        refine (Finset.sum_nbij φ ?_ ?_ ?_ ?_).symm
        · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; dsimp only [φ]; omega
        · intro r₁ _ r₂ _ hab; dsimp only [φ] at hab; omega
        · intro m hm; rw [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨(m + (N : ℤ)).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only [φ]; omega⟩
        · intro r _
          dsimp only [g, φ]; rw [gaussDiff_apply]
          rw [show ((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 + (r : ℤ) =
                ((kIdx a : ℕ) : ℤ) + (-(N : ℤ) + (r : ℤ)) - 1 by ring,
            show ((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) =
                ((kIdx a : ℕ) : ℤ) + (-(N : ℤ) + (r : ℤ)) by push_cast; ring]
      rw [show FN a x = ∑ m ∈ I, gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F x from rfl, hbij, htele]
      dsimp only [g]
      rw [show ((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 + ((0 : ℕ) : ℤ) =
            ((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 by ring,
        show ((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 + ((2 * N + 1 : ℕ) : ℤ) =
            ((kIdx a : ℕ) : ℤ) + (N : ℤ) by push_cast; ring]
    have hFN_m : ∀ a : Fin M_idx, Measurable (FN a) := fun a ↦
      Finset.measurable_sum _ fun m _ ↦ measurable_gaussDiff _ hF
    have hsum_Lp : ∀ (a : Fin M_idx) (s : Finset ℤ),
        MemLp (fun x ↦ ∑ m ∈ s, gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F x)
          (ENNReal.ofReal q) volume := by
      intro a s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hbs ih =>
        simp only [Finset.sum_insert hbs]
        exact (memLp_iff.mpr (lt_of_le_of_lt
          (eLpNorm_gaussDiff_le _ hq_le1 ENNReal.ofReal_ne_top hF)
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hFLp.eLpNorm_lt_top))).add ih
    have hDFN_ae : ∀ a : Fin M_idx, ∀ᵐ x : Fin d → ℝ,
        D a (FN a) x = ∑ m ∈ I, D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x := fun a ↦ by
      have hgen : ∀ s : Finset ℤ, ∀ᵐ x : Fin d → ℝ,
          D a (fun u ↦ ∑ m ∈ s, gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F u) x =
            ∑ m ∈ s, D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          refine ae_of_all _ fun x ↦ ?_
          simp only [Finset.sum_empty, D, shortStepAvg_apply, contPolyAvg_apply]
          simp
        | insert b s hbs ih =>
          simp only [Finset.sum_insert hbs]
          have hb_Lp : MemLp (gaussDiff d (((kIdx a : ℕ) : ℤ) + b) F) (ENNReal.ofReal q) volume :=
            memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_gaussDiff_le _ hq_le1 ENNReal.ofReal_ne_top hF)
              (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hFLp.eLpNorm_lt_top))
          have hadd := hD_add_ae a (measurable_gaussDiff _ hF)
            (Finset.measurable_sum _ fun m _ ↦ measurable_gaussDiff _ hF) hb_Lp (hsum_Lp a s)
          filter_upwards [hadd, ih] with x hx1 hx2
          change D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + b) F +
              fun u ↦ ∑ m ∈ s, gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F u) x = _
          rw [hx1, hx2]
      exact hgen I
    have htri : eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a F x‖ ^ 2))
          (ENNReal.ofReal q) volume ≤
        eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a (FN a) x‖ ^ 2))
          (ENNReal.ofReal q) volume +
        eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a (F - FN a) x‖ ^ 2))
          (ENNReal.ofReal q) volume := by
      have hae : ∀ a : Fin M_idx, ∀ᵐ x : Fin d → ℝ, D a F x = D a (FN a) x + D a (F - FN a) x := by
        intro a
        have h := hD_add_ae a (hFN_m a) (hF.sub (hFN_m a)) (hsum_Lp a I) (hFLp.sub (hsum_Lp a I))
        have heq : FN a + (F - FN a) = F := by ext u; simp
        filter_upwards [h] with x hx; rwa [heq] at hx
      have hsplit_ae : ∀ᵐ x : Fin d → ℝ,
          Real.sqrt (∑ a : Fin M_idx, ‖D a F x‖ ^ 2) =
          Real.sqrt (∑ a : Fin M_idx, ‖D a (FN a) x + D a (F - FN a) x‖ ^ 2) := by
        filter_upwards [ae_all_iff.mpr hae] with x hx
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [hx a]
      rw [eLpNorm_congr_ae hsplit_ae]
      exact eLpNorm_sq_add_le hq_le1 (fun a ↦ hD_m a (hFN_m a)) (fun a ↦ hD_m a (hF.sub (hFN_m a)))
    have hmain_part : eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a (FN a) x‖ ^ 2))
          (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal B_l * eLpNorm F (ENNReal.ofReal q) volume := by
      have hae_eq : ∀ᵐ x : Fin d → ℝ,
          Real.sqrt (∑ a : Fin M_idx, ‖D a (FN a) x‖ ^ 2) =
          Real.sqrt (∑ a : Fin M_idx,
            ‖∑ m ∈ I, D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x‖ ^ 2) := by
        filter_upwards [ae_all_iff.mpr hDFN_ae] with x hx
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [hx a]
      rw [eLpNorm_congr_ae hae_eq]
      have hsum_sq : ∀ s : Finset ℤ,
          eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx,
              ‖∑ m ∈ s, D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x‖ ^ 2))
            (ENNReal.ofReal q) volume ≤
          ∑ m ∈ s, eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx,
              ‖D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x‖ ^ 2))
            (ENNReal.ofReal q) volume := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hbs ih =>
          simp only [Finset.sum_insert hbs]
          exact (eLpNorm_sq_add_le hq_le1 (fun a ↦ hD_m a (measurable_gaussDiff _ hF))
            (fun a ↦ Finset.measurable_sum _ fun m _ ↦
              hD_m a (measurable_gaussDiff _ hF))).trans (add_le_add_right ih _)
      calc eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx,
              ‖∑ m ∈ I, D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x‖ ^ 2))
            (ENNReal.ofReal q) volume
          ≤ ∑ m ∈ I, eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx,
              ‖D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x‖ ^ 2))
            (ENNReal.ofReal q) volume := hsum_sq I
        _ ≤ ∑ m ∈ I, ENNReal.ofReal (A * (2 : ℝ) ^ (-c₀ * (l : ℝ)) * ρ ^ shortGap d l m) *
              eLpNorm F (ENNReal.ofReal q) volume := Finset.sum_le_sum fun m _ ↦ by
            have hfeq : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ a : Fin M_idx,
                ‖D a (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) F) x‖ ^ 2)) =
                fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
                  ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) F) x‖ ^ 2) := by
              ext x; dsimp only [D, kIdx, jIdx]; rw [flat_sum_sq_eq (l := l) (K := K)]
            rw [hfeq]; exact hpiece l K m F hF hFLp
        _ = (∑ m ∈ I, ENNReal.ofReal (A * (2 : ℝ) ^ (-c₀ * (l : ℝ)) * ρ ^ shortGap d l m)) *
              eLpNorm F (ENNReal.ofReal q) volume := (Finset.sum_mul _ _ _).symm
        _ ≤ ENNReal.ofReal B_l * eLpNorm F (ENNReal.ofReal q) volume := by
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_rho_shortGap_le d l N hρ0 hρ1) (by positivity)
    have hrem_part : eLpNorm (fun x ↦ Real.sqrt (∑ a : Fin M_idx, ‖D a (F - FN a) x‖ ^ 2))
          (ENNReal.ofReal q) volume ≤
        ∑ a : Fin M_idx,
          (2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
              (ENNReal.ofReal q) volume +
           2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
              (ENNReal.ofReal q) volume) := by
      refine (eLpNorm_sqrt_sum_le_sum hq_le1 Finset.univ (fun a ↦ D a (F - FN a))
        (fun a ↦ hD_m a (hF.sub (hFN_m a)))).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have hfeq : F - FN a =
          -(anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F) +
          anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F := by
        ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hFN_tele a x]; ring
      calc eLpNorm (D a (F - FN a)) (ENNReal.ofReal q) volume
          ≤ 2 * eLpNorm (F - FN a) (ENNReal.ofReal q) volume := hD_le a (hF.sub (hFN_m a))
        _ ≤ 2 * (eLpNorm (-(anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F))
              (ENNReal.ofReal q) volume +
            eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
              (ENNReal.ofReal q) volume) := by
            rw [hfeq]; exact mul_le_mul_right (eLpNorm_add_le hq_le1) 2
        _ = 2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
              (ENNReal.ofReal q) volume +
            2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
              (ENNReal.ofReal q) volume := by rw [eLpNorm_neg, mul_add]
    exact htri.trans (add_le_add hmain_part hrem_part)
  have hrem_tend : Tendsto (fun N : ℕ ↦ ∑ a : Fin M_idx,
      (2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
          (ENNReal.ofReal q) volume +
       2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
          (ENNReal.ofReal q) volume)) atTop (𝓝 0) := by
    have hterm_tend : ∀ a : Fin M_idx, Tendsto (fun N : ℕ ↦
        2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal q) volume +
        2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
            (ENNReal.ofReal q) volume) atTop (𝓝 0) := fun a ↦ by
      have h1 : Tendsto (fun N : ℕ ↦
          2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
        have hbase :=
          tendsto_eLpNorm_anisoGaussAvgZ_neg_memLp hq_gt1 ENNReal.ofReal_ne_top hF hFLp
        have hshift : Tendsto (fun N : ℕ ↦ N + 1 - kIdx a) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b + kIdx a, fun n hn ↦ by omega⟩
        have hmul : Tendsto (fun N : ℕ ↦
            2 * eLpNorm (anisoGaussAvgZ d (-(((N + 1 - kIdx a : ℕ) : ℤ))) F - F)
              (ENNReal.ofReal q) volume) atTop (𝓝 (2 * 0)) :=
          ENNReal.Tendsto.const_mul (hbase.comp hshift) (Or.inr ENNReal.ofNat_ne_top)
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (kIdx a)] with N hN
        rw [show -(((N + 1 - kIdx a : ℕ) : ℤ)) = ((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1 by omega]
      have h2 : Tendsto (fun N : ℕ ↦
          2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
            (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
        have hbase :=
          tendsto_eLpNorm_anisoGaussAvgZ_pos_memLp hd hq_gt1 ENNReal.ofReal_ne_top hF hFLp
        have hshift : Tendsto (fun N : ℕ ↦ kIdx a + N) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
        have hmul : Tendsto (fun N : ℕ ↦
            2 * eLpNorm (anisoGaussAvgZ d ((kIdx a + N : ℕ) : ℤ) F) (ENNReal.ofReal q) volume)
            atTop (𝓝 (2 * 0)) :=
          ENNReal.Tendsto.const_mul (hbase.comp hshift) (Or.inr ENNReal.ofNat_ne_top)
        rw [mul_zero] at hmul
        exact hmul.congr fun N ↦ by push_cast; rfl
      simpa only [add_zero] using h1.add h2
    have hsum_tend : ∀ s : Finset (Fin M_idx), Tendsto (fun N : ℕ ↦
        ∑ a ∈ s, (2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal q) volume +
          2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
            (ENNReal.ofReal q) volume)) atTop (𝓝 0) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simp only [Finset.sum_insert has]; simpa only [add_zero] using (hterm_tend a).add ih
    exact hsum_tend Finset.univ
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal B_l * eLpNorm F (ENNReal.ofReal q) volume +
      ∑ a : Fin M_idx,
        (2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal q) volume +
         2 * eLpNorm (anisoGaussAvgZ d (((kIdx a : ℕ) : ℤ) + (N : ℤ)) F)
            (ENNReal.ofReal q) volume))
      atTop (𝓝 (ENNReal.ofReal B_l * eLpNorm F (ENNReal.ofReal q) volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem_tend
  exact ge_of_tendsto' hrhs_tend hbound_N

/-- Exponentially decaying $L^p(\mathbb{R}^d)$ bound for the level-$l$ continuous short-step
Rademacher–Menshov square function along the moment curve ($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyMult_shortStep_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (l K : ℕ) (F : (Fin d → ℝ) → ℂ),
        Continuous F → Integrable F volume → Integrable (contFourier F) volume →
        eLpNorm (fun x : Fin d → ℝ ↦
          Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
            ‖contMult (fun ξ ↦
              contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
              contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) F x‖ ^ 2))
          p volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm F p volume := by
  obtain ⟨C, c, hC_pos, hc_pos, havg⟩ := exists_contPolyAvg_shortStep_sq_le_memLp hd hp hpt
  refine ⟨C, c, hC_pos, hc_pos, fun l K F hFc hFi hFfi ↦ ?_⟩
  have hFLp : MemLp F p volume := memLp_of_continuous_integrable_fourier hFc hFi hFfi hp.le
  have hEq : (fun x : Fin d → ℝ ↦
      Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖contMult (fun ξ ↦
          contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
          contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) F x‖ ^ 2)) =
      fun x : Fin d → ℝ ↦
        Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖contPolyAvg d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) F x -
           contPolyAvg d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) F x‖ ^ 2) := by
    ext x; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_c : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    have hint_t : ∀ t : ℝ, Integrable (fun ξ : Fin d → ℝ ↦ contPolyMult d t ξ * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
      fun t ↦ hFfi.norm.mono'
        (((continuous_contPolyMult d t).aestronglyMeasurable.mul hFfi.aestronglyMeasurable).mul
          hexp_c.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by
          have hn := norm_exp_pi_I_sum 2 x ξ
          norm_num at hn; rw [norm_mul, norm_mul, hn, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_contPolyMult_le_one d t ξ))
    have hcm_sub : contMult (fun ξ ↦
        contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
        contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) F x =
        contMult (contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ)) F x -
          contMult (contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ)) F x := by
      change (∫ ξ : Fin d → ℝ,
          (contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
            contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
        (∫ ξ : Fin d → ℝ,
          contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) -
        (∫ ξ : Fin d → ℝ,
          contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))
      exact (integral_congr_ae (ae_of_all _ fun ξ ↦ by rw [sub_mul, sub_mul])).trans
        (integral_sub (hint_t _) (hint_t _))
    rw [hcm_sub, contMult_contPolyMult_eq_contPolyAvg _ hFc hFi hFfi x,
      contMult_contPolyMult_eq_contPolyAvg _ hFc hFi hFfi x]
  rw [hEq]
  exact havg l K F hFc.measurable hFLp

end

end MeasureTheory.ContPolyCurve
