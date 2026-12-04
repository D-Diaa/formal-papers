module

public import PaperLib.MeasureTheory.Integral.OrthantSpherical.CornerSetup
public import PaperLib.MeasureTheory.Integral.OrthantSpherical.RadialCorner

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Non-Vacuity and Sharpness Witnesses for Radial-Corner Integral Bounds

This module supplies domain-authentic non-vacuity and sharpness/optimality witnesses for
`PaperLib.MeasureTheory.Integral.OrthantSpherical.RadialCorner` and
`PaperLib.MeasureTheory.Integral.OrthantSpherical.BesselWeight`.

## Main results

* **Non-vacuity (`N = 1`, `N = 2`)**: `PaperLib.MeasureTheory.radialAnnulus_nonempty_one`,
  `PaperLib.MeasureTheory.radialCornerSet_nonempty_two`, and
  `PaperLib.MeasureTheory.annulusCornerConst_pos_witness_pos_neg` witness that `radialAnnulus` and
  `radialCornerSet` are nonempty and the corner/Bessel bounds apply nontrivially.
* **Critical divergence at `α = -1`**: `PaperLib.MeasureTheory.lintegral_rpow_neg_one_Ioo` and
  `PaperLib.MeasureTheory.lintegral_annulusCornerSet_neg_one_eq_top` prove that the integrability
  threshold `α_i > -1` cannot be weakened to `α_i ≥ -1`.
* **Optimality of the corner exponent `α + 1`**:
  `PaperLib.MeasureTheory.lintegral_annulusCornerSet_lower_two` gives a matching lower bound
  `≥ (1 / 5) * c ^ (α + 1) / (α + 1)` in `N = 2`, and
  `PaperLib.MeasureTheory.not_exists_bound_annulusCornerSet_of_gt` refutes any uniform bound with
  exponent `β > α + 1`.
* **Optimality of the Bessel weight exponent `-α`**:
  `PaperLib.MeasureTheory.lintegral_besselWeight_lower_one` gives a matching lower bound
  `≥ (1 / 5) * 2 ^ (-|α|) * (1 + a) ^ (-α)` in `N = 1`, and
  `PaperLib.MeasureTheory.not_exists_bound_besselWeight_of_gt` refutes any uniform bound with
  faster decay `β > α`.
* **Local homogeneity / doubling exponent `max 1 (α + 1)`**:
  `PaperLib.MeasureTheory.lintegral_bessel_origin_vs_away` exhibits the two scaling regimes
  `r ^ (α + 1)` near the origin and `r ^ 1` away from the origin for the weighted measure
  `t ^ α dt` (`-1 < α`).

## References

* L. E. Blumenson, *A Derivation of n-Dimensional Spherical Coordinates*,
  Amer. Math. Monthly 67 (1960), 63–66, `doi:10.2307/2308932`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007,
  `doi:10.1007/978-3-540-34514-5`.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013,
  `doi:10.1007/978-1-4614-6956-8`.
-/

public section

open scoped ENNReal Real Topology
open Set Real MeasureTheory

namespace PaperLib.MeasureTheory

/-- Non-vacuity for `N = 1`: `fun _ ↦ 1` lies in `radialAnnulus 1 (1 / 2) 2`. -/
theorem radialAnnulus_nonempty_one : (radialAnnulus 1 (1 / 2) 2).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ by norm_num, by norm_num, by norm_num⟩

/-- Non-vacuity for `N = 2`, `k = 1`: `![1 / 16, 1]` lies in
`radialCornerSet 2 1 _ (1 / 2) 2 ![1 / 8]`. -/
theorem radialCornerSet_nonempty_two :
    (radialCornerSet 2 1 (by omega) (1 / 2) 2 ![1 / 8]).Nonempty := by
  refine ⟨![1 / 16, 1], ⟨fun j ↦ ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases i; norm_num

/-- Non-vacuity witness for positive (`α = 1`) and negative (`α = -1 / 2`) exponents in `N = 2`. -/
theorem annulusCornerConst_pos_witness_pos_neg :
    0 < annulusCornerConst 1 1 ![1] ∧ 0 < annulusCornerConst 1 1 ![-1 / 2] := by
  constructor
  · exact annulusCornerConst_pos fun i ↦ by fin_cases i; norm_num
  · exact annulusCornerConst_pos fun i ↦ by fin_cases i; norm_num

/-- Divergence of `∫⁻ t in (0, b), t ^ (-1)` for every `b > 0`. -/
theorem lintegral_rpow_neg_one_Ioo {b : ℝ} (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (-1 : ℝ)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  set r := c.toReal
  set ε := b * Real.exp (-(max r 0 + 1))
  have hε_pos : 0 < ε := mul_pos hb (Real.exp_pos _)
  have hε_lt : ε < b := by
    have hlt : Real.exp (-(max r 0 + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [le_max_right r 0])
    calc ε = b * Real.exp (-(max r 0 + 1)) := rfl
      _ < b * 1 := mul_lt_mul_of_pos_left hlt hb
      _ = b := mul_one b
  have hle : ∫⁻ t in Set.Ioo ε b, ENNReal.ofReal (t ^ (-1 : ℝ)) ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (-1 : ℝ)) :=
    lintegral_mono_set (Set.Ioo_subset_Ioo hε_pos.le le_rfl)
  have heval : ∫⁻ t in Set.Ioo ε b, ENNReal.ofReal (t ^ (-1 : ℝ)) =
      ENNReal.ofReal (Real.log (b / ε)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc ε b) volume :=
      (intervalIntegral.intervalIntegrable_inv (by
        intro x hx; simp only [Set.uIcc_of_le hε_lt.le, Set.mem_Icc] at hx
        exact (lt_of_lt_of_le hε_pos hx.1).ne') continuousOn_id).1
    have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc ε b), 0 ≤ t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact inv_nonneg.mpr (le_trans hε_pos.le ht.1.le)
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by rw [Real.rpow_neg_one t]),
      ← ofReal_integral_eq_lintegral_ofReal hinv hnonneg,
      ← intervalIntegral.integral_of_le hε_lt.le,
      integral_inv_of_pos hε_pos hb]
  have hlog : Real.log (b / ε) = max r 0 + 1 := by
    rw [show b / ε = Real.exp (max r 0 + 1) by
      dsimp only [ε]; rw [div_mul_eq_div_div, div_self hb.ne', one_div, Real.exp_neg, inv_inv],
      Real.log_exp]
  rw [heval, hlog] at hle
  calc
    c = ENNReal.ofReal r := (ENNReal.ofReal_toReal hc.ne).symm
    _ ≤ ENNReal.ofReal (max r 0 + 1) := ENNReal.ofReal_le_ofReal (by linarith [le_max_left r 0])
    _ ≤ _ := hle

private lemma rect_subset_corner_two {c : ℝ} (hc_le : c ≤ 1 / 4) :
    (Set.Ioo (0 : ℝ) c) ×ˢ (Set.Ioo (1 : ℝ) (6 / 5)) ⊆
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm ⁻¹'
        radialCornerSet 2 1 (by omega) (1 / 2) 2 ![c] := by
  rintro ⟨x0, x1⟩ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
  refine ⟨⟨fun j ↦ ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases j <;> simp [h0l, lt_trans zero_lt_one h1l]
  · simp [Fin.sum_univ_two]; nlinarith
  · simp [Fin.sum_univ_two]; nlinarith
  · fin_cases i; simpa using h0u

/-- Sharpness of `-1 < α`: for `N = 2`, `k = 1`, `c = ![1 / 8]`, `α = -1`, the weighted corner
integral diverges to `⊤`. -/
theorem lintegral_annulusCornerSet_neg_one_eq_top :
    ∫⁻ x in radialCornerSet 2 1 (by omega) (1 / 2) 2 ![1 / 8],
      ENNReal.ofReal ((x 0) ^ (-1 : ℝ)) = ⊤ := by
  have hmp := (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hge :
      ∫⁻ p in Set.Ioo (0 : ℝ) (1 / 8) ×ˢ Set.Ioo (1 : ℝ) (6 / 5),
        ENNReal.ofReal (p.1 ^ (-1 : ℝ)) ≤
      ∫⁻ x in radialCornerSet 2 1 (by omega) (1 / 2) 2 ![1 / 8],
        ENNReal.ofReal ((x 0) ^ (-1 : ℝ)) := by
    rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    exact lintegral_mono_set (rect_subset_corner_two (by norm_num))
  have heval :
      ∫⁻ p in Set.Ioo (0 : ℝ) (1 / 8) ×ˢ Set.Ioo (1 : ℝ) (6 / 5),
        ENNReal.ofReal (p.1 ^ (-1 : ℝ)) = ⊤ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (1 / 8)))
      (ν := (volume : Measure ℝ).restrict (Set.Ioo (1 : ℝ) (6 / 5)))
      (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (-1 : ℝ)))
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable
      measurable_const.aemeasurable
    simp only [mul_one] at h
    rw [h, lintegral_rpow_neg_one_Ioo (by norm_num), setLIntegral_one, Real.volume_Ioo]
    exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [eq_top_iff]; exact heval ▸ hge

/-- Matching lower bound in `N = 2`, `k = 1`: for every `α > -1` and `0 < c ≤ 1 / 4`, the corner
integral is bounded below by `(1 / 5) * c ^ (α + 1) / (α + 1)`. -/
theorem lintegral_annulusCornerSet_lower_two {α : ℝ} (hα : -1 < α) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 5 : ℝ) * (c ^ (α + 1) / (α + 1))) ≤
      ∫⁻ x in radialCornerSet 2 1 (by omega) (1 / 2) 2 ![c], ENNReal.ofReal ((x 0) ^ α) := by
  have hmp := (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  calc
    ENNReal.ofReal ((1 / 5 : ℝ) * (c ^ (α + 1) / (α + 1)))
      = ENNReal.ofReal (c ^ (α + 1) / (α + 1)) * ENNReal.ofReal (1 / 5 : ℝ) := by
        rw [mul_comm, ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hc_pos.le _) (by linarith))]
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) c ×ˢ Set.Ioo (1 : ℝ) (6 / 5), ENNReal.ofReal (p.1 ^ α) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have h := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) c))
          (ν := (volume : Measure ℝ).restrict (Set.Ioo (1 : ℝ) (6 / 5)))
          (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ α)) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable
          measurable_const.aemeasurable
        simp only [mul_one] at h
        rw [h, lintegral_rpow_Ioo hα hc_pos, setLIntegral_one, Real.volume_Ioo]
        norm_num
    _ ≤ ∫⁻ x in radialCornerSet 2 1 (by omega) (1 / 2) 2 ![c], ENNReal.ofReal ((x 0) ^ α) := by
        rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
        exact lintegral_mono_set (rect_subset_corner_two hc_le)

/-- Optimality of the exponent `α + 1`: no strictly larger exponent `β > α + 1` admits a uniform
upper bound `∫_{S_c} x_0 ^ α dx ≤ C * c ^ β` over `c ∈ (0, 1 / 4]`. -/
theorem not_exists_bound_annulusCornerSet_of_gt {α β : ℝ} (hα : -1 < α) (hβ : α + 1 < β) :
    ¬ ∃ C : ℝ, ∀ c ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∫⁻ x in radialCornerSet 2 1 (by omega) (1 / 2) 2 ![c], ENNReal.ofReal ((x 0) ^ α) ≤
        ENNReal.ofReal (C * c ^ β) := by
  rintro ⟨C, hC⟩
  have hd : 0 < β - (α + 1) := sub_pos.mpr hβ
  set c_lo : ℝ := (1 / 5 : ℝ) / (α + 1)
  have hclo : 0 < c_lo := div_pos (by norm_num) (by linarith)
  set c : ℝ := min (1 / 4 : ℝ) ((c_lo / (max C 1 + 1)) ^ (1 / (β - (α + 1))))
  have hden : 0 < max C 1 + 1 := by linarith [le_max_right C 1]
  have hc_pos : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hclo hden) _)
  have hc_le : c ≤ 1 / 4 := min_le_left _ _
  have hle := (lintegral_annulusCornerSet_lower_two hα hc_pos hc_le).trans (hC c ⟨hc_pos, hc_le⟩)
  have hCnn : 0 ≤ C * c ^ β := by
    by_contra hlt; push Not at hlt
    rw [ENNReal.ofReal_eq_zero.mpr hlt.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hpos : 0 < (1 / 5 : ℝ) * (c ^ (α + 1) / (α + 1)) :=
      mul_pos (by norm_num) (div_pos (Real.rpow_pos_of_pos hc_pos _) (by linarith))
    linarith
  have hreal : c_lo * c ^ (α + 1) ≤ C * c ^ β := by
    have h1 := (ENNReal.ofReal_le_ofReal_iff hCnn).mp hle
    have : (1 / 5 : ℝ) * (c ^ (α + 1) / (α + 1)) = c_lo * c ^ (α + 1) := by dsimp [c_lo]; ring
    linarith
  have hc_rpow : c ^ (β - (α + 1)) ≤ c_lo / (max C 1 + 1) := by
    calc
      c ^ (β - (α + 1))
        ≤ ((c_lo / (max C 1 + 1)) ^ (1 / (β - (α + 1)))) ^ (β - (α + 1)) :=
          Real.rpow_le_rpow hc_pos.le (min_le_right _ _) hd.le
      _ = c_lo / (max C 1 + 1) := by
          rw [← Real.rpow_mul (div_pos hclo hden).le, one_div_mul_cancel hd.ne', Real.rpow_one]
  have hcontra : C * c ^ (β - (α + 1)) < c_lo := by
    by_cases hC0 : C ≤ 0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hc_pos.le _)) hclo
    · push Not at hC0
      calc
        C * c ^ (β - (α + 1)) ≤ C * (c_lo / (max C 1 + 1)) :=
          mul_le_mul_of_nonneg_left hc_rpow hC0.le
        _ < (max C 1 + 1) * (c_lo / (max C 1 + 1)) :=
            mul_lt_mul_of_pos_right (by linarith [le_max_left C 1]) (div_pos hclo hden)
        _ = c_lo := mul_div_cancel₀ _ hden.ne'
  have hmul : c ^ β = c ^ (α + 1) * c ^ (β - (α + 1)) := by
    rw [← Real.rpow_add hc_pos]; congr 1; ring
  rw [hmul] at hreal
  nlinarith [Real.rpow_pos_of_pos hc_pos (α + 1)]

/-- Sharpness of the decay exponent `-α` in `(1 + a)^(-α)` for `N = 1`. -/
theorem lintegral_besselWeight_lower_one (α : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((1 / 5 : ℝ) * (2 : ℝ) ^ (-|α|) * (1 + a) ^ (-α)) ≤
      ∫⁻ x in radialAnnulus 1 (1 / 2) 2,
        ENNReal.ofReal ((1 + a * x 0) ^ (-α) * (x 0) ^ α) := by
  have hfu := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hsub : Set.Ioo (1 : ℝ) (6 / 5) ⊆
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' radialAnnulus 1 (1 / 2) 2 := by
    intro t ht
    refine ⟨fun _ ↦ lt_trans zero_lt_one ht.1, ?_, ?_⟩
    · simp only [Fin.sum_univ_one, MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
      nlinarith [ht.1]
    · simp only [Fin.sum_univ_one, MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
      nlinarith [ht.1, ht.2]
  have hpt : ∀ t ∈ Set.Ioo (1 : ℝ) (6 / 5),
      (2 : ℝ) ^ (-|α|) * (1 + a) ^ (-α) ≤ (1 + a * t) ^ (-α) * t ^ α := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
    have h1at_pos : 0 < 1 + a * t := by nlinarith [mul_nonneg ha ht_pos.le]
    have h1a : 1 + a ≤ 1 + a * t := by nlinarith [ht.1]
    have h1a_u : 1 + a * t ≤ (6 / 5) * (1 + a) := by nlinarith [ht.2]
    have h2l : (2 : ℝ) ^ (-|α|) ≤ (6 / 5 : ℝ) ^ (-|α|) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (neg_nonpos.mpr (abs_nonneg α))
    by_cases hα0 : 0 ≤ α
    · rw [abs_of_nonneg hα0] at h2l ⊢
      have ht_ge : (1 : ℝ) ≤ t ^ α := Real.one_le_rpow ht.1.le hα0
      have h1 : (6 / 5 : ℝ) ^ (-α) * (1 + a) ^ (-α) ≤ (1 + a * t) ^ (-α) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow_of_nonpos h1at_pos h1a_u (by linarith)
      calc
        (2 : ℝ) ^ (-α) * (1 + a) ^ (-α)
          ≤ (6 / 5 : ℝ) ^ (-α) * (1 + a) ^ (-α) :=
            mul_le_mul_of_nonneg_right h2l (Real.rpow_nonneg (by linarith) _)
        _ ≤ (1 + a * t) ^ (-α) * 1 := by simpa using h1
        _ ≤ (1 + a * t) ^ (-α) * t ^ α :=
            mul_le_mul_of_nonneg_left ht_ge (Real.rpow_nonneg h1at_pos.le _)
    · push Not at hα0
      rw [abs_of_neg hα0] at h2l ⊢
      have ht_ge : (6 / 5 : ℝ) ^ α ≤ t ^ α :=
        Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le hα0.le
      have h1 : (1 + a) ^ (-α) ≤ (1 + a * t) ^ (-α) :=
        Real.rpow_le_rpow (by linarith) h1a (by linarith)
      calc
        (2 : ℝ) ^ (-(-α)) * (1 + a) ^ (-α)
          = (2 : ℝ) ^ α * (1 + a) ^ (-α) := by rw [neg_neg]
        _ ≤ (6 / 5 : ℝ) ^ α * (1 + a) ^ (-α) :=
            mul_le_mul_of_nonneg_right (by simpa [neg_neg] using h2l)
              (Real.rpow_nonneg (by linarith) _)
        _ ≤ (1 + a * t) ^ (-α) * t ^ α := by
            rw [mul_comm]
            exact mul_le_mul h1 ht_ge (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg h1at_pos.le _)
  have hcomp :
      ∫⁻ x in radialAnnulus 1 (1 / 2) 2,
          ENNReal.ofReal ((1 + a * x 0) ^ (-α) * (x 0) ^ α) =
      ∫⁻ t in (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' radialAnnulus 1 (1 / 2) 2,
          ENNReal.ofReal ((1 + a * t) ^ (-α) * t ^ α) :=
    (hfu.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun x : Fin 1 → ℝ ↦ ENNReal.ofReal ((1 + a * x 0) ^ (-α) * (x 0) ^ α))
      (radialAnnulus 1 (1 / 2) 2)).symm
  rw [hcomp]
  calc
    ENNReal.ofReal ((1 / 5 : ℝ) * (2 : ℝ) ^ (-|α|) * (1 + a) ^ (-α))
      = ∫⁻ _t in Set.Ioo (1 : ℝ) (6 / 5),
          ENNReal.ofReal ((2 : ℝ) ^ (-|α|) * (1 + a) ^ (-α)) := by
        rw [setLIntegral_const, Real.volume_Ioo,
          show ((6 / 5 : ℝ) - 1) = 1 / 5 by norm_num, mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ t in Set.Ioo (1 : ℝ) (6 / 5),
          ENNReal.ofReal ((1 + a * t) ^ (-α) * t ^ α) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal (hpt t ht)
    _ ≤ _ := lintegral_mono_set hsub

/-- Non-improvability of the decay exponent `-α` in `lintegral_radialAnnulus_besselWeight_le`. -/
theorem not_exists_bound_besselWeight_of_gt {α β : ℝ} (hβ : α < β) :
    ¬ ∃ C : ℝ, ∀ a : ℝ, 0 ≤ a →
      ∫⁻ x in radialAnnulus 1 (1 / 2) 2,
        ENNReal.ofReal ((1 + a * x 0) ^ (-α) * (x 0) ^ α) ≤
          ENNReal.ofReal (C * (1 + a) ^ (-β)) := by
  rintro ⟨C, hC⟩
  have hd : 0 < β - α := sub_pos.mpr hβ
  set c_lo : ℝ := (1 / 5 : ℝ) * (2 : ℝ) ^ (-|α|)
  have hclo : 0 < c_lo := mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  have hden : 0 < max C 1 + 1 := by linarith [le_max_right C 1]
  set a : ℝ := ((max C 1 + 1) / c_lo) ^ (1 / (β - α))
  have ha : 0 ≤ a := Real.rpow_nonneg (div_pos hden hclo).le _
  have hle := (lintegral_besselWeight_lower_one α ha).trans (hC a ha)
  have hCnn : 0 ≤ C * (1 + a) ^ (-β) := by
    by_contra hlt; push Not at hlt
    rw [ENNReal.ofReal_eq_zero.mpr hlt.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hpos : 0 < (1 / 5 : ℝ) * (2 : ℝ) ^ (-|α|) * (1 + a) ^ (-α) :=
      mul_pos hclo (Real.rpow_pos_of_pos (by linarith) _)
    linarith
  have hreal : c_lo * (1 + a) ^ (-α) ≤ C * (1 + a) ^ (-β) :=
    (ENNReal.ofReal_le_ofReal_iff hCnn).mp (by simpa [c_lo, mul_assoc] using hle)
  have hmul : (1 + a) ^ (-α) = (1 + a) ^ (β - α) * (1 + a) ^ (-β) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [hmul] at hreal
  have h1a : (max C 1 + 1) / c_lo ≤ (1 + a) ^ (β - α) := by
    calc
      (max C 1 + 1) / c_lo
        = (((max C 1 + 1) / c_lo) ^ (1 / (β - α))) ^ (β - α) := by
          rw [← Real.rpow_mul (div_pos hden hclo).le, one_div_mul_cancel hd.ne', Real.rpow_one]
      _ = a ^ (β - α) := rfl
      _ ≤ (1 + a) ^ (β - α) := Real.rpow_le_rpow ha (by linarith) hd.le
  have hgt : C < c_lo * (1 + a) ^ (β - α) := by
    calc C < max C 1 + 1 := by linarith [le_max_left C 1]
      _ = c_lo * ((max C 1 + 1) / c_lo) := (mul_div_cancel₀ _ hclo.ne').symm
      _ ≤ c_lo * (1 + a) ^ (β - α) := mul_le_mul_of_nonneg_left h1a hclo.le
  nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + a) (-β)]

/-- Local homogeneity / doubling witness showing why the homogeneous dimension of `((0, ∞), t^α dt)`
is `max 1 (α + 1)`: the measure of `(0, r)` scales as `r ^ (α + 1)` (at the boundary), while the
measure of `(1, 1 + r)` scales as `r ^ 1` (in the interior, for `0 < r ≤ 1`). -/
theorem lintegral_bessel_origin_vs_away {α r : ℝ} (hα : -1 < α) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ t in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ α) = ENNReal.ofReal (r ^ (α + 1) / (α + 1)) ∧
    ENNReal.ofReal ((2 : ℝ) ^ (-|α|) * r) ≤
      ∫⁻ t in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal (t ^ α) ∧
    ∫⁻ t in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal (t ^ α) ≤
      ENNReal.ofReal ((2 : ℝ) ^ |α| * r) := by
  refine ⟨lintegral_rpow_Ioo hα hr, ?_, ?_⟩
  · calc
      ENNReal.ofReal ((2 : ℝ) ^ (-|α|) * r)
        = ∫⁻ _t in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal ((2 : ℝ) ^ (-|α|)) := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
      _ ≤ ∫⁻ t in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal (t ^ α) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          by_cases hα0 : 0 ≤ α
          · rw [abs_of_nonneg hα0]
            exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
              (Real.one_le_rpow ht.1.le hα0)
          · push Not at hα0
            rw [abs_of_neg hα0, neg_neg]
            exact Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one ht.1)
              (by linarith [ht.2]) hα0.le
  · calc
      ∫⁻ t in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal (t ^ α)
        ≤ ∫⁻ _t in Set.Ioo (1 : ℝ) (1 + r), ENNReal.ofReal ((2 : ℝ) ^ |α|) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          by_cases hα0 : 0 ≤ α
          · rw [abs_of_nonneg hα0]
            exact Real.rpow_le_rpow (lt_trans zero_lt_one ht.1).le (by linarith [ht.2]) hα0
          · push Not at hα0
            rw [abs_of_neg hα0]
            exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le hα0.le)
              (Real.one_le_rpow one_le_two (by linarith))
      _ = ENNReal.ofReal ((2 : ℝ) ^ |α| * r) := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]

end PaperLib.MeasureTheory
