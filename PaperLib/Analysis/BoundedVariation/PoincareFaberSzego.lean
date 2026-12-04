module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Contracting

/-!
# One-Dimensional Poincaré–Faber–Szegő Inequalities and Exterior Bijections

* `TauCeti.poincare_faber_szego_rpow_le`, `TauCeti.poincare_faber_szego_dim3`: 1D
  Poincaré–Faber–Szegő inequality for `p > 1` and its `p = 4 / 3` specialization
  `W α ≤ 27 * E ^ 3 / (β - α) ^ 6`.
* `TauCeti.exists_slab_volume_le_of_coarea_isoperimetric`,
  `TauCeti.exists_level_area_le_of_coarea_isoperimetric`: two-sided coarea–isoperimetric
  slab-volume and unconditional `E ^ 2 / ε ^ 4` level selection.
* `TauCeti.exists_bijective_outside_ball_of_tendsto_id`: global exterior bijection on real Banach
  spaces.
* `TauCeti.exists_poincare_faber_szego_dim3_witness`,
  `TauCeti.not_poincare_faber_szego_dim3_of_lt_twenty_seven`,
  `TauCeti.exists_bijective_outside_ball_inv_add_witness`,
  `TauCeti.not_injOn_outside_ball_add_two_mul_sin`: non-vacuity witnesses and sharpness
  counterexamples.
-/

public section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal

namespace TauCeti

section PoincareFaberSzego

private lemma intervalIntegral_nonneg_of_ae_Ioc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 ≤ f t) : 0 ≤ ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab]; exact integral_nonneg_of_ae h

private lemma sq_setIntegral_le_mul {s : Set ℝ} {f g h : ℝ → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) (hh : IntegrableOn h s volume)
    (hae : ∀ᵐ t ∂volume.restrict s, 0 ≤ f t ∧ 0 ≤ g t ∧ 0 ≤ h t ∧ f t ^ 2 ≤ g t * h t) :
    (∫ t in s, f t) ^ 2 ≤ (∫ t in s, g t) * ∫ t in s, h t := by
  let X := ∫ t in s, f t; let A := ∫ t in s, g t; let B := ∫ t in s, h t
  have hX : 0 ≤ X := integral_nonneg_of_ae (hae.mono fun _ ht ↦ ht.1)
  have hAB : 0 ≤ A ∧ 0 ≤ B := ⟨integral_nonneg_of_ae (hae.mono fun _ ht ↦ ht.2.1),
    integral_nonneg_of_ae (hae.mono fun _ ht ↦ ht.2.2.1)⟩
  have hlin : ∀ c > 0, 2 * c * X ≤ c ^ 2 * A + B := fun c hc ↦ by
    have hae_c : ∀ᵐ t ∂volume.restrict s, 2 * c * f t ≤ c ^ 2 * g t + h t := by
      filter_upwards [hae] with t ⟨hft, hgt, hht, hsq⟩
      rcases hgt.eq_or_lt with h0 | hg_pos
      · rw [← h0, zero_mul] at hsq; nlinarith [show f t = 0 by nlinarith]
      · nlinarith [sq_nonneg (c * g t - f t)]
    have hc2g : IntegrableOn (fun t ↦ c ^ 2 * g t) s volume := hg.const_mul (c ^ 2)
    have hmono := integral_mono_ae (hf.const_mul (2 * c)) (hc2g.fun_add hh) hae_c
    rwa [integral_const_mul, integral_add hc2g hh, integral_const_mul] at hmono
  change X ^ 2 ≤ A * B
  rcases hX.eq_or_lt with h0 | hX_pos
  · rw [← h0]; simp [mul_nonneg hAB.1 hAB.2]
  rcases hAB.1.eq_or_lt with h0 | hA_pos
  · have hc := hlin ((B + 1) / X) (by have := hAB.2; positivity)
    rw [← h0, mul_zero, zero_add, mul_assoc, div_mul_cancel₀ _ hX_pos.ne'] at hc; linarith
  · have hc := mul_le_mul_of_nonneg_left (hlin (X / A) (div_pos hX_pos hA_pos)) hA_pos.le
    linarith [show A * (2 * (X / A) * X) = 2 * X ^ 2 by field_simp [hA_pos.ne'],
      show A * ((X / A) ^ 2 * A + B) = X ^ 2 + A * B by field_simp [hA_pos.ne']]

private lemma sub_div_rpow_le_rpow_sub_div {p u v : ℝ} (hp : 1 < p) (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / v ^ p ≤ (u ^ (1 - p) - v ^ (1 - p)) / (p - 1) := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; let φ : ℝ → ℝ := fun x ↦ -(x ^ (1 - p)) / (p - 1)
  have hderiv : ∀ x ∈ Set.Icc u v, HasDerivAt φ (x ^ (-p)) x := fun x hx ↦ by
    refine (((Real.hasDerivAt_rpow_const (p := 1 - p)
      (Or.inl (hu.trans_le hx.1).ne')).neg).div_const (p - 1)).congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]; field_simp [hp1.ne']; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ x ^ (-p)) hlt
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx)
  have hc_pos : 0 < c := hu.trans hc.1; have hvu : 0 < v - u := sub_pos.mpr hlt
  have hinv_le : (v ^ p)⁻¹ ≤ c ^ (-p) := by
    rw [Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos p)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
  rw [show φ v - φ u = (u ^ (1 - p) - v ^ (1 - p)) / (p - 1) by dsimp only [φ]; ring] at hc_eq
  rw [div_eq_mul_inv, mul_comm]
  exact (mul_le_mul_of_nonneg_right hinv_le hvu.le).trans_eq
    ((hc_eq.trans (div_eq_mul_inv _ _)).symm ▸ by field_simp [hvu.ne'])

private lemma primitive_sub_eq_integral {α β : ℝ} {w W : ℝ → ℝ} (hαβ : α ≤ β)
    (hw_int : IntervalIntegrable w volume α β)
    (hW_eq : ∀ t ∈ Set.Icc α β, W t = W α + ∫ s in α..t, w s)
    {a b : ℝ} (ha : a ∈ Set.Icc α β) (hb : b ∈ Set.Icc α β) : W b - W a = ∫ s in a..b, w s := by
  have hu := Set.uIcc_of_le hαβ
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hw_int.mono_set (hu ▸ Set.uIcc_subset_Icc ⟨le_rfl, hαβ⟩ ha))
    (hw_int.mono_set (hu ▸ Set.uIcc_subset_Icc ha hb)), hW_eq a ha, hW_eq b hb]

private lemma primitive_monotoneOn {α β : ℝ} {w W : ℝ → ℝ} (hαβ : α ≤ β)
    (hw_int : IntervalIntegrable w volume α β)
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), 0 ≤ w t)
    (hW_eq : ∀ t ∈ Set.Icc α β, W t = W α + ∫ s in α..t, w s) :
    MonotoneOn W (Set.Icc α β) := fun a ha b hb hab ↦ by
  have hIoc : Set.Ioc a b ⊆ Set.Ioc α β := fun x hx ↦ ⟨ha.1.trans_lt hx.1, hx.2.trans hb.2⟩
  linarith [primitive_sub_eq_integral hαβ hw_int hW_eq ha hb,
    intervalIntegral_nonneg_of_ae_Ioc hab (ae_mono (Measure.restrict_mono hIoc le_rfl) hw_nonneg)]

private lemma primitive_continuousOn {α β : ℝ} {w W : ℝ → ℝ} (hαβ : α ≤ β)
    (hw_int : IntervalIntegrable w volume α β)
    (hW_eq : ∀ t ∈ Set.Icc α β, W t = W α + ∫ s in α..t, w s) : ContinuousOn W (Set.Icc α β) :=
  (continuousOn_const.add (by simpa only [Set.uIcc_of_le hαβ] using
    intervalIntegral.continuousOn_primitive_interval' hw_int Set.left_mem_uIcc)).congr
    fun t ht ↦ hW_eq t ht

private lemma integral_div_rpow_le {p α β : ℝ} {w W : ℝ → ℝ}
    (hp : 1 < p) (hαβ : α < β) (hw_int : IntervalIntegrable w volume α β)
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), 0 ≤ w t) (hWα : 0 < W α)
    (hW_eq : ∀ t ∈ Set.Icc α β, W t = W α + ∫ s in α..t, w s) :
    IntervalIntegrable (fun t ↦ w t / W t ^ p) volume α β ∧
      ∫ t in α..β, w t / W t ^ p ≤ W α ^ (1 - p) / (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hW_mono := primitive_monotoneOn hαβ.le hw_int hw_nonneg hW_eq
  have hW_ge : ∀ t ∈ Set.Icc α β, W α ≤ W t := fun t ht ↦ hW_mono ⟨le_rfl, hαβ.le⟩ ht ht.1
  have hW_pos : ∀ t ∈ Set.Icc α β, 0 < W t := fun t ht ↦ hWα.trans_le (hW_ge t ht)
  have hWp_cont : ContinuousOn (fun t ↦ W t ^ p) (Set.Icc α β) :=
    (Real.continuous_rpow_const hp_pos.le).comp_continuousOn
      (primitive_continuousOn hαβ.le hw_int hW_eq)
  have hg_int : IntervalIntegrable (fun t ↦ w t / W t ^ p) volume α β := by
    have hinv := hWp_cont.inv₀ fun t ht ↦ (Real.rpow_pos_of_pos (hW_pos t ht) p).ne'
    simpa only [div_eq_mul_inv] using hw_int.mul_continuousOn (Set.uIcc_of_le hαβ.le ▸ hinv)
  refine ⟨hg_int, ?_⟩
  have hfor_eta : ∀ η > 0, ∫ t in α..β, w t / W t ^ p ≤ (1 + η) * (W α ^ (1 - p) / (p - 1)) := by
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hWp_cont)
      (η * W α ^ p) (mul_pos hη (Real.rpow_pos_of_pos hWα p))
    let N : ℕ := ⌊(β - α) / δ⌋₊ + 1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    let δ₀ : ℝ := (β - α) / N; have hstep_pos : 0 < δ₀ := div_pos (sub_pos.mpr hαβ) hN_pos
    have hstep_lt : δ₀ < δ := (div_lt_iff₀ hN_pos).mpr
      (mul_comm δ (N : ℝ) ▸ (div_lt_iff₀ hδ_pos).mp
        ((Nat.lt_floor_add_one ((β - α) / δ)).trans_eq (by push_cast [N]; rfl)))
    let pts : ℕ → ℝ := fun k ↦ α + k * δ₀
    have hpts_zero : pts 0 = α := by simp [pts]
    have hpts_N : pts N = β := by dsimp only [pts, δ₀]; field_simp [hN_pos.ne']; ring
    have hpts_mem : ∀ k ≤ N, pts k ∈ Set.Icc α β := fun k hk ↦ by
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hk) hstep_pos.le
      have hNδ : (N : ℝ) * δ₀ = β - α := mul_div_cancel₀ _ hN_pos.ne'
      exact ⟨by dsimp only [pts]; exact le_add_of_nonneg_right (by positivity),
        by dsimp only [pts]; linarith⟩
    have hpts_sub (k : ℕ) : pts (k + 1) - pts k = δ₀ := by dsimp only [pts]; push_cast; ring
    have hpts_le (k : ℕ) : pts k ≤ pts (k + 1) := by linarith [hpts_sub k]
    have hg_sub_int (k : ℕ) (hk : k < N) :
        IntervalIntegrable (fun t ↦ w t / W t ^ p) volume (pts k) (pts (k + 1)) :=
      hg_int.mono_set (Set.uIcc_of_le hαβ.le ▸
        Set.uIcc_subset_Icc (hpts_mem k hk.le) (hpts_mem (k + 1) hk))
    have hsum_eq := intervalIntegral.sum_integral_adjacent_intervals hg_sub_int
    rw [hpts_zero, hpts_N] at hsum_eq; rw [← hsum_eq]
    have hterm : ∀ k ∈ Finset.range N, ∫ s in pts k..pts (k + 1), w s / W s ^ p ≤
        (1 + η) * ((W (pts k) ^ (1 - p) - W (pts (k + 1)) ^ (1 - p)) / (p - 1)) := fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      have hk_mem := hpts_mem k hkN.le; have hk1_mem := hpts_mem (k + 1) hkN
      have hWk_pos : 0 < W (pts k) := hW_pos _ hk_mem
      have hWkp_pos : 0 < W (pts k) ^ p := Real.rpow_pos_of_pos hWk_pos p
      have hosc := Real.dist_eq _ _ ▸ hδ (pts (k + 1)) hk1_mem (pts k) hk_mem
        (by rw [Real.dist_eq, abs_of_pos (by linarith [hpts_sub k]), hpts_sub k]; exact hstep_lt)
      have hinv_ratio : (W (pts k) ^ p)⁻¹ ≤ (1 + η) / W (pts (k + 1)) ^ p := by
        rw [inv_eq_one_div, div_le_div_iff₀ hWkp_pos (Real.rpow_pos_of_pos (hW_pos _ hk1_mem) p)]
        nlinarith [(le_abs_self _).trans hosc.le,
          Real.rpow_le_rpow hWα.le (hW_ge _ hk_mem) hp_pos.le]
      have hw_sub := hw_int.mono_set (Set.uIcc_of_le hαβ.le ▸ Set.uIcc_subset_Icc hk_mem hk1_mem)
      have hIoc_sub : Set.Ioc (pts k) (pts (k + 1)) ⊆ Set.Ioc α β :=
        fun s hs ↦ ⟨hk_mem.1.trans_lt hs.1, hs.2.trans hk1_mem.2⟩
      have hae_le : ∀ᵐ s ∂volume.restrict (Set.Ioc (pts k) (pts (k + 1))),
          w s / W s ^ p ≤ (W (pts k) ^ p)⁻¹ * w s := by
        filter_upwards [ae_mono (Measure.restrict_mono hIoc_sub le_rfl) hw_nonneg,
          ae_restrict_mem measurableSet_Ioc] with s hws hs_mem
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hWkp_pos (Real.rpow_le_rpow hWk_pos.le
          (hW_mono hk_mem ⟨hk_mem.1.trans hs_mem.1.le, hs_mem.2.trans hk1_mem.2⟩ hs_mem.1.le)
          hp_pos.le)) hws
      have hint_step : ∫ s in pts k..pts (k + 1), w s / W s ^ p ≤
          (W (pts k) ^ p)⁻¹ * (W (pts (k + 1)) - W (pts k)) := by
        rw [primitive_sub_eq_integral hαβ.le hw_int hW_eq hk_mem hk1_mem,
          ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (hpts_le k), intervalIntegral.integral_of_le (hpts_le k)]
        exact integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_le k)).mp (hg_sub_int k hkN))
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_le k)).mp hw_sub).const_mul _)
          hae_le
      have hWk_le : W (pts k) ≤ W (pts (k + 1)) := hW_mono hk_mem hk1_mem (hpts_le k)
      exact hint_step.trans ((mul_le_mul_of_nonneg_right hinv_ratio (sub_nonneg.mpr hWk_le)).trans
        ((by ring : ((1 + η) / W (pts (k + 1)) ^ p) * (W (pts (k + 1)) - W (pts k)) =
          (1 + η) * ((W (pts (k + 1)) - W (pts k)) / W (pts (k + 1)) ^ p)).le.trans
        (mul_le_mul_of_nonneg_left (sub_div_rpow_le_rpow_sub_div hp hWk_pos hWk_le)
          (by positivity))))
    have hWβ : 0 < W β ^ (1 - p) := Real.rpow_pos_of_pos (hW_pos β ⟨hαβ.le, le_rfl⟩) (1 - p)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [show ∑ k ∈ Finset.range N,
        (1 + η) * ((W (pts k) ^ (1 - p) - W (pts (k + 1)) ^ (1 - p)) / (p - 1)) =
      ((1 + η) / (p - 1)) * ∑ k ∈ Finset.range N, (W (pts k) ^ (1 - p) - W (pts (k + 1)) ^ (1 - p))
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_range_sub', hpts_zero, hpts_N]
    exact (by ring : ((1 + η) / (p - 1)) * (W α ^ (1 - p) - W β ^ (1 - p)) =
      (1 + η) * ((W α ^ (1 - p) - W β ^ (1 - p)) / (p - 1))).le.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp1.le) (by positivity))
  let C := W α ^ (1 - p) / (p - 1); have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos hWα _) hp1
  by_contra hgt; push Not at hgt; change C < _ at hgt
  let d := (∫ t in α..β, w t / W t ^ p) - C
  have htest : ∫ t in α..β, w t / W t ^ p ≤ (1 + d / (2 * C)) * C :=
    hfor_eta (d / (2 * C)) (div_pos (sub_pos.mpr hgt) (by positivity))
  linarith [sub_pos.mpr hgt, show (1 + d / (2 * C)) * C = C + d / 2 by field_simp [hC_pos.ne']]

/-- **One-dimensional Poincaré–Faber–Szegő inequality**: for `p > 1`, `α < β`, `w > 0` a.e. on
`(α, β]`, `W(t) = W(α) + ∫_α^t w > 0`, and `∫_α^β W^p / w ≤ E`, one has
`(β - α)^2 ≤ (E / (p - 1)) W(α)^{1 - p}` and `W(α)^{p - 1} ≤ E / ((p - 1) (β - α)^2)`. -/
theorem poincare_faber_szego_rpow_le {p α β E : ℝ} {w W : ℝ → ℝ} (hp : 1 < p) (hαβ : α < β)
    (hw_int : IntervalIntegrable w volume α β)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), 0 < w t)
    (hWα : 0 < W α) (hW_eq : ∀ t ∈ Set.Icc α β, W t = W α + ∫ s in α..t, w s)
    (hf_int : IntervalIntegrable (fun t ↦ W t ^ p / w t) volume α β)
    (hf_le : ∫ t in α..β, W t ^ p / w t ≤ E) :
    (β - α) ^ 2 ≤ E / (p - 1) * W α ^ (1 - p) ∧ W α ^ (p - 1) ≤ E / ((p - 1) * (β - α) ^ 2) := by
  have hw_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), 0 ≤ w t := hw_pos.mono fun _ ht ↦ ht.le
  obtain ⟨hg_int, hg_le⟩ := integral_div_rpow_le hp hαβ hw_int hw_nn hWα hW_eq
  have hW_mono := primitive_monotoneOn hαβ.le hw_int hw_nn hW_eq
  have hae_cs : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), 0 ≤ (1 : ℝ) ∧ 0 ≤ W t ^ p / w t ∧
      0 ≤ w t / W t ^ p ∧ (1 : ℝ) ^ 2 ≤ (W t ^ p / w t) * (w t / W t ^ p) := by
    filter_upwards [hw_pos, ae_restrict_mem measurableSet_Ioc] with t hwt ht
    have hWtp := Real.rpow_pos_of_pos
      (hWα.trans_le (hW_mono ⟨le_rfl, hαβ.le⟩ ⟨ht.1.le, ht.2⟩ ht.1.le)) p
    exact ⟨zero_le_one, div_nonneg hWtp.le hwt.le, div_nonneg hwt.le hWtp.le,
      by field_simp [hwt.ne', hWtp.ne']; rfl⟩
  have hsq := sq_setIntegral_le_mul
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).mp intervalIntegrable_const)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).mp hf_int)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).mp hg_int) hae_cs
  rw [← intervalIntegral.integral_of_le hαβ.le, ← intervalIntegral.integral_of_le hαβ.le,
    ← intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] at hsq
  have hfirst : (β - α) ^ 2 ≤ E / (p - 1) * W α ^ (1 - p) :=
    (hsq.trans (mul_le_mul hf_le hg_le
      (intervalIntegral_nonneg_of_ae_Ioc hαβ.le (hae_cs.mono fun _ h ↦ h.2.2.1))
      ((intervalIntegral_nonneg_of_ae_Ioc hαβ.le (hae_cs.mono fun _ h ↦ h.2.1)).trans
        hf_le))).trans_eq (by ring)
  refine ⟨hfirst, ?_⟩; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmul := mul_le_mul_of_nonneg_right hfirst (Real.rpow_pos_of_pos hWα (p - 1)).le
  rw [mul_assoc, ← Real.rpow_add hWα, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero,
    mul_one] at hmul
  rw [le_div_iff₀ (mul_pos hp1 (sq_pos_of_pos (sub_pos.mpr hαβ)))]
  linarith [(le_div_iff₀ hp1).mp hmul]

/-- **Three-dimensional (`p = 4 / 3`) Poincaré–Faber–Szegő inequality**: `W(α) ≤ 27 E^3 / (β - α)^6`
whenever `W(t) = W(α) + ∫_α^t w > 0`, `w > 0` a.e. on `(α, β]`, and `∫_α^β W^{4/3} / w ≤ E`. -/
theorem poincare_faber_szego_dim3 {α β E : ℝ} {w W : ℝ → ℝ} (hαβ : α < β)
    (hw_int : IntervalIntegrable w volume α β)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), 0 < w t)
    (hWα : 0 < W α) (hW_eq : ∀ t ∈ Set.Icc α β, W t = W α + ∫ s in α..t, w s)
    (hf_int : IntervalIntegrable (fun t ↦ W t ^ ((4 : ℝ) / 3) / w t) volume α β)
    (hf_le : ∫ t in α..β, W t ^ ((4 : ℝ) / 3) / w t ≤ E) : W α ≤ 27 * E ^ 3 / (β - α) ^ 6 := by
  have h := (poincare_faber_szego_rpow_le (by norm_num : (1 : ℝ) < 4 / 3)
    hαβ hw_int hw_pos hWα hW_eq hf_int hf_le).2
  have hne : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
  rw [show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num,
    show E / ((1 / 3) * (β - α) ^ 2) = 3 * E / (β - α) ^ 2 by field_simp [hne]] at h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hWα.le _) h 3
  rwa [show (W α ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = W α by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hWα.le]; norm_num,
    show (3 * E / (β - α) ^ 2) ^ 3 = 27 * E ^ 3 / (β - α) ^ 6 by
      rw [div_pow, mul_pow, ← pow_mul]; norm_num] at hpow

end PoincareFaberSzego

section CoareaIsoperimetric

private lemma nonempty_inter_of_diff_null {a b : ℝ} {Reg : Set ℝ} (hab : a < b)
    (hnull : volume (Set.Ioo a b \ Reg) = 0) : (Reg ∩ Set.Ioo a b).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : Set.Ioo a b ⊆ Set.Ioo a b \ Reg :=
    fun x hx ↦ ⟨hx, fun hxR ↦ Set.notMem_empty x (hemp ▸ ⟨hxR, hx⟩)⟩
  have hvol : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo] at hvol; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma ae_restrict_of_diff_null {s Reg : Set ℝ} {P : ℝ → Prop} (hs : MeasurableSet s)
    (hnull : volume (s \ Reg) = 0) (hP : ∀ t ∈ Reg ∩ s, P t) : ∀ᵐ t ∂volume.restrict s, P t := by
  rw [ae_restrict_iff' hs]
  exact Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun t ht hts ↦
    hP t ⟨by_contra fun htR ↦ ht ⟨hts, htR⟩, hts⟩

private lemma intervalIntegrable_of_Ioo {f : ℝ → ℝ} {A B a b : ℝ}
    (hf : IntegrableOn f (Set.Ioo A B) volume) (ha : a ∈ Set.Ioo A B) (hb : b ∈ Set.Ioo A B) :
    IntervalIntegrable f volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ioo A B := fun _ hx ↦
    ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hx.1, lt_of_le_of_lt hx.2 (max_lt ha.2 hb.2)⟩
  exact (hf.mono_set hsub).intervalIntegrable

private lemma slab_volume_le_of_shifted {ε β C_isop E : ℝ} {S' w' e' W : ℝ → ℝ}
    (hε : 0 < ε) (hC : 0 < C_isop) (hβ : 2 * ε ≤ β)
    (hw' : IntervalIntegrable w' volume ε β) (he' : IntervalIntegrable e' volume ε β)
    (he'_le : ∫ t in ε..β, e' t ≤ E) (hW_eq : ∀ t ∈ Set.Icc ε β, W t = W ε + ∫ s in ε..t, w' s)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioc ε β),
      0 ≤ S' t ∧ 0 ≤ w' t ∧ 0 ≤ e' t ∧ S' t ^ 2 ≤ e' t * w' t ∧
        W t ^ ((2 : ℝ) / 3) ≤ 3 * C_isop * S' t) :
    W ε ≤ 27 * (9 * C_isop ^ 2 * E) ^ 3 / ε ^ 6 := by
  have hεβ : ε < β := by linarith
  have hE_nn : 0 ≤ E :=
    (intervalIntegral_nonneg_of_ae_Ioc hεβ.le (hae.mono fun _ ht ↦ ht.2.2.1)).trans he'_le
  rcases le_or_gt (W ε) 0 with hW0 | hW0_pos
  · exact hW0.trans (by positivity)
  have hW_mono := primitive_monotoneOn hεβ.le hw' (hae.mono fun _ ht ↦ ht.2.1) hW_eq
  have hW_cont := primitive_continuousOn hεβ.le hw' hW_eq
  have hae_pos_bound : ∀ᵐ t ∂volume.restrict (Set.Ioc ε β),
      0 < w' t ∧ W t ^ ((4 : ℝ) / 3) / w' t ≤ 9 * C_isop ^ 2 * e' t := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t ⟨hSt, hwt, _, hSsq, hWt_le⟩ htm
    have hWt_pos : 0 < W t := hW0_pos.trans_le (hW_mono ⟨le_rfl, hεβ.le⟩ ⟨htm.1.le, htm.2⟩ htm.1.le)
    have hSt_pos : 0 < S' t := by
      by_contra hle; push Not at hle; nlinarith [Real.rpow_pos_of_pos hWt_pos ((2 : ℝ) / 3)]
    have hwt_pos : 0 < w' t := hwt.lt_of_ne' fun h0 ↦ by
      rw [h0, mul_zero] at hSsq; nlinarith [sq_pos_of_pos hSt_pos]
    exact ⟨hwt_pos, (div_le_iff₀ hwt_pos).mpr
      ((show W t ^ ((4 : ℝ) / 3) = (W t ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hWt_pos.le]; norm_num) ▸
        by nlinarith [pow_le_pow_left₀ (Real.rpow_nonneg hWt_pos.le _) hWt_le 2, sq_nonneg C_isop])⟩
  have hw'_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hεβ.le).mp hw'
  have he'_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hεβ.le).mp he'
  have hW43_asm : AEStronglyMeasurable (fun t ↦ W t ^ ((4 : ℝ) / 3))
      (volume.restrict (Set.Ioc ε β)) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_continuousOn
      (hW_cont.mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hquot_Ioc : IntegrableOn (fun t ↦ W t ^ ((4 : ℝ) / 3) / w' t) (Set.Ioc ε β) volume := by
    refine (he'_Ioc.const_mul (9 * C_isop ^ 2)).mono'
      (hW43_asm.aemeasurable.div hw'_Ioc.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hae_pos_bound, ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
    have hWt_nn := hW0_pos.le.trans (hW_mono ⟨le_rfl, hεβ.le⟩ ⟨ht_mem.1.le, ht_mem.2⟩ ht_mem.1.le)
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hWt_nn _) ht.1.le)]; exact ht.2
  have hf_le : ∫ t in ε..β, W t ^ ((4 : ℝ) / 3) / w' t ≤ 9 * C_isop ^ 2 * E := by
    have hmono : ∫ t in ε..β, W t ^ ((4 : ℝ) / 3) / w' t ≤ ∫ t in ε..β, 9 * C_isop ^ 2 * e' t := by
      rw [intervalIntegral.integral_of_le hεβ.le, intervalIntegral.integral_of_le hεβ.le]
      exact integral_mono_ae hquot_Ioc (he'_Ioc.const_mul _) (hae_pos_bound.mono fun _ h ↦ h.2)
    exact (hmono.trans_eq (intervalIntegral.integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left he'_le (by positivity))
  exact (poincare_faber_szego_dim3 hεβ hw' (hae_pos_bound.mono fun _ ht ↦ ht.1) hW0_pos hW_eq
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hεβ.le).mpr hquot_Ioc) hf_le).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hε 6)
      (pow_le_pow_left₀ hε.le (by linarith) 6))

/-- **Two-sided coarea–isoperimetric slab-volume bound**: under `S^2 ≤ e w` on `Reg`, `∫ e ≤ E`,
and `(∫_a^b w)^{2/3} ≤ C_isop (S a + S b)`, positive infimal area on `Reg ∩ (0, 5ε)` yields
`s₀ ∈ (0, 5ε)` with `∫_{s₀}^{s₀ + ε} w ≤ 27 (9 C_isop^2 E)^3 / ε^6`. -/
theorem exists_slab_volume_le_of_coarea_isoperimetric {ε E C_isop : ℝ} {S w e : ℝ → ℝ}
    {Reg : Set ℝ} (hε : 0 < ε) (hC : 0 < C_isop) (hReg_ae : volume (Set.Ioo 0 (6 * ε) \ Reg) = 0)
    (hw_int : IntegrableOn w (Set.Ioo 0 (6 * ε)) volume)
    (he_int : IntegrableOn e (Set.Ioo 0 (6 * ε)) volume)
    (hReg_nonneg : ∀ t ∈ Reg, 0 ≤ S t ∧ 0 ≤ w t ∧ 0 ≤ e t ∧ S t ^ 2 ≤ e t * w t)
    (he_le : ∫ t in Set.Ioo 0 (6 * ε), e t ≤ E)
    (hisop : ∀ a ∈ Reg ∩ Set.Ioo 0 (5 * ε), ∀ b ∈ Reg ∩ Set.Ioo 0 (5 * ε), a < b →
      (∫ t in a..b, w t) ^ ((2 : ℝ) / 3) ≤ C_isop * (S a + S b))
    (hinf_pos : 0 < sInf (S '' (Reg ∩ Set.Ioo 0 (5 * ε)))) :
    ∃ s₀ ∈ Set.Ioo 0 (5 * ε), ∫ t in s₀..(s₀ + ε), w t ≤ 27 * (9 * C_isop ^ 2 * E) ^ 3 / ε ^ 6 := by
  let A₅ := Reg ∩ Set.Ioo 0 (5 * ε)
  have h5_sub_6 : Set.Ioo 0 (5 * ε) ⊆ Set.Ioo 0 (6 * ε) := Set.Ioo_subset_Ioo_right (by linarith)
  have hA₅_ne : A₅.Nonempty := nonempty_inter_of_diff_null (by positivity)
    (measure_mono_null (Set.sdiff_subset_sdiff_left h5_sub_6) hReg_ae)
  have hbdd : BddBelow (S '' A₅) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hReg_nonneg t ht.1).1⟩
  obtain ⟨_, ⟨s₀, hs₀_mem, rfl⟩, hs₀_lt⟩ :=
    (csInf_lt_iff hbdd (hA₅_ne.image S)).mp (by linarith : sInf (S '' A₅) < 2 * sInf (S '' A₅))
  have hs₀_le_two : ∀ s ∈ A₅, S s₀ ≤ 2 * S s := fun s hs ↦
    hs₀_lt.le.trans (mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨s, hs, rfl⟩) zero_le_two)
  have he_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (6 * ε))] e :=
    ae_restrict_of_diff_null measurableSet_Ioo hReg_ae fun t ht ↦ (hReg_nonneg t ht.1).2.2.1
  have hs_mem0 : s₀ ∈ Set.Ioo 0 (6 * ε) := h5_sub_6 hs₀_mem.2
  rcases le_or_gt (3 * ε) s₀ with hs₀_ge | hs₀_lt3
  · refine ⟨s₀ - ε, ⟨by linarith [hs₀_mem.2.1], by linarith [hs₀_mem.2.2]⟩, ?_⟩
    rw [sub_add_cancel s₀ ε]; let β := s₀ - ε
    have hs1 : s₀ - β ∈ Set.Ioo 0 (6 * ε) := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
    have hs2 : s₀ - ε ∈ Set.Ioo 0 (6 * ε) := ⟨by linarith, by linarith [hs₀_mem.2.2]⟩
    have hcomp {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 (6 * ε)) volume) :
        IntervalIntegrable (fun t ↦ f (s₀ - t)) volume ε β := by
      simpa only [sub_sub_cancel] using
        ((intervalIntegrable_of_Ioo hf hs1 hs2).comp_sub_left s₀).symm
    have he'_le : ∫ t in ε..β, e (s₀ - t) ≤ E := by
      rw [intervalIntegral.integral_comp_sub_left,
        intervalIntegral.integral_of_le (by dsimp only [β]; linarith)]
      exact (setIntegral_mono_set he_int he_ae_nn (Filter.Eventually.of_forall fun x hx ↦
        ⟨by dsimp only [β] at hx; linarith [hx.1], by linarith [hx.2, hs₀_mem.2.2]⟩)).trans he_le
    have hW_eq : ∀ t ∈ Set.Icc ε β, (∫ u in (s₀ - t)..s₀, w u) =
        (∫ u in (s₀ - ε)..s₀, w u) + ∫ s in ε..t, w (s₀ - s) := fun t ht ↦ by
      rw [intervalIntegral.integral_comp_sub_left]
      have hst : s₀ - t ∈ Set.Ioo 0 (6 * ε) :=
        ⟨by dsimp only [β] at ht; linarith [ht.2], by linarith [ht.1, hs₀_mem.2.2]⟩
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_Ioo hw_int hst hs2) (intervalIntegrable_of_Ioo hw_int hs2 hs_mem0)]
    have hsub_pre : Set.Ioc ε β \ {t | s₀ - t ∈ Reg} ⊆
        (fun t ↦ s₀ - t) ⁻¹' (Set.Ioo 0 (6 * ε) \ Reg) := fun t ⟨ht, htR⟩ ↦
      ⟨⟨by dsimp only [β] at ht; linarith [ht.2], by linarith [ht.1, hs₀_mem.2.2]⟩, htR⟩
    have hnull_pre := measure_mono_null hsub_pre
      ((volume.measurePreserving_sub_left s₀).quasiMeasurePreserving.preimage_null hReg_ae)
    refine slab_volume_le_of_shifted (S' := fun t ↦ S (s₀ - t)) hε hC (by dsimp only [β]; linarith)
      (hcomp hw_int) (hcomp he_int) he'_le hW_eq
      (ae_restrict_of_diff_null measurableSet_Ioc hnull_pre fun t ⟨htR, ht_mem⟩ ↦ ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hReg_nonneg (s₀ - t) htR
    have hs_A₅ : s₀ - t ∈ A₅ :=
      ⟨htR, by dsimp only [β] at ht_mem; linarith [ht_mem.2], by linarith [ht_mem.1, hs₀_mem.2.2]⟩
    exact ⟨h1, h2, h3, h4, (hisop (s₀ - t) hs_A₅ s₀ hs₀_mem (by linarith [ht_mem.1])).trans
      ((mul_le_mul_of_nonneg_left (by linarith [hs₀_le_two (s₀ - t) hs_A₅] :
        S (s₀ - t) + S s₀ ≤ 3 * S (s₀ - t)) hC.le).trans_eq (by ring))⟩
  · refine ⟨s₀, hs₀_mem.2, ?_⟩; let β := (7 * ε - s₀) / 2
    have hs1 : ε + s₀ ∈ Set.Ioo 0 (6 * ε) := ⟨by linarith [hs₀_mem.2.1], by linarith⟩
    have hs2 : β + s₀ ∈ Set.Ioo 0 (6 * ε) :=
      ⟨by dsimp only [β]; linarith [hs₀_mem.2.1], by dsimp only [β]; linarith⟩
    have hcomp {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 (6 * ε)) volume) :
        IntervalIntegrable (fun t ↦ f (s₀ + t)) volume ε β := by
      simpa only [add_sub_cancel_right, add_comm s₀] using
        (intervalIntegrable_of_Ioo hf hs1 hs2).comp_add_right s₀
    have he'_le : ∫ t in ε..β, e (s₀ + t) ≤ E := by
      rw [intervalIntegral.integral_comp_add_left,
        intervalIntegral.integral_of_le (by dsimp only [β]; linarith)]
      exact (setIntegral_mono_set he_int he_ae_nn (Filter.Eventually.of_forall fun x hx ↦
        ⟨by linarith [hx.1, hs₀_mem.2.1], by dsimp only [β] at hx; linarith [hx.2]⟩)).trans he_le
    have hW_eq : ∀ t ∈ Set.Icc ε β, (∫ u in s₀..(s₀ + t), w u) =
        (∫ u in s₀..(s₀ + ε), w u) + ∫ s in ε..t, w (s₀ + s) := fun t ht ↦ by
      rw [intervalIntegral.integral_comp_add_left]
      have hs1' : s₀ + ε ∈ Set.Ioo 0 (6 * ε) := by rwa [add_comm]
      have hst : s₀ + t ∈ Set.Ioo 0 (6 * ε) :=
        ⟨by linarith [ht.1, hs₀_mem.2.1], by dsimp only [β] at ht; linarith [ht.2]⟩
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_Ioo hw_int hs_mem0 hs1') (intervalIntegrable_of_Ioo hw_int hs1' hst)]
    have hsub_pre : Set.Ioc ε β \ {t | s₀ + t ∈ Reg} ⊆
        (fun t ↦ s₀ + t) ⁻¹' (Set.Ioo 0 (6 * ε) \ Reg) := fun t ⟨ht, htR⟩ ↦
      ⟨⟨by linarith [ht.1, hs₀_mem.2.1], by dsimp only [β] at ht; linarith [ht.2]⟩, htR⟩
    have hnull_pre := measure_mono_null hsub_pre
      ((measurePreserving_add_left volume s₀).quasiMeasurePreserving.preimage_null hReg_ae)
    refine slab_volume_le_of_shifted (S' := fun t ↦ S (s₀ + t)) hε hC (by dsimp only [β]; linarith)
      (hcomp hw_int) (hcomp he_int) he'_le hW_eq
      (ae_restrict_of_diff_null measurableSet_Ioc hnull_pre fun t ⟨htR, ht_mem⟩ ↦ ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hReg_nonneg (s₀ + t) htR
    have hs_A₅ : s₀ + t ∈ A₅ :=
      ⟨htR, by linarith [ht_mem.1, hs₀_mem.2.1], by dsimp only [β] at ht_mem; linarith [ht_mem.2]⟩
    exact ⟨h1, h2, h3, h4, (hisop s₀ hs₀_mem (s₀ + t) hs_A₅ (by linarith [ht_mem.1])).trans
      ((mul_le_mul_of_nonneg_left (by linarith [hs₀_le_two (s₀ + t) hs_A₅] :
        S s₀ + S (s₀ + t) ≤ 3 * S (s₀ + t)) hC.le).trans_eq (by ring))⟩

/-- **Unconditional coarea–isoperimetric level-area selection**: under the same two-sided relative
isoperimetric and coarea–Cauchy–Schwarz hypotheses on `(0, 6ε)`, there exists `τ₀ ∈ Reg ∩ (0, 6ε)`
satisfying `S(τ₀) ≤ max 1 √(27 (9 C_isop^2)^3) * E^2 / ε^4`. -/
theorem exists_level_area_le_of_coarea_isoperimetric {ε E C_isop : ℝ} {S w e : ℝ → ℝ}
    {Reg : Set ℝ} (hε : 0 < ε) (hC : 0 < C_isop) (hReg_ae : volume (Set.Ioo 0 (6 * ε) \ Reg) = 0)
    (hS_int : IntegrableOn S (Set.Ioo 0 (6 * ε)) volume)
    (hw_int : IntegrableOn w (Set.Ioo 0 (6 * ε)) volume)
    (he_int : IntegrableOn e (Set.Ioo 0 (6 * ε)) volume)
    (hReg_nonneg : ∀ t ∈ Reg, 0 ≤ S t ∧ 0 ≤ w t ∧ 0 ≤ e t ∧ S t ^ 2 ≤ e t * w t)
    (he_le : ∫ t in Set.Ioo 0 (6 * ε), e t ≤ E)
    (hisop : ∀ a ∈ Reg ∩ Set.Ioo 0 (5 * ε), ∀ b ∈ Reg ∩ Set.Ioo 0 (5 * ε), a < b →
      (∫ t in a..b, w t) ^ ((2 : ℝ) / 3) ≤ C_isop * (S a + S b)) :
    ∃ τ₀ ∈ Reg ∩ Set.Ioo 0 (6 * ε),
      S τ₀ ≤ max 1 (Real.sqrt (27 * (9 * C_isop ^ 2) ^ 3)) * E ^ 2 / ε ^ 4 := by
  let A₆ := Set.Ioo 0 (6 * ε); let K := max 1 (Real.sqrt (27 * (9 * C_isop ^ 2) ^ 3))
  have hK_ge_one : 1 ≤ K := le_max_left _ _
  have he_ae_nn : 0 ≤ᵐ[volume.restrict A₆] e :=
    ae_restrict_of_diff_null measurableSet_Ioo hReg_ae fun t ht ↦ (hReg_nonneg t ht.1).2.2.1
  rcases ((integral_nonneg_of_ae he_ae_nn).trans he_le).eq_or_lt with rfl | hE_pos
  · have he_zero : ∀ᵐ t ∂volume.restrict A₆, e t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae he_ae_nn he_int).mp
        (le_antisymm he_le (integral_nonneg_of_ae he_ae_nn))
    have hne_bot : Filter.NeBot (ae (volume.restrict A₆)) := by
      rw [ae_neBot, ne_eq, Measure.restrict_eq_zero,
        show volume A₆ = ENNReal.ofReal (6 * ε - 0) from Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨τ₀, he0, hτ₀R, hτ₀_A₆⟩ :=
      (he_zero.and (ae_restrict_of_diff_null measurableSet_Ioo hReg_ae fun _ ht ↦ ht)).exists
    obtain ⟨hS_nn, -, -, hSsq⟩ := hReg_nonneg τ₀ hτ₀R; rw [he0, zero_mul] at hSsq
    exact ⟨τ₀, ⟨hτ₀R, hτ₀_A₆⟩, by simp [show S τ₀ = 0 by nlinarith]⟩
  let A₅ := Reg ∩ Set.Ioo 0 (5 * ε)
  have h5_sub_6 : Set.Ioo 0 (5 * ε) ⊆ A₆ := Set.Ioo_subset_Ioo_right (by linarith)
  have hA₅_ne : A₅.Nonempty := nonempty_inter_of_diff_null (by positivity)
    (measure_mono_null (Set.sdiff_subset_sdiff_left h5_sub_6) hReg_ae)
  have hbdd : BddBelow (S '' A₅) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hReg_nonneg t ht.1).1⟩
  rcases (le_csInf (hA₅_ne.image S)
      fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (hReg_nonneg t ht.1).1).eq_or_lt with hinf0 | hinf_pos
  · obtain ⟨_, ⟨τ₀, hτ₀_A₅, rfl⟩, hτ₀_lt⟩ :=
      (csInf_lt_iff hbdd (hA₅_ne.image S)).mp (hinf0.symm ▸ (by positivity : 0 < E ^ 2 / ε ^ 4))
    exact ⟨τ₀, ⟨hτ₀_A₅.1, h5_sub_6 hτ₀_A₅.2⟩, hτ₀_lt.le.trans (div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg E] : E ^ 2 ≤ K * E ^ 2) (pow_nonneg hε.le 4))⟩
  · obtain ⟨s₀, hs₀, hw_slab⟩ := exists_slab_volume_le_of_coarea_isoperimetric
      hε hC hReg_ae hw_int he_int hReg_nonneg he_le hisop hinf_pos
    let J := Set.Ioo s₀ (s₀ + ε)
    have hJ_sub : J ⊆ A₆ := fun t ht ↦ ⟨hs₀.1.trans ht.1, by linarith [ht.2, hs₀.2]⟩
    have hJ_null := measure_mono_null (Set.sdiff_subset_sdiff_left hJ_sub) hReg_ae
    have hSJ := hS_int.mono_set hJ_sub
    have hae_J := ae_restrict_of_diff_null measurableSet_Ioo hJ_null fun t ht ↦ hReg_nonneg t ht.1
    have hsq_J := sq_setIntegral_le_mul hSJ (he_int.mono_set hJ_sub) (hw_int.mono_set hJ_sub)
      (hae_J.mono fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h3, h2, h4⟩)
    have hwJ_le : ∫ t in J, w t ≤ 27 * (9 * C_isop ^ 2 * E) ^ 3 / ε ^ 6 := by
      rwa [intervalIntegral.integral_of_le (by linarith : s₀ ≤ s₀ + ε),
        integral_Ioc_eq_integral_Ioo] at hw_slab
    let M := Real.sqrt (27 * (9 * C_isop ^ 2) ^ 3) * E ^ 2 / ε ^ 3
    have hSJ_le : ∫ t in J, S t ≤ M := (abs_le_of_sq_le_sq'
      ((show M ^ 2 = 27 * (9 * C_isop ^ 2) ^ 3 * E ^ 4 / ε ^ 6 by
          dsimp only [M]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring) ▸
        hsq_J.trans ((mul_le_mul
          ((setIntegral_mono_set he_int he_ae_nn (Filter.Eventually.of_forall hJ_sub)).trans he_le)
          hwJ_le (integral_nonneg_of_ae (hae_J.mono fun _ ht ↦ ht.2.1)) hE_pos.le).trans_eq
          (by ring))) (by positivity)).2
    have hexists_J : ∃ τ₀ ∈ Reg ∩ J, S τ₀ ≤ M / ε := by
      by_contra hnot; push Not at hnot; let g : ℝ → ℝ := fun t ↦ S t - M / ε
      have hvolJ : volume J = ENNReal.ofReal ε := by dsimp only [J]; rw [Real.volume_Ioo]; ring_nf
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ M / ε) J volume :=
        integrableOn_const (by rw [hvolJ]; exact ENNReal.ofReal_lt_top.ne)
      have hg_pos_ae : ∀ᵐ t ∂volume.restrict J, 0 < g t :=
        ae_restrict_of_diff_null measurableSet_Ioo hJ_null fun t ht ↦ sub_pos.mpr (hnot t ht)
      have hsupp_pos : 0 < (volume.restrict J) (Function.support g) := by
        rw [measure_congr (hg_pos_ae.mono fun _ ht ↦ ⟨fun _ ↦ trivial, fun _ ↦ ht.ne'⟩ :
          (Function.support g : Set ℝ) =ᵐ[volume.restrict J] Set.univ),
          Measure.restrict_apply_univ, hvolJ]
        exact ENNReal.ofReal_pos.mpr hε
      have hint_pos := (integral_pos_iff_support_of_nonneg_ae
        (hg_pos_ae.mono fun _ ht ↦ ht.le) (hSJ.sub hconst_int)).mpr hsupp_pos
      rw [show (∫ t in J, g t) = (∫ t in J, S t) - ∫ _ in J, M / ε from
        integral_sub hSJ hconst_int, setIntegral_const, Measure.real, hvolJ,
        ENNReal.toReal_ofReal hε.le, smul_eq_mul, mul_div_cancel₀ _ hε.ne'] at hint_pos
      linarith
    obtain ⟨τ₀, ⟨hτ₀R, hτ₀J⟩, hτ₀_le⟩ := hexists_J
    refine ⟨τ₀, ⟨hτ₀R, hJ_sub hτ₀J⟩, hτ₀_le.trans ?_⟩
    rw [show M / ε = Real.sqrt (27 * (9 * C_isop ^ 2) ^ 3) * E ^ 2 / ε ^ 4 by dsimp only [M]; ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg E)) (pow_nonneg hε.le 4)

end CoareaIsoperimetric

section ExteriorBijection

private lemma norm_sub_id_le_half_on_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {R R₂ : ℝ} (hR : 0 < R) (hR₂ : R < R₂)
    (hdiff : ∀ x : E, R < ‖x‖ → DifferentiableAt ℝ f x)
    (hfderiv : ∀ x : E, R₂ ≤ ‖x‖ → ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    {c u v : E} (hc : 4 * R₂ ≤ ‖c‖) (hu : u ∈ Metric.closedBall c ((1 / 2) * ‖c‖))
    (hv : v ∈ Metric.closedBall c ((1 / 2) * ‖c‖)) :
    ‖(f u - u) - (f v - v)‖ ≤ (1 / 2) * ‖u - v‖ := by
  have hnorm_B : ∀ z ∈ Metric.closedBall c ((1 / 2) * ‖c‖), 2 * R₂ ≤ ‖z‖ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri := norm_sub_norm_le c (c - z); rw [sub_sub_cancel, norm_sub_rev] at htri; linarith
  simpa only [ContinuousLinearMap.id_apply, sub_sub_sub_comm] using
    Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun z hz ↦ hdiff z (by linarith [hnorm_B z hz]))
      (fun z hz ↦ hfderiv z (by linarith [hnorm_B z hz]))
      (convex_closedBall c ((1 / 2) * ‖c‖)) hv hu

/-- **Global exterior bijection for asymptotically identity maps on Banach spaces**: if `f : E → E`
on a real Banach space `E` is Fréchet-differentiable outside `{‖x‖ ≤ R}` (`R > 0`) and satisfies
`‖f(x) - x‖ / ‖x‖ → 0` and `‖Df(x) - id‖ → 0` as `‖x‖ → ∞`, then there exist `L > R` and an open
exterior domain `U ⊆ {x | R < ‖x‖}` containing `{x | 2 L < ‖x‖}` such that `f` maps `U`
bijectively onto `{y | L < ‖y‖}`. -/
theorem exists_bijective_outside_ball_of_tendsto_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {R : ℝ} (hR : 0 < R) (hdiff : ∀ x : E, R < ‖x‖ → DifferentiableAt ℝ f x)
    (htendsto_val : ∀ ε > 0, ∃ R₁ > R, ∀ x : E, R₁ ≤ ‖x‖ → ‖f x - x‖ ≤ ε * ‖x‖)
    (htendsto_fderiv : ∀ ε > 0, ∃ R₂ > R, ∀ x : E,
      R₂ ≤ ‖x‖ → ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ∃ L > R, ∃ U : Set E, IsOpen U ∧ U ⊆ {x | R < ‖x‖} ∧ {x | 2 * L < ‖x‖} ⊆ U ∧
      Set.BijOn f U {y | L < ‖y‖} := by
  obtain ⟨R₁, hR₁_gt, hval⟩ := htendsto_val (1 / 8) (by norm_num)
  obtain ⟨R₂, hR₂_gt, hfderiv⟩ := htendsto_fderiv (1 / 2) (by norm_num)
  let R₀ := max R₁ R₂; have hR₀_gt : R < R₀ := hR₁_gt.trans_le (le_max_left _ _)
  have hval₀ (x : E) (hx : R₀ ≤ ‖x‖) : ‖f x - x‖ ≤ (1 / 8) * ‖x‖ :=
    hval x ((le_max_left _ _).trans hx)
  have hfderiv₀ (x : E) (hx : R₀ ≤ ‖x‖) : ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 :=
    hfderiv x ((le_max_right _ _).trans hx)
  let L := 8 * R₀; let V₀ : Set E := {x | 4 * R₀ < ‖x‖}; let U : Set E := V₀ ∩ f ⁻¹' {y | L < ‖y‖}
  have hf_cont : ContinuousOn f V₀ := fun x hx ↦
    (hdiff x (by change 4 * R₀ < ‖x‖ at hx; linarith)).continuousAt.continuousWithinAt
  have h2L_sub : {x | 2 * L < ‖x‖} ⊆ U := fun x hx ↦ by
    change 2 * L < ‖x‖ at hx; have hxV : 4 * R₀ < ‖x‖ := by dsimp only [L] at hx; linarith
    have htri := norm_sub_norm_le x (x - f x); rw [sub_sub_cancel, norm_sub_rev] at htri
    exact ⟨hxV, by change L < ‖f x‖; dsimp only [L] at hx ⊢; linarith [hval₀ x (by linarith)]⟩
  refine ⟨L, by dsimp only [L]; linarith, U,
    hf_cont.isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
      (isOpen_lt continuous_const continuous_norm),
    fun x hx ↦ by have hxV : 4 * R₀ < ‖x‖ := hx.1; change R < ‖x‖; linarith,
    h2L_sub, ⟨fun _ hx ↦ hx.2, ?_, ?_⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hfeq
    have hx₁V : 4 * R₀ < ‖x₁‖ := hx₁.1; have hx₂V : 4 * R₀ < ‖x₂‖ := hx₂.1
    have hdiff_eq : x₁ - x₂ = (f x₂ - x₂) - (f x₁ - x₁) := by rw [hfeq]; abel
    have hnorm_diff : ‖x₁ - x₂‖ ≤ (1 / 8) * ‖x₂‖ + (1 / 8) * ‖x₁‖ :=
      (congrArg norm hdiff_eq).le.trans ((norm_sub_le _ _).trans
        (add_le_add (hval₀ x₂ (by linarith)) (hval₀ x₁ (by linarith))))
    have hx₂_ball : x₂ ∈ Metric.closedBall x₁ ((1 / 2) * ‖x₁‖) := by
      have htri := norm_sub_norm_le x₂ x₁; rw [norm_sub_rev] at htri
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith [norm_nonneg x₁]
    have hlip := norm_sub_id_le_half_on_closedBall hR hR₀_gt hdiff hfderiv₀
      hx₁V.le hx₂_ball (Metric.mem_closedBall_self (by positivity))
    rw [← hdiff_eq, norm_sub_rev] at hlip
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (x₂ - x₁)]))).symm
  · intro y hy; change L < ‖y‖ at hy; have hy_gt : 8 * R₀ < ‖y‖ := hy
    let B_y := Metric.closedBall y ((1 / 2) * ‖y‖); let Φ : E → E := fun x ↦ y - (f x - x)
    have hmaps : MapsTo Φ B_y B_y := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      have htri := norm_sub_norm_le y (y - x); rw [sub_sub_cancel, norm_sub_rev] at htri
      have hval_x := hval₀ x (by linarith)
      rw [show Φ x - y = -(f x - x) by dsimp only [Φ]; abel, norm_neg]
      linarith [norm_sub_norm_le x y, norm_nonneg y]
    have hcontr : ContractingWith (2⁻¹ : ℝ≥0) (hmaps.restrict Φ B_y B_y) := by
      refine ⟨inv_lt_one_of_one_lt₀ one_lt_two, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
      simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_inv,
        NNReal.coe_ofNat]
      rw [show Φ u.1 - Φ v.1 = (f v.1 - v.1) - (f u.1 - u.1) by dsimp only [Φ]; abel]
      simpa only [norm_sub_rev, one_div] using norm_sub_id_le_half_on_closedBall hR hR₀_gt
        hdiff hfderiv₀ (by linarith : 4 * R₀ ≤ ‖y‖) v.2 u.2
    obtain ⟨x, hx_B, hfix, -, -⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete hmaps hcontr
      (Metric.mem_closedBall_self (by positivity)) (edist_ne_top y (Φ y))
    have hfx_eq : f x = y := by
      have h1 : y - (f x - x) = x := hfix
      have hsub : f x - y = -(y - (f x - x) - x) := by abel
      rw [h1, sub_self, neg_zero] at hsub
      exact sub_eq_zero.mp hsub
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_B
    have htri := norm_sub_norm_le y (y - x); rw [sub_sub_cancel, norm_sub_rev] at htri
    have hnorm_x : (1 / 2) * ‖y‖ ≤ ‖x‖ := by linarith
    exact ⟨x, ⟨show 4 * R₀ < ‖x‖ by linarith, by change L < ‖f x‖; rwa [hfx_eq]⟩, hfx_eq⟩

end ExteriorBijection

section Witnesses

private lemma family_poincare_faber_szego_props {ε : ℝ} (hε : 0 < ε) :
    let W : ℝ → ℝ := fun t ↦ (1 + ε - t)⁻¹ ^ 3; let w : ℝ → ℝ := fun t ↦ 3 * (1 + ε - t)⁻¹ ^ 4
    IntervalIntegrable w volume 0 1 ∧ (∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), 0 < w t) ∧
      0 < W 0 ∧ (∀ t ∈ Set.Icc 0 1, W t = W 0 + ∫ s in (0 : ℝ)..t, w s) ∧
      IntervalIntegrable (fun t ↦ W t ^ ((4 : ℝ) / 3) / w t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, W t ^ ((4 : ℝ) / 3) / w t = 1 / 3 := by
  intro W w
  have hden_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + ε - t := by linarith [ht.2]
  have hw_int : IntervalIntegrable w volume 0 1 := (continuousOn_const.mul
    (((continuousOn_const.sub continuousOn_id).inv₀
      fun t ht ↦ (hden_pos t ht).ne').pow 4)).intervalIntegrable_of_Icc zero_le_one
  have hw_pos : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), 0 < w t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      have hd := hden_pos t ⟨ht.1.le, ht.2⟩; dsimp only [w]; positivity
  have hW_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt W (w s) s := by
    have hd := hden_pos s hs
    refine ((((hasDerivAt_const s (1 + ε)).sub (hasDerivAt_id s)).inv hd.ne').pow 3).congr_deriv ?_
    dsimp [w]; simp_rw [inv_eq_one_div]; field_simp [hd.ne']; ring
  have hW_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : W t = W 0 + ∫ s in (0 : ℝ)..t, w s := by
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 1 :=
      Set.uIcc_of_le ht.1 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hW_deriv s (hsub hs))
      (hw_int.mono_set (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hsub))]
  have hquot_eq : Set.EqOn (fun t ↦ W t ^ ((4 : ℝ) / 3) / w t) (fun _ ↦ (1 : ℝ) / 3)
      (Set.Icc 0 1) := fun t ht ↦ by
    have hd := hden_pos t ht; have hinv_pos : 0 < (1 + ε - t)⁻¹ := inv_pos.mpr hd
    dsimp only; rw [show W t ^ ((4 : ℝ) / 3) = (1 + ε - t)⁻¹ ^ 4 by
      dsimp only [W]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hinv_pos.le,
        show ((3 : ℕ) : ℝ) * ((4 : ℝ) / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    dsimp only [w]; field_simp [hinv_pos.ne', hd.ne']
  have hf_int : IntervalIntegrable (fun t ↦ W t ^ ((4 : ℝ) / 3) / w t) volume 0 1 :=
    (intervalIntegrable_const (c := (1 : ℝ) / 3)).congr fun t ht ↦
      (hquot_eq (Set.Ioc_subset_Icc_self (Set.uIoc_of_le (zero_le_one' ℝ) ▸ ht))).symm
  exact ⟨hw_int, hw_pos, by dsimp only [W]; rw [sub_zero]; positivity, hW_eq, hf_int, by
    rw [intervalIntegral.integral_congr (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hquot_eq),
      intervalIntegral.integral_const]; norm_num⟩

/-- Active rational-power witness `W(t) = (2 - t)⁻¹ ^ 3`, `w(t) = 3 * (2 - t)⁻¹ ^ 4` on `[0, 1]`
satisfying every hypothesis of `poincare_faber_szego_dim3` with `W(0) = 1 / 8` and `E = 1 / 3`. -/
theorem exists_poincare_faber_szego_dim3_witness :
    ∃ w W : ℝ → ℝ, IntervalIntegrable w volume 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), 0 < w t) ∧ W 0 = 1 / 8 ∧
      (∀ t ∈ Set.Icc 0 1, W t = W 0 + ∫ s in (0 : ℝ)..t, w s) ∧
      IntervalIntegrable (fun t ↦ W t ^ ((4 : ℝ) / 3) / w t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, W t ^ ((4 : ℝ) / 3) / w t = 1 / 3 := by
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := family_poincare_faber_szego_props zero_lt_one
  exact ⟨_, _, h1, h2, by norm_num, h4, h5, h6⟩

/-- **Sharpness of the constant `27` in `poincare_faber_szego_dim3`**: no constant `C < 27` can
replace `27` in the inequality `W(α) ≤ 27 * E^3 / (β - α)^6`. -/
theorem not_poincare_faber_szego_dim3_of_lt_twenty_seven {C : ℝ} (hC : C < 27) :
    ∃ w W : ℝ → ℝ, IntervalIntegrable w volume 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), 0 < w t) ∧ 0 < W 0 ∧
      (∀ t ∈ Set.Icc 0 1, W t = W 0 + ∫ s in (0 : ℝ)..t, w s) ∧
      IntervalIntegrable (fun t ↦ W t ^ ((4 : ℝ) / 3) / w t) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, W t ^ ((4 : ℝ) / 3) / w t ≤ 1 / 3) ∧
      C * (1 / 3 : ℝ) ^ 3 / ((1 : ℝ) - 0) ^ 6 < W 0 := by
  let C' := max C 1; have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  have h27_gt : 1 < 27 / C' := (one_lt_div hC'_pos).mpr (max_lt hC (by norm_num))
  let ε := min 1 ((27 / C' - 1) / 8); have hε_pos : 0 < ε := lt_min zero_lt_one (by linarith)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := family_poincare_faber_szego_props hε_pos
  refine ⟨_, _, h1, h2, h3, h4, h5, h6.le, ?_⟩
  have hε1 : ε ≤ 1 := min_le_left _ _; have hεf : ε ≤ (27 / C' - 1) / 8 := min_le_right _ _
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hcube_lt : (1 + ε) ^ 3 < 27 / C' := by
    linarith [show (1 + ε) ^ 3 = 1 + 3 * ε + 3 * ε ^ 2 + ε ^ 3 by ring, (by nlinarith : ε ^ 3 ≤ ε)]
  refine (by have : C ≤ C' := le_max_left _ _; linarith :
      C * (1 / 3 : ℝ) ^ 3 / ((1 : ℝ) - 0) ^ 6 ≤ C' / 27).trans_lt ?_
  rw [sub_zero, inv_pow, inv_eq_one_div,
    div_lt_div_iff₀ (by norm_num) (pow_pos (by linarith : 0 < 1 + ε) 3)]
  linarith [(lt_div_iff₀ hC'_pos).mp hcube_lt]

/-- Active non-affine witness `f(x) = x + x⁻¹` on `ℝ` outside `[-1, 1]` satisfying every hypothesis
of `exists_bijective_outside_ball_of_tendsto_id`. -/
theorem exists_bijective_outside_ball_inv_add_witness :
    ∃ L > (1 : ℝ), ∃ U : Set ℝ, IsOpen U ∧ U ⊆ {x : ℝ | 1 < ‖x‖} ∧
      {x : ℝ | 2 * L < ‖x‖} ⊆ U ∧ Set.BijOn (fun x : ℝ ↦ x + x⁻¹) U {y : ℝ | L < ‖y‖} := by
  let f : ℝ → ℝ := fun x ↦ x + x⁻¹
  have hinv_le {ε x : ℝ} (hε : 0 < ε) (hx : max 2 (1 / ε) ≤ ‖x‖) : 0 < ‖x‖ ∧ ‖x‖⁻¹ ≤ ε := by
    have hx_pos : 0 < ‖x‖ := by linarith [le_max_left 2 (1 / ε)]
    exact ⟨hx_pos, by rw [inv_eq_one_div, div_le_iff₀ hx_pos]; linarith
      [(div_le_iff₀ hε).mp ((le_max_right 2 (1 / ε)).trans hx)]⟩
  refine exists_bijective_outside_ball_of_tendsto_id zero_lt_one
    (fun x hx ↦ differentiableAt_id.add
      (differentiableAt_inv fun h0 ↦ by simp [h0] at hx; linarith))
    (fun ε hε ↦ ⟨max 2 (1 / ε), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun x hx ↦ ?_⟩)
    (fun ε hε ↦ ⟨max 2 (1 / ε), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun x hx ↦ ?_⟩)
  · obtain ⟨hx_pos, hinv⟩ := hinv_le hε hx
    rw [show f x - x = x⁻¹ by dsimp only [f]; ring, norm_inv]; nlinarith [le_max_left 2 (1 / ε)]
  · obtain ⟨hx_pos, hinv⟩ := hinv_le hε hx
    have hx_ge : 2 ≤ ‖x‖ := (le_max_left 2 (1 / ε)).trans hx
    have hdf : HasFDerivAt (fun y : ℝ ↦ y + y⁻¹)
        (ContinuousLinearMap.toSpanSingleton ℝ (1 + -(x ^ 2)⁻¹)) x :=
      ((hasDerivAt_id x).add (hasDerivAt_inv (norm_pos_iff.mp hx_pos))).hasFDerivAt
    rw [hdf.fderiv, ContinuousLinearMap.toSpanSingleton_add,
      show ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ by ext; simp,
      add_sub_cancel_left, ContinuousLinearMap.norm_toSpanSingleton, norm_neg, norm_inv, norm_pow]
    exact (inv_anti₀ hx_pos (by nlinarith : ‖x‖ ≤ ‖x‖ ^ 2)).trans hinv

/-- **Sharpness of the derivative-proximity hypothesis**: `f(x) = x + 2 sin x` on `ℝ` satisfies
`‖f(x) - x‖ / ‖x‖ → 0` as `‖x‖ → ∞`, yet fails to be injective on `{x : ℝ | L < ‖x‖}` for every `L`
because `f'(x) - 1 = 2 cos x` does not vanish at infinity. -/
theorem not_injOn_outside_ball_add_two_mul_sin :
    let f : ℝ → ℝ := fun x ↦ x + 2 * Real.sin x
    Differentiable ℝ f ∧
      (∀ ε > 0, ∃ R₁ > (1 : ℝ), ∀ x : ℝ, R₁ ≤ ‖x‖ → ‖f x - x‖ ≤ ε * ‖x‖) ∧
      ∀ L : ℝ, ¬ Set.InjOn f {x : ℝ | L < ‖x‖} := by
  intro f
  refine ⟨differentiable_id.add (Real.differentiable_sin.const_mul 2),
    fun ε hε ↦ ⟨max 2 (2 / ε), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun x hx ↦ ?_⟩,
    fun L hinj ↦ ?_⟩
  · rw [show f x - x = 2 * Real.sin x by dsimp only [f]; ring, Real.norm_eq_abs, abs_mul,
      abs_of_pos zero_lt_two]
    linarith [Real.abs_sin_le_one x, (div_le_iff₀ hε).mp ((le_max_right 2 (2 / ε)).trans hx)]
  · let M := max L 0; have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    let k : ℕ := ⌊M / (2 * Real.pi)⌋₊ + 1
    have hk_gt : M < k * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp
      ((Nat.lt_floor_add_one (M / (2 * Real.pi))).trans_eq (by push_cast [k]; rfl))
    let u₀ := Real.pi / 2 + k * (2 * Real.pi); let u₁ := 3 * Real.pi / 2 + k * (2 * Real.pi)
    let u₂ := 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hpi_ge2 := Real.two_le_pi; have hpi_lt4 := Real.pi_lt_four
    have hu₀_gt_M : M < u₀ := by dsimp only [u₀]; linarith
    have hu₀_pos : 0 < u₀ := (le_max_right L 0).trans_lt hu₀_gt_M
    have hfu₁ : f u₁ ≤ f u₀ := by
      dsimp only [f, u₀, u₁]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
        show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      linarith
    have hfu₂ : f u₀ ≤ f u₂ := by
      dsimp only [f, u₀, u₂]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
        Real.sin_pi_div_two, Real.sin_zero]; push_cast; linarith
    obtain ⟨x₂, hx₂_Icc, hfx₂⟩ := intermediate_value_Icc
      (by dsimp only [u₁, u₂]; push_cast; linarith : u₁ ≤ u₂)
      (continuous_id.add (continuous_const.mul Real.continuous_sin)).continuousOn ⟨hfu₁, hfu₂⟩
    have hu₀_lt_x₂ : u₀ < x₂ := (by dsimp only [u₀, u₁]; linarith : u₀ < u₁).trans_le hx₂_Icc.1
    have hmem {x : ℝ} (hx : 0 < x) (hMx : M < x) : x ∈ {z : ℝ | L < ‖z‖} := by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hx]
      exact (le_max_left L 0).trans_lt hMx
    exact hu₀_lt_x₂.ne (hinj (hmem hu₀_pos hu₀_gt_M)
      (hmem (hu₀_pos.trans hu₀_lt_x₂) (hu₀_gt_M.trans hu₀_lt_x₂)) hfx₂.symm)

end Witnesses

end TauCeti
