module

public import PaperLib.Probability.ConvexOrder.CompleteMixability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Archimedes' Hat-Box Projection, Uniform Joint Mixability, and Two-Step Uniform Mixtures

Geometric joint mixability of uniform intervals via Archimedes' hat-box projection of the unit
sphere $S^2$ and planar polygon closure, finite convex closure of complete mixability, and an exact
two-region decomposition proving complete mixability for two-step decreasing uniform mixtures on
$[0, 1]$.

## Main declarations

In `namespace ProbabilityTheory`:

* `exists_polygon_vectors`, `map_hatBoxProj_eq_uniformMeasure`, `uniformOrDirac`,
  `uniformOrDirac_def`, `uniformOrDirac_of_lt`, `uniformOrDirac_of_le`, `uniformOrDirac_self`,
  `isProbabilityMeasure_uniformOrDirac`, `isCompletelyMixable_avg_uniformInterval`,
  `isCompletelyMixable_convex`, `isCompletelyMixable_finset_convex`.
* `twoStepUniform`, `twoStepUniform_def`, `isCompletelyMixable_twoStepUniform`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Archimedes' Hat-Box Theorem and Joint Mixability of Uniform Intervals -/

private lemma exists_triangle_pair {a b c : ℝ} (hc : 0 ≤ c) (hab : c ≤ a + b)
    (hbc : a ≤ b + c) (hca : b ≤ c + a) {w : ℝ × ℝ}
    (hw : w.1 ^ 2 + w.2 ^ 2 = (c / 2) ^ 2) :
    ∃ v₀ v₁ : ℝ × ℝ, v₀.1 ^ 2 + v₀.2 ^ 2 = (a / 2) ^ 2 ∧
      v₁.1 ^ 2 + v₁.2 ^ 2 = (b / 2) ^ 2 ∧ v₀.1 + v₁.1 = w.1 ∧ v₀.2 + v₁.2 = w.2 := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have hab_eq : a = b := by linarith
    have hw1 : w.1 = 0 := by nlinarith
    have hw2 : w.2 = 0 := by nlinarith
    exact ⟨(a / 2, 0), (-(a / 2), 0), by ring, by rw [hab_eq]; ring, by linarith, by linarith⟩
  · let R : ℝ := c / 2
    have hR : 0 < R := half_pos hcpos
    let u₁ : ℝ := w.1 / R
    let u₂ : ℝ := w.2 / R
    have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
      simp only [u₁, u₂]; field_simp [hR.ne']; simpa [R] using hw
    let p : ℝ := (c ^ 2 + a ^ 2 - b ^ 2) / (4 * c)
    have hrad : 0 ≤ (a / 2) ^ 2 - p ^ 2 := by
      have hfac : (a / 2) ^ 2 - p ^ 2 =
          (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) / (16 * c ^ 2) := by
        simp only [p]; field_simp [hcpos.ne']; ring
      rw [hfac]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (by linarith)) (by positivity)
    let q : ℝ := Real.sqrt ((a / 2) ^ 2 - p ^ 2)
    have hqsq : p ^ 2 + q ^ 2 = (a / 2) ^ 2 := by
      dsimp only [q]; rw [Real.sq_sqrt hrad]; ring
    refine ⟨(p * u₁ - q * u₂, p * u₂ + q * u₁),
      ((R - p) * u₁ + q * u₂, (R - p) * u₂ - q * u₁), ?_, ?_, ?_, ?_⟩
    · calc (p * u₁ - q * u₂) ^ 2 + (p * u₂ + q * u₁) ^ 2
          = (p ^ 2 + q ^ 2) * (u₁ ^ 2 + u₂ ^ 2) := by ring
        _ = (a / 2) ^ 2 := by rw [hqsq, hu, mul_one]
    · calc ((R - p) * u₁ + q * u₂) ^ 2 + ((R - p) * u₂ - q * u₁) ^ 2
          = ((R - p) ^ 2 + q ^ 2) * (u₁ ^ 2 + u₂ ^ 2) := by ring
        _ = (R ^ 2 - 2 * R * p) + (p ^ 2 + q ^ 2) := by rw [hu, mul_one]; ring
        _ = (b / 2) ^ 2 := by rw [hqsq]; simp only [R, p]; field_simp [hcpos.ne']; ring
    · calc (p * u₁ - q * u₂) + ((R - p) * u₁ + q * u₂) = R * u₁ := by ring
        _ = w.1 := mul_div_cancel₀ w.1 hR.ne'
    · calc (p * u₂ + q * u₁) + ((R - p) * u₂ - q * u₁) = R * u₂ := by ring
        _ = w.2 := mul_div_cancel₀ w.2 hR.ne'

private lemma exists_polygon_vectors_add_two : ∀ (k : ℕ) (L : Fin (k + 2) → ℝ),
    (∀ i, 0 ≤ L i) → (∀ i, 2 * L i ≤ ∑ j, L j) →
    ∃ v : Fin (k + 2) → ℝ × ℝ, (∀ i, (v i).1 ^ 2 + (v i).2 ^ 2 = (L i / 2) ^ 2) ∧
      ∑ i, (v i).1 = 0 ∧ ∑ i, (v i).2 = 0
  | 0, L, _, hL => by
    have h0 := hL 0; have h1 := hL 1
    rw [Fin.sum_univ_two] at h0 h1
    have heq : L 0 = L 1 := by linarith
    refine ⟨![(L 0 / 2, 0), (-(L 0 / 2), 0)], fun i ↦ ?_,
      by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
      by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, heq]; ring
  | k + 1, L, hL0, hL => by
    let tail : Fin (k + 1) → ℝ := fun j ↦ L j.succ.succ
    let S' : ℝ := ∑ j : Fin (k + 1), tail j
    have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let M' : ℝ := Finset.univ.sup' hne tail
    have hS : ∑ i : Fin (k + 3), L i = L 0 + L 1 + S' := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [S', tail, add_assoc]
    let r : ℝ := max |L 0 - L 1| (2 * M' - S')
    have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
    have hr_le_add : r ≤ L 0 + L 1 := by
      refine max_le (abs_le.mpr ⟨by linarith [hL0 0, hL0 1], by linarith [hL0 0, hL0 1]⟩) ?_
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne tail
      have h2 := hL j₀.succ.succ
      rw [hS] at h2; linarith [hj₀]
    have hr_ge_abs : |L 0 - L 1| ≤ r := le_max_left _ _
    let L' : Fin (k + 2) → ℝ := Fin.cons r tail
    have hL'0 : ∀ i : Fin (k + 2), 0 ≤ L' i := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hr0
      | succ j => exact hL0 j.succ.succ
    have hL' : ∀ i : Fin (k + 2), 2 * L' i ≤ ∑ j, L' j := by
      have hsum' : ∑ j : Fin (k + 2), L' j = r + S' := by
        rw [Fin.sum_univ_succ]; simp [L', S']
      rw [hsum']
      intro i; cases i using Fin.cases with
      | zero =>
        simp only [L', Fin.cons_zero]
        have habs : |L 0 - L 1| ≤ S' := by
          have h0 := hL 0; have h1 := hL 1; rw [hS] at h0 h1
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hM' : M' ≤ S' := by
          obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne tail
          dsimp only [M']; rw [hj₀]
          exact Finset.single_le_sum (fun j _ ↦ hL0 j.succ.succ) (Finset.mem_univ j₀)
        have : r ≤ S' := max_le habs (by linarith)
        linarith
      | succ j =>
        simp only [L', Fin.cons_succ]
        have hle : tail j ≤ M' := Finset.le_sup' tail (Finset.mem_univ j)
        have : 2 * M' - S' ≤ r := le_max_right _ _
        linarith
    obtain ⟨u, hunorm, hu1, hu2⟩ := exists_polygon_vectors_add_two k L' hL'0 hL'
    obtain ⟨v₀, v₁, hv₀, hv₁, hsum1, hsum2⟩ := exists_triangle_pair hr0 hr_le_add
      (by linarith [(abs_le.mp hr_ge_abs).2]) (by linarith [(abs_le.mp hr_ge_abs).1])
      (by simpa [L'] using hunorm 0)
    refine ⟨Fin.cons v₀ (Fin.cons v₁ fun j ↦ u j.succ), ?_, ?_, ?_⟩
    · refine Fin.cases (by simpa using hv₀) (Fin.cases (by simpa using hv₁) fun j ↦ ?_)
      simpa [L', tail] using hunorm j.succ
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ] at hu1; linarith
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ] at hu2; linarith

/-- **Closed polygon realization**: any `N ≥ 2` nonnegative lengths satisfying the polygon
inequality `2 * L i ≤ ∑ j, L j` are realized as `2 * ‖v i‖` for planar vectors summing to `0`. -/
theorem exists_polygon_vectors {N : ℕ} (hN : 2 ≤ N) (L : Fin N → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hL : ∀ i, 2 * L i ≤ ∑ j, L j) :
    ∃ v : Fin N → ℝ × ℝ, (∀ i, (v i).1 ^ 2 + (v i).2 ^ 2 = (L i / 2) ^ 2) ∧
      ∑ i, (v i).1 = 0 ∧ ∑ i, (v i).2 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact exists_polygon_vectors_add_two k L hL0 hL

private lemma map_uniformMeasure_rot {L φ : ℝ} (hL : 0 < L) (hφ0 : 0 ≤ φ) (hφL : φ < L) :
    (uniformMeasure 0 L).map (fun θ ↦ if θ + φ ≤ L then θ + φ else θ + φ - L) =
      uniformMeasure 0 L := by
  let T : ℝ → ℝ := fun θ ↦ if θ + φ ≤ L then θ + φ else θ + φ - L
  have hTm : Measurable T :=
    Measurable.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
      (by fun_prop) (by fun_prop)
  have _ := isProbabilityMeasure_uniformMeasure hL
  have _ : IsProbabilityMeasure ((uniformMeasure 0 L).map T) :=
    ⟨by rw [Measure.map_apply hTm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf; ext x
  rw [cdf_eq_real, map_measureReal_apply hTm measurableSet_Iic, measureReal_def,
    uniformMeasure_apply, cdf_uniformMeasure hL]
  by_cases hx0 : x ≤ 0
  · have hemp : T ⁻¹' Set.Iic x ∩ Set.Ioc 0 L = ∅ :=
      Set.eq_empty_of_forall_notMem fun θ ⟨h1, h2⟩ ↦ by
        simp only [mem_preimage, mem_Iic, T] at h1; split_ifs at h1 <;> linarith [h2.1, h2.2]
    rw [hemp, measure_empty, mul_zero, ENNReal.toReal_zero, ite_eq_left hx0]
  · push Not at hx0
    by_cases hxL : L ≤ x
    · have huniv : T ⁻¹' Set.Iic x ∩ Set.Ioc 0 L = Set.Ioc 0 L := Set.ext fun θ ↦
        ⟨fun h ↦ h.2, fun h ↦ ⟨by
          simp only [mem_preimage, mem_Iic, T]; split_ifs <;> linarith [h.1, h.2], h⟩⟩
      rw [huniv, Real.volume_Ioc, sub_zero, ENNReal.inv_mul_cancel (by simpa using hL) (by simp),
        ENNReal.toReal_one, ite_eq_right (not_le.mpr hx0), ite_eq_left hxL]
    · push Not at hxL
      have hvol : volume (T ⁻¹' Set.Iic x ∩ Set.Ioc 0 L) = ENNReal.ofReal x := by
        by_cases hxφ : x ≤ φ
        · rw [show T ⁻¹' Set.Iic x ∩ Set.Ioc 0 L = Set.Ioc (L - φ) (L - φ + x) by
              ext θ; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, T]
              split_ifs with h
              · exact ⟨fun ⟨_, _, _⟩ ↦ by linarith, fun ⟨_, _⟩ ↦ by linarith⟩
              · exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
                  fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩,
            Real.volume_Ioc]; congr 1; ring
        · push Not at hxφ
          rw [show T ⁻¹' Set.Iic x ∩ Set.Ioc 0 L =
                Set.Ioc 0 (x - φ) ∪ Set.Ioc (L - φ) L by
                ext θ; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_union, T]
                split_ifs with h
                · exact ⟨fun ⟨_, h1, _⟩ ↦ Or.inl ⟨h1, by linarith⟩,
                    fun h' ↦ h'.elim (fun ⟨a, _⟩ ↦ ⟨by linarith, a, by linarith⟩)
                      fun ⟨_, _⟩ ↦ by linarith⟩
                · exact ⟨fun ⟨_, _, h2⟩ ↦ Or.inr ⟨by linarith, h2⟩,
                    fun h' ↦ h'.elim (fun ⟨_, _⟩ ↦ by linarith)
                      fun ⟨_, b⟩ ↦ ⟨by linarith, by linarith, b⟩⟩,
            measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
              measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      rw [hvol, sub_zero L, ← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity), ite_eq_right (not_le.mpr hx0),
        ite_eq_right (not_le.mpr hxL)]; ring

private lemma hatBox_trig_integral {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ θ in (0 : ℝ)..Real.arccos t, Real.sqrt (1 - (t / Real.cos θ) ^ 2) =
      Real.pi / 2 * (1 - t) := by
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht2
  have hs1 : s < 1 := by
    rw [show s = Real.sqrt (1 - t ^ 2) from rfl, Real.sqrt_lt' zero_lt_one]; nlinarith
  have hsq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht2.le
  let g : ℝ → ℝ := fun ψ ↦ Real.arcsin (s * Real.sin ψ)
  let g' : ℝ → ℝ := fun ψ ↦ s * Real.cos ψ / Real.sqrt (1 - (s * Real.sin ψ) ^ 2)
  have hden : ∀ ψ : ℝ, 0 < 1 - (s * Real.sin ψ) ^ 2 := fun ψ ↦ by
    have hsin : (Real.sin ψ) ^ 2 ≤ 1 := Real.sin_sq_le_one ψ
    have : (s * Real.sin ψ) ^ 2 ≤ s ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg s]
    nlinarith [hsq]
  have hgs : ∀ ψ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' ψ) ψ := fun ψ _ ↦ by
    have hlt : |s * Real.sin ψ| < 1 := by
      rw [abs_mul, abs_of_pos hs0]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hs0.le (Real.abs_sin_le_one ψ)) hs1
    have h1 : s * Real.sin ψ ≠ -1 := by linarith [(abs_lt.mp hlt).1]
    have h2 : s * Real.sin ψ ≠ 1 := by linarith [(abs_lt.mp hlt).2]
    have hd := (Real.hasDerivAt_arcsin h1 h2).comp ψ ((Real.hasDerivAt_sin ψ).const_mul s)
    refine hd.congr_deriv ?_
    rw [div_eq_inv_mul]; ring
  have hcont_g' : ContinuousOn g' (uIcc 0 (Real.pi / 2)) :=
    ((continuous_const.mul Real.continuous_cos).div
      (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2)))
      fun ψ ↦ (Real.sqrt_pos.mpr (hden ψ)).ne').continuousOn
  have harcsin_eq : g (Real.pi / 2) = Real.arccos t := by
    simp only [g, Real.sin_pi_div_two, mul_one]
    have hmem : Real.arcsin s ∈ Icc (0 : ℝ) Real.pi :=
      ⟨Real.arcsin_nonneg.mpr hs0.le,
        (Real.arcsin_le_pi_div_two s).trans (by linarith [Real.pi_pos])⟩
    rw [← Real.arccos_cos hmem.1 hmem.2, Real.cos_arcsin, hsq]
    congr 1; rw [show 1 - (1 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht0.le]
  have hg0 : g 0 = 0 := by simp [g]
  have hcont_f : ContinuousOn (fun θ ↦ Real.sqrt (1 - (t / Real.cos θ) ^ 2))
      (g '' uIcc 0 (Real.pi / 2)) := by
    refine ContinuousOn.sqrt (continuousOn_const.sub ((continuousOn_const.div
      Real.continuous_cos.continuousOn fun θ hθ ↦ ?_).pow 2))
    rcases hθ with ⟨ψ, _, rfl⟩
    rw [show Real.cos (g ψ) = Real.sqrt (1 - (s * Real.sin ψ) ^ 2) from Real.cos_arcsin _]
    exact (Real.sqrt_pos.mpr (hden ψ)).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hgs hcont_g' hcont_f
  rw [hg0, harcsin_eq] at hsub
  rw [← hsub]
  let h : ℝ → ℝ := fun ψ ↦ s ^ 2 * (Real.cos ψ) ^ 2 / (1 - (s * Real.sin ψ) ^ 2)
  have heq : ∫ ψ in (0 : ℝ)..Real.pi / 2,
      ((fun θ ↦ Real.sqrt (1 - (t / Real.cos θ) ^ 2)) ∘ g) ψ * g' ψ =
      ∫ ψ in (0 : ℝ)..Real.pi / 2, h ψ := by
    refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hψ
    have hcos_pos : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
    have hd := hden ψ
    have hcg : Real.cos (g ψ) = Real.sqrt (1 - (s * Real.sin ψ) ^ 2) := Real.cos_arcsin _
    have hnum : 1 - (t / Real.cos (g ψ)) ^ 2 =
        (s * Real.cos ψ) ^ 2 / (1 - (s * Real.sin ψ) ^ 2) := by
      rw [hcg, div_pow, Real.sq_sqrt hd.le]
      have hsc := Real.sin_sq_add_cos_sq ψ
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hd.ne']
      nlinarith [hsq, hsc, mul_pow s (Real.sin ψ) 2, mul_pow s (Real.cos ψ) 2]
    dsimp only [Function.comp_apply]
    rw [hnum, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hs0.le hcos_pos)]
    simp only [g', h, div_mul_div_comm, Real.mul_self_sqrt hd.le]; ring
  rw [heq]
  have hcont_h : Continuous h :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).div
      (continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2))
      fun ψ ↦ (hden ψ).ne'
  have hFTC : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ ψ in (0 : ℝ)..b, h ψ = b - t * Real.arctan (t * Real.tan b) := by
    intro b hb
    let F : ℝ → ℝ := fun ψ ↦ ψ - t * Real.arctan (t * Real.tan ψ)
    have hderiv : ∀ ψ ∈ uIcc (0 : ℝ) b, HasDerivAt F (h ψ) ψ := fun ψ hψ ↦ by
      rw [uIcc_of_le hb.1.le] at hψ
      have hcos : Real.cos ψ ≠ 0 := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hψ.1, Real.pi_pos], lt_of_le_of_lt hψ.2 hb.2⟩).ne'
      have h1 := (Real.hasDerivAt_arctan (t * Real.tan ψ)).comp ψ
        ((Real.hasDerivAt_tan hcos).const_mul t)
      have h2 := (hasDerivAt_id ψ).sub (h1.const_mul t)
      refine h2.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq ψ
      have htan : Real.tan ψ = Real.sin ψ / Real.cos ψ := Real.tan_eq_sin_div_cos ψ
      have hd1 : 1 + (t * Real.tan ψ) ^ 2 ≠ 0 := by positivity
      have hd3 : 1 - (s * Real.sin ψ) ^ 2 = Real.cos ψ ^ 2 + t ^ 2 * Real.sin ψ ^ 2 := by
        nlinarith [hsq, hsc, mul_pow s (Real.sin ψ) 2]
      have hd2 : Real.cos ψ ^ 2 + t ^ 2 * Real.sin ψ ^ 2 ≠ 0 := by rw [← hd3]; exact (hden ψ).ne'
      dsimp only [h]; rw [htan, hd3]; field_simp [hcos, hd1, hd2]; nlinarith [hsq, hsc]
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_h.intervalIntegrable 0 b)
    simpa [F, Real.tan_zero, Real.arctan_zero] using hres
  have hlim1 : Tendsto (fun b ↦ ∫ ψ in (0 : ℝ)..b, h ψ) (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ ψ in (0 : ℝ)..Real.pi / 2, h ψ)) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hcont_h.intervalIntegrable a b)
      0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun b ↦ b - t * Real.arctan (t * Real.tan b)) (𝓝[<] (Real.pi / 2))
      (𝓝 (Real.pi / 2 - t * (Real.pi / 2))) := by
    have htan : Tendsto (fun b ↦ t * Real.tan b) (𝓝[<] (Real.pi / 2)) atTop :=
      Tendsto.const_mul_atTop ht0 Real.tendsto_tan_pi_div_two
    have harctan : Tendsto (fun b ↦ Real.arctan (t * Real.tan b)) (𝓝[<] (Real.pi / 2))
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).sub (harctan.const_mul t)
  have hev : ∀ᶠ b in 𝓝[<] (Real.pi / 2),
      ∫ ψ in (0 : ℝ)..b, h ψ = b - t * Real.arctan (t * Real.tan b) := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with b hb using hFTC b hb
  have hfin := tendsto_nhds_unique (hlim1.congr' hev) hlim2
  linarith

private lemma map_hatBoxProj_base :
    ((uniformMeasure (-1 : ℝ) 1).prod (uniformMeasure 0 (2 * Real.pi))).map
        (fun ω : ℝ × ℝ ↦ Real.sqrt (1 - ω.1 ^ 2) * Real.cos ω.2) =
      uniformMeasure (-1 : ℝ) 1 := by
  let U₁ : Measure ℝ := uniformMeasure (-1 : ℝ) 1
  let U₂ : Measure ℝ := uniformMeasure 0 (2 * Real.pi)
  let P : Measure (ℝ × ℝ) := U₁.prod U₂
  let f : ℝ × ℝ → ℝ := fun ω ↦ Real.sqrt (1 - ω.1 ^ 2) * Real.cos ω.2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have _ : IsProbabilityMeasure U₁ := isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure U₂ := isProbabilityMeasure_uniformMeasure h2pi
  have _ : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure U₁ U₂
  have hfm : Measurable f := by fun_prop
  have _ : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply hfm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hsym : P.map (fun ω ↦ -f ω) = P.map f := by
    let rotπ : ℝ → ℝ := fun θ ↦
      if θ + Real.pi ≤ 2 * Real.pi then θ + Real.pi else θ + Real.pi - 2 * Real.pi
    have hrot_m : Measurable rotπ :=
      Measurable.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
        (by fun_prop) (by fun_prop)
    have hrot_law : U₂.map rotπ = U₂ :=
      map_uniformMeasure_rot h2pi Real.pi_pos.le (by linarith [Real.pi_pos])
    have hP_rot : P.map (fun ω : ℝ × ℝ ↦ (ω.1, rotπ ω.2)) = P := by
      change (U₁.prod U₂).map (Prod.map id rotπ) = U₁.prod U₂
      rw [← Measure.map_prod_map _ _ measurable_id hrot_m, Measure.map_id, hrot_law]
    have hneg : ∀ ω : ℝ × ℝ, f (ω.1, rotπ ω.2) = -f ω := fun ω ↦ by
      simp only [f, rotπ]; split_ifs
      · rw [Real.cos_add_pi]; ring
      · rw [show ω.2 + Real.pi - 2 * Real.pi = ω.2 - Real.pi by ring, Real.cos_sub_pi]; ring
    calc P.map (fun ω ↦ -f ω)
        = P.map (f ∘ fun ω ↦ (ω.1, rotπ ω.2)) := by
            congr 1; ext ω; simp [hneg]
      _ = (P.map (fun ω ↦ (ω.1, rotπ ω.2))).map f :=
            (Measure.map_map hfm (measurable_fst.prodMk (hrot_m.comp measurable_snd))).symm
      _ = P.map f := by rw [hP_rot]
  have htail : ∀ t ∈ Ioo (0 : ℝ) 1, (P.map f).real (Set.Ioi t) = (1 - t) / 2 := by
    intro t ⟨ht0, ht1⟩
    rw [map_measureReal_apply hfm measurableSet_Ioi, measureReal_def]
    have hs : MeasurableSet (f ⁻¹' Set.Ioi t) := measurableSet_Ioi.preimage hfm
    have hprod : P (f ⁻¹' Set.Ioi t) =
        ∫⁻ θ, U₁ ((fun z : ℝ ↦ (z, θ)) ⁻¹' (f ⁻¹' Set.Ioi t)) ∂U₂ :=
      Measure.prod_apply_symm hs
    have hinner : ∀ θ : ℝ, U₁ ((fun z : ℝ ↦ (z, θ)) ⁻¹' (f ⁻¹' Set.Ioi t)) =
        ENNReal.ofReal (if t < Real.cos θ then Real.sqrt (1 - (t / Real.cos θ) ^ 2) else 0) := by
      intro θ
      by_cases hct : t < Real.cos θ
      · rw [ite_eq_left hct]
        have hcpos : 0 < Real.cos θ := ht0.trans hct
        let a : ℝ := Real.sqrt (1 - (t / Real.cos θ) ^ 2)
        have htc1 : t / Real.cos θ < 1 := (div_lt_one hcpos).mpr hct
        have ha_rad : 0 < 1 - (t / Real.cos θ) ^ 2 := by
          have : (t / Real.cos θ) ^ 2 < 1 := by nlinarith [div_nonneg ht0.le hcpos.le]
          linarith
        have ha0 : 0 ≤ a := Real.sqrt_nonneg _
        have ha1 : a < 1 := by
          rw [show a = Real.sqrt (1 - (t / Real.cos θ) ^ 2) from rfl, Real.sqrt_lt' zero_lt_one]
          have : 0 < (t / Real.cos θ) ^ 2 := sq_pos_of_pos (div_pos ht0 hcpos)
          linarith
        have hset : ((fun z : ℝ ↦ (z, θ)) ⁻¹' (f ⁻¹' Set.Ioi t)) ∩ Set.Ioc (-1 : ℝ) 1 =
            Set.Ioo (-a) a := by
          ext z; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioc, mem_Ioo, f]
          constructor
          · rintro ⟨hz, hz1, hz2⟩
            have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
            have hdiv : t / Real.cos θ < Real.sqrt (1 - z ^ 2) := (div_lt_iff₀ hcpos).mpr hz
            have hsq' : (t / Real.cos θ) ^ 2 < 1 - z ^ 2 := by
              have := sq_lt_sq' (by linarith [div_pos ht0 hcpos, Real.sqrt_nonneg (1 - z ^ 2)]) hdiv
              rwa [Real.sq_sqrt h1z] at this
            have hzsq : z ^ 2 < a ^ 2 := by rw [Real.sq_sqrt ha_rad.le]; linarith
            exact abs_lt.mp (by nlinarith [sq_abs z, abs_nonneg z, ha0])
          · rintro ⟨h1, h2⟩
            have hza : z ^ 2 < a ^ 2 := by nlinarith
            have hz1 : z ^ 2 < 1 := by nlinarith [Real.sq_sqrt ha_rad.le]
            refine ⟨?_, by linarith, by linarith⟩
            rw [← div_lt_iff₀ hcpos, Real.lt_sqrt (div_nonneg ht0.le hcpos.le)]
            rw [Real.sq_sqrt ha_rad.le] at hza; linarith
        rw [uniformMeasure_apply, hset, Real.volume_Ioo]
        rw [show (1 : ℝ) - (-1 : ℝ) = 2 by ring, show a - (-a) = 2 * a by ring,
          ENNReal.ofReal_mul zero_le_two, ← mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
      · rw [ite_eq_right hct, ENNReal.ofReal_zero]
        have hemp : ((fun z : ℝ ↦ (z, θ)) ⁻¹' (f ⁻¹' Set.Ioi t)) ∩ Set.Ioc (-1 : ℝ) 1 = ∅ :=
          Set.eq_empty_of_forall_notMem fun z ⟨hz, _, _⟩ ↦ by
            simp only [mem_preimage, mem_Ioi, f] at hz
            have hsq1 : Real.sqrt (1 - z ^ 2) ≤ 1 :=
              (Real.sqrt_le_one).mpr (by nlinarith [sq_nonneg z])
            rcases le_or_gt (Real.cos θ) 0 with hc0 | hc0
            · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (1 - z ^ 2)) hc0]
            · linarith [mul_le_of_le_one_left hc0.le hsq1]
        rw [uniformMeasure_apply, hemp, measure_empty, mul_zero]
    rw [hprod]; simp_rw [hinner]
    let ψ : ℝ → ℝ := fun θ ↦ if t < Real.cos θ then Real.sqrt (1 - (t / Real.cos θ) ^ 2) else 0
    have hψm : Measurable ψ :=
      Measurable.ite (measurableSet_lt measurable_const Real.continuous_cos.measurable)
        (by fun_prop) measurable_const
    have hψnn : ∀ θ, 0 ≤ ψ θ := fun θ ↦ by dsimp [ψ]; split_ifs <;> positivity
    have hψle : ∀ θ, ψ θ ≤ 1 := fun θ ↦ by
      dsimp [ψ]; split_ifs
      · exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (t / Real.cos θ)])
      · exact zero_le_one
    have hψint : Integrable ψ U₂ :=
      Integrable.of_bound hψm.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψnn θ)]; exact hψle θ)
    rw [← ofReal_integral_eq_lintegral_ofReal hψint (ae_of_all _ hψnn),
      ENNReal.toReal_ofReal (integral_nonneg hψnn), integral_uniformMeasure h2pi.le, sub_zero,
      smul_eq_mul]
    let α : ℝ := Real.arccos t
    have hα0 : 0 < α := Real.arccos_pos.mpr ht1
    have hαpi : α < Real.pi / 2 := by
      rw [show α = Real.arccos t from rfl]
      calc Real.arccos t < Real.arccos 0 := Real.arccos_lt_arccos (by linarith) ht0 (by linarith)
        _ = Real.pi / 2 := Real.arccos_zero
    have hψintOn : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b ↦
      (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hψm.aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψnn θ)]; exact hψle θ)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hψintOn 0 α) (hψintOn α (2 * Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals (hψintOn α (2 * Real.pi - α))
        (hψintOn (2 * Real.pi - α) (2 * Real.pi))]
    have hmid : ∫ θ in α..(2 * Real.pi - α), ψ θ = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      rw [uIoc_of_le (by linarith [Real.pi_pos])]
      refine ae_of_all _ fun θ hθ ↦ ?_
      have hcos_le : Real.cos θ ≤ t := by
        rcases le_total θ Real.pi with hpi | hpi
        · rw [← Real.cos_arccos (by linarith) ht1.le]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hα0.le, by linarith⟩
            ⟨by linarith [hθ.1], hpi⟩ hθ.1.le
        · rw [← Real.cos_arccos (by linarith) ht1.le, ← Real.cos_two_pi_sub θ]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hα0.le, by linarith⟩
            ⟨by linarith [hθ.2], by linarith⟩ (by linarith [hθ.2])
      simp [ψ, not_lt.mpr hcos_le]
    have hright : ∫ θ in (2 * Real.pi - α)..(2 * Real.pi), ψ θ = ∫ θ in (0 : ℝ)..α, ψ θ := by
      have hcomp := intervalIntegral.integral_comp_sub_left ψ (2 * Real.pi) (a := 0) (b := α)
      simp only [sub_zero] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp [ψ, Real.cos_two_pi_sub]
    have hleft : ∫ θ in (0 : ℝ)..α, ψ θ =
        ∫ θ in (0 : ℝ)..α, Real.sqrt (1 - (t / Real.cos θ) ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hα0.le]
      filter_upwards [volume.ae_ne α] with θ hne hθ
      have hlt : θ < α := lt_of_le_of_ne hθ.2 hne
      have hct : t < Real.cos θ := by
        rw [← Real.cos_arccos (by linarith) ht1.le]
        exact Real.strictAntiOn_cos ⟨hθ.1.le, by linarith⟩ ⟨hα0.le, by linarith⟩ hlt
      simp [ψ, hct]
    rw [hmid, zero_add, hright, hleft, hatBox_trig_integral ht0 ht1]
    field_simp [Real.pi_pos.ne']; ring
  have hcdf_Ioo_pos : ∀ t ∈ Ioo (0 : ℝ) 1, cdf (P.map f) t = (t + 1) / 2 := fun t ht ↦ by
    have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf (P.map f) t
    rw [htail t ht] at h1; linarith
  have hlt_neg : ∀ t ∈ Ioo (-1 : ℝ) 0, (P.map f).real (Set.Iio t) = (1 + t) / 2 :=
    fun t ⟨h1, h2⟩ ↦ by
      have hpre : (fun ω ↦ -f ω) ⁻¹' Set.Ioi (-t) = f ⁻¹' Set.Iio t := by ext ω; simp
      have hsym' := congrArg (fun m : Measure ℝ ↦ m.real (Set.Ioi (-t))) hsym
      rw [map_measureReal_apply (by fun_prop : Measurable fun ω ↦ -f ω) measurableSet_Ioi, hpre,
        ← map_measureReal_apply hfm measurableSet_Iio] at hsym'
      rw [hsym', htail (-t) ⟨by linarith, by linarith⟩]; ring
  have hcdf_Ioo_neg : ∀ t ∈ Ioo (-1 : ℝ) 0, cdf (P.map f) t = (t + 1) / 2 :=
    fun t ⟨h1, h2⟩ ↦ by
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ : ℝ := min ε (-t / 2)
        have hδ0 : 0 < δ := lt_min hε (by linarith)
        have hδle : δ ≤ ε := min_le_left _ _
        have htδ : t + δ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith [min_le_right ε (-t / 2)]⟩
        calc cdf (P.map f) t = (P.map f).real (Set.Iic t) := cdf_eq_real _ _
          _ ≤ (P.map f).real (Set.Iio (t + δ)) :=
              measureReal_mono (fun x hx ↦ lt_of_le_of_lt hx (by linarith))
          _ = (1 + (t + δ)) / 2 := hlt_neg (t + δ) htδ
          _ ≤ (t + 1) / 2 + ε := by linarith
      · calc (t + 1) / 2 = (P.map f).real (Set.Iio t) := by rw [hlt_neg t ⟨h1, h2⟩]; ring
          _ ≤ (P.map f).real (Set.Iic t) := measureReal_mono Set.Iio_subset_Iic_self
          _ = cdf (P.map f) t := (cdf_eq_real _ _).symm
  have hbd_all : ∀ ω : ℝ × ℝ, |f ω| ≤ 1 := fun ω ↦ by
    have hsq1 : Real.sqrt (1 - ω.1 ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ω.1])
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hsq1 (abs_nonneg _)).trans
      (by simpa using Real.abs_cos_le_one ω.2)
  apply Measure.eq_of_cdf; ext t
  rw [cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
  by_cases ht_neg1 : t < -1
  · have hemp : f ⁻¹' Set.Iic t = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      linarith [(abs_le.mp (hbd_all ω)).1, mem_Iic.mp (mem_preimage.mp hω)]
    rw [ite_eq_left ht_neg1.le, cdf_eq_real, map_measureReal_apply hfm measurableSet_Iic, hemp,
      measureReal_empty]
  · push Not at ht_neg1
    rcases eq_or_lt_of_le ht_neg1 with rfl | ht_gt_neg1
    · rw [ite_eq_left le_rfl]
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ : ℝ := min ε (1 / 2)
        have hδ0 : 0 < δ := lt_min hε (by norm_num)
        calc cdf (P.map f) (-1) ≤ cdf (P.map f) (-1 + δ) :=
              monotone_cdf (P.map f) (by linarith)
          _ = (-1 + δ + 1) / 2 :=
              hcdf_Ioo_neg (-1 + δ) ⟨by linarith, by linarith [min_le_right ε (1 / 2 : ℝ)]⟩
          _ ≤ 0 + ε := by linarith [min_le_left ε (1 / 2 : ℝ)]
      · exact cdf_nonneg _ _
    · rw [ite_eq_right (not_le.mpr ht_gt_neg1)]
      by_cases ht1 : 1 ≤ t
      · have huniv : f ⁻¹' Set.Iic t = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
          simp only [mem_preimage, mem_Iic]; linarith [(abs_le.mp (hbd_all ω)).2]
        rw [ite_eq_left ht1, cdf_eq_real, map_measureReal_apply hfm measurableSet_Iic, huniv,
          probReal_univ]
      · push Not at ht1; rw [ite_eq_right (not_le.mpr ht1)]
        rcases lt_trichotomy t 0 with ht0 | rfl | ht0
        · rw [hcdf_Ioo_neg t ⟨ht_gt_neg1, ht0⟩]; ring
        · apply le_antisymm
          · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            let δ : ℝ := min ε (1 / 2)
            have hδ0 : 0 < δ := lt_min hε (by norm_num)
            calc cdf (P.map f) 0 ≤ cdf (P.map f) δ := monotone_cdf (P.map f) hδ0.le
              _ = (δ + 1) / 2 := hcdf_Ioo_pos δ ⟨hδ0, by linarith [min_le_right ε (1 / 2 : ℝ)]⟩
              _ ≤ (0 - -1) / (1 - -1) + ε := by linarith [min_le_left ε (1 / 2 : ℝ)]
          · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            let δ : ℝ := min ε (1 / 2)
            have hδ0 : 0 < δ := lt_min hε (by norm_num)
            have hle : cdf (P.map f) (-δ) ≤ cdf (P.map f) 0 :=
              monotone_cdf (P.map f) (by linarith)
            rw [hcdf_Ioo_neg (-δ) ⟨by linarith [min_le_right ε (1 / 2 : ℝ)], by linarith⟩] at hle
            linarith [min_le_left ε (1 / 2 : ℝ)]
        · rw [hcdf_Ioo_pos t ⟨ht0, ht1⟩]; ring

/-- **Archimedes' hat-box projection**: for any nonzero vector `(a, b)` with norm
`r = √(a ^ 2 + b ^ 2) > 0`, the horizontal projection
`ω ↦ √(1 - ω.1 ^ 2) * (a * cos ω.2 + b * sin ω.2)` of the uniform cylinder law
`uniformMeasure (-1) 1 × uniformMeasure 0 (2 * π)` is `uniformMeasure (-r) r`. -/
theorem map_hatBoxProj_eq_uniformMeasure {a b : ℝ} (hr : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    ((uniformMeasure (-1 : ℝ) 1).prod (uniformMeasure 0 (2 * Real.pi))).map
        (fun ω : ℝ × ℝ ↦ Real.sqrt (1 - ω.1 ^ 2) * (a * Real.cos ω.2 + b * Real.sin ω.2)) =
      uniformMeasure (-Real.sqrt (a ^ 2 + b ^ 2)) (Real.sqrt (a ^ 2 + b ^ 2)) := by
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let U₁ : Measure ℝ := uniformMeasure (-1 : ℝ) 1
  let U₂ : Measure ℝ := uniformMeasure 0 (2 * Real.pi)
  let P : Measure (ℝ × ℝ) := U₁.prod U₂
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (sq_pos_of_pos hr).ne']
  have ha_le : -1 ≤ a / r ∧ a / r ≤ 1 :=
    abs_le.mp (by nlinarith [sq_abs (a / r), sq_nonneg (b / r)])
  let θ₀ : ℝ := if 0 ≤ b then Real.arccos (a / r) else 2 * Real.pi - Real.arccos (a / r)
  have hθ₀_nonneg : 0 ≤ θ₀ := by
    dsimp only [θ₀]; split_ifs
    · exact Real.arccos_nonneg _
    · linarith [Real.arccos_le_pi (a / r), Real.pi_pos]
  have hθ₀_le : θ₀ ≤ 2 * Real.pi := by
    dsimp only [θ₀]; split_ifs
    · linarith [Real.arccos_le_pi (a / r), Real.pi_pos]
    · linarith [Real.arccos_nonneg (a / r)]
  have hcos : Real.cos θ₀ = a / r := by
    dsimp only [θ₀]; split_ifs
    · exact Real.cos_arccos ha_le.1 ha_le.2
    · rw [Real.cos_two_pi_sub, Real.cos_arccos ha_le.1 ha_le.2]
  have hsin : Real.sin θ₀ = b / r := by
    have h1 : Real.sin (Real.arccos (a / r)) = |b| / r := by
      rw [Real.sin_arccos, show 1 - (a / r) ^ 2 = (b / r) ^ 2 by linarith, Real.sqrt_sq_eq_abs,
        abs_div, abs_of_pos hr]
    dsimp only [θ₀]; split_ifs with hb
    · rw [h1, abs_of_nonneg hb]
    · rw [Real.sin_two_pi_sub, h1, abs_of_neg (not_le.mp hb)]; ring
  let φ : ℝ := if θ₀ = 0 then 0 else 2 * Real.pi - θ₀
  have hφ0 : 0 ≤ φ := by dsimp only [φ]; split_ifs <;> linarith
  have hφ2pi : φ < 2 * Real.pi := by
    dsimp only [φ]; split_ifs with h0
    · exact h2pi
    · linarith [lt_of_le_of_ne hθ₀_nonneg (Ne.symm h0)]
  let rotφ : ℝ → ℝ := fun θ ↦ if θ + φ ≤ 2 * Real.pi then θ + φ else θ + φ - 2 * Real.pi
  have hrot_m : Measurable rotφ :=
    Measurable.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
      (by fun_prop) (by fun_prop)
  have hP_rot : P.map (fun ω : ℝ × ℝ ↦ (ω.1, rotφ ω.2)) = P := by
    change (U₁.prod U₂).map (Prod.map id rotφ) = U₁.prod U₂
    rw [← Measure.map_prod_map _ _ measurable_id hrot_m, Measure.map_id,
      map_uniformMeasure_rot h2pi hφ0 hφ2pi]
  have htrig : ∀ θ : ℝ, a * Real.cos θ + b * Real.sin θ = r * Real.cos (rotφ θ) := fun θ ↦ by
    have hcos_rot : Real.cos (rotφ θ) = Real.cos (θ - θ₀) := by
      have hadd : Real.cos (θ + φ) = Real.cos (θ - θ₀) := by
        dsimp only [φ]; split_ifs with h0
        · simp [h0]
        · rw [show θ + (2 * Real.pi - θ₀) = (θ - θ₀) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      simp only [rotφ]; split_ifs
      · exact hadd
      · rw [Real.cos_sub_two_pi, hadd]
    rw [hcos_rot, Real.cos_sub, hcos, hsin]
    calc a * Real.cos θ + b * Real.sin θ
        = r * (a / r) * Real.cos θ + r * (b / r) * Real.sin θ := by
            rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
      _ = r * (Real.cos θ * (a / r) + Real.sin θ * (b / r)) := by ring
  have hmap_r : U₁.map (fun x ↦ r * x) = uniformMeasure (-r) r := by
    have h1 : (uniformMeasure 0 1).map (fun x : ℝ ↦ (-1 : ℝ) + (1 - (-1 : ℝ)) * x) = U₁ :=
      map_uniformMeasure_affine (by norm_num)
    have h2 : (uniformMeasure 0 1).map (fun x : ℝ ↦ (-r) + (r - (-r)) * x) =
        uniformMeasure (-r) r := map_uniformMeasure_affine (by linarith)
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), ← h2]
    congr 1; ext x; dsimp only [Function.comp_apply]; ring
  let g₁ : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, rotφ ω.2)
  let g₂ : ℝ × ℝ → ℝ := fun ω ↦ Real.sqrt (1 - ω.1 ^ 2) * Real.cos ω.2
  have hg₁m : Measurable g₁ := measurable_fst.prodMk (hrot_m.comp measurable_snd)
  have hg₂m : Measurable g₂ := by fun_prop
  calc P.map (fun ω ↦ Real.sqrt (1 - ω.1 ^ 2) * (a * Real.cos ω.2 + b * Real.sin ω.2))
      = P.map ((fun x ↦ r * x) ∘ (g₂ ∘ g₁)) := by
          congr 1; ext ω; simp only [Function.comp_apply, g₁, g₂, htrig]; ring
    _ = ((P.map g₁).map g₂).map (fun x ↦ r * x) := by
          rw [← Measure.map_map (by fun_prop) (hg₂m.comp hg₁m), ← Measure.map_map hg₂m hg₁m]
    _ = uniformMeasure (-r) r := by rw [hP_rot, map_hatBoxProj_base, hmap_r]

/-- The uniform probability law on `(u, v]` when `u < v`, or the point mass `Measure.dirac u`
when `v ≤ u`. -/
def uniformOrDirac (u v : ℝ) : Measure ℝ :=
  if u < v then uniformMeasure u v else Measure.dirac u

/-- Definitional expansion of `ProbabilityTheory.uniformOrDirac`. -/
theorem uniformOrDirac_def (u v : ℝ) :
    uniformOrDirac u v = if u < v then uniformMeasure u v else Measure.dirac u := rfl

/-- On a nondegenerate interval `u < v`, `uniformOrDirac u v` is `uniformMeasure u v`. -/
@[simp]
theorem uniformOrDirac_of_lt {u v : ℝ} (h : u < v) :
    uniformOrDirac u v = uniformMeasure u v := ite_eq_left h

/-- On a degenerate interval `v ≤ u`, `uniformOrDirac u v` is `Measure.dirac u`. -/
@[simp]
theorem uniformOrDirac_of_le {u v : ℝ} (h : v ≤ u) :
    uniformOrDirac u v = Measure.dirac u := ite_eq_right (not_lt.mpr h)

/-- On a singleton interval, `uniformOrDirac u u = Measure.dirac u`. -/
theorem uniformOrDirac_self (u : ℝ) : uniformOrDirac u u = Measure.dirac u :=
  uniformOrDirac_of_le le_rfl

/-- `uniformOrDirac u v` is always a probability measure. -/
instance isProbabilityMeasure_uniformOrDirac (u v : ℝ) :
    IsProbabilityMeasure (uniformOrDirac u v) := by
  rw [uniformOrDirac_def]; split_ifs with h
  · exact isProbabilityMeasure_uniformMeasure h
  · infer_instance

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, add_apply, ih]

/-- **Joint mixability of uniform intervals**: if `N ≥ 2` intervals `[u i, v i]` satisfy the
polygon inequality `2 * (v i - u i) ≤ ∑ j, (v j - u j)`, then their uniform average is
`N`-completely mixable at the average of their midpoints. -/
theorem isCompletelyMixable_avg_uniformInterval {N : ℕ} (hN : 2 ≤ N) (u v : Fin N → ℝ)
    (huv : ∀ i, u i ≤ v i) (hpoly : ∀ i, 2 * (v i - u i) ≤ ∑ j, (v j - u j)) :
    IsCompletelyMixable N ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, uniformOrDirac (u i) (v i))
      ((∑ i : Fin N, (u i + v i) / 2) / (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have _ : NeZero N := ⟨by omega⟩
  obtain ⟨p, hp_norm, hp1, hp2⟩ := exists_polygon_vectors hN (fun i ↦ v i - u i)
    (fun i ↦ sub_nonneg.mpr (huv i)) hpoly
  let P : Measure (ℝ × ℝ) := (uniformMeasure (-1 : ℝ) 1).prod (uniformMeasure 0 (2 * Real.pi))
  have _ : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure (by positivity)
  have _ : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  let X : Fin N → ℝ × ℝ → ℝ := fun i ω ↦
    (u i + v i) / 2 + Real.sqrt (1 - ω.1 ^ 2) * ((p i).1 * Real.cos ω.2 + (p i).2 * Real.sin ω.2)
  have hXm : ∀ i, Measurable (X i) := fun i ↦ by fun_prop
  have hXlaw : ∀ i, P.map (X i) = uniformOrDirac (u i) (v i) := fun i ↦ by
    rcases eq_or_lt_of_le (huv i) with heq | hlt
    · have hpz : (p i).1 = 0 ∧ (p i).2 = 0 := by
        have h0 := hp_norm i; rw [heq, sub_self, zero_div, zero_pow two_ne_zero] at h0
        exact ⟨by nlinarith, by nlinarith⟩
      have hXc : X i = fun _ ↦ u i := by
        ext ω; simp [X, heq, hpz.1, hpz.2]
      rw [hXc, Measure.map_const, measure_univ, one_smul, heq, uniformOrDirac_self]
    · have hr : Real.sqrt ((p i).1 ^ 2 + (p i).2 ^ 2) = (v i - u i) / 2 := by
        rw [hp_norm i, Real.sqrt_sq (by linarith)]
      have hrpos : 0 < Real.sqrt ((p i).1 ^ 2 + (p i).2 ^ 2) := by rw [hr]; linarith
      have hhat := map_hatBoxProj_eq_uniformMeasure hrpos
      rw [hr] at hhat
      have hshift : (uniformMeasure (-((v i - u i) / 2)) ((v i - u i) / 2)).map
          (fun x ↦ (u i + v i) / 2 + x) = uniformMeasure (u i) (v i) := by
        have h1 : (uniformMeasure 0 1).map
            (fun x ↦ -((v i - u i) / 2) + ((v i - u i) / 2 - -((v i - u i) / 2)) * x) =
            uniformMeasure (-((v i - u i) / 2)) ((v i - u i) / 2) :=
          map_uniformMeasure_affine (by linarith)
        have h2 : (uniformMeasure 0 1).map (fun x ↦ u i + (v i - u i) * x) =
            uniformMeasure (u i) (v i) := map_uniformMeasure_affine hlt
        rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), ← h2]
        congr 1; ext x; dsimp only [Function.comp_apply]; ring
      rw [uniformOrDirac_of_lt hlt, ← hshift, ← hhat, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
  have hXsum : ∀ ω, ∑ i : Fin N, X i ω = ∑ i : Fin N, (u i + v i) / 2 := fun ω ↦ by
    simp only [X, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, hp1, hp2, zero_mul, add_zero, mul_zero]
  let UFin : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
  have hUFin : IsProbabilityMeasure UFin := ⟨by
    simp only [UFin, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)⟩
  let Q : Measure (Fin N × (ℝ × ℝ)) := UFin.prod P
  have _ : IsProbabilityMeasure Q := Measure.prod.instIsProbabilityMeasure UFin P
  let W : Fin N → Fin N × (ℝ × ℝ) → ℝ := fun i z ↦ X (i + z.1) z.2
  refine ⟨Fin N × (ℝ × ℝ), inferInstance, Q, inferInstance, W, ?_, ?_, ?_⟩
  · intro i
    exact measurable_from_prod_countable_right fun σ ↦ hXm (i + σ)
  · intro i
    ext s hs
    rw [Measure.map_apply (measurable_from_prod_countable_right fun σ ↦ hXm (i + σ)) hs,
      Measure.prod_apply (hs.preimage (measurable_from_prod_countable_right fun σ ↦ hXm (i + σ))),
      lintegral_smul_measure, lintegral_count]
    simp only [tsum_fintype, smul_apply, measure_finset_sum_apply, smul_eq_mul]
    congr 1
    have hbij : ∑ σ : Fin N, P (Prod.mk σ ⁻¹' (W i ⁻¹' s)) =
        ∑ j : Fin N, P (X j ⁻¹' s) :=
      Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ ↦ rfl
    rw [hbij]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Measure.map_apply (hXm j) hs, hXlaw j]
  · intro ⟨σ, ω⟩
    change ∑ i : Fin N, X (i + σ) ω = (N : ℝ) * ((∑ i : Fin N, (u i + v i) / 2) / (N : ℝ))
    rw [Fintype.sum_equiv (Equiv.addRight σ) (fun i ↦ X (i + σ) ω) (fun j ↦ X j ω) (fun _ ↦ rfl),
      hXsum ω, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Complete mixability with a fixed center `c` is closed under binary convex combinations. -/
theorem isCompletelyMixable_convex {N : ℕ} {ν₁ ν₂ : Measure ℝ} {c w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h₁ : IsCompletelyMixable N ν₁ c)
    (h₂ : IsCompletelyMixable N ν₂ c) :
    IsCompletelyMixable N (ENNReal.ofReal w • ν₁ + ENNReal.ofReal (1 - w) • ν₂) c := by
  rcases h₁ with ⟨Ω₁, _, P₁, _, W₁, hm₁, hl₁, hs₁⟩
  rcases h₂ with ⟨Ω₂, _, P₂, _, W₂, hm₂, hl₂, hs₂⟩
  let P : Measure (Ω₁ ⊕ Ω₂) :=
    ENNReal.ofReal w • P₁.map Sum.inl + ENNReal.ofReal (1 - w) • P₂.map Sum.inr
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inl MeasurableSet.univ,
      Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ, measure_univ, mul_one,
      ← ENNReal.ofReal_add hw0 (sub_nonneg.mpr hw1), add_sub_cancel, ENNReal.ofReal_one]⟩
  refine ⟨Ω₁ ⊕ Ω₂, inferInstance, P, hP, fun i ↦ Sum.elim (W₁ i) (W₂ i),
    fun i ↦ Measurable.sumElim (hm₁ i) (hm₂ i), fun i ↦ ?_, fun x ↦ ?_⟩
  · have hm := Measurable.sumElim (hm₁ i) (hm₂ i)
    ext s hs
    simp only [P, Measure.map_apply hm hs, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inl (hs.preimage hm),
      Measure.map_apply measurable_inr (hs.preimage hm)]
    change ENNReal.ofReal w * P₁ (W₁ i ⁻¹' s) + ENNReal.ofReal (1 - w) * P₂ (W₂ i ⁻¹' s) = _
    rw [← Measure.map_apply (hm₁ i) hs, ← Measure.map_apply (hm₂ i) hs, hl₁ i, hl₂ i]
  · cases x with
    | inl ω₁ => simpa using hs₁ ω₁
    | inr ω₂ => simpa using hs₂ ω₂

/-- Complete mixability with a fixed center `c` is closed under finite convex combinations. -/
theorem isCompletelyMixable_finset_convex {ι : Type*} {N : ℕ} {c : ℝ}
    (s : Finset ι) (w : ι → ℝ) (ν : ι → Measure ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1)
    (hcm : ∀ i ∈ s, 0 < w i → IsCompletelyMixable N (ν i) c) :
    IsCompletelyMixable N (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) c := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hwsum
  | insert a t hat ih =>
    rw [Finset.sum_insert hat] at hwsum ⊢
    have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a t)
    have hwt0 : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
    let W : ℝ := ∑ i ∈ t, w i
    have hW0 : 0 ≤ W := Finset.sum_nonneg hwt0
    have hWa : w a + W = 1 := hwsum
    rcases eq_or_lt_of_le hwa0 with hwa_eq | hwa_pos
    · rw [← hwa_eq, ENNReal.ofReal_zero, zero_smul, zero_add]
      exact ih w hwt0 (by linarith) fun i hi hpos ↦ hcm i (Finset.mem_insert_of_mem hi) hpos
    · rcases eq_or_lt_of_le hW0 with hW_eq | hW_pos
      · have hzero : ∀ i ∈ t, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hwt0).mp hW_eq.symm
        have hsum_zero : ∑ i ∈ t, ENNReal.ofReal (w i) • ν i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, ENNReal.ofReal_zero, zero_smul]
        rw [hsum_zero, add_zero, show w a = 1 by linarith, ENNReal.ofReal_one, one_smul]
        exact hcm a (Finset.mem_insert_self a t) hwa_pos
      · have ht_cm : IsCompletelyMixable N (∑ i ∈ t, ENNReal.ofReal (w i / W) • ν i) c :=
          ih (fun i ↦ w i / W) (fun i hi ↦ div_nonneg (hwt0 i hi) hW_pos.le)
            (by rw [← Finset.sum_div, div_self hW_pos.ne'])
            fun i hi hpos ↦ hcm i (Finset.mem_insert_of_mem hi)
              ((div_pos_iff_of_pos_right hW_pos).mp hpos)
        have hconv := isCompletelyMixable_convex hwa_pos.le (by linarith)
          (hcm a (Finset.mem_insert_self a t) hwa_pos) ht_cm
        convert hconv using 1
        rw [show 1 - w a = W by linarith, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [smul_smul, ← ENNReal.ofReal_mul hW_pos.le, mul_div_cancel₀ _ hW_pos.ne']

/-! ### 2. Exact Two-Region Proof for Two-Step Uniform Mixtures -/

private lemma uniformMeasure_split {x y z : ℝ} (hxy : x ≤ y) (hyz : y < z) :
    ENNReal.ofReal ((y - x) / (z - x)) • uniformOrDirac x y +
      ENNReal.ofReal ((z - y) / (z - x)) • uniformMeasure y z = uniformMeasure x z := by
  have hxz : 0 < z - x := by linarith
  have hzy : 0 < z - y := sub_pos.mpr hyz
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp [div_self hxz.ne']
  · have hyx : 0 < y - x := sub_pos.mpr hlt
    rw [uniformOrDirac_of_lt hlt, uniformMeasure_eq_smul, uniformMeasure_eq_smul,
      uniformMeasure_eq_smul, smul_smul, smul_smul,
      ENNReal.ofReal_div_of_pos hxz, ENNReal.ofReal_div_of_pos hxz,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc, mul_assoc,
      ENNReal.mul_inv_cancel (by simpa using hyx) (by simp),
      ENNReal.mul_inv_cancel (by simpa using hzy) (by simp), mul_one, ← smul_add,
      ← Measure.restrict_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hxy hyz.le]

/-- Two-step decreasing uniform mixture on `[0, 1]` with step point `a` and mean `μ`. -/
def twoStepUniform (a μ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - 2 * μ) / (1 - a)) • uniformOrDirac 0 a +
    ENNReal.ofReal ((2 * μ - a) / (1 - a)) • uniformMeasure 0 1

/-- Definitional expansion of `ProbabilityTheory.twoStepUniform`. -/
theorem twoStepUniform_def (a μ : ℝ) : twoStepUniform a μ =
    ENNReal.ofReal ((1 - 2 * μ) / (1 - a)) • uniformOrDirac 0 a +
      ENNReal.ofReal ((2 * μ - a) / (1 - a)) • uniformMeasure 0 1 := rfl

private lemma map_uniformMeasure_one_sub :
    (uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x) = uniformMeasure 0 1 := by
  have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf; ext x
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, measureReal_def,
    uniformMeasure_apply, cdf_uniformMeasure zero_lt_one]
  by_cases hx0 : x ≤ 0
  · rw [measure_mono_null (t := {(1 : ℝ)}) (fun t ht ↦ by
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_singleton_iff] at ht ⊢
          linarith [ht.1, ht.2.2]) (by simp),
      mul_zero, ENNReal.toReal_zero, ite_eq_left hx0]
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · rw [show (fun t : ℝ ↦ 1 - t) ⁻¹' Iic x ∩ Ioc 0 1 = Ioc 0 1 from Set.ext fun t ↦
          ⟨fun h ↦ h.2, fun h ↦ ⟨by simp only [mem_preimage, mem_Iic]; linarith [h.1], h⟩⟩,
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, mul_one, ENNReal.toReal_one,
        ite_eq_right (not_le.mpr hx0), ite_eq_left hx1]
    · push Not at hx1
      rw [show (fun t : ℝ ↦ 1 - t) ⁻¹' Iic x ∩ Ioc 0 1 = Icc (1 - x) 1 by
            ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨by linarith, h3⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, h2⟩⟩,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        show 1 - (1 - x) = x by ring, ENNReal.toReal_ofReal hx0.le,
        ite_eq_right (not_le.mpr hx0), ite_eq_right (not_le.mpr hx1)]; ring

private lemma map_uniformMeasure_neg_affine {u v c d : ℝ} (huv : u < v) (hc : c < 0) :
    (uniformMeasure u v).map (fun x : ℝ ↦ c * x + d) =
      uniformMeasure (c * v + d) (c * u + d) := by
  have hlt : c * v + d < c * u + d := by nlinarith
  have h1 := map_uniformMeasure_affine huv
  have h2 := map_uniformMeasure_affine hlt
  calc (uniformMeasure u v).map (fun x : ℝ ↦ c * x + d)
      = (uniformMeasure 0 1).map (fun x : ℝ ↦ c * (u + (v - u) * x) + d) := by
        rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = ((uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x)).map
          (fun x : ℝ ↦ (c * v + d) + (c * u + d - (c * v + d)) * x) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; ext x; dsimp only [Function.comp_apply]; ring
    _ = uniformMeasure (c * v + d) (c * u + d) := by rw [map_uniformMeasure_one_sub, h2]

private lemma isCompletelyMixable_twoTuple {m k : ℕ} (hmk : 2 ≤ m + k)
    {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂)
    (hp1 : 1 ≤ m → 2 * (v₁ - u₁) ≤ (m : ℝ) * (v₁ - u₁) + (k : ℝ) * (v₂ - u₂))
    (hp2 : 1 ≤ k → 2 * (v₂ - u₂) ≤ (m : ℝ) * (v₁ - u₁) + (k : ℝ) * (v₂ - u₂)) :
    IsCompletelyMixable (m + k)
      (ENNReal.ofReal ((m : ℝ) / ((m : ℝ) + (k : ℝ))) • uniformOrDirac u₁ v₁ +
        ENNReal.ofReal ((k : ℝ) / ((m : ℝ) + (k : ℝ))) • uniformOrDirac u₂ v₂)
      (((m : ℝ) * ((u₁ + v₁) / 2) + (k : ℝ) * ((u₂ + v₂) / 2)) / ((m : ℝ) + (k : ℝ))) := by
  let u : Fin (m + k) → ℝ := Fin.addCases (fun _ ↦ u₁) (fun _ ↦ u₂)
  let v : Fin (m + k) → ℝ := Fin.addCases (fun _ ↦ v₁) (fun _ ↦ v₂)
  have hlen : ∑ j : Fin (m + k), (v j - u j) =
      (m : ℝ) * (v₁ - u₁) + (k : ℝ) * (v₂ - u₂) := by
    rw [Fin.sum_univ_add]; simp [u, v]; ring
  have hcm := isCompletelyMixable_avg_uniformInterval hmk u v
    (Fin.addCases (fun _ ↦ by simpa [u, v] using h1) (fun _ ↦ by simpa [u, v] using h2))
    (Fin.addCases (fun i ↦ by rw [hlen]; simpa [u, v] using hp1 (by have := i.isLt; omega))
      (fun j ↦ by rw [hlen]; simpa [u, v] using hp2 (by have := j.isLt; omega)))
  have hNpos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
  convert hcm using 1
  · rw [Fin.sum_univ_add]; simp only [u, v, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add]
    have hsm : ∀ (n : ℕ) (μ : Measure ℝ),
        ENNReal.ofReal ((n : ℝ) / ((m : ℝ) + (k : ℝ))) • μ =
          ((m + k : ℕ) : ℝ≥0∞)⁻¹ • (n • μ) := fun n μ ↦ by
      rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.div_eq_inv_mul, ENNReal.ofReal_natCast,
        ← Nat.cast_add, ENNReal.ofReal_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
    rw [hsm m, hsm k]
  · rw [Fin.sum_univ_add]; simp [u, v]

private lemma isCompletelyMixable_fourTuple {m₁ k₁ : ℕ}
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) (h3 : u₃ ≤ v₃) (h4 : u₄ ≤ v₄)
    (hp1 : 1 ≤ m₁ → 2 * (v₁ - u₁) ≤
      (m₁ : ℝ) * (v₁ - u₁) + (k₁ : ℝ) * (v₂ - u₂) + (v₃ - u₃) + (v₄ - u₄))
    (hp2 : 1 ≤ k₁ → 2 * (v₂ - u₂) ≤
      (m₁ : ℝ) * (v₁ - u₁) + (k₁ : ℝ) * (v₂ - u₂) + (v₃ - u₃) + (v₄ - u₄))
    (hp3 : 2 * (v₃ - u₃) ≤
      (m₁ : ℝ) * (v₁ - u₁) + (k₁ : ℝ) * (v₂ - u₂) + (v₃ - u₃) + (v₄ - u₄))
    (hp4 : 2 * (v₄ - u₄) ≤
      (m₁ : ℝ) * (v₁ - u₁) + (k₁ : ℝ) * (v₂ - u₂) + (v₃ - u₃) + (v₄ - u₄)) :
    IsCompletelyMixable (m₁ + k₁ + 2)
      (ENNReal.ofReal ((m₁ : ℝ) / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) • uniformOrDirac u₁ v₁ +
        ENNReal.ofReal ((k₁ : ℝ) / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) • uniformOrDirac u₂ v₂ +
        ENNReal.ofReal (1 / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) • uniformOrDirac u₃ v₃ +
        ENNReal.ofReal (1 / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) • uniformOrDirac u₄ v₄)
      (((m₁ : ℝ) * ((u₁ + v₁) / 2) + (k₁ : ℝ) * ((u₂ + v₂) / 2) +
        (u₃ + v₃) / 2 + (u₄ + v₄) / 2) / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) := by
  let u : Fin (m₁ + k₁ + 2) → ℝ :=
    Fin.addCases (Fin.addCases (fun _ ↦ u₁) (fun _ ↦ u₂)) ![u₃, u₄]
  let v : Fin (m₁ + k₁ + 2) → ℝ :=
    Fin.addCases (Fin.addCases (fun _ ↦ v₁) (fun _ ↦ v₂)) ![v₃, v₄]
  have hlen : ∑ j : Fin (m₁ + k₁ + 2), (v j - u j) =
      (m₁ : ℝ) * (v₁ - u₁) + (k₁ : ℝ) * (v₂ - u₂) + (v₃ - u₃) + (v₄ - u₄) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]; simp [u, v]; ring
  have hcm := isCompletelyMixable_avg_uniformInterval (by omega) u v
    (Fin.addCases (Fin.addCases (fun _ ↦ by simpa [u, v] using h1)
        (fun _ ↦ by simpa [u, v] using h2))
      (fun j ↦ by fin_cases j; exacts [by simpa [u, v] using h3, by simpa [u, v] using h4]))
    (Fin.addCases (Fin.addCases (fun i ↦ by
          rw [hlen]; simpa [u, v] using hp1 (by have := i.isLt; omega))
        (fun j ↦ by rw [hlen]; simpa [u, v] using hp2 (by have := j.isLt; omega)))
      (fun j ↦ by
        fin_cases j
        · rw [hlen]; simpa [u, v] using hp3
        · rw [hlen]; simpa [u, v] using hp4))
  have hNpos : (0 : ℝ) < (m₁ : ℝ) + (k₁ : ℝ) + 2 := by positivity
  convert hcm using 1
  · rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [u, v, Fin.addCases_left, Fin.addCases_right, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add]
    have hsm : ∀ (n : ℕ) (μ : Measure ℝ),
        ENNReal.ofReal ((n : ℝ) / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) • μ =
          ((m₁ + k₁ + 2 : ℕ) : ℝ≥0∞)⁻¹ • (n • μ) := fun n μ ↦ by
      have hcast : (m₁ : ℝ) + (k₁ : ℝ) + 2 = ((m₁ + k₁ + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.div_eq_inv_mul, ENNReal.ofReal_natCast,
        hcast, ENNReal.ofReal_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
    have hsm1 : ∀ (μ : Measure ℝ),
        ENNReal.ofReal (1 / ((m₁ : ℝ) + (k₁ : ℝ) + 2)) • μ =
          ((m₁ + k₁ + 2 : ℕ) : ℝ≥0∞)⁻¹ • μ :=
      fun μ ↦ by simpa using hsm 1 μ
    rw [hsm m₁, hsm k₁, hsm1, hsm1, add_assoc]
  · rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
    simp [u, v]; ring

private lemma region1_choose_m {N : ℕ} {a s : ℝ} (hN : 3 ≤ N) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hsN : 2 * s < N) (hbNm1 : 0 ≤ 2 * s - 1 - ((N : ℝ) - 1) * a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N - 1 ∧ 0 ≤ 2 * s - (N : ℝ) + (m : ℝ) * (1 - a) ∧
      2 * s - (N : ℝ) + (m : ℝ) * (1 - a) < 1 ∧
      (m = N - 1 ∨ a ≤ 2 * s - (N : ℝ) + (m : ℝ) * (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  by_cases hsmall : 2 * s - 1 - ((N : ℝ) - 1) * a < 1
  · refine ⟨N - 1, by omega, le_rfl, ?_, ?_, Or.inl rfl⟩
    · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
    · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  · push Not at hsmall
    let x : ℝ := ((N : ℝ) + 1 - 2 * s) / (1 - a)
    have hx1 : 1 < x := by rw [one_lt_div h1a]; linarith
    have hxle : x ≤ (N : ℝ) - 1 := by rw [div_le_iff₀ h1a]; linarith
    let c_nat : ℕ := Nat.ceil x
    have hc2 : 2 ≤ c_nat := by
      have : (1 : ℕ) < c_nat := Nat.lt_ceil.mpr (by simpa using hx1); omega
    have hcle : c_nat ≤ N - 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; exact hxle)
    let m : ℕ := c_nat - 1
    have hcm_eq : (m : ℝ) + 1 = (c_nat : ℝ) := by
      rw [show m = c_nat - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ c_nat), Nat.cast_one]; ring
    have h1 : (m : ℝ) * (1 - a) < (N : ℝ) + 1 - 2 * s :=
      (lt_div_iff₀ h1a).mp (Nat.lt_ceil.mp (show m < c_nat by omega))
    have h2 : (N : ℝ) + 1 - 2 * s ≤ ((m : ℝ) + 1) * (1 - a) :=
      (div_le_iff₀ h1a).mp (by rw [hcm_eq]; exact Nat.le_ceil x)
    exact ⟨m, by omega, by omega, by linarith, by linarith, Or.inr (by linarith)⟩

private lemma region1_tuple2_cm {N m k : ℕ} {a μ b c : ℝ} (hN : 3 ≤ N) (hm1 : 1 ≤ m) (hk1 : 1 ≤ k)
    (hmk : m + k = N) (ha0 : 0 ≤ a) (ha1 : a < 1) (hs1 : 1 ≤ (N : ℝ) * μ)
    (hR1 : ((N : ℝ) - 1) * a ≤ (N : ℝ) * μ ∨ 1 ≤ 2 * ((N : ℝ) * μ) - (N : ℝ) * a)
    (hb_eq : b = 2 * ((N : ℝ) * μ) - (N : ℝ) + (m : ℝ) * (1 - a))
    (hb_pos : 0 < b) (hb1 : b < 1) (hcase : m = N - 1 ∨ a ≤ b) (hc_eq : c = b / (k : ℝ)) :
    IsCompletelyMixable N
      (ENNReal.ofReal (((m - 1 : ℕ) : ℝ) / (N : ℝ)) • uniformOrDirac 0 a +
        ENNReal.ofReal (((k - 1 : ℕ) : ℝ) / (N : ℝ)) • uniformMeasure c 1 +
        ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure 0 c +
        ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure a 1) μ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmk_real : (m : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast hmk
  have hkc : (k : ℝ) * c = b := by rw [hc_eq, mul_div_cancel₀ b hkpos.ne']
  have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos hb_pos hkpos
  have hc1 : c < 1 := by
    rw [hc_eq, div_lt_one hkpos]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
  let m₁ : ℕ := m - 1; let k₁ : ℕ := k - 1
  have hm₁k₁ : m₁ + k₁ + 2 = N := by omega
  have hm₁_r : (m₁ : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hk₁_r : (k₁ : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have htot : (m₁ : ℝ) + (k₁ : ℝ) + 2 = (N : ℝ) := by linarith
  have hmid2 : ((m₁ : ℝ) * ((0 + a) / 2) + (k₁ : ℝ) * ((c + 1) / 2) +
      (0 + c) / 2 + (a + 1) / 2) / (N : ℝ) = μ := by
    have hnum : (m₁ : ℝ) * ((0 + a) / 2) + (k₁ : ℝ) * ((c + 1) / 2) +
        (0 + c) / 2 + (a + 1) / 2 = (N : ℝ) * μ := by
      rw [hm₁_r, hk₁_r]; linarith [hkc, hb_eq, hmk_real]
    rw [hnum, mul_div_cancel_left₀ μ hNpos.ne']
  have hm1a : 0 ≤ (m₁ : ℝ) * a := mul_nonneg (Nat.cast_nonneg m₁) ha0
  have hk1c : 0 ≤ (k₁ : ℝ) * (1 - c) := mul_nonneg (Nat.cast_nonneg k₁) (sub_nonneg.mpr hc1.le)
  have hp1 : 1 ≤ m₁ → 2 * (a - 0) ≤
      (m₁ : ℝ) * (a - 0) + (k₁ : ℝ) * (1 - c) + (c - 0) + (1 - a) := fun hm₁_pos ↦ by
    by_cases hm2 : 2 ≤ m₁
    · have : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm2
      nlinarith
    · have hm1_one : (m₁ : ℝ) = 1 := by exact_mod_cast (show m₁ = 1 by omega)
      by_cases hk1_eq : k₁ = 0
      · have hN_r : (N : ℝ) = 3 := by exact_mod_cast (show N = 3 by omega)
        have hm_r : (m : ℝ) = 2 := by linarith
        have hk_r : (k : ℝ) = 1 := by linarith
        have hc_b : c = b := by rw [← hkc, hk_r, one_mul]
        have hk1_zero : (k₁ : ℝ) = 0 := by exact_mod_cast hk1_eq
        have h2a : 2 * a ≤ b + 1 := by
          rw [hN_r, hm_r] at hb_eq
          rcases hR1 with h1 | h2
          · rw [hN_r] at h1; linarith
          · rw [hN_r] at h2; linarith
        rw [hm1_one, hk1_zero, hc_b]; linarith
      · have : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (show 1 ≤ k₁ by omega)
        have : 1 - c ≤ (k₁ : ℝ) * (1 - c) := by nlinarith [sub_pos.mpr hc1]
        rw [hm1_one]; linarith
  have hp2 : 1 ≤ k₁ → 2 * (1 - c) ≤
      (m₁ : ℝ) * (a - 0) + (k₁ : ℝ) * (1 - c) + (c - 0) + (1 - a) := fun hk₁_pos ↦ by
    by_cases hk2 : 2 ≤ k₁
    · have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk2
      have : 2 * (1 - c) ≤ (k₁ : ℝ) * (1 - c) := by nlinarith [sub_pos.mpr hc1]
      linarith
    · have hk1_one : (k₁ : ℝ) = 1 := by exact_mod_cast (show k₁ = 1 by omega)
      have h2c : 2 * c = b := by
        rw [← hkc, show (k : ℝ) = 2 by exact_mod_cast (show k = 2 by omega)]
      have hab : a ≤ b := hcase.resolve_left (by omega)
      rw [hk1_one]; linarith
  have hp3 : 2 * (c - 0) ≤ (m₁ : ℝ) * (a - 0) + (k₁ : ℝ) * (1 - c) + (c - 0) + (1 - a) := by
    rcases eq_or_lt_of_le hk1 with hkeq | hk2
    · have hc_b : c = b := by rw [← hkc, show (k : ℝ) = 1 by exact_mod_cast hkeq.symm, one_mul]
      have : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (show 1 ≤ m₁ by omega)
      have : a ≤ (m₁ : ℝ) * a := by nlinarith
      linarith
    · have : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (show 1 ≤ k₁ by omega)
      have : 1 - c ≤ (k₁ : ℝ) * (1 - c) := by nlinarith [sub_pos.mpr hc1]
      have : 2 * c < 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith [hkc]
      linarith
  have hp4 : 2 * (1 - a) ≤ (m₁ : ℝ) * (a - 0) + (k₁ : ℝ) * (1 - c) + (c - 0) + (1 - a) := by
    rcases eq_or_lt_of_le hk1 with hkeq | hk2
    · have hk_r : (k : ℝ) = 1 := by exact_mod_cast hkeq.symm
      have hmN : (m : ℝ) = (N : ℝ) - 1 := by linarith
      have hc_b : c = b := by rw [← hkc, hk_r, one_mul]
      have hk1_zero : (k₁ : ℝ) = 0 := by linarith
      rw [hm₁_r, hk1_zero, hc_b, hb_eq]
      have : ((m : ℝ) - 1) * (a - 0) + (m : ℝ) * (1 - a) = (m : ℝ) - a := by ring
      linarith
    · have : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (show 1 ≤ k₁ by omega)
      have : 1 - c ≤ (k₁ : ℝ) * (1 - c) := by nlinarith [sub_pos.mpr hc1]
      linarith
  have h := isCompletelyMixable_fourTuple (m₁ := m₁) (k₁ := k₁) ha0 hc1.le hc_pos.le ha1.le
    hp1 hp2 hp3 hp4
  rw [hm₁k₁, htot, uniformOrDirac_of_lt hc1, uniformOrDirac_of_lt hc_pos,
    uniformOrDirac_of_lt ha1] at h
  convert h using 1; exact hmid2.symm

private lemma isCompletelyMixable_twoStepUniform_region1 {N : ℕ} {a μ : ℝ}
    (hN : 3 ≤ N) (ha0 : 0 ≤ a) (haμ : a < 2 * μ) (hμlo : 1 / (N : ℝ) ≤ μ) (hμhi : μ < 1 / 2)
    (hR1 : ((N : ℝ) - 1) * a ≤ (N : ℝ) * μ ∨ 1 ≤ 2 * ((N : ℝ) * μ) - (N : ℝ) * a) :
    IsCompletelyMixable N (twoStepUniform a μ) μ := by
  let s : ℝ := (N : ℝ) * μ
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs1 : 1 ≤ s := by have := (div_le_iff₀ hNpos).mp hμlo; linarith
  have hsN : 2 * s < (N : ℝ) := by nlinarith
  have ha1 : a < 1 := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hbNm1 : 0 ≤ 2 * s - 1 - ((N : ℝ) - 1) * a := by rcases hR1 with h1 | h2 <;> linarith
  obtain ⟨m, hm1, hmle, hb0, hb1, hcase⟩ := region1_choose_m hN ha0 ha1 hsN hbNm1
  let k : ℕ := N - m
  have hk1 : 1 ≤ k := by omega
  have hmk_nat : m + k = N := by omega
  have hmk_real : (m : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast hmk_nat
  let b : ℝ := 2 * s - (N : ℝ) + (m : ℝ) * (1 - a)
  let c : ℝ := b / (k : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hc0 : 0 ≤ c := div_nonneg hb0 hkpos.le
  have hkc : (k : ℝ) * c = b := mul_div_cancel₀ b hkpos.ne'
  have hc1 : c < 1 := by
    rw [div_lt_one hkpos]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
  have hmid1 : ((m : ℝ) * ((0 + a) / 2) + (k : ℝ) * ((c + 1) / 2)) / (N : ℝ) = μ := by
    field_simp [hNpos.ne']; linarith [hkc, hmk_real]
  have ht1 : IsCompletelyMixable N
      (ENNReal.ofReal ((m : ℝ) / (N : ℝ)) • uniformOrDirac 0 a +
        ENNReal.ofReal ((k : ℝ) / (N : ℝ)) • uniformMeasure c 1) μ := by
    have h := isCompletelyMixable_twoTuple (m := m) (k := k) (by omega) ha0 hc1.le
      (fun _ ↦ by
        rcases eq_or_lt_of_le hk1 with hkeq | hk2
        · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          nlinarith [sub_pos.mpr hc1]
        · have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith [hkc])
      (fun _ ↦ by
        rcases eq_or_lt_of_le hk1 with hkeq | hk2
        · have hk1r : (k : ℝ) = 1 := by exact_mod_cast hkeq.symm
          have hmN : (m : ℝ) = (N : ℝ) - 1 := by linarith
          have hceq : c = b := by rw [← hkc, hk1r, one_mul]
          nlinarith [hmN, hceq, hs1]
        · have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith [mul_nonneg (Nat.cast_nonneg m) ha0, sub_pos.mpr hc1])
    rw [hmk_nat, hmk_real, uniformOrDirac_of_lt hc1] at h
    convert h using 1; exact hmid1.symm
  rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
  · have hb_zero : b = 0 := hb_eq.symm
    have hc_eq : c = 0 := by dsimp only [c]; rw [hb_zero, zero_div]
    have hp_eq : (1 - 2 * μ) / (1 - a) = (m : ℝ) / (N : ℝ) := by
      have : (N : ℝ) - 2 * s = (m : ℝ) * (1 - a) := by linarith [hb_zero]
      field_simp [hNpos.ne', h1a.ne']; linarith [show (N : ℝ) * μ = s from rfl]
    have hq_eq : (2 * μ - a) / (1 - a) = (k : ℝ) / (N : ℝ) := by
      have : 2 * s - (N : ℝ) * a = (k : ℝ) * (1 - a) := by nlinarith [hb_zero, hmk_real]
      field_simp [hNpos.ne', h1a.ne']; linarith [show (N : ℝ) * μ = s from rfl]
    rw [twoStepUniform_def, hp_eq, hq_eq]
    simpa [hc_eq] using ht1
  · have hc_pos : 0 < c := div_pos hb_pos hkpos
    let m₁ : ℕ := m - 1; let k₁ : ℕ := k - 1
    have hm₁_r : (m₁ : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
    have hk₁_r : (k₁ : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    have ht2 := region1_tuple2_cm hN hm1 hk1 hmk_nat ha0 ha1 hs1 hR1 rfl hb_pos hb1 hcase rfl
    have hconv := isCompletelyMixable_convex (sub_nonneg.mpr hb1.le) (by linarith) ht1 ht2
    rw [sub_sub_cancel] at hconv
    convert hconv using 1
    have hsplit_c : ENNReal.ofReal (b / (N : ℝ)) • uniformMeasure 0 c +
        ENNReal.ofReal (((k : ℝ) - b) / (N : ℝ)) • uniformMeasure c 1 =
        ENNReal.ofReal ((k : ℝ) / (N : ℝ)) • uniformMeasure 0 1 := by
      have hsp := uniformMeasure_split hc0 hc1
      rw [uniformOrDirac_of_lt hc_pos] at hsp
      have := congrArg (ENNReal.ofReal ((k : ℝ) / (N : ℝ)) • ·) hsp
      simp only [smul_add, smul_smul, sub_zero, div_one,
        ← ENNReal.ofReal_mul (p := (k : ℝ) / (N : ℝ)) (div_nonneg hkpos.le hNpos.le)] at this
      convert this using 2
      · congr 2; rw [← hkc]; ring
      · congr 2; rw [← hkc]; ring
    have hsplit_a : ENNReal.ofReal (b * a / ((N : ℝ) * (1 - a))) • uniformOrDirac 0 a +
        ENNReal.ofReal (b / (N : ℝ)) • uniformMeasure a 1 =
        ENNReal.ofReal (b / ((N : ℝ) * (1 - a))) • uniformMeasure 0 1 := by
      have hsp := uniformMeasure_split ha0 ha1
      have := congrArg (ENNReal.ofReal (b / ((N : ℝ) * (1 - a))) • ·) hsp
      simp only [smul_add, smul_smul, sub_zero, div_one,
        ← ENNReal.ofReal_mul (p := b / ((N : ℝ) * (1 - a)))
          (by positivity : 0 ≤ b / ((N : ℝ) * (1 - a)))] at this
      convert this using 2
      · congr 1; field_simp [hNpos.ne', h1a.ne']
      · congr 1; field_simp [hNpos.ne', h1a.ne']
    have hsm_add : ∀ {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (M : Measure ℝ),
        ENNReal.ofReal x • M + ENNReal.ofReal y • M = ENNReal.ofReal (x + y) • M :=
      fun hx hy M ↦ by rw [← add_smul, ENNReal.ofReal_add hx hy]
    have hc1_a : (1 - b) * ((m : ℝ) / (N : ℝ)) + b * ((m₁ : ℝ) / (N : ℝ)) =
        ((m : ℝ) - b) / (N : ℝ) := by rw [hm₁_r]; ring
    have hc1_c : (1 - b) * ((k : ℝ) / (N : ℝ)) + b * ((k₁ : ℝ) / (N : ℝ)) =
        ((k : ℝ) - b) / (N : ℝ) := by rw [hk₁_r]; ring
    have hp_id : (1 - 2 * μ) / (1 - a) + b * a / ((N : ℝ) * (1 - a)) =
        ((m : ℝ) - b) / (N : ℝ) := by
      field_simp [hNpos.ne', h1a.ne']; dsimp only [b, s]; ring
    have hq_id : (k : ℝ) / (N : ℝ) + b / ((N : ℝ) * (1 - a)) = (2 * μ - a) / (1 - a) := by
      have hmk1a : (m : ℝ) * (1 - a) + (k : ℝ) * (1 - a) = (N : ℝ) * (1 - a) := by
        rw [← add_mul, hmk_real]
      field_simp [hNpos.ne', h1a.ne']; dsimp only [b, s]; linarith
    have h1b0 : 0 ≤ 1 - b := sub_nonneg.mpr hb1.le
    have hb0' : 0 ≤ b := hb_pos.le
    calc twoStepUniform a μ
        = ENNReal.ofReal ((1 - 2 * μ) / (1 - a)) • uniformOrDirac 0 a +
            (ENNReal.ofReal ((k : ℝ) / (N : ℝ)) • uniformMeasure 0 1 +
              ENNReal.ofReal (b / ((N : ℝ) * (1 - a))) • uniformMeasure 0 1) := by
          rw [twoStepUniform_def, hsm_add (by positivity) (by positivity), hq_id]
      _ = ENNReal.ofReal ((1 - 2 * μ) / (1 - a)) • uniformOrDirac 0 a +
            (ENNReal.ofReal (b / (N : ℝ)) • uniformMeasure 0 c +
              ENNReal.ofReal (((k : ℝ) - b) / (N : ℝ)) • uniformMeasure c 1) +
            (ENNReal.ofReal (b * a / ((N : ℝ) * (1 - a))) • uniformOrDirac 0 a +
              ENNReal.ofReal (b / (N : ℝ)) • uniformMeasure a 1) := by
          rw [← hsplit_c, ← hsplit_a]; ac_rfl
      _ = ENNReal.ofReal (((m : ℝ) - b) / (N : ℝ)) • uniformOrDirac 0 a +
            ENNReal.ofReal (((k : ℝ) - b) / (N : ℝ)) • uniformMeasure c 1 +
            ENNReal.ofReal (b / (N : ℝ)) • uniformMeasure 0 c +
            ENNReal.ofReal (b / (N : ℝ)) • uniformMeasure a 1 := by
          have hp0 : 0 ≤ (1 - 2 * μ) / (1 - a) := div_nonneg (by linarith) h1a.le
          have hba0 : 0 ≤ b * a / ((N : ℝ) * (1 - a)) := by positivity
          rw [← hp_id, ← hsm_add hp0 hba0]; ac_rfl
      _ = ENNReal.ofReal (1 - b) • (ENNReal.ofReal ((m : ℝ) / (N : ℝ)) • uniformOrDirac 0 a +
              ENNReal.ofReal ((k : ℝ) / (N : ℝ)) • uniformMeasure c 1) +
            ENNReal.ofReal b • (ENNReal.ofReal ((m₁ : ℝ) / (N : ℝ)) • uniformOrDirac 0 a +
              ENNReal.ofReal ((k₁ : ℝ) / (N : ℝ)) • uniformMeasure c 1 +
              ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure 0 c +
              ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure a 1) := by
          simp only [smul_add, smul_smul, ← ENNReal.ofReal_mul h1b0, ← ENNReal.ofReal_mul hb0',
            mul_one_div]
          rw [← hc1_a, ← hc1_c,
            ← hsm_add (by positivity) (by positivity) (uniformOrDirac 0 a),
            ← hsm_add (by positivity) (by positivity) (uniformMeasure c 1)]; ac_rfl

private lemma region2_mix_eq {N : ℕ} {a μ w₁ v a' μ' : ℝ}
    (hN : 3 ≤ N) (ha_pos : 0 < a) (ha1 : a < 1) (haμ : a < 2 * μ) (hμhi : μ < 1 / 2)
    (hw1_eq : w₁ = 2 * ((N : ℝ) * μ) - (N : ℝ) * a) (hw1_pos : 0 < w₁) (hw1_lt : w₁ < 1)
    (hv_pos : 0 < v) (hv_lt : v < a)
    (hv_eq : ((N : ℝ) - 1) * v = 2 * ((N : ℝ) * μ) - 1 - a)
    (ha'_eq : a' = (a - v) / a) (ha'_lt1 : a' < 1) (ha'_lt_2μ' : a' < 2 * μ')
    (hμ'_eq : μ' = ((N : ℝ) - (N : ℝ) * μ / a) / (N : ℝ)) :
    twoStepUniform a μ =
      ENNReal.ofReal w₁ • (ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure a 1 +
          ENNReal.ofReal (((N : ℝ) - 1) / (N : ℝ)) • uniformMeasure 0 v) +
        ENNReal.ofReal (1 - w₁) • (ENNReal.ofReal ((1 - 2 * μ') / (1 - a')) •
            uniformMeasure v a +
          ENNReal.ofReal ((2 * μ' - a') / (1 - a')) • uniformMeasure 0 a) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1a' : 1 - a' = v / a := by rw [ha'_eq]; field_simp [ha_pos.ne']; ring
  have h1w0 : 0 ≤ 1 - w₁ := sub_nonneg.mpr hw1_lt.le
  have hNm1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hnn1 : 0 ≤ w₁ * ((N : ℝ) - 1) * a / ((N : ℝ) * v) := by positivity
  have hp'_eq : (1 - w₁) * ((1 - 2 * μ') / (1 - a')) =
      w₁ * ((N : ℝ) - 1) * (a - v) / ((N : ℝ) * v) := by
    have h1w : 1 - w₁ = ((N : ℝ) - 1) * (a - v) := by linarith [hv_eq, hw1_eq]
    have hnum : 1 - 2 * μ' = w₁ / ((N : ℝ) * a) := by
      rw [hμ'_eq, hw1_eq]; field_simp [hNpos.ne', ha_pos.ne']; ring
    rw [h1w, hnum, h1a']; field_simp [hNpos.ne', ha_pos.ne', hv_pos.ne']
  have hsplit_v : ENNReal.ofReal (w₁ * (((N : ℝ) - 1) / (N : ℝ))) • uniformMeasure 0 v +
      ENNReal.ofReal ((1 - w₁) * ((1 - 2 * μ') / (1 - a'))) • uniformMeasure v a =
      ENNReal.ofReal (w₁ * ((N : ℝ) - 1) * a / ((N : ℝ) * v)) • uniformMeasure 0 a := by
    have hsp := uniformMeasure_split hv_pos.le hv_lt
    rw [uniformOrDirac_of_lt hv_pos] at hsp
    have := congrArg (ENNReal.ofReal (w₁ * ((N : ℝ) - 1) * a / ((N : ℝ) * v)) • ·) hsp
    simp only [smul_add, smul_smul, sub_zero,
      ← ENNReal.ofReal_mul (p := w₁ * ((N : ℝ) - 1) * a / ((N : ℝ) * v)) hnn1] at this
    rw [hp'_eq]; convert this using 2
    · congr 1; field_simp [hNpos.ne', ha_pos.ne', hv_pos.ne']
    · congr 1; field_simp [hNpos.ne', ha_pos.ne', hv_pos.ne']
  have hsm_add : ∀ {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (M : Measure ℝ),
      ENNReal.ofReal x • M + ENNReal.ofReal y • M = ENNReal.ofReal (x + y) • M :=
    fun hx hy M ↦ by rw [← add_smul, ENNReal.ofReal_add hx hy]
  have hsplit_a : ENNReal.ofReal ((2 * μ - a) * a / (1 - a)) • uniformMeasure 0 a +
      ENNReal.ofReal (w₁ / (N : ℝ)) • uniformMeasure a 1 =
      ENNReal.ofReal ((2 * μ - a) / (1 - a)) • uniformMeasure 0 1 := by
    have hsp := uniformMeasure_split ha_pos.le ha1
    rw [uniformOrDirac_of_lt ha_pos] at hsp
    have := congrArg (ENNReal.ofReal ((2 * μ - a) / (1 - a)) • ·) hsp
    simp only [smul_add, smul_smul, sub_zero, div_one,
      ← ENNReal.ofReal_mul (p := (2 * μ - a) / (1 - a))
        (div_nonneg (by linarith) h1a.le)] at this
    convert this using 2
    · congr 1; field_simp [h1a.ne']
    · congr 1; rw [hw1_eq]; field_simp [hNpos.ne', h1a.ne']
  have hcoeff_a : (1 - 2 * μ) / (1 - a) + (2 * μ - a) * a / (1 - a) =
      w₁ * ((N : ℝ) - 1) * a / ((N : ℝ) * v) + (1 - w₁) * ((2 * μ' - a') / (1 - a')) := by
    have hsum1 : (1 - 2 * μ') / (1 - a') + (2 * μ' - a') / (1 - a') = 1 := by
      have hne : 1 - a' ≠ 0 := by linarith
      field_simp [hne]; ring
    have hsum2 : (1 - 2 * μ) / (1 - a) + (2 * μ - a) * a / (1 - a) = 1 - w₁ / (N : ℝ) := by
      rw [hw1_eq]; field_simp [hNpos.ne', h1a.ne']; ring
    have hsub1 : (1 - w₁) * ((2 * μ' - a') / (1 - a')) =
        (1 - w₁) - (1 - w₁) * ((1 - 2 * μ') / (1 - a')) := by
      have : (2 * μ' - a') / (1 - a') = 1 - (1 - 2 * μ') / (1 - a') := by linarith
      rw [this]; ring
    rw [hsum2, hsub1, hp'_eq]; field_simp [hNpos.ne', hv_pos.ne']; ring
  calc twoStepUniform a μ
      = ENNReal.ofReal ((1 - 2 * μ) / (1 - a)) • uniformMeasure 0 a +
          (ENNReal.ofReal ((2 * μ - a) * a / (1 - a)) • uniformMeasure 0 a +
            ENNReal.ofReal (w₁ / (N : ℝ)) • uniformMeasure a 1) := by
        rw [twoStepUniform_def, uniformOrDirac_of_lt ha_pos, ← hsplit_a]
    _ = ENNReal.ofReal (w₁ / (N : ℝ)) • uniformMeasure a 1 +
          ENNReal.ofReal (w₁ * ((N : ℝ) - 1) * a / ((N : ℝ) * v)) • uniformMeasure 0 a +
          ENNReal.ofReal ((1 - w₁) * ((2 * μ' - a') / (1 - a'))) • uniformMeasure 0 a := by
        rw [← add_assoc, hsm_add (div_nonneg (by linarith) h1a.le)
          (div_nonneg (mul_nonneg (by linarith) ha_pos.le) h1a.le), hcoeff_a,
          ← hsm_add hnn1 (mul_nonneg h1w0 (div_nonneg (by linarith) (by linarith)))]; ac_rfl
    _ = ENNReal.ofReal w₁ • (ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure a 1 +
            ENNReal.ofReal (((N : ℝ) - 1) / (N : ℝ)) • uniformMeasure 0 v) +
          ENNReal.ofReal (1 - w₁) • (ENNReal.ofReal ((1 - 2 * μ') / (1 - a')) •
              uniformMeasure v a +
            ENNReal.ofReal ((2 * μ' - a') / (1 - a')) • uniformMeasure 0 a) := by
        rw [← hsplit_v]
        simp only [smul_add, smul_smul, ← ENNReal.ofReal_mul hw1_pos.le,
          ← ENNReal.ofReal_mul h1w0, mul_one_div]; ac_rfl

/-- **Complete mixability of two-step uniform mixtures**: for `3 ≤ N`, `0 ≤ a < 2 * μ`, and
`1 / N ≤ μ < 1 / 2`, the two-step mixture `twoStepUniform a μ` is `N`-completely mixable at `μ`. -/
theorem isCompletelyMixable_twoStepUniform {N : ℕ} {a μ : ℝ} (hN : 3 ≤ N) (ha0 : 0 ≤ a)
    (haμ : a < 2 * μ) (hμlo : 1 / (N : ℝ) ≤ μ) (hμhi : μ < 1 / 2) :
    IsCompletelyMixable N (twoStepUniform a μ) μ := by
  let s : ℝ := (N : ℝ) * μ
  by_cases hR1 : ((N : ℝ) - 1) * a ≤ s ∨ 1 ≤ 2 * s - (N : ℝ) * a
  · exact isCompletelyMixable_twoStepUniform_region1 hN ha0 haμ hμlo hμhi hR1
  · push Not at hR1
    obtain ⟨hsa, hw1_lt⟩ := hR1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hs1 : 1 ≤ s := by have := (div_le_iff₀ hNpos).mp hμlo; linarith
    have ha_pos : 0 < a := by nlinarith
    have ha1 : a < 1 := by linarith
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    let w₁ : ℝ := 2 * s - (N : ℝ) * a
    have hw1_pos : 0 < w₁ := by
      have : (N : ℝ) * a < 2 * s := by nlinarith
      linarith
    let v : ℝ := (2 * s - 1 - a) / ((N : ℝ) - 1)
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hv_eq : ((N : ℝ) - 1) * v = 2 * s - 1 - a := mul_div_cancel₀ _ hNm1.ne'
    have hv_pos : 0 < v := div_pos (by linarith) hNm1
    have hv_lt : v < a := by rw [div_lt_iff₀ hNm1]; linarith
    have hcastN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hmid1 : ((1 : ℝ) * ((a + 1) / 2) + ((N - 1 : ℕ) : ℝ) * ((0 + v) / 2)) /
        ((1 : ℝ) + ((N - 1 : ℕ) : ℝ)) = μ := by
      rw [hcastN1, show (1 : ℝ) + ((N : ℝ) - 1) = (N : ℝ) by ring]
      field_simp [hNpos.ne']; linarith [hv_eq]
    have ht1 : IsCompletelyMixable N
        (ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure a 1 +
          ENNReal.ofReal (((N : ℝ) - 1) / (N : ℝ)) • uniformMeasure 0 v) μ := by
      have h := isCompletelyMixable_twoTuple (m := 1) (k := N - 1) (by omega) ha1.le hv_pos.le
        (fun _ ↦ by rw [hcastN1]; simp only [Nat.cast_one, one_mul, sub_zero]; linarith [hv_eq])
        (fun _ ↦ by
          have : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N - 1 by omega)
          nlinarith [h1a])
      have h1N : 1 + (N - 1) = N := by omega
      rw [h1N, uniformOrDirac_of_lt ha1, uniformOrDirac_of_lt hv_pos] at h
      convert h using 1
      · simp only [Nat.cast_one, hcastN1, show (1 : ℝ) + ((N : ℝ) - 1) = (N : ℝ) by ring]
      · simpa only [Nat.cast_one] using hmid1.symm
    let a' : ℝ := (a - v) / a
    let s' : ℝ := (N : ℝ) - s / a
    let μ' : ℝ := s' / (N : ℝ)
    have ha'_pos : 0 < a' := div_pos (sub_pos.mpr hv_lt) ha_pos
    have ha'_lt1 : a' < 1 := (div_lt_one ha_pos).mpr (by linarith)
    have h1a' : 1 - a' = v / a := by dsimp only [a']; field_simp [ha_pos.ne']; ring
    have hs'_gt1 : 1 < s' := by
      have : s / a < (N : ℝ) - 1 := (div_lt_iff₀ ha_pos).mpr hsa
      linarith
    have hμ'_lo : 1 / (N : ℝ) ≤ μ' := div_le_div_of_nonneg_right hs'_gt1.le hNpos.le
    have hμ'_hi : μ' < 1 / 2 := by
      rw [div_lt_div_iff₀ hNpos two_pos]
      have h1 : (N : ℝ) * a < 2 * s := by nlinarith
      have h2 : (N : ℝ) < 2 * s / a := (lt_div_iff₀ ha_pos).mpr h1
      have h3 : 2 * (s / a) = 2 * s / a := by ring
      linarith
    have ha'_lt_2μ' : a' < 2 * μ' := by
      have hpos1 : 0 < (N : ℝ) * ((N : ℝ) - 2) * (((N : ℝ) - 1) * a - s) := by
        have : 0 < (N : ℝ) * ((N : ℝ) - 2) := by nlinarith
        exact mul_pos this (by linarith)
      have hpos2 : 0 ≤ ((N : ℝ) ^ 2 - 2) * (s - 1) := by
        have : 0 ≤ (N : ℝ) ^ 2 - 2 := by nlinarith
        exact mul_nonneg this (by linarith)
      have hkey : 0 < (N : ℝ) * ((N : ℝ) - 2) * a + 2 * s - (N : ℝ) := by nlinarith
      have hnum : (N : ℝ) * a' < 2 * s' := by
        have hlt : (N : ℝ) * (a - v) < 2 * ((N : ℝ) * a - s) := by
          have hid : ((N : ℝ) - 1) * (2 * ((N : ℝ) * a - s) - (N : ℝ) * (a - v)) =
              (N : ℝ) * ((N : ℝ) - 2) * a + 2 * s - (N : ℝ) := by nlinarith [hv_eq]
          nlinarith
        have h1 : (N : ℝ) * a' = (N : ℝ) * (a - v) / a := by ring
        have h2 : 2 * s' = 2 * ((N : ℝ) * a - s) / a := by
          dsimp only [s']; field_simp [ha_pos.ne']
        rw [h1, h2]; exact div_lt_div_of_pos_right hlt ha_pos
      have : μ' * (N : ℝ) = s' := div_mul_cancel₀ s' hNpos.ne'
      nlinarith
    have hR1' : ((N : ℝ) - 1) * a' ≤ (N : ℝ) * μ' := by
      have h1 : (N : ℝ) * μ' = s' := mul_div_cancel₀ s' hNpos.ne'
      have hdiff : ((N : ℝ) - 1) * a' - s' = (1 - s) / a := by
        dsimp only [a', s']; field_simp [ha_pos.ne']; linarith [hv_eq]
      have hle : (1 - s) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha_pos.le
      linarith
    have ht2_raw := (isCompletelyMixable_twoStepUniform_region1 hN ha'_pos.le ha'_lt_2μ' hμ'_lo
      hμ'_hi (Or.inl hR1')).affine (-a) a
    have hcenter2 : (-a) * μ' + a = μ := by
      simp only [μ', s']; field_simp [hNpos.ne', ha_pos.ne']; ring
    have hmap_u01 : (uniformMeasure 0 1).map (fun x : ℝ ↦ (-a) * x + a) = uniformMeasure 0 a := by
      simpa using map_uniformMeasure_neg_affine (d := a) zero_lt_one (neg_lt_zero.mpr ha_pos)
    have hmap_u0a' : (uniformMeasure 0 a').map (fun x : ℝ ↦ (-a) * x + a) =
        uniformMeasure v a := by
      have h := map_uniformMeasure_neg_affine (d := a) ha'_pos (neg_lt_zero.mpr ha_pos)
      have hv_id : (-a) * a' + a = v := by dsimp only [a']; field_simp [ha_pos.ne']; ring
      rw [hv_id, mul_zero, zero_add] at h; exact h
    have ht2_map : (twoStepUniform a' μ').map (fun x : ℝ ↦ (-a) * x + a) =
        ENNReal.ofReal ((1 - 2 * μ') / (1 - a')) • uniformMeasure v a +
          ENNReal.ofReal ((2 * μ' - a') / (1 - a')) • uniformMeasure 0 a := by
      have hm : Measurable (fun x : ℝ ↦ (-a) * x + a) := by fun_prop
      ext t ht
      rw [twoStepUniform_def, uniformOrDirac_of_lt ha'_pos, Measure.map_apply hm ht,
        add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
        ← hmap_u0a', ← hmap_u01, Measure.map_apply hm ht, Measure.map_apply hm ht]
    rw [hcenter2, ht2_map] at ht2_raw
    rw [region2_mix_eq hN ha_pos ha1 haμ hμhi rfl hw1_pos hw1_lt hv_pos hv_lt hv_eq rfl ha'_lt1
      ha'_lt_2μ' rfl]
    exact isCompletelyMixable_convex hw1_pos.le hw1_lt.le ht1 ht2_raw


end ProbabilityTheory

end
