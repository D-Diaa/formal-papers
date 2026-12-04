module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.IndividualWeight

import TauCeti.MeasureTheory.Integral.Average

/-!
# Self-Improvement and Openness of Multiple Muckenhoupt Weights

On finite-dimensional real normed spaces equipped with an additive Haar measure, this module
establishes the two fundamental self-improvement properties of Lerner–Ombrosi–Pérez–Torres–
Trujillo-González (LOPTT) multiple Muckenhoupt weights $A_{\vec{p}}(\mu)$:

1. **Power-raise self-improvement**
   (`MeasureTheory.IsMultipleMuckenhouptWeight.exists_rpow_isMultipleMuckenhouptWeight`):
   for $1 \le p_1, \dots, p_m < \infty$ and $\vec{w} \in A_{\vec{p}}(\mu)$, there exists
   $\varepsilon > 0$ such that $(w_1^{1+\varepsilon}, \dots, w_m^{1+\varepsilon}) \in
   A_{\vec{p}}(\mu)$.
2. **Openness / downward exponent dilation**
   (`MeasureTheory.IsMultipleMuckenhouptWeight.exists_div_isMultipleMuckenhouptWeight`):
   for $1 < p_1, \dots, p_m < \infty$ and $\vec{w} \in A_{\vec{p}}(\mu)$, there exists $s > 1$
   with $p_j / s > 1$ for all $j$ such that $\vec{w} \in A_{\vec{p}/s}(\mu)$.

## Main declarations

* `MeasureTheory.IsMultipleMuckenhouptWeight.exists_rpow_isMultipleMuckenhouptWeight`: power-raise
  self-improvement of $A_{\vec{p}}(\mu)$ ($1 \le p_j < \infty$).
* `MeasureTheory.IsMultipleMuckenhouptWeight.exists_div_isMultipleMuckenhouptWeight`: openness /
  downward exponent dilation of $A_{\vec{p}}(\mu)$ ($1 < p_j < \infty$).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma isMuckenhouptOne_rpow {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {u : X → ℝ≥0∞} (hu : IsMuckenhouptOne μ u) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) : IsMuckenhouptOne μ (fun x ↦ u x ^ θ) := by
  obtain ⟨hm, hpos, C, hC⟩ := isMuckenhouptOne_iff.mp hu
  have hinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr hθ1
  refine isMuckenhouptOne_iff.mpr ⟨hm.pow_const θ, ?_, C ^ θ, ?_⟩
  · filter_upwards [hpos] with x ⟨hx0, hxt⟩
    exact ⟨ENNReal.rpow_pos hx0 hxt.ne, ENNReal.rpow_lt_top_of_nonneg hθ0.le hxt.ne⟩
  · rw [isMuckenhouptOneWith_iff] at hC ⊢
    filter_upwards [hC] with x hx
    have hM : TauCeti.uncenteredMaximalFunction μ (fun z ↦ u z ^ θ) x ≤
        TauCeti.uncenteredMaximalFunction μ u x ^ θ := by
      refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
      have hjensen : (⨍⁻ z in ball y r, u z ^ θ ∂μ) ^ θ⁻¹ ≤
          ⨍⁻ z in ball y r, u z ∂μ :=
        (TauCeti.rpow_laverage_le_laverage_rpow hinv).trans_eq <|
          laverage_congr (.of_forall fun z ↦ by
            dsimp; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one])
      have hle : (⨍⁻ z in ball y r, u z ^ θ ∂μ) ^ θ⁻¹ ≤
          TauCeti.uncenteredMaximalFunction μ u x :=
        hjensen.trans (by simpa only [eNorm_eq_self] using
          TauCeti.setLAverage_le_uncenteredMaximalFunction μ u hxy)
      simpa only [eNorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ hθ0.ne', ENNReal.rpow_one]
        using ENNReal.rpow_le_rpow hle hθ0.le
    calc TauCeti.uncenteredMaximalFunction μ (fun z ↦ u z ^ θ) x
      _ ≤ TauCeti.uncenteredMaximalFunction μ u x ^ θ := hM
      _ ≤ ((C : ℝ≥0∞) * u x) ^ θ := ENNReal.rpow_le_rpow hx hθ0.le
      _ = ((C ^ θ : ℝ≥0) : ℝ≥0∞) * u x ^ θ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.coe_rpow_of_nonneg _ hθ0.le]

end Helpers

section SelfImprovement

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Power-raise self-improvement of multiple Muckenhoupt weights**: for $m \ge 1$,
$1 \le p_1, \dots, p_m < \infty$, and $\vec{w} \in A_{\vec{p}}(\mu)$ on a finite-dimensional real
normed space equipped with an additive Haar measure, there exists $\varepsilon > 0$ such that
$(w_1^{1 + \varepsilon}, \dots, w_m^{1 + \varepsilon}) \in A_{\vec{p}}(\mu)$. -/
theorem IsMultipleMuckenhouptWeight.exists_rpow_isMultipleMuckenhouptWeight [NeZero m]
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) {w : Fin m → E → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ p w) :
    ∃ ε : ℝ, 0 < ε ∧ IsMultipleMuckenhouptWeight μ p (fun j x ↦ w j x ^ (1 + ε)) := by
  obtain ⟨hv, hcomp⟩ := (isMultipleMuckenhouptWeight_iff_individual hp).mp hw
  have hε₀ : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      IsMultipleMuckenhouptProductWeight μ p (fun j x ↦ w j x ^ (1 + ε₀)) := by
    rw [isMultipleMuckenhouptProductWeight_def] at hv
    split_ifs at hv with hmP
    · obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hv.exists_rpow_isMuckenhouptWeight hmP
      refine ⟨ε₀, hε₀_pos, (isMultipleMuckenhouptProductWeight_of_one_lt μ hmP _).mpr ?_⟩
      rwa [show (fun x ↦ multipleWeightProduct p w x ^ (1 + ε₀)) =
          multipleWeightProduct p (fun j x ↦ w j x ^ (1 + ε₀)) from
        funext fun x ↦ (multipleWeightProduct_rpow _ _ (by linarith) x).symm] at hε₀
    · obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hv.exists_rpow_isMuckenhouptOne
      refine ⟨ε₀, hε₀_pos,
        (isMultipleMuckenhouptProductWeight_of_le_one μ (not_lt.mp hmP) _).mpr ?_⟩
      rwa [show (fun x ↦ multipleWeightProduct p w x ^ (1 + ε₀)) =
          multipleWeightProduct p (fun j x ↦ w j x ^ (1 + ε₀)) from
        funext fun x ↦ (multipleWeightProduct_rpow _ _ (by linarith) x).symm] at hε₀
  obtain ⟨ε₀, hε₀_pos, hε₀_prod⟩ := hε₀
  have hεj : ∀ j : Fin m, ∃ εj : ℝ, 0 < εj ∧
      IsMultipleMuckenhouptComponent μ m (p j) (fun x ↦ w j x ^ (1 + εj)) := fun j ↦ by
    have hj := hcomp j
    rw [isMultipleMuckenhouptComponent_def] at hj
    split_ifs at hj with hpj
    · have hmq : 1 < (m : ℝ) * (p j / (p j - 1)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
        have hq1 : 1 < p j / (p j - 1) := (one_lt_div (sub_pos.mpr hpj)).mpr (by linarith)
        nlinarith
      obtain ⟨εj, hεj_pos, hεj⟩ := hj.exists_rpow_isMuckenhouptWeight hmq
      refine ⟨εj, hεj_pos, (isMultipleMuckenhouptComponent_of_one_lt μ m hpj _).mpr ?_⟩
      have heq : (fun x ↦ (w j x ^ (-(1 / (p j - 1)))) ^ (1 + εj)) =
          fun x ↦ (w j x ^ (1 + εj)) ^ (-(1 / (p j - 1))) :=
        funext fun x ↦ by rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
      rwa [← heq]
    · obtain ⟨εj, hεj_pos, hεj⟩ := hj.exists_rpow_isMuckenhouptOne
      refine ⟨εj, hεj_pos, ?_⟩
      rw [isMultipleMuckenhouptComponent_def, ite_eq_right_iff.mpr fun h ↦ (hpj h).elim]
      have heq : (fun x ↦ (w j x ^ (1 / (m : ℝ))) ^ (1 + εj)) =
          fun x ↦ (w j x ^ (1 + εj)) ^ (1 / (m : ℝ)) :=
        funext fun x ↦ by rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
      rwa [← heq]
  choose εj hεj_pos hεj_comp using hεj
  let ε : ℝ := min ε₀ (Finset.univ.inf' Finset.univ_nonempty εj)
  have hε_pos : 0 < ε :=
    lt_min hε₀_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hεj_pos j)
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_lej : ∀ j : Fin m, ε ≤ εj j := fun j ↦
    (min_le_right _ _).trans (Finset.inf'_le εj (Finset.mem_univ j))
  refine ⟨ε, hε_pos, (isMultipleMuckenhouptWeight_iff_individual hp).mpr ⟨?_, fun j ↦ ?_⟩⟩
  · let θ₀ : ℝ := (1 + ε) / (1 + ε₀)
    have hθ₀_pos : 0 < θ₀ := div_pos (by linarith) (by linarith)
    have hθ₀_le : θ₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hpow : multipleWeightProduct p (fun j x ↦ w j x ^ (1 + ε)) =
        fun x ↦ multipleWeightProduct p (fun j y ↦ w j y ^ (1 + ε₀)) x ^ θ₀ := by
      ext x
      rw [multipleWeightProduct_rpow _ _ (by linarith),
        multipleWeightProduct_rpow _ _ (by linarith), ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ (by linarith : (1 : ℝ) + ε₀ ≠ 0)]
    rw [isMultipleMuckenhouptProductWeight_def] at hε₀_prod ⊢
    split_ifs at hε₀_prod ⊢ with hmP
    · rw [hpow]; exact hε₀_prod.rpow hmP hθ₀_pos.le hθ₀_le
    · rw [hpow]; exact isMuckenhouptOne_rpow hε₀_prod hθ₀_pos hθ₀_le
  · let θ : ℝ := (1 + ε) / (1 + εj j)
    have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith [hεj_pos j])
    have hθ_le : θ ≤ 1 := (div_le_one (by linarith [hεj_pos j])).mpr (by linarith [hε_lej j])
    have hj := hεj_comp j
    rw [isMultipleMuckenhouptComponent_def] at hj ⊢
    split_ifs at hj ⊢ with hpj
    · have hmq : 1 < (m : ℝ) * (p j / (p j - 1)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
        have hq1 : 1 < p j / (p j - 1) := (one_lt_div (sub_pos.mpr hpj)).mpr (by linarith)
        nlinarith
      have hpow : (fun x ↦ (w j x ^ (1 + ε)) ^ (-(1 / (p j - 1)))) =
          fun x ↦ ((w j x ^ (1 + εj j)) ^ (-(1 / (p j - 1)))) ^ θ := by
        ext x
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1; dsimp [θ]; field_simp [(by linarith [hεj_pos j] : (1 : ℝ) + εj j ≠ 0)]
      rw [hpow]; exact hj.rpow hmq hθ_pos.le hθ_le
    · have hpow : (fun x ↦ (w j x ^ (1 + ε)) ^ (1 / (m : ℝ))) =
          fun x ↦ ((w j x ^ (1 + εj j)) ^ (1 / (m : ℝ))) ^ θ := by
        ext x
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1; dsimp [θ]; field_simp [(by linarith [hεj_pos j] : (1 : ℝ) + εj j ≠ 0)]
      rw [hpow]; exact isMuckenhouptOne_rpow hj hθ_pos hθ_le

/-- **Openness / downward exponent dilation of multiple Muckenhoupt weights**: for $m \ge 1$,
$1 < p_1, \dots, p_m < \infty$, and $\vec{w} \in A_{\vec{p}}(\mu)$ on a finite-dimensional real
normed space equipped with an additive Haar measure, there exists $s > 1$ with $1 < p_j / s$ for
every $j$ such that $\vec{w} \in A_{\vec{p} / s}(\mu)$. -/
theorem IsMultipleMuckenhouptWeight.exists_div_isMultipleMuckenhouptWeight [NeZero m]
    {p : Fin m → ℝ} (hp : ∀ j, 1 < p j) {w : Fin m → E → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ p w) :
    ∃ s : ℝ, 1 < s ∧ (∀ j, 1 < p j / s) ∧
      IsMultipleMuckenhouptWeight μ (fun j ↦ p j / s) w := by
  have hp1 : ∀ j, 1 ≤ p j := fun j ↦ (hp j).le
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans (hp j)
  set P : ℝ := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  let σ : Fin m → E → ℝ≥0∞ := fun j x ↦ w j x ^ (-(1 / (p j - 1)))
  have hRH_ex : ∀ j : Fin m, ∃ (τ : ℝ) (C : ℝ≥0), 1 < τ ∧ 0 < C ∧
      IsReverseHolderWith μ τ C (σ j) := fun j ↦ by
    have hmq : 1 < (m : ℝ) * (p j / (p j - 1)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
      have hq1 : 1 < p j / (p j - 1) := (one_lt_div (sub_pos.mpr (hp j))).mpr (by linarith)
      nlinarith
    exact exists_reverseHolder_of_isMuckenhouptWeight hmq (hw.dual_isMuckenhouptWeight hp1 (hp j))
  choose τ C hτ_gt hC_pos hRH_τ using hRH_ex
  let u : Fin m → ℝ := fun j ↦ (τ j * p j) / (p j - 1 + τ j)
  have hu_gt : ∀ j, 1 < u j := fun j ↦ by
    have hden : 0 < p j - 1 + τ j := by linarith [hp j, hτ_gt j]
    exact (one_lt_div hden).mpr (by nlinarith [hp j, hτ_gt j])
  have hu_lt : ∀ j, u j < p j := fun j ↦ by
    have hden : 0 < p j - 1 + τ j := by linarith [hp j, hτ_gt j]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [hp j])
  let s : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  have hs_gt : 1 < s := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hu_gt j
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hs_le_u : ∀ j, s ≤ u j := fun j ↦ Finset.inf'_le u (Finset.mem_univ j)
  have hs_lt_p : ∀ j, s < p j := fun j ↦ (hs_le_u j).trans_lt (hu_lt j)
  have hq_gt : ∀ j, 1 < p j / s := fun j ↦ (one_lt_div hs_pos).mpr (hs_lt_p j)
  refine ⟨s, hs_gt, hq_gt, hw.1, hw.2.1, ?_⟩
  have hPs : multipleWeightExp (fun j ↦ p j / s) = P / s := by
    have hfun : (fun j ↦ p j / s) = fun j ↦ s⁻¹ * p j := funext fun j ↦ by ring
    rw [hfun, multipleWeightExp_const_mul, ← hP_def, inv_mul_eq_div]
  have hv_eq : multipleWeightProduct (fun j ↦ p j / s) w = multipleWeightProduct p w := by
    have hfun : (fun j ↦ p j / s) = fun j ↦ s⁻¹ * p j := funext fun j ↦ by ring
    rw [hfun, multipleWeightProduct_const_mul_exp (inv_ne_zero hs_pos.ne')]
  let e : Fin m → ℝ := fun j ↦ P * (p j - 1) / p j
  have he_pos : ∀ j, 0 < e j := fun j ↦ by
    have : 0 < p j - 1 := sub_pos.mpr (hp j); have := hp_pos j; positivity
  let K : ℝ≥0∞ := ∏ j : Fin m, (C j : ℝ≥0∞) ^ e j
  have hK_lt : K < ∞ :=
    ENNReal.prod_lt_top fun j _ ↦ ENNReal.rpow_lt_top_of_nonneg (he_pos j).le ENNReal.coe_ne_top
  refine (multipleMuckenhouptConst_le_iff.mpr fun x R hR ↦ ?_).trans_lt
    (ENNReal.mul_lt_top hK_lt hw.2.2)
  have hfac_le : ∀ j : Fin m,
      multipleMuckenhouptFactor μ (P / s) (p j / s) (w j) (ball x R) ≤
        (C j : ℝ≥0∞) ^ e j * multipleMuckenhouptFactor μ P (p j) (w j) (ball x R) := fun j ↦ by
    have hpj1 : 0 < p j - 1 := sub_pos.mpr (hp j)
    have hps : 0 < p j - s := sub_pos.mpr (hs_lt_p j)
    have hqs1 : 0 < p j / s - 1 := sub_pos.mpr (hq_gt j)
    let r : ℝ := s * (p j - 1) / (p j - s)
    have hr_gt : 1 < r := (one_lt_div hps).mpr (by nlinarith [hp j, hs_gt])
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    have hr_le : r ≤ τ j := by
      have hden : 0 < p j - 1 + τ j := by linarith [hp j, hτ_gt j]
      have hsu : s * (p j - 1 + τ j) ≤ τ j * p j := (le_div_iff₀ hden).mp (hs_le_u j)
      exact (div_le_iff₀ hps).mpr (by nlinarith)
    have hRH_r := (hRH_τ j).anti_exponent hr_pos hr_le x hR
    have hsig_eq : (fun y ↦ w j y ^ (-(1 / (p j / s - 1)))) = fun y ↦ σ j y ^ r := by
      ext y; dsimp [σ]; rw [← ENNReal.rpow_mul]; congr 1
      dsimp [r]; field_simp [hpj1.ne', hps.ne', hqs1.ne', hs_pos.ne']
    have hexp_eq : (P / s) * (p j / s - 1) / (p j / s) = (1 / r) * e j := by
      dsimp [r, e]; field_simp [hpj1.ne', hps.ne', hs_pos.ne', (hp_pos j).ne']
    rw [multipleMuckenhouptFactor_of_one_lt _ _ (hq_gt j),
      multipleMuckenhouptFactor_of_one_lt _ _ (hp j), hsig_eq, hexp_eq, ENNReal.rpow_mul]
    exact (ENNReal.rpow_le_rpow hRH_r (he_pos j).le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (he_pos j).le)
  rw [hPs, hv_eq]
  calc (⨍⁻ y in ball x R, multipleWeightProduct p w y ∂μ) *
        ∏ j : Fin m, multipleMuckenhouptFactor μ (P / s) (p j / s) (w j) (ball x R)
    _ ≤ (⨍⁻ y in ball x R, multipleWeightProduct p w y ∂μ) *
          ∏ j : Fin m,
            ((C j : ℝ≥0∞) ^ e j * multipleMuckenhouptFactor μ P (p j) (w j) (ball x R)) :=
        mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hfac_le j) _
    _ = K * ((⨍⁻ y in ball x R, multipleWeightProduct p w y ∂μ) *
          ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball x R)) := by
        rw [Finset.prod_mul_distrib]; dsimp only [K]; ring
    _ ≤ K * multipleMuckenhouptConst μ p w :=
        mul_le_mul_right (mul_prod_multipleMuckenhouptFactor_le μ p w x hR) K

end SelfImprovement

end MeasureTheory

end
