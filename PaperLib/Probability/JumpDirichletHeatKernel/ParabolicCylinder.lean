module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelScale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scale-Adapted Parabolic Cylinders and Integration Helpers

Defines `HarnackParams` and the nested backward and forward parabolic cylinders
`harnackCylinderMinus` and `harnackCylinderPlus` adapted to arbitrary parabolic Harnack
parameters $(\delta, \theta_1, \theta_2, \theta_3, \theta_4)$ at natural jump time scale
$\tau = \Phi_{\beta, \alpha}(R)$, together with scale comparison lemmas, volume and doubling
bounds, continuity-to-subbox lifting, and cylinder integrability helpers shared across the
De Giorgi, Moser, weighted Poincaré, and parabolic Harnack modules.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Scale Comparison Lemmas -/

section ScaleComparison

lemma stableLikeScale_le_of_le (β : ℝ≥0∞) {α s r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hs : 0 < s) (hsr : s ≤ r) :
    stableLikeScale β α s ≤ stableLikeScale β α r := by
  have hr : 0 < r := hs.trans_le hsr
  have hdiv : 0 < s / r := div_pos hs hr
  have hle1 : s / r ≤ 1 := (div_le_one hr).mpr hsr
  have h1 := jphScale_mul_le β hα₀ hα₂ hdiv hr
  rw [div_mul_cancel₀ s hr.ne'] at h1
  have hmax : max ((s / r) ^ α) ((s / r) ^ (2 : ℝ)) ≤ 1 :=
    max_le (Real.rpow_le_one hdiv.le hle1 hα₀.le) (Real.rpow_le_one hdiv.le hle1 (by norm_num))
  exact h1.trans (mul_le_of_le_one_left (stableLikeScale_pos β α hr).le hmax)

lemma inv_stableLikeScale_le_of_le (β : ℝ≥0∞) {α s r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hs : 0 < s) (hsr : s ≤ r) :
    (stableLikeScale β α s)⁻¹ ≤ (r / s) ^ 2 * (stableLikeScale β α r)⁻¹ := by
  have hr : 0 < r := hs.trans_le hsr
  have hdiv : 0 < s / r := div_pos hs hr
  have hle1 : s / r ≤ 1 := (div_le_one hr).mpr hsr
  have hlow := le_jphScale_mul β hα₀ hα₂ hdiv hr
  rw [div_mul_cancel₀ s hr.ne'] at hlow
  have hmin : min ((s / r) ^ α) ((s / r) ^ (2 : ℝ)) = (s / r) ^ (2 : ℝ) :=
    min_eq_right (Real.rpow_le_rpow_of_exponent_ge hdiv hle1 hα₂.le)
  rw [hmin, Real.rpow_two] at hlow
  have hpos_l : 0 < (s / r) ^ 2 * stableLikeScale β α r :=
    mul_pos (sq_pos_of_pos hdiv) (stableLikeScale_pos β α hr)
  have hinv := inv_anti₀ hpos_l hlow
  rw [mul_inv, ← inv_pow, inv_div] at hinv
  exact hinv

end ScaleComparison

/-! ### 2. Parabolic Harnack Geometry Parameters and Nested Cylinders -/

section HarnackGeometry

/-- Admissible dimensionless parameters $(\delta, \theta_1, \theta_2, \theta_3, \theta_4)$ for
the scale-adapted ball parabolic Harnack inequality. -/
structure HarnackParams where
  /-- Spatial inner ball radius ratio $\delta \in (0, 1)$. -/
  δ : ℝ
  /-- Lower time coefficient $\theta_1 > 0$ of the past cylinder $Q_-$. -/
  θ₁ : ℝ
  /-- Upper time coefficient $\theta_2 \ge \theta_1$ of the past cylinder $Q_-$. -/
  θ₂ : ℝ
  /-- Lower time coefficient $\theta_3 > \theta_2$ of the future cylinder $Q_+$. -/
  θ₃ : ℝ
  /-- Upper time coefficient $\theta_4 \ge \theta_3$ of the future cylinder $Q_+$. -/
  θ₄ : ℝ
  hδ₀ : 0 < δ
  hδ₁ : δ < 1
  hθ₁ : 0 < θ₁
  hθ₁₂ : θ₁ ≤ θ₂
  hθ₂₃ : θ₂ < θ₃
  hθ₃₄ : θ₃ ≤ θ₄

namespace HarnackParams

/-- Dimensionless time buffer separating the past and future cylinders and keeping $a_-(1) > 0$. -/
noncomputable def γt (gp : HarnackParams) : ℝ := min (gp.θ₁ / 4) ((gp.θ₃ - gp.θ₂) / 4)

/-- Outer spatial radius fraction $\frac{1 + \delta}{2} \in (\delta, 1)$. -/
noncomputable def rHi (gp : HarnackParams) : ℝ := (1 + gp.δ) / 2

/-- Linearly interpolated spatial radius fraction $s \mapsto \delta + (s - \frac{1}{2})(1 - \delta)$
mapping $1/2 \mapsto \delta$ and $1 \mapsto \frac{1+\delta}{2}$. -/
noncomputable def rad (gp : HarnackParams) (s : ℝ) : ℝ := gp.δ + (s - 1 / 2) * (1 - gp.δ)

/-- Lower time coefficient of the nested backward cylinder $Q_-(s)$. -/
noncomputable def aMinus (gp : HarnackParams) (s : ℝ) : ℝ := gp.θ₁ - 2 * s * gp.γt

/-- Upper time coefficient of the nested backward cylinder $Q_-(s)$. -/
noncomputable def bMinus (gp : HarnackParams) (s : ℝ) : ℝ := gp.θ₂ + 2 * s * gp.γt

/-- Lower time coefficient of the nested forward cylinder $Q_+(s)$. -/
noncomputable def aPlus (gp : HarnackParams) (s : ℝ) : ℝ := gp.θ₃ - 2 * s * gp.γt

/-- Upper time coefficient of the nested forward cylinder $Q_+(s)$. -/
noncomputable def bPlus (gp : HarnackParams) : ℝ := gp.θ₄ + gp.γt

/-- Separating midpoint time coefficient $\frac{\theta_2 + \theta_3}{2}$. -/
noncomputable def tMid (gp : HarnackParams) : ℝ := (gp.θ₂ + gp.θ₃) / 2

/-- Uniform cylinder volume doubling factor between $s = 1$ and $s = 1/2$. -/
noncomputable def volDoubling (gp : HarnackParams) (d : ℕ) : ℝ := 2 * (gp.rHi / gp.δ) ^ d

/-- Lower volume ratio between $Q_\pm(s)$ ($s \ge 1/2$) and $\tau |B(r_{\mathrm{hi}} R)|$. -/
noncomputable def cVolLo (gp : HarnackParams) (d : ℕ) : ℝ :=
  2 * gp.γt * (gp.δ / gp.rHi) ^ d

lemma γt_pos (gp : HarnackParams) : 0 < gp.γt :=
  lt_min (by linarith [gp.hθ₁]) (by linarith [gp.hθ₂₃])

lemma γt_le_θ₁ (gp : HarnackParams) : gp.γt ≤ gp.θ₁ / 4 := min_le_left _ _

lemma γt_le_gap (gp : HarnackParams) : gp.γt ≤ (gp.θ₃ - gp.θ₂) / 4 := min_le_right _ _

lemma rHi_def (gp : HarnackParams) : gp.rHi = (1 + gp.δ) / 2 := rfl

lemma δ_lt_rHi (gp : HarnackParams) : gp.δ < gp.rHi := by
  dsimp only [rHi]; linarith [gp.hδ₁]

lemma rHi_lt_one (gp : HarnackParams) : gp.rHi < 1 := by
  dsimp only [rHi]; linarith [gp.hδ₁]

lemma rHi_pos (gp : HarnackParams) : 0 < gp.rHi := gp.hδ₀.trans gp.δ_lt_rHi

lemma one_le_rHi_div_δ (gp : HarnackParams) : 1 ≤ gp.rHi / gp.δ :=
  (one_le_div gp.hδ₀).mpr gp.δ_lt_rHi.le

lemma rad_half (gp : HarnackParams) : gp.rad (1 / 2) = gp.δ := by dsimp only [rad]; ring

@[simp]
lemma rad_one (gp : HarnackParams) : gp.rad 1 = gp.rHi := by dsimp only [rad, rHi]; ring

lemma rad_sub (gp : HarnackParams) (s s' : ℝ) :
    gp.rad s' - gp.rad s = (1 - gp.δ) * (s' - s) := by dsimp only [rad]; ring

lemma rad_mono (gp : HarnackParams) {s s' : ℝ} (hss' : s ≤ s') : gp.rad s ≤ gp.rad s' := by
  have h : 0 ≤ (1 - gp.δ) * (s' - s) := mul_nonneg (by linarith [gp.hδ₁]) (sub_nonneg.mpr hss')
  linarith [gp.rad_sub s s']

lemma rad_strictMono (gp : HarnackParams) {s s' : ℝ} (hss' : s < s') : gp.rad s < gp.rad s' := by
  have h : 0 < (1 - gp.δ) * (s' - s) := mul_pos (by linarith [gp.hδ₁]) (sub_pos.mpr hss')
  linarith [gp.rad_sub s s']

lemma rad_ge_δ (gp : HarnackParams) {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) : gp.δ ≤ gp.rad s := by
  rw [← gp.rad_half]; exact gp.rad_mono hs

lemma rad_le_rHi (gp : HarnackParams) {s : ℝ} (hs : s ≤ 1) : gp.rad s ≤ gp.rHi := by
  rw [← gp.rad_one]; exact gp.rad_mono hs

lemma rad_pos (gp : HarnackParams) {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) : 0 < gp.rad s :=
  gp.hδ₀.trans_le (gp.rad_ge_δ hs)

lemma rad_lt_one (gp : HarnackParams) {s : ℝ} (hs : s ≤ 1) : gp.rad s < 1 :=
  (gp.rad_le_rHi hs).trans_lt gp.rHi_lt_one

lemma aMinus_one_pos (gp : HarnackParams) : 0 < gp.aMinus 1 := by
  dsimp only [aMinus]; linarith [gp.hθ₁, gp.γt_le_θ₁]

lemma aMinus_sub (gp : HarnackParams) (s s' : ℝ) :
    gp.aMinus s - gp.aMinus s' = 2 * gp.γt * (s' - s) := by dsimp only [aMinus]; ring

lemma aMinus_antitone (gp : HarnackParams) {s s' : ℝ} (hss' : s ≤ s') :
    gp.aMinus s' ≤ gp.aMinus s := by
  have h : 0 ≤ 2 * gp.γt * (s' - s) := mul_nonneg (by linarith [gp.γt_pos]) (sub_nonneg.mpr hss')
  linarith [gp.aMinus_sub s s']

lemma aMinus_pos (gp : HarnackParams) {s : ℝ} (hs : s ≤ 1) : 0 < gp.aMinus s :=
  gp.aMinus_one_pos.trans_le (gp.aMinus_antitone hs)

lemma bMinus_sub (gp : HarnackParams) (s s' : ℝ) :
    gp.bMinus s' - gp.bMinus s = 2 * gp.γt * (s' - s) := by dsimp only [bMinus]; ring

lemma bMinus_mono (gp : HarnackParams) {s s' : ℝ} (hss' : s ≤ s') :
    gp.bMinus s ≤ gp.bMinus s' := by
  have h : 0 ≤ 2 * gp.γt * (s' - s) := mul_nonneg (by linarith [gp.γt_pos]) (sub_nonneg.mpr hss')
  linarith [gp.bMinus_sub s s']

lemma bMinus_one_le_tMid (gp : HarnackParams) : gp.bMinus 1 ≤ gp.tMid := by
  dsimp only [bMinus, tMid]; linarith [gp.γt_le_gap]

lemma tMid_le_aPlus_one (gp : HarnackParams) : gp.tMid ≤ gp.aPlus 1 := by
  dsimp only [aPlus, tMid]; linarith [gp.γt_le_gap]

lemma aPlus_sub (gp : HarnackParams) (s s' : ℝ) :
    gp.aPlus s - gp.aPlus s' = 2 * gp.γt * (s' - s) := by dsimp only [aPlus]; ring

lemma aPlus_antitone (gp : HarnackParams) {s s' : ℝ} (hss' : s ≤ s') :
    gp.aPlus s' ≤ gp.aPlus s := by
  have h : 0 ≤ 2 * gp.γt * (s' - s) := mul_nonneg (by linarith [gp.γt_pos]) (sub_nonneg.mpr hss')
  linarith [gp.aPlus_sub s s']

lemma aPlus_pos (gp : HarnackParams) {s : ℝ} (hs : s ≤ 1) : 0 < gp.aPlus s := by
  have h1 : 0 < gp.tMid := by dsimp only [tMid]; linarith [gp.hθ₁, gp.hθ₁₂, gp.hθ₂₃]
  exact h1.trans_le (gp.tMid_le_aPlus_one.trans (gp.aPlus_antitone hs))

lemma bPlus_pos (gp : HarnackParams) : 0 < gp.bPlus := by
  dsimp only [bPlus]; linarith [gp.hθ₁, gp.hθ₁₂, gp.hθ₂₃, gp.hθ₃₄, gp.γt_pos]

lemma bMinus_sub_aMinus_ge (gp : HarnackParams) {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) :
    2 * gp.γt ≤ gp.bMinus s - gp.aMinus s := by
  dsimp only [bMinus, aMinus]
  have h1 : 2 * gp.γt ≤ 4 * s * gp.γt := by nlinarith [gp.γt_pos, hs]
  linarith [gp.hθ₁₂]

lemma bMinus_sub_aMinus_le (gp : HarnackParams) {s : ℝ} (hs : s ≤ 1) :
    gp.bMinus s - gp.aMinus s ≤ gp.bPlus := by
  dsimp only [bMinus, aMinus, bPlus]
  have h1 : 4 * s * gp.γt ≤ 4 * gp.γt := by nlinarith [gp.γt_pos, hs]
  linarith [gp.hθ₁, gp.hθ₁₂, gp.hθ₂₃, gp.hθ₃₄, gp.γt_le_θ₁, gp.γt_pos]

lemma bPlus_sub_aPlus_ge (gp : HarnackParams) {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) :
    2 * gp.γt ≤ gp.bPlus - gp.aPlus s := by
  dsimp only [bPlus, aPlus]
  have h1 : gp.γt ≤ 2 * s * gp.γt := by nlinarith [gp.γt_pos, hs]
  linarith [gp.hθ₃₄]

lemma bPlus_sub_aPlus_le (gp : HarnackParams) {s : ℝ} (hs : s ≤ 1) :
    gp.bPlus - gp.aPlus s ≤ gp.bPlus := by
  linarith [gp.aPlus_pos hs]

lemma bMinus_sub_aMinus_one_le (gp : HarnackParams) :
    gp.bMinus 1 - gp.aMinus 1 ≤ 2 * (gp.bMinus (1 / 2) - gp.aMinus (1 / 2)) := by
  dsimp only [bMinus, aMinus]; linarith [gp.hθ₁₂]

lemma bPlus_sub_aPlus_one_le (gp : HarnackParams) :
    gp.bPlus - gp.aPlus 1 ≤ 2 * (gp.bPlus - gp.aPlus (1 / 2)) := by
  dsimp only [bPlus, aPlus]; linarith [gp.hθ₃₄, gp.γt_pos]

lemma one_le_volDoubling (gp : HarnackParams) (d : ℕ) : 1 ≤ gp.volDoubling d := by
  dsimp only [volDoubling]
  have h1 : (1 : ℝ) ≤ (gp.rHi / gp.δ) ^ d := one_le_pow₀ gp.one_le_rHi_div_δ
  linarith

lemma cVolLo_pos (gp : HarnackParams) (d : ℕ) : 0 < gp.cVolLo d := by
  dsimp only [cVolLo]
  exact mul_pos (mul_pos zero_lt_two gp.γt_pos) (pow_pos (div_pos gp.hδ₀ gp.rHi_pos) d)

end HarnackParams

/-- Nested backward parabolic cylinder $Q_-(s) = [a_-(s)\tau, b_-(s)\tau] \times
B(x_0, \rho(s) R)$, where $\tau = \Phi_{\beta, \alpha}(R)$. -/
noncomputable def harnackCylinderMinus {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Icc (gp.aMinus s * stableLikeScale β α R) (gp.bMinus s * stableLikeScale β α R) ×ˢ
    Metric.ball x₀ (gp.rad s * R)

lemma harnackCylinderMinus_def {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    harnackCylinderMinus gp β α x₀ R s =
      Icc (gp.aMinus s * stableLikeScale β α R) (gp.bMinus s * stableLikeScale β α R) ×ˢ
        Metric.ball x₀ (gp.rad s * R) := rfl

/-- Nested forward parabolic cylinder $Q_+(s) = [a_+(s)\tau, b_+\tau] \times
B(x_0, \rho(s) R)$, where $\tau = \Phi_{\beta, \alpha}(R)$. -/
noncomputable def harnackCylinderPlus {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Icc (gp.aPlus s * stableLikeScale β α R) (gp.bPlus * stableLikeScale β α R) ×ˢ
    Metric.ball x₀ (gp.rad s * R)

lemma harnackCylinderPlus_def {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    harnackCylinderPlus gp β α x₀ R s =
      Icc (gp.aPlus s * stableLikeScale β α R) (gp.bPlus * stableLikeScale β α R) ×ˢ
        Metric.ball x₀ (gp.rad s * R) := rfl

lemma harnackCylinderMinus_measurableSet {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    MeasurableSet (harnackCylinderMinus gp β α x₀ R s) :=
  measurableSet_Icc.prod Metric.isOpen_ball.measurableSet

lemma harnackCylinderPlus_measurableSet {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    MeasurableSet (harnackCylinderPlus gp β α x₀ R s) :=
  measurableSet_Icc.prod Metric.isOpen_ball.measurableSet

lemma harnackCylinderMinus_mono {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s s' : ℝ} (hR : 0 < R) (hss' : s ≤ s') :
    harnackCylinderMinus gp β α x₀ R s ⊆ harnackCylinderMinus gp β α x₀ R s' := by
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  exact Set.prod_mono
    (Icc_subset_Icc (mul_le_mul_of_nonneg_right (gp.aMinus_antitone hss') hτ.le)
      (mul_le_mul_of_nonneg_right (gp.bMinus_mono hss') hτ.le))
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (gp.rad_mono hss') hR.le))

lemma harnackCylinderPlus_mono {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s s' : ℝ} (hR : 0 < R) (hss' : s ≤ s') :
    harnackCylinderPlus gp β α x₀ R s ⊆ harnackCylinderPlus gp β α x₀ R s' := by
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  exact Set.prod_mono
    (Icc_subset_Icc (mul_le_mul_of_nonneg_right (gp.aPlus_antitone hss') hτ.le) le_rfl)
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (gp.rad_mono hss') hR.le))

lemma targetMinus_subset_harnackCylinderMinus_half {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    Icc (gp.θ₁ * stableLikeScale β α R) (gp.θ₂ * stableLikeScale β α R) ×ˢ
        Metric.ball x₀ (gp.δ * R) ⊆
      harnackCylinderMinus gp β α x₀ R (1 / 2) := by
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  rw [harnackCylinderMinus, gp.rad_half]
  refine Set.prod_mono (Icc_subset_Icc ?_ ?_) Subset.rfl
  · refine mul_le_mul_of_nonneg_right ?_ hτ.le
    dsimp only [HarnackParams.aMinus]; linarith [gp.γt_pos]
  · refine mul_le_mul_of_nonneg_right ?_ hτ.le
    dsimp only [HarnackParams.bMinus]; linarith [gp.γt_pos]

lemma targetPlus_subset_harnackCylinderPlus_half {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    Icc (gp.θ₃ * stableLikeScale β α R) (gp.θ₄ * stableLikeScale β α R) ×ˢ
        Metric.ball x₀ (gp.δ * R) ⊆
      harnackCylinderPlus gp β α x₀ R (1 / 2) := by
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  rw [harnackCylinderPlus, gp.rad_half]
  refine Set.prod_mono (Icc_subset_Icc ?_ ?_) Subset.rfl
  · refine mul_le_mul_of_nonneg_right ?_ hτ.le
    dsimp only [HarnackParams.aPlus]; linarith [gp.γt_pos]
  · refine mul_le_mul_of_nonneg_right ?_ hτ.le
    dsimp only [HarnackParams.bPlus]; linarith [gp.γt_pos]

lemma volume_prod_Icc_ball_real {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {a b r : ℝ}
    (hab : a ≤ b) :
    (volume.prod volume).real (Icc a b ×ˢ Metric.ball x₀ r) =
      (b - a) * volume.real (Metric.ball x₀ r) := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← measureReal_def]

lemma harnackCylinderMinus_measureReal {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R) (hs : (1 / 2 : ℝ) ≤ s) :
    (volume.prod volume).real (harnackCylinderMinus gp β α x₀ R s) =
      (gp.bMinus s - gp.aMinus s) * (gp.rad s / gp.rHi) ^ d *
        (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) := by
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hab : gp.aMinus s * stableLikeScale β α R ≤ gp.bMinus s * stableLikeScale β α R :=
    mul_le_mul_of_nonneg_right (by linarith [gp.bMinus_sub_aMinus_ge hs, gp.γt_pos]) hτ.le
  rw [harnackCylinderMinus, volume_prod_Icc_ball_real x₀ hab,
    volume_real_ball_eq d x₀ (mul_pos (gp.rad_pos hs) hR),
    volume_real_ball_eq d x₀ (mul_pos gp.rHi_pos hR), mul_pow, mul_pow, div_pow]
  have hrHi_ne : gp.rHi ^ d ≠ 0 := (pow_pos gp.rHi_pos d).ne'
  field_simp [hrHi_ne]

lemma harnackCylinderPlus_measureReal {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R) (hs : (1 / 2 : ℝ) ≤ s) :
    (volume.prod volume).real (harnackCylinderPlus gp β α x₀ R s) =
      (gp.bPlus - gp.aPlus s) * (gp.rad s / gp.rHi) ^ d *
        (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) := by
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hab : gp.aPlus s * stableLikeScale β α R ≤ gp.bPlus * stableLikeScale β α R :=
    mul_le_mul_of_nonneg_right (by linarith [gp.bPlus_sub_aPlus_ge hs, gp.γt_pos]) hτ.le
  rw [harnackCylinderPlus, volume_prod_Icc_ball_real x₀ hab,
    volume_real_ball_eq d x₀ (mul_pos (gp.rad_pos hs) hR),
    volume_real_ball_eq d x₀ (mul_pos gp.rHi_pos hR), mul_pow, mul_pow, div_pow]
  have hrHi_ne : gp.rHi ^ d ≠ 0 := (pow_pos gp.rHi_pos d).ne'
  field_simp [hrHi_ne]

lemma harnackCylinderMinus_measureReal_ge {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R) (hs : (1 / 2 : ℝ) ≤ s) :
    gp.cVolLo d * (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) ≤
      (volume.prod volume).real (harnackCylinderMinus gp β α x₀ R s) := by
  rw [harnackCylinderMinus_measureReal gp β α x₀ hR hs]
  have hV_nn : 0 ≤ stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)) :=
    mul_nonneg (stableLikeScale_pos β α hR).le measureReal_nonneg
  refine mul_le_mul_of_nonneg_right ?_ hV_nn
  dsimp only [HarnackParams.cVolLo]
  exact mul_le_mul (gp.bMinus_sub_aMinus_ge hs)
    (pow_le_pow_left₀ (div_nonneg gp.hδ₀.le gp.rHi_pos.le)
      (div_le_div_of_nonneg_right (gp.rad_ge_δ hs) gp.rHi_pos.le) d)
    (pow_nonneg (div_nonneg gp.hδ₀.le gp.rHi_pos.le) d)
    (by linarith [gp.bMinus_sub_aMinus_ge hs, gp.γt_pos])

lemma harnackCylinderPlus_measureReal_ge {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R) (hs : (1 / 2 : ℝ) ≤ s) :
    gp.cVolLo d * (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) ≤
      (volume.prod volume).real (harnackCylinderPlus gp β α x₀ R s) := by
  rw [harnackCylinderPlus_measureReal gp β α x₀ hR hs]
  have hV_nn : 0 ≤ stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)) :=
    mul_nonneg (stableLikeScale_pos β α hR).le measureReal_nonneg
  refine mul_le_mul_of_nonneg_right ?_ hV_nn
  dsimp only [HarnackParams.cVolLo]
  exact mul_le_mul (gp.bPlus_sub_aPlus_ge hs)
    (pow_le_pow_left₀ (div_nonneg gp.hδ₀.le gp.rHi_pos.le)
      (div_le_div_of_nonneg_right (gp.rad_ge_δ hs) gp.rHi_pos.le) d)
    (pow_nonneg (div_nonneg gp.hδ₀.le gp.rHi_pos.le) d)
    (by linarith [gp.bPlus_sub_aPlus_ge hs, gp.γt_pos])

lemma harnackCylinderMinus_measureReal_le {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R)
    (hs : (1 / 2 : ℝ) ≤ s) (hs1 : s ≤ 1) :
    (volume.prod volume).real (harnackCylinderMinus gp β α x₀ R s) ≤
      gp.bPlus * (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) := by
  rw [harnackCylinderMinus_measureReal gp β α x₀ hR hs]
  have hV_nn : 0 ≤ stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)) :=
    mul_nonneg (stableLikeScale_pos β α hR).le measureReal_nonneg
  refine mul_le_mul_of_nonneg_right ?_ hV_nn
  have hpow : (gp.rad s / gp.rHi) ^ d ≤ 1 :=
    pow_le_one₀ (div_nonneg (gp.rad_pos hs).le gp.rHi_pos.le)
      ((div_le_one gp.rHi_pos).mpr (gp.rad_le_rHi hs1))
  calc (gp.bMinus s - gp.aMinus s) * (gp.rad s / gp.rHi) ^ d
      ≤ (gp.bMinus s - gp.aMinus s) * 1 :=
        mul_le_mul_of_nonneg_left hpow (by linarith [gp.bMinus_sub_aMinus_ge hs, gp.γt_pos])
    _ ≤ gp.bPlus := by rw [mul_one]; exact gp.bMinus_sub_aMinus_le hs1

lemma harnackCylinderPlus_measureReal_le {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R)
    (hs : (1 / 2 : ℝ) ≤ s) (hs1 : s ≤ 1) :
    (volume.prod volume).real (harnackCylinderPlus gp β α x₀ R s) ≤
      gp.bPlus * (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) := by
  rw [harnackCylinderPlus_measureReal gp β α x₀ hR hs]
  have hV_nn : 0 ≤ stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)) :=
    mul_nonneg (stableLikeScale_pos β α hR).le measureReal_nonneg
  refine mul_le_mul_of_nonneg_right ?_ hV_nn
  have hpow : (gp.rad s / gp.rHi) ^ d ≤ 1 :=
    pow_le_one₀ (div_nonneg (gp.rad_pos hs).le gp.rHi_pos.le)
      ((div_le_one gp.rHi_pos).mpr (gp.rad_le_rHi hs1))
  calc (gp.bPlus - gp.aPlus s) * (gp.rad s / gp.rHi) ^ d
      ≤ (gp.bPlus - gp.aPlus s) * 1 :=
        mul_le_mul_of_nonneg_left hpow (by linarith [gp.bPlus_sub_aPlus_ge hs, gp.γt_pos])
    _ ≤ gp.bPlus := by rw [mul_one]; exact gp.bPlus_sub_aPlus_le hs1

lemma harnackCylinderMinus_measureReal_pos {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R) (hs : (1 / 2 : ℝ) ≤ s) :
    0 < (volume.prod volume).real (harnackCylinderMinus gp β α x₀ R s) := by
  refine lt_of_lt_of_le ?_ (harnackCylinderMinus_measureReal_ge gp β α x₀ hR hs)
  rw [volume_real_ball_eq d x₀ (mul_pos gp.rHi_pos hR)]
  exact mul_pos (gp.cVolLo_pos d)
    (mul_pos (stableLikeScale_pos β α hR)
      (mul_pos (pow_pos (mul_pos gp.rHi_pos hR) d) (volume_real_unitBall_pos d)))

lemma harnackCylinderPlus_measureReal_pos {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R s : ℝ} (hR : 0 < R) (hs : (1 / 2 : ℝ) ≤ s) :
    0 < (volume.prod volume).real (harnackCylinderPlus gp β α x₀ R s) := by
  refine lt_of_lt_of_le ?_ (harnackCylinderPlus_measureReal_ge gp β α x₀ hR hs)
  rw [volume_real_ball_eq d x₀ (mul_pos gp.rHi_pos hR)]
  exact mul_pos (gp.cVolLo_pos d)
    (mul_pos (stableLikeScale_pos β α hR)
      (mul_pos (pow_pos (mul_pos gp.rHi_pos hR) d) (volume_real_unitBall_pos d)))

lemma harnackCylinderMinus_measure_lt_top {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    (volume.prod volume) (harnackCylinderMinus gp β α x₀ R s) < ⊤ := by
  rw [harnackCylinderMinus, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    measure_ball_lt_top

lemma harnackCylinderPlus_measure_lt_top {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    (volume.prod volume) (harnackCylinderPlus gp β α x₀ R s) < ⊤ := by
  rw [harnackCylinderPlus, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    measure_ball_lt_top

lemma harnackCylinderMinus_doubling {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume.prod volume).real (harnackCylinderMinus gp β α x₀ R 1) ≤
      gp.volDoubling d *
        (volume.prod volume).real (harnackCylinderMinus gp β α x₀ R (1 / 2)) := by
  rw [harnackCylinderMinus_measureReal gp β α x₀ hR (by norm_num),
    harnackCylinderMinus_measureReal gp β α x₀ hR le_rfl, gp.rad_one, gp.rad_half,
    div_self gp.rHi_pos.ne', one_pow, mul_one]
  dsimp only [HarnackParams.volDoubling]
  have hcancel : (gp.rHi / gp.δ) ^ d * (gp.δ / gp.rHi) ^ d = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ gp.hδ₀.ne', div_self gp.rHi_pos.ne', one_pow]
  have hV_nn : 0 ≤ stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)) :=
    mul_nonneg (stableLikeScale_pos β α hR).le measureReal_nonneg
  calc (gp.bMinus 1 - gp.aMinus 1) *
        (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)))
      ≤ (2 * (gp.bMinus (1 / 2) - gp.aMinus (1 / 2))) *
          (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) :=
        mul_le_mul_of_nonneg_right gp.bMinus_sub_aMinus_one_le hV_nn
    _ = 2 * ((gp.rHi / gp.δ) ^ d * (gp.δ / gp.rHi) ^ d) *
          (gp.bMinus (1 / 2) - gp.aMinus (1 / 2)) *
          (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) := by
        rw [hcancel, mul_one]
    _ = 2 * (gp.rHi / gp.δ) ^ d *
          ((gp.bMinus (1 / 2) - gp.aMinus (1 / 2)) * (gp.δ / gp.rHi) ^ d *
            (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)))) := by ring

lemma harnackCylinderPlus_doubling {d : ℕ} (gp : HarnackParams) (β : ℝ≥0∞) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume.prod volume).real (harnackCylinderPlus gp β α x₀ R 1) ≤
      gp.volDoubling d *
        (volume.prod volume).real (harnackCylinderPlus gp β α x₀ R (1 / 2)) := by
  rw [harnackCylinderPlus_measureReal gp β α x₀ hR (by norm_num),
    harnackCylinderPlus_measureReal gp β α x₀ hR le_rfl, gp.rad_one, gp.rad_half,
    div_self gp.rHi_pos.ne', one_pow, mul_one]
  dsimp only [HarnackParams.volDoubling]
  have hcancel : (gp.rHi / gp.δ) ^ d * (gp.δ / gp.rHi) ^ d = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ gp.hδ₀.ne', div_self gp.rHi_pos.ne', one_pow]
  have hV_nn : 0 ≤ stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)) :=
    mul_nonneg (stableLikeScale_pos β α hR).le measureReal_nonneg
  calc (gp.bPlus - gp.aPlus 1) *
        (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)))
      ≤ (2 * (gp.bPlus - gp.aPlus (1 / 2))) *
          (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) :=
        mul_le_mul_of_nonneg_right gp.bPlus_sub_aPlus_one_le hV_nn
    _ = 2 * ((gp.rHi / gp.δ) ^ d * (gp.δ / gp.rHi) ^ d) *
          (gp.bPlus - gp.aPlus (1 / 2)) *
          (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R))) := by
        rw [hcancel, mul_one]
    _ = 2 * (gp.rHi / gp.δ) ^ d *
          ((gp.bPlus - gp.aPlus (1 / 2)) * (gp.δ / gp.rHi) ^ d *
            (stableLikeScale β α R * volume.real (Metric.ball x₀ (gp.rHi * R)))) := by ring

end HarnackGeometry

/-! ### 3. Continuity, Subbox, and Cylinder Integrability Helpers -/

section ContinuityAndIntegrability

/-- Continuity on a cylinder $I \times B(x_0, r)$ lifts a strict pointwise lower bound
$c < f(z)$ to a positive-measure product sub-box $[t_a, t_b] \times B(z_2, \eta_0)$. -/
lemma exists_box_mem_of_continuousOn_cylinder {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {a b r c : ℝ} (hab : a < b) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Metric.ball x₀ r))
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Icc a b ×ˢ Metric.ball x₀ r)
    (hcz : c < f z) :
    ∃ t_a t_b η₀ : ℝ, t_a < t_b ∧ 0 < η₀ ∧
      Icc t_a t_b ×ˢ Metric.ball z.2 η₀ ⊆ Icc a b ×ˢ Metric.ball x₀ r ∧
      ∀ y ∈ Icc t_a t_b ×ˢ Metric.ball z.2 η₀, c ≤ f y := by
  have hnhds : Ioi c ∈ 𝓝 (f z) := Ioi_mem_nhds hcz
  have hpre : f ⁻¹' Ioi c ∈ 𝓝[Icc a b ×ˢ Metric.ball x₀ r] z := hf z hz hnhds
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hpre
  have hrad_pos : 0 < r - dist z.2 x₀ := sub_pos.mpr (Metric.mem_ball.mp hz.2)
  let η₀ : ℝ := min (δ₁ / 2) (min ((b - a) / 2) (r - dist z.2 x₀))
  have hη₀_pos : 0 < η₀ :=
    lt_min (half_pos hδ₁_pos) (lt_min (half_pos (sub_pos.mpr hab)) hrad_pos)
  have hη₀_δ : η₀ ≤ δ₁ / 2 := min_le_left _ _
  have hη₀_ab : η₀ ≤ (b - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀_r : η₀ ≤ r - dist z.2 x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hball_sub : Metric.ball z.2 η₀ ⊆ Metric.ball x₀ r := fun x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    calc dist x x₀ ≤ dist x z.2 + dist z.2 x₀ := dist_triangle x z.2 x₀
      _ < η₀ + dist z.2 x₀ := by linarith
      _ ≤ r := by linarith
  by_cases hmid : z.1 ≤ (a + b) / 2
  · refine ⟨z.1, z.1 + η₀, η₀, by linarith, hη₀_pos,
      Set.prod_mono (Icc_subset_Icc hz.1.1 (by linarith)) hball_sub, fun y hy ↦ ?_⟩
    have hy_in : y ∈ Icc a b ×ˢ Metric.ball x₀ r :=
      ⟨⟨hz.1.1.trans hy.1.1, hy.1.2.trans (by linarith)⟩, hball_sub hy.2⟩
    have hy_ball : y ∈ Metric.ball z δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.1)]
        linarith [hy.1.2]
      · exact (Metric.mem_ball.mp hy.2).trans_le (by linarith)
    exact (hδ₁ ⟨hy_ball, hy_in⟩).le
  · push Not at hmid
    refine ⟨z.1 - η₀, z.1, η₀, by linarith, hη₀_pos,
      Set.prod_mono (Icc_subset_Icc (by linarith) hz.1.2) hball_sub, fun y hy ↦ ?_⟩
    have hy_in : y ∈ Icc a b ×ˢ Metric.ball x₀ r :=
      ⟨⟨(by linarith : a ≤ z.1 - η₀).trans hy.1.1, hy.1.2.trans hz.1.2⟩, hball_sub hy.2⟩
    have hy_ball : y ∈ Metric.ball z δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1.2)]
        linarith [hy.1.1]
      · exact (Metric.mem_ball.mp hy.2).trans_le (by linarith)
    exact (hδ₁ ⟨hy_ball, hy_in⟩).le

/-- Product and iterated integrability of a function continuous on the closed cylinder
$[a, b] \times \overline{B}(x_0, r)$. -/
lemma integrableOn_prod_and_iterated_of_continuousOn {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {a b r : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Icc a b ×ˢ Metric.closedBall x₀ r)) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Icc a b ×ˢ Metric.ball x₀ r) (volume.prod volume) ∧
    IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ r, f t x) (Icc a b) volume ∧
    ∀ t ∈ Icc a b, IntegrableOn (f t) (Metric.ball x₀ r) volume := by
  have hprod : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Icc a b ×ˢ Metric.ball x₀ r) (volume.prod volume) :=
    (hf.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall x₀ r))).mono_set
      (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
  have hiter : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ r, f t x) (Icc a b) volume := by
    have hp : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
        ((volume.restrict (Icc a b)).prod (volume.restrict (Metric.ball x₀ r))) := by
      rw [Measure.prod_restrict]; exact hprod
    exact hp.integral_prod_left
  refine ⟨hprod, hiter, fun t ht ↦ ?_⟩
  exact ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
    fun x hx ↦ ⟨ht, hx⟩).integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    Metric.ball_subset_closedBall

/-- Continuity of the cumulative integral $t \mapsto \int_{a_0}^t T(\tau)\,d\tau$ on $[t_a, t_b]$
when $T$ is continuous on $[a_0 / 2, \infty)$ with $0 < a_0 \le t_a$. -/
lemma continuousOn_intervalIntegral_of_continuousOn_Ici {T : ℝ → ℝ} {a₀ t_a t_b : ℝ}
    (ha₀ : 0 < a₀) (hat : a₀ ≤ t_a) (hT : ContinuousOn T (Ici (a₀ / 2))) :
    ContinuousOn (fun t ↦ ∫ t' in a₀..t, T t') (Icc t_a t_b) := fun t ht ↦ by
  have hI : ∀ x ∈ Ioo (a₀ / 2) (t_b + 1), ContinuousAt T x := fun x hx ↦
    (hT x (Set.mem_Ici.mpr hx.1.le)).continuousAt (Ici_mem_nhds hx.1)
  have hderiv : HasDerivAt (fun s ↦ ∫ t' in a₀..s, T t') (T t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hT.mono fun x hx ↦ Set.mem_Ici.mpr (by
        rw [uIcc_of_le (hat.trans ht.1)] at hx; linarith [hx.1])).intervalIntegrable
    · exact (hT.mono fun x (hx : x ∈ Ioo (a₀ / 2) (t_b + 1)) ↦
        Set.mem_Ici.mpr hx.1.le).stronglyMeasurableAtFilter
        isOpen_Ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact hI t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hderiv.continuousAt.continuousWithinAt

/-- Weighted power-mean inequality $M^p X^q \le \frac{1}{4} M + 4^{p/q} X$ for $p, q > 0$
with $p + q = 1$. -/
lemma weighted_young_quarter {p q M X : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hM : 0 ≤ M) (hX : 0 ≤ X) :
    M ^ p * X ^ q ≤ (1 / 4 : ℝ) * M + 4 ^ (p / q) * X := by
  have h1 : (1 / 4 : ℝ) ^ p * (4 ^ (p / q)) ^ q = 1 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), div_mul_cancel₀ p hq.ne',
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) p).ne']
  have hrewrite : M ^ p * X ^ q =
      ((1 / 4 : ℝ) * M) ^ p * (4 ^ (p / q) * X) ^ q := by
    rw [Real.mul_rpow (by norm_num) hM, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hX]
    calc M ^ p * X ^ q = 1 * (M ^ p * X ^ q) := (one_mul _).symm
      _ = ((1 / 4 : ℝ) ^ p * (4 ^ (p / q)) ^ q) * (M ^ p * X ^ q) := by rw [h1]
      _ = (1 / 4 : ℝ) ^ p * M ^ p * ((4 ^ (p / q)) ^ q * X ^ q) := by ring
  rw [hrewrite]
  have hM' : 0 ≤ (1 / 4 : ℝ) * M := by positivity
  have hX' : 0 ≤ 4 ^ (p / q) * X := by positivity
  have hy := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le hM' hX' hpq
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  calc ((1 / 4 : ℝ) * M) ^ p * (4 ^ (p / q) * X) ^ q
      ≤ p * ((1 / 4 : ℝ) * M) + q * (4 ^ (p / q) * X) := hy
    _ ≤ 1 * ((1 / 4 : ℝ) * M) + 1 * (4 ^ (p / q) * X) :=
        add_le_add (mul_le_mul_of_nonneg_right hp1 hM') (mul_le_mul_of_nonneg_right hq1 hX')
    _ = (1 / 4 : ℝ) * M + 4 ^ (p / q) * X := by ring

/-- Average $L^1$-to-$L^p$ Jensen/Hölder inequality on any finite-measure set:
$(\fint_Q f)^p \le \fint_Q f^p$ for $p \ge 1$ and $f \ge 0$ bounded/integrable. -/
lemma avg_rpow_le_rpow_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Set Ω} {f : Ω → ℝ} {p : ℝ}
    (hQ_meas : MeasurableSet Q) (hQ_pos : 0 < μ.real Q) (hQ_fin : μ Q ≠ ⊤)
    (hp : 1 ≤ p) (hf_nn : ∀ ω ∈ Q, 0 ≤ f ω)
    (hf_int : IntegrableOn f Q μ) (hfp_int : IntegrableOn (fun ω ↦ f ω ^ p) Q μ) :
    ((μ.real Q)⁻¹ * ∫ ω in Q, f ω ∂μ) ≤
      ((μ.real Q)⁻¹ * ∫ ω in Q, f ω ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  set I_p : ℝ := (μ.real Q)⁻¹ * ∫ ω in Q, f ω ^ p ∂μ
  have hIp_nn : 0 ≤ I_p :=
    mul_nonneg (inv_nonneg.mpr hQ_pos.le)
      (setIntegral_nonneg hQ_meas fun ω hω ↦ Real.rpow_nonneg (hf_nn ω hω) p)
  rcases eq_or_lt_of_le hIp_nn with hIp0 | hIp_pos
  · have hint0 : ∫ ω in Q, f ω ^ p ∂μ = 0 := by
      have := mul_eq_zero.mp hIp0.symm
      rcases this with hinv | hi
      · exact absurd (inv_ne_zero hQ_pos.ne') (not_not.mpr hinv)
      · exact hi
    have hae : ∀ᵐ ω ∂(μ.restrict Q), f ω ^ p = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem hQ_meas fun ω hω ↦ Real.rpow_nonneg (hf_nn ω hω) p)
        hfp_int).mp hint0
    have hae_f : ∀ᵐ ω ∂(μ.restrict Q), f ω = 0 := by
      filter_upwards [hae, ae_restrict_mem hQ_meas] with ω hω hmem
      by_contra hne
      have hpos : 0 < f ω := lt_of_le_of_ne (hf_nn ω hmem) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hω
    have hzero : ∫ ω in Q, f ω ∂μ = 0 := integral_eq_zero_of_ae hae_f
    rw [hzero, mul_zero, ← hIp0, Real.zero_rpow (one_div_pos.mpr hp_pos).ne']
  · set t : ℝ := I_p ^ (1 / p)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hIp_pos _
    have htp : t ^ p = I_p := by
      dsimp only [t]
      rw [← Real.rpow_mul hIp_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hq_pos : 0 < 1 - 1 / p := by
      rw [sub_pos, div_lt_one hp_pos]; exact hp_gt
    have hpt_bound : ∀ ω ∈ Q, f ω / t ≤ (1 / p) * (f ω / t) ^ p + (1 - 1 / p) := fun ω hω ↦ by
      have hdiv_nn : 0 ≤ f ω / t := div_nonneg (hf_nn ω hω) ht_pos.le
      have h1 := Real.geom_mean_le_arith_mean2_weighted
        (one_div_nonneg.mpr hp_pos.le) hq_pos.le
        (Real.rpow_nonneg hdiv_nn p) zero_le_one (by ring : 1 / p + (1 - 1 / p) = 1)
      rw [← Real.rpow_mul hdiv_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.one_rpow, mul_one, mul_one] at h1
      exact h1
    have hint_div : IntegrableOn (fun ω ↦ f ω / t) Q μ := hf_int.div_const t
    have hpow_base : IntegrableOn (fun ω ↦ f ω ^ p / t ^ p) Q μ := hfp_int.div_const (t ^ p)
    have hpow_int : IntegrableOn (fun ω ↦ (f ω / t) ^ p) Q μ :=
      hpow_base.congr_fun (fun ω hω ↦ (Real.div_rpow (hf_nn ω hω) ht_pos.le p).symm) hQ_meas
    have hint_rhs : IntegrableOn (fun ω ↦ (1 / p) * (f ω / t) ^ p + (1 - 1 / p)) Q μ :=
      (hpow_int.const_mul (1 / p)).add (integrableOn_const hQ_fin)
    have hmono := setIntegral_mono_on hint_div hint_rhs hQ_meas hpt_bound
    have hint_pos : 0 < ∫ ω in Q, f ω ^ p ∂μ := by
      have hprod : 0 < μ.real Q * I_p := mul_pos hQ_pos hIp_pos
      dsimp only [I_p] at hprod
      rwa [mul_inv_cancel_left₀ hQ_pos.ne'] at hprod
    have hrhs_eq : ∫ ω in Q, ((1 / p) * (f ω / t) ^ p + (1 - 1 / p)) ∂μ = μ.real Q := by
      rw [integral_add (hpow_int.const_mul (1 / p)) (integrableOn_const hQ_fin),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      have hpow_eq : ∫ ω in Q, (f ω / t) ^ p ∂μ = (∫ ω in Q, f ω ^ p ∂μ) / t ^ p := by
        rw [← integral_div]
        exact setIntegral_congr_fun hQ_meas fun ω hω ↦ Real.div_rpow (hf_nn ω hω) ht_pos.le p
      rw [hpow_eq, htp]
      dsimp only [I_p]
      field_simp [hQ_pos.ne', hp_pos.ne', hint_pos.ne']
      ring
    rw [integral_div, hrhs_eq] at hmono
    have h1 : (μ.real Q)⁻¹ * ((∫ ω in Q, f ω ∂μ) / t) ≤ 1 := by
      calc (μ.real Q)⁻¹ * ((∫ ω in Q, f ω ∂μ) / t)
          ≤ (μ.real Q)⁻¹ * μ.real Q := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hQ_pos.le)
        _ = 1 := inv_mul_cancel₀ hQ_pos.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
    rw [one_mul] at h2
    calc (μ.real Q)⁻¹ * ∫ ω in Q, f ω ∂μ
        = (μ.real Q)⁻¹ * ((∫ ω in Q, f ω ∂μ) / t) * t := by field_simp [ht_pos.ne']
      _ ≤ t := h2

end ContinuityAndIntegrability

end ProbabilityTheory
