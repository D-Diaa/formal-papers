module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.NonlinearParabolicRegularity.RescaledCutoff

/-!
# Rescaled Parabolic Cutoff Right-Hand Side Hölder Bounds

Establishes uniform sup and parabolic `α`-Hölder bounds on localized rescaled PDE right-hand sides
for general parabolic cutoff radii `r < R`, general rescaling bounds `h ≤ R_loc ≤ R_max`, and
general nonnegative interpolation weights:
* `CutoffBounds`: sup and parabolic `α`-Hölder bounds on `spatialCutoff r R`, `timeCutoff r R`,
  and their derivatives up to order two.
* `cutoff_bounds`: existence of a uniform constant `K_c ≥ 1` satisfying `CutoffBounds` for any
  `1 / 2 ≤ r < R ≤ 1` and `0 ≤ α ≤ 1`.
* `rescaled_rhs_scalar_collapse`: pure scalar scaling collapse of interpolated derivative and
  Hölder weights into the rescaled control functional `P`.
* `rescaled_rhs_holder_bound`: combines scalar weight collapse with term-by-term Hölder bounds on
  the frozen-coefficient commutator, lower-order terms, and cutoff-derivative commutators, then
  extends the estimate from `(closedBall 0 R ∩ K_loc) × [-R², 0]` to `K_loc × [-1, 0]`.
-/

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter Function Matrix Metric Set Topology TauCeti.PDE
open scoped ContDiff NNReal

variable {n : ℕ}

section RescaledRhsHolder

/-- Sup and parabolic `α`-Hölder bounds on the spatial cutoff `spatialCutoff r R`, its first two
spatial derivatives, and `timeCutoff r R` and its time derivative. -/
public structure CutoffBounds (n : ℕ) (r R α K_c : ℝ) : Prop where
  phi_bd : ∀ y : EuclideanSpace ℝ (Fin n), |spatialCutoff r R y| ≤ 1
  phi_h : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
    |spatialCutoff r R z₁.1 - spatialCutoff r R z₂.1| ≤ K_c * parabolicDist z₁ z₂ ^ α
  psi_bd : ∀ s : ℝ, |timeCutoff r R s| ≤ 1
  psi_h : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
    |timeCutoff r R z₁.2 - timeCutoff r R z₂.2| ≤ K_c * parabolicDist z₁ z₂ ^ α
  dphi_bd : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)),
    |fderiv ℝ (spatialCutoff r R) y (EuclideanSpace.single i 1)| ≤ K_c
  dphi_h : ∀ (i : Fin n) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ),
    |fderiv ℝ (spatialCutoff r R) z₁.1 (EuclideanSpace.single i 1) -
      fderiv ℝ (spatialCutoff r R) z₂.1 (EuclideanSpace.single i 1)| ≤
      K_c * parabolicDist z₁ z₂ ^ α
  d2phi_bd : ∀ (i j : Fin n) (y : EuclideanSpace ℝ (Fin n)),
    |fderiv ℝ (fderiv ℝ (spatialCutoff r R)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K_c
  d2phi_h : ∀ (i j : Fin n) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ),
    |fderiv ℝ (fderiv ℝ (spatialCutoff r R)) z₁.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ (spatialCutoff r R)) z₂.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      K_c * parabolicDist z₁ z₂ ^ α
  dpsi_bd : ∀ s : ℝ, |deriv (timeCutoff r R) s| ≤ K_c
  dpsi_h : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ,
    |deriv (timeCutoff r R) z₁.2 - deriv (timeCutoff r R) z₂.2| ≤
      K_c * parabolicDist z₁ z₂ ^ α

/-- Existence of a uniform constant `K_c ≥ 1` bounding `spatialCutoff r R`, `timeCutoff r R`, and
their derivatives in `C^{0,α}` for any `1 / 2 ≤ r < R ≤ 1`. -/
public theorem cutoff_bounds {r R α : ℝ} (hr : 1 / 2 ≤ r) (hlt : r < R) (hR : R ≤ 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ K_c : ℝ, 1 ≤ K_c ∧ CutoffBounds n r R α K_c := by
  obtain ⟨K_h, hKh_pos, hcut⟩ := cutoff_holder_bounds (n := n) hα₀ hα₁
  obtain ⟨hφh, hψh, hD1, hD1h, hD2, hD2h, hdt, hdth⟩ := hcut hr hlt hR
  have hd_pos : 0 < R - r := sub_pos.mpr hlt
  have hd_le1 : R - r ≤ 1 := by linarith
  let K_c : ℝ := K_h / (R - r) ^ 3 + 1
  have hKc_ge1 : 1 ≤ K_c := by
    dsimp only [K_c]
    linarith [div_nonneg hKh_pos.le (pow_nonneg hd_pos.le 3)]
  have hpow_le : ∀ {p : ℝ}, 0 ≤ p → p ≤ 3 → K_h / (R - r) ^ p ≤ K_c := by
    intro p _ hp3
    have h1 : (R - r) ^ (3 : ℝ) ≤ (R - r) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hp3
    have h2 : (R - r) ^ (3 : ℝ) = (R - r) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : K_h / (R - r) ^ p ≤ K_h / (R - r) ^ 3 := by
      rw [← h2]
      exact div_le_div_of_nonneg_left hKh_pos.le (Real.rpow_pos_of_pos hd_pos 3) h1
    dsimp only [K_c]; linarith
  refine ⟨K_c, hKc_ge1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y
    rw [abs_of_nonneg (spatialCutoff_mem_Icc _ _ y).1]
    exact (spatialCutoff_mem_Icc _ _ y).2
  · intro z₁ z₂
    exact (hφh z₁ z₂).trans (mul_le_mul_of_nonneg_right
      (hpow_le hα₀ (by linarith)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · intro s
    rw [abs_of_nonneg (timeCutoff_mem_Icc _ _ s).1]
    exact (timeCutoff_mem_Icc _ _ s).2
  · intro z₁ z₂
    exact (hψh z₁ z₂).trans (mul_le_mul_of_nonneg_right
      (hpow_le hα₀ (by linarith)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · intro i y
    exact (hD1 i y).trans (by
      have := hpow_le (p := 1) (by norm_num) (by norm_num)
      rwa [Real.rpow_one] at this)
  · intro i z₁ z₂
    exact (hD1h i z₁ z₂).trans (mul_le_mul_of_nonneg_right
      (hpow_le (by linarith) (by linarith)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · intro i j y
    exact (hD2 i j y).trans (by
      have := hpow_le (p := 2) (by norm_num) (by norm_num)
      rwa [Real.rpow_two] at this)
  · intro i j z₁ z₂
    exact (hD2h i j z₁ z₂).trans (mul_le_mul_of_nonneg_right
      (hpow_le (by linarith) (by linarith)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · intro s
    exact (hdt s).trans (by
      have := hpow_le (p := 1) (by norm_num) (by norm_num)
      rwa [Real.rpow_one] at this)
  · intro z₁ z₂
    exact (hdth z₁ z₂).trans (mul_le_mul_of_nonneg_right
      (hpow_le (by linarith) (by linarith)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))

/-- Scalar scaling collapse for rescaled parabolic Hölder interpolation bounds with general scale
bound `0 < h ≤ R_loc ≤ R_max` and general nonnegative interpolation weights. -/
public theorem rescaled_rhs_scalar_collapse
    {α h R_loc R_max M₀ M_f H_f φ_R c₁₀ c₁₁ c₂₀ c₂₁ d₀₀ d₀₁ d₁₀ d₁₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hh : 0 < h) (hhR : h ≤ R_loc) (hR_le : R_loc ≤ R_max)
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f) (hφR : 0 ≤ φ_R)
    (hc10 : 0 ≤ c₁₀) (hc11 : 0 ≤ c₁₁) (hc20 : 0 ≤ c₂₀) (hc21 : 0 ≤ c₂₁)
    (hd00 : 0 ≤ d₀₀) (hd01 : 0 ≤ d₀₁) (hd10 : 0 ≤ d₁₀) (hd11 : 0 ≤ d₁₁) :
    let Λ := max R_max 1
    let S₀ := M₀ + M_f + H_f
    let P := R_loc ^ (2 + 2 * α) * φ_R + R_loc ^ 2 * h ^ α * φ_R + R_loc ^ 2 * S₀ / h ^ 2
    let M₁ := c₁₀ * M₀ / h + c₁₁ * h ^ (1 + α) * φ_R
    let M₂ := c₂₀ * M₀ / h ^ 2 + c₂₁ * h ^ α * φ_R
    let H₀ := d₀₀ * M₀ / h ^ α + d₀₁ * h ^ 2 * φ_R
    let H₁ := d₁₀ * M₀ / h ^ (1 + α) + d₁₁ * h * φ_R
    M₀ ≤ P ∧ R_loc * M₁ ≤ (c₁₀ + c₁₁) * P ∧ R_loc ^ 2 * M₂ ≤ (c₂₀ + c₂₁) * P ∧
    R_loc ^ α * H₀ ≤ (d₀₀ + d₀₁) * P ∧ R_loc ^ (1 + α) * H₁ ≤ (d₁₀ + d₁₁) * P ∧
    R_loc ^ 2 * M_f ≤ Λ ^ 2 * P ∧ R_loc ^ (2 + α) * H_f ≤ Λ ^ 3 * P ∧
    R_loc ^ (2 + 2 * α) * φ_R ≤ P := by
  intro Λ S₀ P M₁ M₂ H₀ H₁
  have hR_pos : 0 < R_loc := hh.trans_le hhR
  have hΛ_ge1 : 1 ≤ Λ := le_max_right R_max 1
  have hR_leΛ : R_loc ≤ Λ := hR_le.trans (le_max_left R_max 1)
  have hh_leΛ : h ≤ Λ := hhR.trans hR_leΛ
  have hP1 : R_loc ^ (2 + 2 * α) * φ_R ≤ P := by
    dsimp only [P]; linarith [show (0 : ℝ) ≤ R_loc ^ 2 * h ^ α * φ_R by positivity,
      show (0 : ℝ) ≤ R_loc ^ 2 * S₀ / h ^ 2 by positivity]
  have hP2 : R_loc ^ 2 * h ^ α * φ_R ≤ P := by
    dsimp only [P]; linarith [show (0 : ℝ) ≤ R_loc ^ (2 + 2 * α) * φ_R by positivity,
      show (0 : ℝ) ≤ R_loc ^ 2 * S₀ / h ^ 2 by positivity]
  have hP3 : R_loc ^ 2 * S₀ / h ^ 2 ≤ P := by
    dsimp only [P]; linarith [show (0 : ℝ) ≤ R_loc ^ (2 + 2 * α) * φ_R by positivity,
      show (0 : ℝ) ≤ R_loc ^ 2 * h ^ α * φ_R by positivity]
  have hrat_ge1 : 1 ≤ R_loc / h := (one_le_div hh).mpr hhR
  have hrat_pow : ∀ {p : ℝ}, p ≤ 2 → (R_loc / h) ^ p * M₀ ≤ P := fun {p} hp ↦ by
    have h1 : (R_loc / h) ^ p ≤ (R_loc / h) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hrat_ge1 hp
    have h2 : (R_loc / h) ^ (2 : ℝ) = R_loc ^ 2 / h ^ 2 := by rw [Real.rpow_two, div_pow]
    calc (R_loc / h) ^ p * M₀ ≤ (R_loc ^ 2 / h ^ 2) * M₀ := by
          rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hM₀
      _ = R_loc ^ 2 * M₀ / h ^ 2 := by ring
      _ ≤ R_loc ^ 2 * S₀ / h ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by dsimp only [S₀]; linarith) (sq_nonneg _)) (sq_nonneg _)
      _ ≤ P := hP3
  have hM0_P : M₀ ≤ P := by simpa using hrat_pow (p := 0) (by norm_num)
  have hRM1 : R_loc * M₁ ≤ (c₁₀ + c₁₁) * P := by
    have h1 : R_loc * (c₁₀ * M₀ / h) = c₁₀ * ((R_loc / h) ^ (1 : ℝ) * M₀) := by
      rw [Real.rpow_one]; ring
    have h2 : R_loc * (c₁₁ * h ^ (1 + α) * φ_R) ≤ c₁₁ * (R_loc ^ 2 * h ^ α * φ_R) := by
      have hh1 : h ^ (1 + α) = h * h ^ α := by rw [Real.rpow_add hh, Real.rpow_one]
      rw [hh1]
      have hle : R_loc * h ≤ R_loc ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hh.le α) hφR)
      calc R_loc * (c₁₁ * (h * h ^ α) * φ_R) = c₁₁ * (R_loc * h * (h ^ α * φ_R)) := by ring
        _ ≤ c₁₁ * (R_loc ^ 2 * (h ^ α * φ_R)) := mul_le_mul_of_nonneg_left hmul hc11
        _ = c₁₁ * (R_loc ^ 2 * h ^ α * φ_R) := by ring
    have h3 : c₁₀ * ((R_loc / h) ^ (1 : ℝ) * M₀) ≤ c₁₀ * P :=
      mul_le_mul_of_nonneg_left (hrat_pow (by norm_num)) hc10
    have h4 : c₁₁ * (R_loc ^ 2 * h ^ α * φ_R) ≤ c₁₁ * P :=
      mul_le_mul_of_nonneg_left hP2 hc11
    dsimp only [M₁]; rw [mul_add, h1]; linarith
  have hR2M2 : R_loc ^ 2 * M₂ ≤ (c₂₀ + c₂₁) * P := by
    have h1 : R_loc ^ 2 * (c₂₀ * M₀ / h ^ 2) = c₂₀ * ((R_loc / h) ^ (2 : ℝ) * M₀) := by
      rw [Real.rpow_two, div_pow]; ring
    have h2 : c₂₀ * ((R_loc / h) ^ (2 : ℝ) * M₀) ≤ c₂₀ * P :=
      mul_le_mul_of_nonneg_left (hrat_pow le_rfl) hc20
    have h3 : R_loc ^ 2 * (c₂₁ * h ^ α * φ_R) = c₂₁ * (R_loc ^ 2 * h ^ α * φ_R) := by ring
    have h4 : c₂₁ * (R_loc ^ 2 * h ^ α * φ_R) ≤ c₂₁ * P :=
      mul_le_mul_of_nonneg_left hP2 hc21
    dsimp only [M₂]; rw [mul_add, h1, h3]; linarith
  have hRaH0 : R_loc ^ α * H₀ ≤ (d₀₀ + d₀₁) * P := by
    have h1 : R_loc ^ α * (d₀₀ * M₀ / h ^ α) = d₀₀ * ((R_loc / h) ^ α * M₀) := by
      rw [Real.div_rpow hR_pos.le hh.le]; ring
    have h2 : R_loc ^ α * (d₀₁ * h ^ 2 * φ_R) ≤ d₀₁ * (R_loc ^ 2 * h ^ α * φ_R) := by
      have hpow : h ^ (2 : ℝ) = h ^ (2 - α) * h ^ α := by
        rw [← Real.rpow_add hh, sub_add_cancel]
      have hle : R_loc ^ α * h ^ (2 - α) ≤ R_loc ^ 2 := by
        calc R_loc ^ α * h ^ (2 - α) ≤ R_loc ^ α * R_loc ^ (2 - α) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hhR (by linarith))
                (Real.rpow_nonneg hR_pos.le _)
          _ = R_loc ^ (2 : ℝ) := by rw [← Real.rpow_add hR_pos, add_sub_cancel]
          _ = R_loc ^ 2 := Real.rpow_two R_loc
      have hsq : h ^ (2 : ℕ) = h ^ (2 : ℝ) := (Real.rpow_two h).symm
      rw [hsq, hpow]
      have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hh.le α) hφR)
      calc R_loc ^ α * (d₀₁ * (h ^ (2 - α) * h ^ α) * φ_R)
          = d₀₁ * (R_loc ^ α * h ^ (2 - α) * (h ^ α * φ_R)) := by ring
        _ ≤ d₀₁ * (R_loc ^ 2 * (h ^ α * φ_R)) := mul_le_mul_of_nonneg_left hmul hd01
        _ = d₀₁ * (R_loc ^ 2 * h ^ α * φ_R) := by ring
    have h3 : d₀₀ * ((R_loc / h) ^ α * M₀) ≤ d₀₀ * P :=
      mul_le_mul_of_nonneg_left (hrat_pow (by linarith)) hd00
    have h4 : d₀₁ * (R_loc ^ 2 * h ^ α * φ_R) ≤ d₀₁ * P :=
      mul_le_mul_of_nonneg_left hP2 hd01
    dsimp only [H₀]; rw [mul_add, h1]; linarith
  have hR1aH1 : R_loc ^ (1 + α) * H₁ ≤ (d₁₀ + d₁₁) * P := by
    have h1 : R_loc ^ (1 + α) * (d₁₀ * M₀ / h ^ (1 + α)) =
        d₁₀ * ((R_loc / h) ^ (1 + α) * M₀) := by
      rw [Real.div_rpow hR_pos.le hh.le]; ring
    have h2 : R_loc ^ (1 + α) * (d₁₁ * h * φ_R) ≤ d₁₁ * (R_loc ^ 2 * h ^ α * φ_R) := by
      have hpow : h = h ^ (1 - α) * h ^ α := by
        rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
      have hle : R_loc ^ (1 + α) * h ^ (1 - α) ≤ R_loc ^ 2 := by
        calc R_loc ^ (1 + α) * h ^ (1 - α) ≤ R_loc ^ (1 + α) * R_loc ^ (1 - α) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hhR (by linarith))
                (Real.rpow_nonneg hR_pos.le _)
          _ = R_loc ^ (2 : ℝ) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
          _ = R_loc ^ 2 := Real.rpow_two R_loc
      have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hh.le α) hφR)
      calc R_loc ^ (1 + α) * (d₁₁ * h * φ_R)
          = d₁₁ * (R_loc ^ (1 + α) * h ^ (1 - α) * (h ^ α * φ_R)) := by
            conv_lhs => rw [hpow]
            ring
        _ ≤ d₁₁ * (R_loc ^ 2 * (h ^ α * φ_R)) := mul_le_mul_of_nonneg_left hmul hd11
        _ = d₁₁ * (R_loc ^ 2 * h ^ α * φ_R) := by ring
    have h3 : d₁₀ * ((R_loc / h) ^ (1 + α) * M₀) ≤ d₁₀ * P :=
      mul_le_mul_of_nonneg_left (hrat_pow (by linarith)) hd10
    have h4 : d₁₁ * (R_loc ^ 2 * h ^ α * φ_R) ≤ d₁₁ * P :=
      mul_le_mul_of_nonneg_left hP2 hd11
    dsimp only [H₁]; rw [mul_add, h1]; linarith
  have hh2_le : h ^ 2 ≤ Λ ^ 2 := by nlinarith
  have hR2Mf : R_loc ^ 2 * M_f ≤ Λ ^ 2 * P := by
    have hfrac : R_loc ^ 2 * M_f / h ^ 2 ≤ P :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by dsimp only [S₀]; linarith) (sq_nonneg _)) (sq_nonneg _)).trans hP3
    calc R_loc ^ 2 * M_f = h ^ 2 * (R_loc ^ 2 * M_f / h ^ 2) := by
          field_simp [hh.ne']
      _ ≤ Λ ^ 2 * P := mul_le_mul hh2_le hfrac (by positivity) (sq_nonneg _)
  have hR2aHf : R_loc ^ (2 + α) * H_f ≤ Λ ^ 3 * P := by
    have hRa : R_loc ^ α ≤ Λ :=
      (Real.rpow_le_rpow hR_pos.le hR_leΛ hα₀).trans
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hΛ_ge1 hα₁)
    have hpow : R_loc ^ (2 + α) = R_loc ^ 2 * R_loc ^ α := by
      rw [Real.rpow_add hR_pos, Real.rpow_two]
    have hfrac : R_loc ^ 2 * H_f / h ^ 2 ≤ P :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by dsimp only [S₀]; linarith) (sq_nonneg _)) (sq_nonneg _)).trans hP3
    calc R_loc ^ (2 + α) * H_f = R_loc ^ α * h ^ 2 * (R_loc ^ 2 * H_f / h ^ 2) := by
          rw [hpow]; field_simp [hh.ne']
      _ ≤ Λ * Λ ^ 2 * P := mul_le_mul
          (mul_le_mul hRa hh2_le (sq_nonneg _) (by linarith)) hfrac (by positivity) (by positivity)
      _ = Λ ^ 3 * P := by ring
  exact ⟨hM0_P, hRM1, hR2M2, hRaH0, hR1aH1, hR2Mf, hR2aHf, hP1⟩

private lemma rhs_term1_bound {α : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x_c : EuclideanSpace ℝ (Fin n)} {r R t₀ R_loc Λ M_c K_c M₂ φ_R A₂ P W : ℝ}
    (hR_pos : 0 < R_loc) (hΛ_ge1 : 1 ≤ Λ) (hRa_le : R_loc ^ (α : ℝ) ≤ Λ)
    (hMc : 0 ≤ M_c) (hM2_nn : 0 ≤ M₂) (hA2_nn : 0 ≤ A₂) (hP_nn : 0 ≤ P)
    (hR2M2_P : R_loc ^ 2 * M₂ ≤ A₂ * P) (hR22a_P : R_loc ^ (2 + 2 * (α : ℝ)) * φ_R ≤ P)
    (hN2Mc_W' : (n : ℝ) ^ 2 * M_c ≤ W) (hN2McK_W : (n : ℝ) ^ 2 * M_c * K_c ≤ W)
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφψ_b : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q.1 * timeCutoff r R q.2| ≤ 1)
    (hφψ_h : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q₁.1 * timeCutoff r R q₁.2 -
        spatialCutoff r R q₂.1 * timeCutoff r R q₂.2| ≤
        2 * K_c * parabolicDist q₁ q₂ ^ (α : ℝ))
    (ha_0 : ∀ i j, ∀ q ∈ S,
      |a i j (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2) - a i j x_c t₀| ≤
        2 * M_c * R_loc ^ (α : ℝ))
    (ha_rh : ∀ i j, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |a i j (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        a i j (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        M_c * R_loc ^ (α : ℝ) * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hD2_b : ∀ i j, ∀ q ∈ S,
      |fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2))) (x_c + R_loc • q.1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M₂)
    (hD2_h : ∀ i j, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2))) (x_c + R_loc • q₁.1)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2))) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        R_loc ^ (α : ℝ) * φ_R * parabolicDist q₁ q₂ ^ (α : ℝ)) :
    let T1 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
      R_loc ^ 2 * spatialCutoff r R q.1 * timeCutoff r R q.2 *
        ∑ i, ∑ j, (a i j (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2) - a i j x_c t₀) *
          fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2))) (x_c + R_loc • q.1)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    (∀ q ∈ S, |T1 q| ≤ 2 * Λ * A₂ * W * P) ∧
    (∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |T1 q₁ - T1 q₂| ≤ Λ * (2 + 5 * A₂) * W * P * parabolicDist q₁ q₂ ^ (α : ℝ)) := by
  intro T1
  have hΛ_nn : 0 ≤ Λ := by linarith
  let g : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun i j q ↦
    R_loc ^ 2 * (a i j (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2) - a i j x_c t₀) *
      fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2))) (x_c + R_loc • q.1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hgb : ∀ i j, ∀ q ∈ S, |g i j q| ≤ 2 * Λ * A₂ * M_c * P := fun i j q hq ↦ by
    dsimp only [g]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R_loc)]
    have h1 : R_loc ^ 2 * (2 * M_c * R_loc ^ (α : ℝ)) * M₂ ≤
        2 * M_c * Λ * (R_loc ^ 2 * M₂) := by
      calc R_loc ^ 2 * (2 * M_c * R_loc ^ (α : ℝ)) * M₂
          = (2 * M_c * (R_loc ^ 2 * M₂)) * R_loc ^ (α : ℝ) := by ring
        _ ≤ (2 * M_c * (R_loc ^ 2 * M₂)) * Λ := mul_le_mul_of_nonneg_left hRa_le (by positivity)
        _ = 2 * M_c * Λ * (R_loc ^ 2 * M₂) := by ring
    calc _ ≤ R_loc ^ 2 * (2 * M_c * R_loc ^ (α : ℝ)) * M₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha_0 i j q hq) (sq_nonneg _))
            (hD2_b i j q hq) (abs_nonneg _) (by positivity)
      _ ≤ 2 * M_c * Λ * (R_loc ^ 2 * M₂) := h1
      _ ≤ 2 * M_c * Λ * (A₂ * P) := mul_le_mul_of_nonneg_left hR2M2_P (by positivity)
      _ = 2 * Λ * A₂ * M_c * P := by ring
  have hgh : ∀ i j, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |g i j q₁ - g i j q₂| ≤ Λ * (2 + A₂) * M_c * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
      fun i j q₁ hq₁ q₂ hq₂ ↦ by
    have hda_h : |(a i j (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) - a i j x_c t₀) -
          (a i j (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2) - a i j x_c t₀)| ≤
        M_c * R_loc ^ (α : ℝ) * parabolicDist q₁ q₂ ^ (α : ℝ) := by
      rw [sub_sub_sub_cancel_right]; exact ha_rh i j q₁ hq₁ q₂ hq₂
    have hp := prod_holder_bound (by positivity) (ha_0 i j q₁ hq₁) (hD2_b i j q₂ hq₂)
      hda_h (hD2_h i j q₁ hq₁ q₂ hq₂)
    have heq : g i j q₁ - g i j q₂ = R_loc ^ 2 *
        ((a i j (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) - a i j x_c t₀) *
          fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2)))
            (x_c + R_loc • q₁.1) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) -
        (a i j (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2) - a i j x_c t₀) *
          fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)))
            (x_c + R_loc • q₂.1) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) := by dsimp only [g]; ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg R_loc)]
    have hcoef : R_loc ^ 2 * (2 * M_c * R_loc ^ (α : ℝ) * (R_loc ^ (α : ℝ) * φ_R) +
        M_c * R_loc ^ (α : ℝ) * M₂) ≤ Λ * (2 + A₂) * M_c * P := by
      have hpow : R_loc ^ 2 * R_loc ^ (α : ℝ) * R_loc ^ (α : ℝ) =
          R_loc ^ (2 + 2 * (α : ℝ)) := by
        rw [← Real.rpow_two R_loc, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
        congr 1; ring
      have h1 : R_loc ^ 2 * (2 * M_c * R_loc ^ (α : ℝ) * (R_loc ^ (α : ℝ) * φ_R)) =
          2 * M_c * (R_loc ^ (2 + 2 * (α : ℝ)) * φ_R) := by rw [← hpow]; ring
      have h2 : R_loc ^ 2 * (M_c * R_loc ^ (α : ℝ) * M₂) ≤ M_c * Λ * (R_loc ^ 2 * M₂) := by
        calc R_loc ^ 2 * (M_c * R_loc ^ (α : ℝ) * M₂)
            = (M_c * (R_loc ^ 2 * M₂)) * R_loc ^ (α : ℝ) := by ring
          _ ≤ (M_c * (R_loc ^ 2 * M₂)) * Λ := mul_le_mul_of_nonneg_left hRa_le (by positivity)
          _ = M_c * Λ * (R_loc ^ 2 * M₂) := by ring
      have h3 : 2 * M_c * (R_loc ^ (2 + 2 * (α : ℝ)) * φ_R) ≤ 2 * Λ * M_c * P := by
        have h3a : 2 * M_c * (R_loc ^ (2 + 2 * (α : ℝ)) * φ_R) ≤ 2 * M_c * P :=
          mul_le_mul_of_nonneg_left hR22a_P (by positivity)
        have h3b : 2 * M_c * P ≤ 2 * Λ * M_c * P := by
          calc 2 * M_c * P = 1 * (2 * M_c * P) := (one_mul _).symm
            _ ≤ Λ * (2 * M_c * P) := mul_le_mul_of_nonneg_right hΛ_ge1 (by positivity)
            _ = 2 * Λ * M_c * P := by ring
        exact h3a.trans h3b
      have h4 : M_c * Λ * (R_loc ^ 2 * M₂) ≤ M_c * Λ * (A₂ * P) :=
        mul_le_mul_of_nonneg_left hR2M2_P (by positivity)
      linarith
    calc R_loc ^ 2 * |_| ≤
          R_loc ^ 2 * ((2 * M_c * R_loc ^ (α : ℝ) * (R_loc ^ (α : ℝ) * φ_R) +
            M_c * R_loc ^ (α : ℝ) * M₂) * parabolicDist q₁ q₂ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = (R_loc ^ 2 * (2 * M_c * R_loc ^ (α : ℝ) * (R_loc ^ (α : ℝ) * φ_R) +
          M_c * R_loc ^ (α : ℝ) * M₂)) * parabolicDist q₁ q₂ ^ (α : ℝ) := by ring
      _ ≤ Λ * (2 + A₂) * M_c * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  have hsum_b : ∀ q ∈ S, |∑ i, ∑ j, g i j q| ≤ 2 * Λ * A₂ * (n : ℝ) ^ 2 * M_c * P :=
    fun q hq ↦ by
      calc |∑ i, ∑ j, g i j q| ≤ ∑ i, |∑ j, g i j q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 * Λ * A₂ * M_c * P := Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hgb i j q hq)
        _ = 2 * Λ * A₂ * (n : ℝ) ^ 2 * M_c * P := by simp [sq]; ring
  have hsum_h : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |(∑ i, ∑ j, g i j q₁) - (∑ i, ∑ j, g i j q₂)| ≤
        Λ * (2 + A₂) * (n : ℝ) ^ 2 * M_c * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
    fun q₁ hq₁ q₂ hq₂ ↦ by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, ((∑ j, g i j q₁) - (∑ j, g i j q₂))|
          ≤ ∑ i, |(∑ j, g i j q₁) - (∑ j, g i j q₂)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
              Λ * (2 + A₂) * M_c * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← Finset.sum_sub_distrib]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ hgh i j q₁ hq₁ q₂ hq₂)
        _ = Λ * (2 + A₂) * (n : ℝ) ^ 2 * M_c * P * parabolicDist q₁ q₂ ^ (α : ℝ) := by
            simp [sq]; ring
  have hT1_eq : ∀ q, T1 q =
      (spatialCutoff r R q.1 * timeCutoff r R q.2) * (∑ i, ∑ j, g i j q) := fun q ↦ by
    dsimp only [T1, g]; simp only [mul_assoc, ← Finset.mul_sum]; ring
  refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  · rw [hT1_eq, abs_mul]
    calc _ ≤ 1 * (2 * Λ * A₂ * (n : ℝ) ^ 2 * M_c * P) :=
          mul_le_mul (hφψ_b q) (hsum_b q hq) (abs_nonneg _) zero_le_one
      _ = 2 * Λ * A₂ * ((n : ℝ) ^ 2 * M_c) * P := by ring
      _ ≤ 2 * Λ * A₂ * W * P := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN2Mc_W' (by positivity)) hP_nn
  · rw [hT1_eq, hT1_eq]
    have hp := prod_holder_bound zero_le_one (hφψ_b q₁) (hsum_b q₂ hq₂)
      (hφψ_h q₁ q₂) (hsum_h q₁ hq₁ q₂ hq₂)
    refine hp.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have h1 : Λ * (2 + A₂) * ((n : ℝ) ^ 2 * M_c) * P ≤ Λ * (2 + A₂) * W * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2Mc_W' (by positivity)) hP_nn
    have h2 : 4 * Λ * A₂ * ((n : ℝ) ^ 2 * M_c * K_c) * P ≤ 4 * Λ * A₂ * W * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2McK_W (by positivity)) hP_nn
    linarith

private lemma rhs_term2_bound {α : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x_c : EuclideanSpace ℝ (Fin n)}
    {r R t₀ R_loc Λ M_c K_c M₀ M₁ M_f H₀ H₁ H_f A₁ B₀ B₁ P W : ℝ}
    (hR_pos : 0 < R_loc) (hΛ_ge1 : 1 ≤ Λ) (hR_le : R_loc ≤ Λ) (hRa_le : R_loc ^ (α : ℝ) ≤ Λ)
    (hMc : 0 ≤ M_c) (hM₀ : 0 ≤ M₀) (hM1_nn : 0 ≤ M₁) (hH0_nn : 0 ≤ H₀)
    (hH1_nn : 0 ≤ H₁) (hA1_nn : 0 ≤ A₁) (hB0_nn : 0 ≤ B₀) (hB1_nn : 0 ≤ B₁) (hP_nn : 0 ≤ P)
    (hM0_P : M₀ ≤ P) (hRM1_P : R_loc * M₁ ≤ A₁ * P)
    (hRaH0_P : R_loc ^ (α : ℝ) * H₀ ≤ B₀ * P)
    (hR1aH1_P : R_loc ^ (1 + (α : ℝ)) * H₁ ≤ B₁ * P)
    (hR2Mf_P : R_loc ^ 2 * M_f ≤ Λ ^ 2 * P)
    (hR2aHf_P : R_loc ^ (2 + (α : ℝ)) * H_f ≤ Λ ^ 3 * P)
    (hN1Mc_W : ((n : ℝ) + 1) * (M_c + 1) ≤ W)
    (hN1McK_W : ((n : ℝ) + 1) * (M_c + 1) * K_c ≤ W)
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφψ_b : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q.1 * timeCutoff r R q.2| ≤ 1)
    (hφψ_h : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q₁.1 * timeCutoff r R q₁.2 -
        spatialCutoff r R q₂.1 * timeCutoff r R q₂.2| ≤
        2 * K_c * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hb_rb : ∀ i, ∀ q ∈ S, |b i (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)| ≤ M_c)
    (hb_rh : ∀ i, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |b i (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        b i (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        M_c * R_loc ^ (α : ℝ) * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hc_rb : ∀ q ∈ S, |c (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)| ≤ M_c)
    (hc_rh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |c (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        c (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        M_c * R_loc ^ (α : ℝ) * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hf_rb : ∀ q ∈ S, |f (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)| ≤ M_f)
    (hf_rh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |f (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        f (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        R_loc ^ (α : ℝ) * H_f * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hu_rb : ∀ q ∈ S, |u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)| ≤ M₀)
    (hu_rh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |u (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        u (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        R_loc ^ (α : ℝ) * H₀ * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hDu_b : ∀ i, ∀ q ∈ S,
      |fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
        (EuclideanSpace.single i 1)| ≤ M₁)
    (hDu_h : ∀ i, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2)) (x_c + R_loc • q₁.1)
          (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single i 1)| ≤
        R_loc ^ (α : ℝ) * H₁ * parabolicDist q₁ q₂ ^ (α : ℝ)) :
    let T2 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
      R_loc ^ 2 * spatialCutoff r R q.1 * timeCutoff r R q.2 *
        ((∑ i, b i (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2) *
            fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
              (EuclideanSpace.single i 1)) +
          c (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2) *
            u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2) +
          f (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2))
    let C₂ := max (B₁ + A₁) (B₀ + 1)
    (∀ q ∈ S, |T2 q| ≤ Λ ^ 2 * (A₁ + 1) * W * P) ∧
    (∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |T2 q₁ - T2 q₂| ≤ Λ ^ 3 * (C₂ + 2 * (A₁ + 1)) * W * P * parabolicDist q₁ q₂ ^ (α : ℝ)) := by
  intro T2 C₂
  have hΛ_nn : 0 ≤ Λ := by linarith
  have hΛ_le2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hΛ2_le3 : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith
  have hΛ_le3 : Λ ≤ Λ ^ 3 := hΛ_le2.trans hΛ2_le3
  have hC2_ge1 : 1 ≤ C₂ := (by linarith : 1 ≤ B₀ + 1).trans (le_max_right _ _)
  have hC2_nn : 0 ≤ C₂ := by linarith
  let resc : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q ↦ (x_c + R_loc • q.1, t₀ + R_loc ^ 2 * q.2)
  let Bsum : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
    R_loc ^ 2 * ((∑ i, b i (resc q).1 (resc q).2 *
        fderiv ℝ (fun z ↦ u z (resc q).2) (resc q).1 (EuclideanSpace.single i 1)) +
      c (resc q).1 (resc q).2 * u (resc q).1 (resc q).2 + f (resc q).1 (resc q).2)
  have hR2_leΛ2 : R_loc ^ 2 ≤ Λ ^ 2 := by nlinarith
  have hR2M1 : R_loc ^ 2 * M₁ ≤ Λ ^ 2 * A₁ * P := by
    have h1 : R_loc ^ 2 * M₁ = R_loc * (R_loc * M₁) := by ring
    rw [h1]
    calc R_loc * (R_loc * M₁) ≤ Λ * (A₁ * P) :=
          mul_le_mul hR_le hRM1_P (mul_nonneg hR_pos.le hM1_nn) hΛ_nn
      _ ≤ Λ ^ 2 * (A₁ * P) := mul_le_mul_of_nonneg_right hΛ_le2 (by positivity)
      _ = Λ ^ 2 * A₁ * P := by ring
  have hR2aH1 : R_loc ^ 2 * (R_loc ^ (α : ℝ) * H₁) ≤ Λ ^ 3 * B₁ * P := by
    have h1 : R_loc ^ 2 * R_loc ^ (α : ℝ) = R_loc * R_loc ^ (1 + (α : ℝ)) := by
      rw [Real.rpow_add hR_pos, Real.rpow_one]; ring
    calc R_loc ^ 2 * (R_loc ^ (α : ℝ) * H₁)
        = R_loc * (R_loc ^ (1 + (α : ℝ)) * H₁) := by rw [← mul_assoc, h1, mul_assoc]
      _ ≤ Λ * (B₁ * P) := mul_le_mul hR_le hR1aH1_P (by positivity) hΛ_nn
      _ ≤ Λ ^ 3 * (B₁ * P) := mul_le_mul_of_nonneg_right hΛ_le3 (by positivity)
      _ = Λ ^ 3 * B₁ * P := by ring
  have hR2aH0 : R_loc ^ 2 * (R_loc ^ (α : ℝ) * H₀) ≤ Λ ^ 3 * B₀ * P := by
    calc R_loc ^ 2 * (R_loc ^ (α : ℝ) * H₀)
        ≤ Λ ^ 2 * (B₀ * P) := mul_le_mul hR2_leΛ2 hRaH0_P (by positivity) (sq_nonneg _)
      _ ≤ Λ ^ 3 * (B₀ * P) := mul_le_mul_of_nonneg_right hΛ2_le3 (by positivity)
      _ = Λ ^ 3 * B₀ * P := by ring
  have hBb : ∀ q ∈ S, |Bsum q| ≤ Λ ^ 2 * (A₁ + 1) * ((n : ℝ) + 1) * (M_c + 1) * P :=
      fun q hq ↦ by
    have hbi : |∑ i, b i (resc q).1 (resc q).2 *
        fderiv ℝ (fun z ↦ u z (resc q).2) (resc q).1 (EuclideanSpace.single i 1)| ≤
        (n : ℝ) * (M_c * M₁) := by
      calc _ ≤ ∑ i, |b i (resc q).1 (resc q).2 *
            fderiv ℝ (fun z ↦ u z (resc q).2) (resc q).1 (EuclideanSpace.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, M_c * M₁ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hb_rb i q hq) (hDu_b i q hq) (abs_nonneg _) hMc
        _ = (n : ℝ) * (M_c * M₁) := by simp
    have hcu : |c (resc q).1 (resc q).2 * u (resc q).1 (resc q).2| ≤ M_c * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hc_rb q hq) (hu_rb q hq) (abs_nonneg _) hMc
    have htri : |Bsum q| ≤ R_loc ^ 2 * ((n : ℝ) * (M_c * M₁) + M_c * M₀ + M_f) := by
      dsimp only [Bsum]; rw [abs_mul, abs_of_nonneg (sq_nonneg R_loc)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hbi hcu) (hf_rb q hq))
    have hR2M0 : R_loc ^ 2 * M₀ ≤ Λ ^ 2 * P :=
      mul_le_mul hR2_leΛ2 hM0_P hM₀ (sq_nonneg _)
    calc |Bsum q| ≤ (n : ℝ) * M_c * (R_loc ^ 2 * M₁) + M_c * (R_loc ^ 2 * M₀) +
          R_loc ^ 2 * M_f := by linarith
      _ ≤ (n : ℝ) * M_c * (Λ ^ 2 * A₁ * P) + M_c * (Λ ^ 2 * P) + Λ ^ 2 * P := by
          have h1 := mul_le_mul_of_nonneg_left hR2M1 (by positivity : 0 ≤ (n : ℝ) * M_c)
          have h2 := mul_le_mul_of_nonneg_left hR2M0 hMc
          linarith
      _ = ((n : ℝ) * M_c * A₁ + M_c + 1) * (Λ ^ 2 * P) := by ring
      _ ≤ ((A₁ + 1) * ((n : ℝ) + 1) * (M_c + 1)) * (Λ ^ 2 * P) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have h1 : 0 ≤ (n : ℝ) * M_c := mul_nonneg hn_nn hMc
          have h2 : 0 ≤ A₁ * (n : ℝ) := mul_nonneg hA1_nn hn_nn
          have h3 : 0 ≤ A₁ * M_c := mul_nonneg hA1_nn hMc
          linarith only [hn_nn, hMc, hA1_nn, h1, h2, h3]
      _ = Λ ^ 2 * (A₁ + 1) * ((n : ℝ) + 1) * (M_c + 1) * P := by ring
  have hBh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |Bsum q₁ - Bsum q₂| ≤ Λ ^ 3 * C₂ * ((n : ℝ) + 1) * (M_c + 1) * P *
        parabolicDist q₁ q₂ ^ (α : ℝ) := fun q₁ hq₁ q₂ hq₂ ↦ by
    have hbi : |(∑ i, b i (resc q₁).1 (resc q₁).2 *
          fderiv ℝ (fun z ↦ u z (resc q₁).2) (resc q₁).1 (EuclideanSpace.single i 1)) -
        (∑ i, b i (resc q₂).1 (resc q₂).2 *
          fderiv ℝ (fun z ↦ u z (resc q₂).2) (resc q₂).1 (EuclideanSpace.single i 1))| ≤
        (n : ℝ) * (M_c * (R_loc ^ (α : ℝ) * H₁) + M_c * R_loc ^ (α : ℝ) * M₁) *
          parabolicDist q₁ q₂ ^ (α : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ i, |b i (resc q₁).1 (resc q₁).2 *
            fderiv ℝ (fun z ↦ u z (resc q₁).2) (resc q₁).1 (EuclideanSpace.single i 1) -
          b i (resc q₂).1 (resc q₂).2 *
            fderiv ℝ (fun z ↦ u z (resc q₂).2) (resc q₂).1 (EuclideanSpace.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n,
            (M_c * (R_loc ^ (α : ℝ) * H₁) + M_c * R_loc ^ (α : ℝ) * M₁) *
            parabolicDist q₁ q₂ ^ (α : ℝ) := Finset.sum_le_sum fun i _ ↦
            prod_holder_bound hMc (hb_rb i q₁ hq₁) (hDu_b i q₂ hq₂)
              (hb_rh i q₁ hq₁ q₂ hq₂) (hDu_h i q₁ hq₁ q₂ hq₂)
        _ = _ := by simp [mul_assoc]
    have hcu : |c (resc q₁).1 (resc q₁).2 * u (resc q₁).1 (resc q₁).2 -
        c (resc q₂).1 (resc q₂).2 * u (resc q₂).1 (resc q₂).2| ≤
        (M_c * (R_loc ^ (α : ℝ) * H₀) + M_c * R_loc ^ (α : ℝ) * M₀) *
          parabolicDist q₁ q₂ ^ (α : ℝ) :=
      prod_holder_bound hMc (hc_rb q₁ hq₁) (hu_rb q₂ hq₂) (hc_rh q₁ hq₁ q₂ hq₂)
        (hu_rh q₁ hq₁ q₂ hq₂)
    have htri : |Bsum q₁ - Bsum q₂| ≤ R_loc ^ 2 *
        (((n : ℝ) * (M_c * (R_loc ^ (α : ℝ) * H₁) + M_c * R_loc ^ (α : ℝ) * M₁) +
          (M_c * (R_loc ^ (α : ℝ) * H₀) + M_c * R_loc ^ (α : ℝ) * M₀) +
          R_loc ^ (α : ℝ) * H_f) * parabolicDist q₁ q₂ ^ (α : ℝ)) := by
      have heq : Bsum q₁ - Bsum q₂ = R_loc ^ 2 *
          (((∑ i, b i (resc q₁).1 (resc q₁).2 *
              fderiv ℝ (fun z ↦ u z (resc q₁).2) (resc q₁).1 (EuclideanSpace.single i 1)) -
            (∑ i, b i (resc q₂).1 (resc q₂).2 *
              fderiv ℝ (fun z ↦ u z (resc q₂).2) (resc q₂).1 (EuclideanSpace.single i 1))) +
            (c (resc q₁).1 (resc q₁).2 * u (resc q₁).1 (resc q₁).2 -
              c (resc q₂).1 (resc q₂).2 * u (resc q₂).1 (resc q₂).2) +
            (f (resc q₁).1 (resc q₁).2 - f (resc q₂).1 (resc q₂).2)) := by
        dsimp only [Bsum]; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg R_loc)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsum1 := abs_add_le
        (((∑ i, b i (resc q₁).1 (resc q₁).2 *
            fderiv ℝ (fun z ↦ u z (resc q₁).2) (resc q₁).1 (EuclideanSpace.single i 1)) -
          (∑ i, b i (resc q₂).1 (resc q₂).2 *
            fderiv ℝ (fun z ↦ u z (resc q₂).2) (resc q₂).1 (EuclideanSpace.single i 1))) +
          (c (resc q₁).1 (resc q₁).2 * u (resc q₁).1 (resc q₁).2 -
            c (resc q₂).1 (resc q₂).2 * u (resc q₂).1 (resc q₂).2))
        (f (resc q₁).1 (resc q₁).2 - f (resc q₂).1 (resc q₂).2)
      have hsum2 := abs_add_le
        ((∑ i, b i (resc q₁).1 (resc q₁).2 *
            fderiv ℝ (fun z ↦ u z (resc q₁).2) (resc q₁).1 (EuclideanSpace.single i 1)) -
          (∑ i, b i (resc q₂).1 (resc q₂).2 *
            fderiv ℝ (fun z ↦ u z (resc q₂).2) (resc q₂).1 (EuclideanSpace.single i 1)))
        (c (resc q₁).1 (resc q₁).2 * u (resc q₁).1 (resc q₁).2 -
          c (resc q₂).1 (resc q₂).2 * u (resc q₂).1 (resc q₂).2)
      linarith only [hsum1, hsum2, hbi, hcu, hf_rh q₁ hq₁ q₂ hq₂]
    have hcoef : R_loc ^ 2 * ((n : ℝ) * (M_c * (R_loc ^ (α : ℝ) * H₁) +
          M_c * R_loc ^ (α : ℝ) * M₁) +
        (M_c * (R_loc ^ (α : ℝ) * H₀) + M_c * R_loc ^ (α : ℝ) * M₀) +
        R_loc ^ (α : ℝ) * H_f) ≤ Λ ^ 3 * C₂ * ((n : ℝ) + 1) * (M_c + 1) * P := by
      have h1 : R_loc ^ 2 * (R_loc ^ (α : ℝ) * M₁) ≤ Λ ^ 3 * A₁ * P := by
        calc R_loc ^ 2 * (R_loc ^ (α : ℝ) * M₁)
            = R_loc ^ (α : ℝ) * (R_loc ^ 2 * M₁) := by ring
          _ ≤ Λ * (Λ ^ 2 * A₁ * P) := mul_le_mul hRa_le hR2M1 (by positivity) hΛ_nn
          _ = Λ ^ 3 * A₁ * P := by ring
      have h2 : R_loc ^ 2 * (R_loc ^ (α : ℝ) * M₀) ≤ Λ ^ 3 * P := by
        have h1' : R_loc ^ 2 * R_loc ^ (α : ℝ) ≤ Λ ^ 3 := by
          calc R_loc ^ 2 * R_loc ^ (α : ℝ) ≤ Λ ^ 2 * Λ :=
                mul_le_mul hR2_leΛ2 hRa_le (Real.rpow_nonneg hR_pos.le _) (sq_nonneg _)
            _ = Λ ^ 3 := by ring
        calc R_loc ^ 2 * (R_loc ^ (α : ℝ) * M₀)
            = (R_loc ^ 2 * R_loc ^ (α : ℝ)) * M₀ := by ring
          _ ≤ Λ ^ 3 * P := mul_le_mul h1' hM0_P hM₀ (by positivity)
      have h3 : R_loc ^ 2 * (R_loc ^ (α : ℝ) * H_f) ≤ Λ ^ 3 * P := by
        have hpow : R_loc ^ 2 * R_loc ^ (α : ℝ) = R_loc ^ (2 + (α : ℝ)) := by
          rw [Real.rpow_add hR_pos, Real.rpow_two]
        rw [← mul_assoc, hpow]; exact hR2aHf_P
      have h4 := mul_le_mul_of_nonneg_left (add_le_add hR2aH1 h1)
        (by positivity : 0 ≤ (n : ℝ) * M_c)
      have h5 := mul_le_mul_of_nonneg_left (add_le_add hR2aH0 h2) hMc
      have hBA : B₁ + A₁ ≤ C₂ := le_max_left _ _
      have hB01 : B₀ + 1 ≤ C₂ := le_max_right _ _
      have hpoly : (n : ℝ) * M_c * (B₁ + A₁) + M_c * (B₀ + 1) + 1 ≤
          C₂ * (((n : ℝ) + 1) * (M_c + 1)) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hnm : 0 ≤ (n : ℝ) * M_c := mul_nonneg hn_nn hMc
        calc (n : ℝ) * M_c * (B₁ + A₁) + M_c * (B₀ + 1) + 1
            ≤ (n : ℝ) * M_c * C₂ + M_c * C₂ + C₂ :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBA hnm)
                (mul_le_mul_of_nonneg_left hB01 hMc)) hC2_ge1
          _ = C₂ * ((n : ℝ) * M_c + M_c + 1) := by ring
          _ ≤ C₂ * (((n : ℝ) + 1) * (M_c + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hn_nn]) hC2_nn
      calc R_loc ^ 2 * ((n : ℝ) * (M_c * (R_loc ^ (α : ℝ) * H₁) +
              M_c * R_loc ^ (α : ℝ) * M₁) +
            (M_c * (R_loc ^ (α : ℝ) * H₀) + M_c * R_loc ^ (α : ℝ) * M₀) +
            R_loc ^ (α : ℝ) * H_f)
          = (n : ℝ) * M_c * (R_loc ^ 2 * (R_loc ^ (α : ℝ) * H₁) +
              R_loc ^ 2 * (R_loc ^ (α : ℝ) * M₁)) +
            M_c * (R_loc ^ 2 * (R_loc ^ (α : ℝ) * H₀) +
              R_loc ^ 2 * (R_loc ^ (α : ℝ) * M₀)) +
            R_loc ^ 2 * (R_loc ^ (α : ℝ) * H_f) := by ring
        _ ≤ (n : ℝ) * M_c * (Λ ^ 3 * B₁ * P + Λ ^ 3 * A₁ * P) +
            M_c * (Λ ^ 3 * B₀ * P + Λ ^ 3 * P) + Λ ^ 3 * P :=
            add_le_add (add_le_add h4 h5) h3
        _ = ((n : ℝ) * M_c * (B₁ + A₁) + M_c * (B₀ + 1) + 1) * (Λ ^ 3 * P) := by ring
        _ ≤ (C₂ * (((n : ℝ) + 1) * (M_c + 1))) * (Λ ^ 3 * P) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = Λ ^ 3 * C₂ * ((n : ℝ) + 1) * (M_c + 1) * P := by ring
    calc |Bsum q₁ - Bsum q₂| ≤ _ := htri
      _ = (R_loc ^ 2 * _) * parabolicDist q₁ q₂ ^ (α : ℝ) := by ring
      _ ≤ Λ ^ 3 * C₂ * ((n : ℝ) + 1) * (M_c + 1) * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  have hT2_eq : ∀ q, T2 q =
      (spatialCutoff r R q.1 * timeCutoff r R q.2) * Bsum q := fun q ↦ by
    dsimp only [T2, Bsum, resc]; ring
  refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  · rw [hT2_eq, abs_mul]
    calc _ ≤ 1 * (Λ ^ 2 * (A₁ + 1) * ((n : ℝ) + 1) * (M_c + 1) * P) :=
          mul_le_mul (hφψ_b q) (hBb q hq) (abs_nonneg _) zero_le_one
      _ = Λ ^ 2 * (A₁ + 1) * (((n : ℝ) + 1) * (M_c + 1)) * P := by ring
      _ ≤ Λ ^ 2 * (A₁ + 1) * W * P := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN1Mc_W (by positivity)) hP_nn
  · rw [hT2_eq, hT2_eq]
    have hp := prod_holder_bound zero_le_one (hφψ_b q₁) (hBb q₂ hq₂)
      (hφψ_h q₁ q₂) (hBh q₁ hq₁ q₂ hq₂)
    refine hp.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have h1 : Λ ^ 3 * C₂ * (((n : ℝ) + 1) * (M_c + 1)) * P ≤ Λ ^ 3 * C₂ * W * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1Mc_W (by positivity)) hP_nn
    have h2 : 2 * Λ ^ 2 * (A₁ + 1) * (((n : ℝ) + 1) * (M_c + 1) * K_c) * P ≤
        2 * Λ ^ 3 * (A₁ + 1) * W * P := by
      have h2a : 2 * Λ ^ 2 * (A₁ + 1) * (((n : ℝ) + 1) * (M_c + 1) * K_c) * P ≤
          2 * Λ ^ 2 * (A₁ + 1) * W * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1McK_W (by positivity)) hP_nn
      have h2b : 2 * Λ ^ 2 * (A₁ + 1) * W * P ≤ 2 * Λ ^ 3 * (A₁ + 1) * W * P := by
        have hW_nn : 0 ≤ W := (by positivity : 0 ≤ ((n : ℝ) + 1) * (M_c + 1)).trans hN1Mc_W
        calc 2 * Λ ^ 2 * (A₁ + 1) * W * P = Λ ^ 2 * (2 * (A₁ + 1) * W * P) := by ring
          _ ≤ Λ ^ 3 * (2 * (A₁ + 1) * W * P) :=
              mul_le_mul_of_nonneg_right hΛ2_le3 (by positivity)
          _ = 2 * Λ ^ 3 * (A₁ + 1) * W * P := by ring
      exact h2a.trans h2b
    linarith

private lemma rhs_term3_bound {α : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x_c : EuclideanSpace ℝ (Fin n)} {r R t₀ R_loc K_c M₀ H₀ B₀ P W : ℝ}
    (hKc : 1 ≤ K_c) (hM₀ : 0 ≤ M₀) (hB0_nn : 0 ≤ B₀) (hP_nn : 0 ≤ P)
    (hM0_P : M₀ ≤ P) (hRaH0_P : R_loc ^ (α : ℝ) * H₀ ≤ B₀ * P) (hKc2_W : K_c ^ 2 ≤ W)
    (hcut : CutoffBounds n r R (α : ℝ) K_c)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_rb : ∀ q ∈ S, |u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)| ≤ M₀)
    (hu_rh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |u (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        u (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        R_loc ^ (α : ℝ) * H₀ * parabolicDist q₁ q₂ ^ (α : ℝ)) :
    let T3 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
      spatialCutoff r R q.1 * deriv (timeCutoff r R) q.2 *
        u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)
    (∀ q ∈ S, |T3 q| ≤ W * P) ∧
    (∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |T3 q₁ - T3 q₂| ≤ (B₀ + 2) * W * P * parabolicDist q₁ q₂ ^ (α : ℝ)) := by
  intro T3
  have hKc_le : K_c ≤ K_c ^ 2 := by nlinarith
  have hφψ'_b : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q.1 * deriv (timeCutoff r R) q.2| ≤ K_c := fun q ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hcut.phi_bd q.1) (hcut.dpsi_bd q.2) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hφψ'_h : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q₁.1 * deriv (timeCutoff r R) q₁.2 -
        spatialCutoff r R q₂.1 * deriv (timeCutoff r R) q₂.2| ≤
        2 * K_c ^ 2 * parabolicDist q₁ q₂ ^ (α : ℝ) := fun q₁ q₂ ↦ by
    have hp := prod_holder_bound zero_le_one (hcut.phi_bd q₁.1) (hcut.dpsi_bd q₂.2)
      (hcut.phi_h q₁ q₂) (hcut.dpsi_h q₁ q₂)
    exact hp.trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  · dsimp only [T3]; rw [abs_mul]
    calc _ ≤ K_c * M₀ := mul_le_mul (hφψ'_b q) (hu_rb q hq) (abs_nonneg _) (by linarith)
      _ ≤ K_c ^ 2 * P := mul_le_mul hKc_le hM0_P hM₀ (sq_nonneg _)
      _ ≤ W * P := mul_le_mul_of_nonneg_right hKc2_W hP_nn
  · have hp := prod_holder_bound (by linarith) (hφψ'_b q₁) (hu_rb q₂ hq₂)
      (hφψ'_h q₁ q₂) (hu_rh q₁ hq₁ q₂ hq₂)
    refine hp.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have h1 : K_c * (R_loc ^ (α : ℝ) * H₀) ≤ B₀ * K_c ^ 2 * P := by
      calc K_c * (R_loc ^ (α : ℝ) * H₀) ≤ K_c * (B₀ * P) :=
            mul_le_mul_of_nonneg_left hRaH0_P (by linarith)
        _ ≤ K_c ^ 2 * (B₀ * P) := mul_le_mul_of_nonneg_right hKc_le (by positivity)
        _ = B₀ * K_c ^ 2 * P := by ring
    have h2 : 2 * K_c ^ 2 * M₀ ≤ 2 * K_c ^ 2 * P :=
      mul_le_mul_of_nonneg_left hM0_P (by positivity)
    calc K_c * (R_loc ^ (α : ℝ) * H₀) + 2 * K_c ^ 2 * M₀ ≤ (B₀ + 2) * K_c ^ 2 * P := by linarith
      _ ≤ (B₀ + 2) * W * P := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKc2_W (by linarith)) hP_nn

private lemma rhs_term4_bound {α : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x_c : EuclideanSpace ℝ (Fin n)} {r R t₀ R_loc M_c K_c M₀ M₁ H₀ H₁ A₁ B₀ B₁ P W : ℝ}
    (hR_pos : 0 < R_loc) (hMc : 0 ≤ M_c) (hKc : 1 ≤ K_c) (hM₀ : 0 ≤ M₀)
    (hA1_nn : 0 ≤ A₁) (hB0_nn : 0 ≤ B₀) (hB1_nn : 0 ≤ B₁) (hP_nn : 0 ≤ P)
    (hM0_P : M₀ ≤ P) (hRM1_P : R_loc * M₁ ≤ A₁ * P)
    (hRaH0_P : R_loc ^ (α : ℝ) * H₀ ≤ B₀ * P)
    (hR1aH1_P : R_loc ^ (1 + (α : ℝ)) * H₁ ≤ B₁ * P)
    (hN2Mc_W : (n : ℝ) ^ 2 * M_c * K_c ^ 2 ≤ W)
    (hcut : CutoffBounds n r R (α : ℝ) K_c)
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_xc : ∀ i j, |a i j x_c t₀| ≤ M_c)
    (hu_rb : ∀ q ∈ S, |u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)| ≤ M₀)
    (hu_rh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |u (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        u (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        R_loc ^ (α : ℝ) * H₀ * parabolicDist q₁ q₂ ^ (α : ℝ))
    (hDu_b : ∀ i, ∀ q ∈ S,
      |fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
        (EuclideanSpace.single i 1)| ≤ M₁)
    (hDu_h : ∀ i, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2)) (x_c + R_loc • q₁.1)
          (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single i 1)| ≤
        R_loc ^ (α : ℝ) * H₁ * parabolicDist q₁ q₂ ^ (α : ℝ)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := spatialCutoff r R
    let ψ : ℝ → ℝ := timeCutoff r R
    let T4 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
      ∑ i, ∑ j, a i j x_c t₀ *
        (R_loc * fderiv ℝ φ q.1 (EuclideanSpace.single i 1) * ψ q.2 *
          fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
            (EuclideanSpace.single j 1) +
         R_loc * fderiv ℝ φ q.1 (EuclideanSpace.single j 1) * ψ q.2 *
          fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
            (EuclideanSpace.single i 1) +
         fderiv ℝ (fderiv ℝ φ) q.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ψ q.2 * u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2))
    (∀ q ∈ S, |T4 q| ≤ (2 * A₁ + 1) * W * P) ∧
    (∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |T4 q₁ - T4 q₂| ≤
        (2 * B₁ + 4 * A₁ + B₀ + 2) * W * P * parabolicDist q₁ q₂ ^ (α : ℝ)) := by
  intro φ ψ T4
  have hKc_le : K_c ≤ K_c ^ 2 := by nlinarith
  let termA : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun i j q ↦
    (fderiv ℝ φ q.1 (EuclideanSpace.single i 1) * ψ q.2) *
      (R_loc * fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
        (EuclideanSpace.single j 1))
  let termB : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun i j q ↦
    (fderiv ℝ (fderiv ℝ φ) q.1 (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) * ψ q.2) *
      u (x_c + R_loc • q.1) (t₀ + R_loc ^ 2 * q.2)
  have hA_b : ∀ i j, ∀ q ∈ S, |termA i j q| ≤ A₁ * K_c ^ 2 * P := fun i j q hq ↦ by
    have hc1 : |fderiv ℝ φ q.1 (EuclideanSpace.single i 1) * ψ q.2| ≤ K_c := by
      rw [abs_mul]
      exact (mul_le_mul (hcut.dphi_bd i q.1) (hcut.psi_bd q.2) (abs_nonneg _)
        (by linarith)).trans_eq (mul_one _)
    have hc2 : |R_loc * fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
        (EuclideanSpace.single j 1)| ≤ A₁ * P := by
      rw [abs_mul, abs_of_nonneg hR_pos.le]
      exact (mul_le_mul_of_nonneg_left (hDu_b j q hq) hR_pos.le).trans hRM1_P
    dsimp only [termA]; rw [abs_mul]
    calc _ ≤ K_c * (A₁ * P) := mul_le_mul hc1 hc2 (abs_nonneg _) (by linarith)
      _ ≤ K_c ^ 2 * (A₁ * P) := mul_le_mul_of_nonneg_right hKc_le (by positivity)
      _ = A₁ * K_c ^ 2 * P := by ring
  have hA_h : ∀ i j, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |termA i j q₁ - termA i j q₂| ≤
        (B₁ + 2 * A₁) * K_c ^ 2 * P * parabolicDist q₁ q₂ ^ (α : ℝ) := by
    intro i j q₁ hq₁ q₂ hq₂
    have hc1 : |fderiv ℝ φ q₁.1 (EuclideanSpace.single i 1) * ψ q₁.2| ≤ K_c := by
      rw [abs_mul]
      exact (mul_le_mul (hcut.dphi_bd i q₁.1) (hcut.psi_bd q₁.2) (abs_nonneg _)
        (by linarith)).trans_eq (mul_one _)
    have hc1_h : |fderiv ℝ φ q₁.1 (EuclideanSpace.single i 1) * ψ q₁.2 -
        fderiv ℝ φ q₂.1 (EuclideanSpace.single i 1) * ψ q₂.2| ≤
        2 * K_c ^ 2 * parabolicDist q₁ q₂ ^ (α : ℝ) := by
      have hp := prod_holder_bound (by linarith) (hcut.dphi_bd i q₁.1) (hcut.psi_bd q₂.2)
        (hcut.dphi_h i q₁ q₂) (hcut.psi_h q₁ q₂)
      exact hp.trans (mul_le_mul_of_nonneg_right (by nlinarith)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hc2_b : |R_loc *
        fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single j 1)| ≤ A₁ * P := by
      rw [abs_mul, abs_of_nonneg hR_pos.le]
      exact (mul_le_mul_of_nonneg_left (hDu_b j q₂ hq₂) hR_pos.le).trans hRM1_P
    have hc2_h : |R_loc *
          fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2)) (x_c + R_loc • q₁.1)
            (EuclideanSpace.single j 1) -
        R_loc * fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single j 1)| ≤ B₁ * P * parabolicDist q₁ q₂ ^ (α : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hR_pos.le]
      calc R_loc * |_| ≤
            R_loc * (R_loc ^ (α : ℝ) * H₁ * parabolicDist q₁ q₂ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hDu_h j q₁ hq₁ q₂ hq₂) hR_pos.le
        _ = R_loc ^ (1 + (α : ℝ)) * H₁ * parabolicDist q₁ q₂ ^ (α : ℝ) := by
            rw [Real.rpow_add hR_pos, Real.rpow_one]; ring
        _ ≤ B₁ * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right hR1aH1_P (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
    have hp := prod_holder_bound (by linarith) hc1 hc2_b hc1_h hc2_h
    refine hp.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have h1 : K_c * (B₁ * P) ≤ K_c ^ 2 * (B₁ * P) :=
      mul_le_mul_of_nonneg_right hKc_le (by positivity)
    linarith
  have hB_b : ∀ i j, ∀ q ∈ S, |termB i j q| ≤ K_c ^ 2 * P := fun i j q hq ↦ by
    have hc1 : |fderiv ℝ (fderiv ℝ φ) q.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * ψ q.2| ≤ K_c := by
      rw [abs_mul]
      exact (mul_le_mul (hcut.d2phi_bd i j q.1) (hcut.psi_bd q.2) (abs_nonneg _)
        (by linarith)).trans_eq (mul_one _)
    dsimp only [termB]; rw [abs_mul]
    calc _ ≤ K_c * M₀ := mul_le_mul hc1 (hu_rb q hq) (abs_nonneg _) (by linarith)
      _ ≤ K_c ^ 2 * P := mul_le_mul hKc_le hM0_P hM₀ (sq_nonneg _)
  have hB_h : ∀ i j, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |termB i j q₁ - termB i j q₂| ≤
        (B₀ + 2) * K_c ^ 2 * P * parabolicDist q₁ q₂ ^ (α : ℝ) := by
    intro i j q₁ hq₁ q₂ hq₂
    have hc1 : |fderiv ℝ (fderiv ℝ φ) q₁.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * ψ q₁.2| ≤ K_c := by
      rw [abs_mul]
      exact (mul_le_mul (hcut.d2phi_bd i j q₁.1) (hcut.psi_bd q₁.2) (abs_nonneg _)
        (by linarith)).trans_eq (mul_one _)
    have hc1_h : |fderiv ℝ (fderiv ℝ φ) q₁.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * ψ q₁.2 -
        fderiv ℝ (fderiv ℝ φ) q₂.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * ψ q₂.2| ≤
        2 * K_c ^ 2 * parabolicDist q₁ q₂ ^ (α : ℝ) := by
      have hp := prod_holder_bound (by linarith) (hcut.d2phi_bd i j q₁.1) (hcut.psi_bd q₂.2)
        (hcut.d2phi_h i j q₁ q₂) (hcut.psi_h q₁ q₂)
      exact hp.trans (mul_le_mul_of_nonneg_right (by nlinarith)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hp := prod_holder_bound (by linarith) hc1 (hu_rb q₂ hq₂) hc1_h
      (hu_rh q₁ hq₁ q₂ hq₂)
    refine hp.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have h1 : K_c * (R_loc ^ (α : ℝ) * H₀) ≤ B₀ * K_c ^ 2 * P := by
      calc K_c * (R_loc ^ (α : ℝ) * H₀) ≤ K_c * (B₀ * P) :=
            mul_le_mul_of_nonneg_left hRaH0_P (by linarith)
        _ ≤ K_c ^ 2 * (B₀ * P) := mul_le_mul_of_nonneg_right hKc_le (by positivity)
        _ = B₀ * K_c ^ 2 * P := by ring
    have h2 : 2 * K_c ^ 2 * M₀ ≤ 2 * K_c ^ 2 * P :=
      mul_le_mul_of_nonneg_left hM0_P (by positivity)
    linarith
  have hT4_eq : ∀ q, T4 q = ∑ i, ∑ j, a i j x_c t₀ *
      (termA i j q + termA j i q + termB i j q) := fun q ↦ by
    dsimp only [T4, termA, termB]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  · rw [hT4_eq]
    calc _ ≤ ∑ i, ∑ j, |a i j x_c t₀ * (termA i j q + termA j i q + termB i j q)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M_c * ((2 * A₁ + 1) * K_c ^ 2 * P) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            refine mul_le_mul (ha_xc i j) ?_ (abs_nonneg _) hMc
            have htri1 := abs_add_le (termA i j q + termA j i q) (termB i j q)
            have htri2 := abs_add_le (termA i j q) (termA j i q)
            linarith [hA_b i j q hq, hA_b j i q hq, hB_b i j q hq]
      _ = (2 * A₁ + 1) * ((n : ℝ) ^ 2 * M_c * K_c ^ 2) * P := by simp [sq]; ring
      _ ≤ (2 * A₁ + 1) * W * P := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN2Mc_W (by positivity)) hP_nn
  · rw [hT4_eq, hT4_eq, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ∑ j, |a i j x_c t₀| * (|termA i j q₁ - termA i j q₂| +
            |termA j i q₁ - termA j i q₂| + |termB i j q₁ - termB i j q₂|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              have heq : a i j x_c t₀ * (termA i j q₁ + termA j i q₁ + termB i j q₁) -
                  a i j x_c t₀ * (termA i j q₂ + termA j i q₂ + termB i j q₂) =
                  a i j x_c t₀ * ((termA i j q₁ - termA i j q₂) +
                    (termA j i q₁ - termA j i q₂) +
                    (termB i j q₁ - termB i j q₂)) := by ring
              rw [heq, abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (abs_nonneg _)))
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
          M_c * ((2 * B₁ + 4 * A₁ + B₀ + 2) * K_c ^ 2 * P *
            parabolicDist q₁ q₂ ^ (α : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul (ha_xc i j)
              (by linarith [hA_h i j q₁ hq₁ q₂ hq₂, hA_h j i q₁ hq₁ q₂ hq₂,
                hB_h i j q₁ hq₁ q₂ hq₂])
              (by positivity) hMc
      _ = (2 * B₁ + 4 * A₁ + B₀ + 2) * ((n : ℝ) ^ 2 * M_c * K_c ^ 2) * P *
            parabolicDist q₁ q₂ ^ (α : ℝ) := by
          simp [sq]; ring
      _ ≤ (2 * B₁ + 4 * A₁ + B₀ + 2) * W * P * parabolicDist q₁ q₂ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN2Mc_W (by positivity)) hP_nn)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)

private lemma rescaled_rhs_W_bounds {M_c K_c : ℝ} (hMc : 0 ≤ M_c) (hKc : 1 ≤ K_c) :
    let W := ((n : ℝ) ^ 2 + (n : ℝ) + 1) * (M_c + 1) * K_c ^ 2
    0 ≤ W ∧ (n : ℝ) ^ 2 * M_c * K_c ^ 2 ≤ W ∧ (n : ℝ) ^ 2 * M_c * K_c ≤ W ∧
    (n : ℝ) ^ 2 * M_c ≤ W ∧ ((n : ℝ) + 1) * (M_c + 1) * K_c ≤ W ∧
    ((n : ℝ) + 1) * (M_c + 1) ≤ W ∧ K_c ^ 2 ≤ W := by
  intro W
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hKc_le : K_c ≤ K_c ^ 2 := by nlinarith
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hN2Mc_W : (n : ℝ) ^ 2 * M_c * K_c ^ 2 ≤ W := by
    dsimp only [W]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) hMc (by positivity)) (sq_nonneg _)
  have hN2McK_W : (n : ℝ) ^ 2 * M_c * K_c ≤ W :=
    (mul_le_mul_of_nonneg_left hKc_le (by positivity)).trans hN2Mc_W
  have hN2Mc_W' : (n : ℝ) ^ 2 * M_c ≤ W :=
    (le_mul_of_one_le_right (by positivity) (by nlinarith : 1 ≤ K_c ^ 2)).trans hN2Mc_W
  have hN1McK_W : ((n : ℝ) + 1) * (M_c + 1) * K_c ≤ W := by
    dsimp only [W]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (n : ℝ)])
      (by linarith)) hKc_le (by linarith) (by positivity)
  have hN1Mc_W : ((n : ℝ) + 1) * (M_c + 1) ≤ W :=
    (le_mul_of_one_le_right (by positivity) hKc).trans hN1McK_W
  have hKc2_W : K_c ^ 2 ≤ W := by
    dsimp only [W]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [sq_nonneg (n : ℝ)])
  exact ⟨hW_nn, hN2Mc_W, hN2McK_W, hN2Mc_W', hN1McK_W, hN1Mc_W, hKc2_W⟩

private lemma rescaled_parabolicDist_rpow {α : ℝ≥0} {x_c : EuclideanSpace ℝ (Fin n)}
    {t₀ R_loc : ℝ} (hR_pos : 0 < R_loc) (q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist (x_c + R_loc • q₁.1, t₀ + R_loc ^ 2 * q₁.2)
        (x_c + R_loc • q₂.1, t₀ + R_loc ^ 2 * q₂.2) ^ (α : ℝ) =
      R_loc ^ (α : ℝ) * parabolicDist q₁ q₂ ^ (α : ℝ) := by
  have h1 : parabolicDist (x_c + R_loc • q₁.1, t₀ + R_loc ^ 2 * q₁.2)
      (x_c + R_loc • q₂.1, t₀ + R_loc ^ 2 * q₂.2) = R_loc * parabolicDist q₁ q₂ := by
    rw [parabolicDist_def, parabolicDist_def]
    have hx : x_c + R_loc • q₁.1 - (x_c + R_loc • q₂.1) = R_loc • (q₁.1 - q₂.1) := by
      rw [smul_sub]; abel
    have ht : t₀ + R_loc ^ 2 * q₁.2 - (t₀ + R_loc ^ 2 * q₂.2) =
        R_loc ^ 2 * (q₁.2 - q₂.2) := by ring
    rw [hx, ht, norm_smul, Real.norm_of_nonneg hR_pos.le, abs_mul,
      abs_of_nonneg (sq_nonneg R_loc), Real.sqrt_mul (sq_nonneg R_loc),
      Real.sqrt_sq hR_pos.le, mul_add]
  rw [h1, Real.mul_rpow hR_pos.le (parabolicDist_nonneg _ _)]

private lemma rescaled_parabolicDist_origin {α : ℝ≥0} (hα1 : α < 1)
    {x_c : EuclideanSpace ℝ (Fin n)} {R t₀ R_loc : ℝ} (hR_nn : 0 ≤ R) (hR1 : R ≤ 1)
    (hR_pos : 0 < R_loc) {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq1 : q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hq2 : q.2 ∈ Icc (-R ^ 2) 0) :
    parabolicDist (x_c + R_loc • q.1, t₀ + R_loc ^ 2 * q.2) (x_c, t₀) ^ (α : ℝ) ≤
      2 * R_loc ^ (α : ℝ) := by
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have h0 : (x_c, t₀) =
      (x_c + R_loc • (0 : EuclideanSpace ℝ (Fin n)), t₀ + R_loc ^ 2 * 0) := by
    simp
  conv_lhs => rw [h0]
  rw [rescaled_parabolicDist_rpow hR_pos q (0, 0)]
  have hd : parabolicDist q (0, 0) ≤ 2 := by
    rw [parabolicDist_def, sub_zero, sub_zero]
    have hx : ‖q.1‖ ≤ R := mem_closedBall_zero_iff.mp hq1
    have ht : |q.2| ≤ R ^ 2 := abs_le.mpr ⟨hq2.1, by linarith [hq2.2, sq_nonneg R]⟩
    have hrt : Real.sqrt |q.2| ≤ R := by
      rw [← Real.sqrt_sq hR_nn]; exact Real.sqrt_le_sqrt ht
    linarith
  have hpow : parabolicDist q (0, 0) ^ (α : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd hα₀).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₁)
  nlinarith [Real.rpow_nonneg hR_pos.le (α : ℝ)]

private lemma holder_cone_of_support_radii {E : Type*} [NormedAddCommGroup E]
    {K : Set (EuclideanSpace ℝ (Fin n))} {r R α M H : ℝ}
    (hr : 0 < r) (hlt : r < R) (hR1 : R ≤ 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E}
    (hsupp : ∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 0,
      (r + R) / 2 ≤ ‖y‖ ∨ s ≤ -((r + R) / 2) ^ 2 → g y s = 0)
    (hbd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K,
      ∀ s ∈ Icc (-R ^ 2) 0, ‖g y s‖ ≤ M)
    (hhold : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K,
      ∀ s₁ ∈ Icc (-R ^ 2) 0,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K,
      ∀ s₂ ∈ Icc (-R ^ 2) 0,
        ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ α) :
    (∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 0, ‖g y s‖ ≤ M) ∧
    (∀ y₁ ∈ K, ∀ s₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ K, ∀ s₂ ∈ Icc (-1 : ℝ) 0,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤
        (H + 2 / (R - r) * M) * parabolicDist (y₁, s₁) (y₂, s₂) ^ α) := by
  let ρ : ℝ := (r + R) / 2
  let gap : ℝ := (R - r) / 2
  have hRr : 0 < R - r := sub_pos.mpr hlt
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  have hgap_le1 : gap ≤ 1 := by dsimp only [gap]; linarith
  have hρ_ltR : ρ < R := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hgap_pow : gap ≤ gap ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hgap_pos hgap_le1 hα₁
  have hdist_gap : ∀ {y₁ y₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ},
      ‖y₁‖ < ρ → -ρ ^ 2 < s₁ → (R < ‖y₂‖ ∨ s₂ < -R ^ 2) →
      gap ≤ parabolicDist (y₁, s₁) (y₂, s₂) := by
    intro y₁ y₂ s₁ s₂ hy₁ hs₁ hout
    rw [parabolicDist_def]
    rcases hout with hy₂ | hs₂
    · have h1 : ‖y₂‖ - ‖y₁‖ ≤ ‖y₁ - y₂‖ := by
        have := norm_sub_norm_le y₂ y₁; rwa [norm_sub_rev] at this
      have h2 : gap ≤ ‖y₂‖ - ‖y₁‖ := by dsimp only [gap, ρ] at hy₁ ⊢; linarith
      linarith [Real.sqrt_nonneg |s₁ - s₂|]
    · have h1 : gap ^ 2 ≤ |s₁ - s₂| := by
        have hpos : 0 < s₁ - s₂ := by nlinarith
        rw [abs_of_pos hpos]
        dsimp only [gap, ρ] at hs₁ ⊢
        nlinarith
      have h2 : gap ≤ Real.sqrt |s₁ - s₂| := by
        rw [← Real.sqrt_sq hgap_pos.le]; exact Real.sqrt_le_sqrt h1
      linarith [norm_nonneg (y₁ - y₂)]
  have hM_mul : 2 / (R - r) * M * gap = M := by
    dsimp only [gap]; field_simp [hRr.ne']
  refine ⟨fun y hy s hs ↦ ?_, fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ ?_⟩
  · by_cases hin : ‖y‖ < ρ ∧ -ρ ^ 2 < s
    · exact hbd y ⟨mem_closedBall_zero_iff.mpr (by linarith [hin.1]), hy⟩ s
        ⟨by nlinarith [hin.2], hs.2⟩
    · have h0 : g y s = 0 := hsupp y hy s hs (by
        by_contra h; push Not at h; exact hin h)
      rw [h0, norm_zero]; exact hM
  · by_cases h1 : ‖y₁‖ ≤ R ∧ -R ^ 2 ≤ s₁
    · by_cases h2 : ‖y₂‖ ≤ R ∧ -R ^ 2 ≤ s₂
      · exact (hhold y₁ ⟨mem_closedBall_zero_iff.mpr h1.1, hy₁⟩ s₁ ⟨h1.2, hs₁.2⟩
          y₂ ⟨mem_closedBall_zero_iff.mpr h2.1, hy₂⟩ s₂ ⟨h2.2, hs₂.2⟩).trans
          (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 2 / (R - r) * M by positivity])
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) α))
      · have hg₂ : g y₂ s₂ = 0 := hsupp y₂ hy₂ s₂ hs₂ (by
          by_contra h; push Not at h
          exact h2 ⟨by linarith [h.1], by nlinarith [h.2]⟩)
        by_cases h1s : ‖y₁‖ < ρ ∧ -ρ ^ 2 < s₁
        · have hd := hdist_gap h1s.1 h1s.2 (by
            by_contra h; push Not at h; exact h2 h)
          have hpow : gap ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
            hgap_pow.trans (Real.rpow_le_rpow hgap_pos.le hd hα₀)
          rw [hg₂, sub_zero]
          calc ‖g y₁ s₁‖
              ≤ M := hbd y₁ ⟨mem_closedBall_zero_iff.mpr h1.1, hy₁⟩ s₁ ⟨h1.2, hs₁.2⟩
            _ = 2 / (R - r) * M * gap := hM_mul.symm
            _ ≤ 2 / (R - r) * M * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ ≤ (H + 2 / (R - r) * M) * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
        · have hg₁ : g y₁ s₁ = 0 := hsupp y₁ hy₁ s₁ hs₁ (by
            by_contra h; push Not at h; exact h1s h)
          rw [hg₁, hg₂, sub_self, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
    · have hg₁ : g y₁ s₁ = 0 := hsupp y₁ hy₁ s₁ hs₁ (by
        by_contra h; push Not at h
        exact h1 ⟨by linarith [h.1], by nlinarith [h.2]⟩)
      by_cases h2s : ‖y₂‖ < ρ ∧ -ρ ^ 2 < s₂
      · have hd := hdist_gap h2s.1 h2s.2 (by
          by_contra h; push Not at h; exact h1 h)
        rw [parabolicDist_comm] at hd
        have hpow : gap ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
          hgap_pow.trans (Real.rpow_le_rpow hgap_pos.le hd hα₀)
        rw [hg₁, zero_sub, norm_neg]
        calc ‖g y₂ s₂‖
            ≤ M := hbd y₂ ⟨mem_closedBall_zero_iff.mpr (by linarith [h2s.1]), hy₂⟩ s₂
                ⟨by nlinarith [h2s.2], hs₂.2⟩
          _ = 2 / (R - r) * M * gap := hM_mul.symm
          _ ≤ 2 / (R - r) * M * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ (H + 2 / (R - r) * M) * parabolicDist (y₁, s₁) (y₂, s₂) ^ α :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)
      · have hg₂ : g y₂ s₂ = 0 := hsupp y₂ hy₂ s₂ hs₂ (by
          by_contra h; push Not at h; exact h2s h)
        rw [hg₁, hg₂, sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (parabolicDist_nonneg _ _) α)

private lemma abs4_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h1 : |a₁| ≤ b₁) (h2 : |a₂| ≤ b₂) (h3 : |a₃| ≤ b₃) (h4 : |a₄| ≤ b₄) :
    |a₁ + a₂ + a₃ - a₄| ≤ b₁ + b₂ + b₃ + b₄ := by
  have t1 := abs_sub (a₁ + a₂ + a₃) a₄
  have t2 := abs_add_le (a₁ + a₂) a₃
  have t3 := abs_add_le a₁ a₂
  linarith

private lemma abs4_sub_le {a₁ a₂ a₃ a₄ c₁ c₂ c₃ c₄ b₁ b₂ b₃ b₄ : ℝ}
    (h1 : |a₁ - c₁| ≤ b₁) (h2 : |a₂ - c₂| ≤ b₂)
    (h3 : |a₃ - c₃| ≤ b₃) (h4 : |a₄ - c₄| ≤ b₄) :
    |(a₁ + a₂ + a₃ - a₄) - (c₁ + c₂ + c₃ - c₄)| ≤ b₁ + b₂ + b₃ + b₄ := by
  have heq : (a₁ + a₂ + a₃ - a₄) - (c₁ + c₂ + c₃ - c₄) =
      (a₁ - c₁) + (a₂ - c₂) + (a₃ - c₃) - (a₄ - c₄) := by ring
  rw [heq]; exact abs4_le h1 h2 h3 h4

private lemma clm_eval_single_abs_le (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
    |L (EuclideanSpace.single i 1)| ≤ ‖L‖ := by
  simpa only [Real.norm_eq_abs, EuclideanSpace.orthonormal_single.1, mul_one] using
    ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i (1 : ℝ))

private lemma clm_sub_eval_single_abs_le
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
    |L₁ (EuclideanSpace.single i 1) - L₂ (EuclideanSpace.single i 1)| ≤
      ‖L₁ - L₂‖ := by
  rw [← sub_apply]
  exact clm_eval_single_abs_le (L₁ - L₂) i

private lemma clm2_eval_single_abs_le
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i j : Fin n) :
    |L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖L‖ := by
  have h1 : |L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      ‖L (EuclideanSpace.single i 1)‖ :=
    clm_eval_single_abs_le (L (EuclideanSpace.single i 1)) j
  have h2 : ‖L (EuclideanSpace.single i 1)‖ ≤ ‖L‖ := by
    simpa only [EuclideanSpace.orthonormal_single.1, mul_one] using
      ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i (1 : ℝ))
  exact h1.trans h2

private lemma clm2_sub_eval_single_abs_le
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i j : Fin n) :
    |L₁ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      L₂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖L₁ - L₂‖ := by
  exact clm2_eval_single_abs_le (L₁ - L₂) i j

/-- Uniform sup and parabolic `α`-Hölder bounds on a localized rescaled right-hand side `F` on
`K_loc × [-1, 0]` for general cutoff radii `0 < r < R ≤ 1`, general rescaling bound
`0 < h ≤ R_loc ≤ R_max`, and general nonnegative interpolation weights. -/
public theorem rescaled_rhs_holder_bound {α : ℝ≥0} (hα1 : α < 1)
    {K_loc : Set (EuclideanSpace ℝ (Fin n))} {Q_b : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x_c : EuclideanSpace ℝ (Fin n)}
    {r R t₀ R_loc R_max h M_c K_c M₀ M_f H_f φ_R : ℝ}
    {c₁₀ c₁₁ c₂₀ c₂₁ d₀₀ d₀₁ d₁₀ d₁₁ : ℝ}
    (hr : 0 < r) (hlt : r < R) (hR1 : R ≤ 1)
    (hh : 0 < h) (hhR : h ≤ R_loc) (hR_le : R_loc ≤ R_max)
    (hMc : 0 ≤ M_c) (hKc : 1 ≤ K_c) (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f)
    (hHf : 0 ≤ H_f) (hφR : 0 ≤ φ_R)
    (hc10 : 0 ≤ c₁₀) (hc11 : 0 ≤ c₁₁) (hc20 : 0 ≤ c₂₀) (hc21 : 0 ≤ c₂₁)
    (hd00 : 0 ≤ d₀₀) (hd01 : 0 ≤ d₀₁) (hd10 : 0 ≤ d₁₀) (hd11 : 0 ≤ d₁₁)
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcut : CutoffBounds n r R (α : ℝ) K_c)
    (hxc_in : (x_c, t₀) ∈ Q_b)
    (hmap_rb : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K_loc,
      ∀ s ∈ Icc (-R ^ 2) 0, (x_c + R_loc • y, t₀ + R_loc ^ 2 * s) ∈ Q_b)
    (ha_bd : ∀ i j, ∀ z ∈ Q_b, |a i j z.1 z.2| ≤ M_c)
    (ha_h : ∀ i j, ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      |a i j z₁.1 z₁.2 - a i j z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hb_bd : ∀ i, ∀ z ∈ Q_b, |b i z.1 z.2| ≤ M_c)
    (hb_h : ∀ i, ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      |b i z₁.1 z₁.2 - b i z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hc_bd : ∀ z ∈ Q_b, |c z.1 z.2| ≤ M_c)
    (hc_h : ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      |c z₁.1 z₁.2 - c z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hf_bd : ∀ z ∈ Q_b, |f z.1 z.2| ≤ M_f)
    (hf_h : ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hu_bd : ∀ z ∈ Q_b, |u z.1 z.2| ≤ M₀)
    (hu_h : ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤
        (d₀₀ * M₀ / h ^ (α : ℝ) + d₀₁ * h ^ 2 * φ_R) * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hDu_bd : ∀ z ∈ Q_b,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ c₁₀ * M₀ / h + c₁₁ * h ^ (1 + (α : ℝ)) * φ_R)
    (hDu_h : ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        (d₁₀ * M₀ / h ^ (1 + (α : ℝ)) + d₁₁ * h * φ_R) * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hD2u_bd : ∀ z ∈ Q_b,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤
        c₂₀ * M₀ / h ^ 2 + c₂₁ * h ^ (α : ℝ) * φ_R)
    (hD2u_h : ∀ z₁ ∈ Q_b, ∀ z₂ ∈ Q_b,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        φ_R * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hF_supp : ∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0,
      (r + R) / 2 ≤ ‖y‖ ∨ s ≤ -((r + R) / 2) ^ 2 → F y s = 0)
    (hF_form : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K_loc,
      ∀ s ∈ Icc (-R ^ 2) 0,
        let φ : EuclideanSpace ℝ (Fin n) → ℝ := spatialCutoff r R
        let ψ : ℝ → ℝ := timeCutoff r R
        let x := x_c + R_loc • y
        let t := t₀ + R_loc ^ 2 * s
        F y s =
          R_loc ^ 2 * φ y * ψ s *
            (∑ i, ∑ j, (a i j x t - a i j x_c t₀) *
              fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          R_loc ^ 2 * φ y * ψ s *
            ((∑ i, b i x t * fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1)) +
              c x t * u x t + f x t) +
          φ y * deriv ψ s * u x t -
          ∑ i, ∑ j, a i j x_c t₀ *
            (R_loc * fderiv ℝ φ y (EuclideanSpace.single i 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single j 1) +
             R_loc * fderiv ℝ φ y (EuclideanSpace.single j 1) * ψ s *
              fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single i 1) +
             fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ψ s * u x t)) :
    let Λ := max R_max 1
    let A₁ := c₁₀ + c₁₁
    let A₂ := c₂₀ + c₂₁
    let B₀ := d₀₀ + d₀₁
    let B₁ := d₁₀ + d₁₁
    let C_M := 2 * Λ * A₂ + Λ ^ 2 * (A₁ + 1) + 2 * A₁ + 2
    let C_H := Λ * (2 + 5 * A₂) + Λ ^ 3 * (max (B₁ + A₁) (B₀ + 1) + 2 * (A₁ + 1)) +
      2 * B₁ + 4 * A₁ + 2 * B₀ + 4
    let S₀ := M₀ + M_f + H_f
    let P := R_loc ^ (2 + 2 * (α : ℝ)) * φ_R + R_loc ^ 2 * h ^ (α : ℝ) * φ_R +
      R_loc ^ 2 * S₀ / h ^ 2
    let W := ((n : ℝ) ^ 2 + (n : ℝ) + 1) * (M_c + 1) * K_c ^ 2
    ∃ M_F H_F : ℝ, 0 ≤ M_F ∧ 0 ≤ H_F ∧
      M_F + H_F ≤ ((1 + 2 / (R - r)) * C_M + C_H) * W * P ∧
      (∀ y ∈ K_loc, ∀ s ∈ Icc (-1 : ℝ) 0, |F y s| ≤ M_F) ∧
      (∀ y₁ ∈ K_loc, ∀ s₁ ∈ Icc (-1 : ℝ) 0,
        ∀ y₂ ∈ K_loc, ∀ s₂ ∈ Icc (-1 : ℝ) 0,
        |F y₁ s₁ - F y₂ s₂| ≤
          H_F * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) := by
  intro Λ A₁ A₂ B₀ B₁ C_M C_H S₀ P W
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hR_pos : 0 < R_loc := hh.trans_le hhR
  have hR_nn : 0 ≤ R := hr.le.trans hlt.le
  have hΛ_ge1 : 1 ≤ Λ := le_max_right R_max 1
  have hΛ_nn : 0 ≤ Λ := by linarith
  have hR_leΛ : R_loc ≤ Λ := hR_le.trans (le_max_left R_max 1)
  have hRa_leΛ : R_loc ^ (α : ℝ) ≤ Λ :=
    (Real.rpow_le_rpow hR_pos.le hR_leΛ hα₀).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hΛ_ge1 hα₁)
  have hA1_nn : 0 ≤ A₁ := add_nonneg hc10 hc11
  have hA2_nn : 0 ≤ A₂ := add_nonneg hc20 hc21
  have hB0_nn : 0 ≤ B₀ := add_nonneg hd00 hd01
  have hB1_nn : 0 ≤ B₁ := add_nonneg hd10 hd11
  have hS0_nn : 0 ≤ S₀ := add_nonneg (add_nonneg hM₀ hMf) hHf
  have hP_nn : 0 ≤ P :=
    add_nonneg
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hR_pos.le _) hφR)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hh.le _)) hφR))
      (div_nonneg (mul_nonneg (sq_nonneg _) hS0_nn) (sq_nonneg _))
  obtain ⟨hW_nn, hN2Mc_W, hN2McK_W, hN2Mc_W', hN1McK_W, hN1Mc_W, hKc2_W⟩ :=
    rescaled_rhs_W_bounds (n := n) hMc hKc
  let M₁ := c₁₀ * M₀ / h + c₁₁ * h ^ (1 + (α : ℝ)) * φ_R
  let M₂ := c₂₀ * M₀ / h ^ 2 + c₂₁ * h ^ (α : ℝ) * φ_R
  let H₀ := d₀₀ * M₀ / h ^ (α : ℝ) + d₀₁ * h ^ 2 * φ_R
  let H₁ := d₁₀ * M₀ / h ^ (1 + (α : ℝ)) + d₁₁ * h * φ_R
  obtain ⟨hM0_P, hRM1_P, hR2M2_P, hRaH0_P, hR1aH1_P, hR2Mf_P, hR2aHf_P, hR22a_P⟩ :=
    rescaled_rhs_scalar_collapse hα₀ hα₁ hh hhR hR_le hM₀ hMf hHf hφR
      hc10 hc11 hc20 hc21 hd00 hd01 hd10 hd11
  let S := (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K_loc) ×ˢ Icc (-R ^ 2) 0
  have hφψ_b : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q.1 * timeCutoff r R q.2| ≤ 1 := fun q ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hcut.phi_bd q.1) (hcut.psi_bd q.2) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one _)
  have hφψ_h : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ,
      |spatialCutoff r R q₁.1 * timeCutoff r R q₁.2 -
        spatialCutoff r R q₂.1 * timeCutoff r R q₂.2| ≤
        2 * K_c * parabolicDist q₁ q₂ ^ (α : ℝ) := fun q₁ q₂ ↦
    (prod_holder_bound zero_le_one (hcut.phi_bd q₁.1) (hcut.psi_bd q₂.2)
      (hcut.phi_h q₁ q₂) (hcut.psi_h q₁ q₂)).trans_eq (by ring)
  have hDu_e_b : ∀ i, ∀ q ∈ S,
      |fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)) (x_c + R_loc • q.1)
        (EuclideanSpace.single i 1)| ≤ M₁ := fun i q hq ↦
    (clm_eval_single_abs_le _ i).trans (hDu_bd _ (hmap_rb q.1 hq.1 q.2 hq.2))
  have hDu_e_h : ∀ i, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2)) (x_c + R_loc • q₁.1)
          (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single i 1)| ≤
        R_loc ^ (α : ℝ) * H₁ * parabolicDist q₁ q₂ ^ (α : ℝ) :=
      fun i q₁ hq₁ q₂ hq₂ ↦
    (clm_sub_eval_single_abs_le _ _ i).trans
      ((hDu_h _ (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2) _
        (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
        (by rw [rescaled_parabolicDist_rpow hR_pos]; ring))
  have hD2_e_b : ∀ i j, ∀ q ∈ S,
      |fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2))) (x_c + R_loc • q.1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M₂ :=
    fun i j q hq ↦
      le_trans
        (clm2_eval_single_abs_le
          (fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q.2)))
            (x_c + R_loc • q.1)) i j)
        (hD2u_bd (x_c + R_loc • q.1, t₀ + R_loc ^ 2 * q.2) (hmap_rb q.1 hq.1 q.2 hq.2))
  have hD2_e_h : ∀ i j, ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2))) (x_c + R_loc • q₁.1)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2))) (x_c + R_loc • q₂.1)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        R_loc ^ (α : ℝ) * φ_R * parabolicDist q₁ q₂ ^ (α : ℝ) :=
    fun i j q₁ hq₁ q₂ hq₂ ↦
      le_trans
        (clm2_sub_eval_single_abs_le
          (fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₁.2)))
            (x_c + R_loc • q₁.1))
          (fderiv ℝ (fderiv ℝ (fun z ↦ u z (t₀ + R_loc ^ 2 * q₂.2)))
            (x_c + R_loc • q₂.1)) i j)
        ((hD2u_h (x_c + R_loc • q₁.1, t₀ + R_loc ^ 2 * q₁.2)
          (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2)
          (x_c + R_loc • q₂.1, t₀ + R_loc ^ 2 * q₂.2)
          (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
          (by rw [rescaled_parabolicDist_rpow hR_pos]; ring))
  have hM1_nn : 0 ≤ M₁ :=
    add_nonneg (div_nonneg (mul_nonneg hc10 hM₀) hh.le)
      (mul_nonneg (mul_nonneg hc11 (Real.rpow_nonneg hh.le _)) hφR)
  have hM2_nn : 0 ≤ M₂ :=
    add_nonneg (div_nonneg (mul_nonneg hc20 hM₀) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hc21 (Real.rpow_nonneg hh.le _)) hφR)
  have hH0_nn : 0 ≤ H₀ :=
    add_nonneg (div_nonneg (mul_nonneg hd00 hM₀) (Real.rpow_nonneg hh.le _))
      (mul_nonneg (mul_nonneg hd01 (sq_nonneg _)) hφR)
  have hH1_nn : 0 ≤ H₁ :=
    add_nonneg (div_nonneg (mul_nonneg hd10 hM₀) (Real.rpow_nonneg hh.le _))
      (mul_nonneg (mul_nonneg hd11 hh.le) hφR)
  have hu_rh : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
      |u (x_c + R_loc • q₁.1) (t₀ + R_loc ^ 2 * q₁.2) -
        u (x_c + R_loc • q₂.1) (t₀ + R_loc ^ 2 * q₂.2)| ≤
        R_loc ^ (α : ℝ) * H₀ * parabolicDist q₁ q₂ ^ (α : ℝ) :=
    fun q₁ hq₁ q₂ hq₂ ↦
      (hu_h _ (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2) _
        (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
        (by rw [rescaled_parabolicDist_rpow hR_pos]; ring)
  have hT1 := rhs_term1_bound (S := S) (r := r) (R := R) (Λ := Λ) (M₂ := M₂) (A₂ := A₂)
    hR_pos hΛ_ge1 hRa_leΛ hMc hM2_nn hA2_nn hP_nn
    hR2M2_P hR22a_P hN2Mc_W' hN2McK_W hφψ_b hφψ_h
    (fun i j q hq ↦ (ha_h i j _ (hmap_rb q.1 hq.1 q.2 hq.2) _ hxc_in).trans
      ((mul_le_mul_of_nonneg_left
        (rescaled_parabolicDist_origin hα1 hR_nn hR1 hR_pos hq.1.1 hq.2) hMc).trans_eq (by ring)))
    (fun i j q₁ hq₁ q₂ hq₂ ↦ (ha_h i j _ (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2) _
      (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
      (by rw [rescaled_parabolicDist_rpow hR_pos]; ring))
    hD2_e_b hD2_e_h
  have hT2 := rhs_term2_bound (S := S) (r := r) (R := R) (Λ := Λ)
    (M₁ := M₁) (H₀ := H₀) (H₁ := H₁) (A₁ := A₁) (B₀ := B₀) (B₁ := B₁)
    hR_pos hΛ_ge1 hR_leΛ hRa_leΛ hMc hM₀ hM1_nn hH0_nn hH1_nn hA1_nn hB0_nn hB1_nn hP_nn
    hM0_P hRM1_P hRaH0_P hR1aH1_P hR2Mf_P hR2aHf_P hN1Mc_W hN1McK_W hφψ_b hφψ_h
    (fun i q hq ↦ hb_bd i _ (hmap_rb q.1 hq.1 q.2 hq.2))
    (fun i q₁ hq₁ q₂ hq₂ ↦ (hb_h i _ (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2) _
      (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
      (by rw [rescaled_parabolicDist_rpow hR_pos]; ring))
    (fun q hq ↦ hc_bd _ (hmap_rb q.1 hq.1 q.2 hq.2))
    (fun q₁ hq₁ q₂ hq₂ ↦ (hc_h _ (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2) _
      (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
      (by rw [rescaled_parabolicDist_rpow hR_pos]; ring))
    (fun q hq ↦ hf_bd _ (hmap_rb q.1 hq.1 q.2 hq.2))
    (fun q₁ hq₁ q₂ hq₂ ↦ (hf_h _ (hmap_rb q₁.1 hq₁.1 q₁.2 hq₁.2) _
      (hmap_rb q₂.1 hq₂.1 q₂.2 hq₂.2)).trans_eq
      (by rw [rescaled_parabolicDist_rpow hR_pos]; ring))
    (fun q hq ↦ hu_bd _ (hmap_rb q.1 hq.1 q.2 hq.2)) hu_rh hDu_e_b hDu_e_h
  have hT3 := rhs_term3_bound (S := S) (H₀ := H₀) (B₀ := B₀)
    hKc hM₀ hB0_nn hP_nn hM0_P hRaH0_P hKc2_W hcut
    (fun q hq ↦ hu_bd _ (hmap_rb q.1 hq.1 q.2 hq.2)) hu_rh
  have hT4 := rhs_term4_bound (S := S) (M₁ := M₁) (H₀ := H₀) (H₁ := H₁)
    (A₁ := A₁) (B₀ := B₀) (B₁ := B₁)
    hR_pos hMc hKc hM₀ hA1_nn hB0_nn hB1_nn hP_nn hM0_P hRM1_P hRaH0_P hR1aH1_P
    hN2Mc_W hcut (fun i j ↦ ha_bd i j _ hxc_in)
    (fun q hq ↦ hu_bd _ (hmap_rb q.1 hq.1 q.2 hq.2)) hu_rh hDu_e_b hDu_e_h
  have hF_loc_b : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K_loc,
      ∀ s ∈ Icc (-R ^ 2) 0, ‖F y s‖ ≤ C_M * W * P := fun y hy s hs ↦ by
    rw [Real.norm_eq_abs, hF_form y hy s hs]
    exact (abs4_le (hT1.1 (y, s) ⟨hy, hs⟩) (hT2.1 (y, s) ⟨hy, hs⟩)
      (hT3.1 (y, s) ⟨hy, hs⟩) (hT4.1 (y, s) ⟨hy, hs⟩)).trans_eq (by dsimp only [C_M]; ring)
  have hF_loc_h : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K_loc,
      ∀ s₁ ∈ Icc (-R ^ 2) 0,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ K_loc,
      ∀ s₂ ∈ Icc (-R ^ 2) 0,
        ‖F y₁ s₁ - F y₂ s₂‖ ≤
          C_H * W * P * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
    intro y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂
    rw [Real.norm_eq_abs, hF_form y₁ hy₁ s₁ hs₁, hF_form y₂ hy₂ s₂ hs₂]
    exact (abs4_sub_le (hT1.2 (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
      (hT2.2 (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
      (hT3.2 (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)
      (hT4.2 (y₁, s₁) ⟨hy₁, hs₁⟩ (y₂, s₂) ⟨hy₂, hs₂⟩)).trans_eq (by dsimp only [C_H]; ring)
  have hWP : 0 ≤ W * P := mul_nonneg hW_nn hP_nn
  have hCM_nn : 0 ≤ C_M := by dsimp only [C_M]; positivity
  have hCH_nn : 0 ≤ C_H := by
    dsimp only [C_H]
    have hmax_nn : 0 ≤ max (B₁ + A₁) (B₀ + 1) := le_trans (by positivity) (le_max_right _ _)
    positivity
  have hM_nn : 0 ≤ C_M * W * P := by rw [mul_assoc]; exact mul_nonneg hCM_nn hWP
  have hH_loc_nn : 0 ≤ C_H * W * P := by rw [mul_assoc]; exact mul_nonneg hCH_nn hWP
  have hRr_pos : 0 < R - r := sub_pos.mpr hlt
  have hH_nn : 0 ≤ C_H * W * P + 2 / (R - r) * (C_M * W * P) :=
    add_nonneg hH_loc_nn (mul_nonneg (by positivity) hM_nn)
  have hsum_le : C_M * W * P + (C_H * W * P + 2 / (R - r) * (C_M * W * P)) ≤
      ((1 + 2 / (R - r)) * C_M + C_H) * W * P := by
    exact le_of_eq (by ring)
  have hcone := holder_cone_of_support_radii hr hlt hR1 hα₀ hα₁ hM_nn hH_loc_nn
    hF_supp hF_loc_b hF_loc_h
  refine ⟨C_M * W * P, C_H * W * P + 2 / (R - r) * (C_M * W * P), hM_nn, hH_nn, hsum_le,
    fun y hy s hs ↦ by simpa only [Real.norm_eq_abs] using hcone.1 y hy s hs,
    fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa only [Real.norm_eq_abs] using hcone.2 y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂⟩

end RescaledRhsHolder

end PaperLib.Analysis.NonlinearParabolicRegularity

end
