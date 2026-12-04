module

public import PaperLib.Probability.StatisticalMechanics.StochasticSixVertex.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Homogeneous Stochastic Six-Vertex Limit Shape and Convergence-in-Probability Transfer

This module formalizes the homogeneous limit shape profile for the step-initial-data stochastic
six-vertex (S6V) model, convergence-in-probability to almost-sure limit identification, boundary
base cases, and `(1, 1)` sharpness counterexamples.

## Main declarations

- `PaperLib.ProbabilityTheory.s6vHomogLimitShape`,
  `PaperLib.ProbabilityTheory.s6vHomogLimitShape_def`,
  `PaperLib.ProbabilityTheory.s6vHomogLimitShape_nonneg`,
  `PaperLib.ProbabilityTheory.s6vHomogLimitShape_le_right`,
  `PaperLib.ProbabilityTheory.max_sub_zero_le_s6vHomogLimitShape`,
  `PaperLib.ProbabilityTheory.continuousOn_s6vHomogLimitShape`: guarded limit shape profile,
  `@[simp]` boundary laws, sandwich inequalities, and continuity on `[0, ∞) × [0, ∞)`.
- `PaperLib.ProbabilityTheory.tendsto_ae_s6vHeight_of_tendstoInMeasure`,
  `PaperLib.ProbabilityTheory.ae_tendsto_s6vHeight_eq_of_tendstoInMeasure`,
  `PaperLib.ProbabilityTheory.ae_forall_tendsto_s6vHeight_eq_of_tendstoInMeasure`:
  identification of an almost-sure limit from convergence in probability.
- `PaperLib.ProbabilityTheory.ae_tendsto_s6vHeight_b2_zero`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_s6vHeight_b2_zero`,
  `PaperLib.ProbabilityTheory.ae_tendsto_s6vHeight_homog_b2_zero`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_s6vHeight_homog_b2_zero`,
  `PaperLib.ProbabilityTheory.ae_tendsto_s6vHeight_b2_one`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_s6vHeight_b2_one`,
  `PaperLib.ProbabilityTheory.ae_tendsto_s6vHeight_homog_b2_one_of_b1_lt_one`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_s6vHeight_homog_b2_one_of_b1_lt_one`,
  `PaperLib.ProbabilityTheory.not_ae_tendsto_s6vHeight_homog_one_one`,
  `PaperLib.ProbabilityTheory.not_tendstoInMeasure_s6vHeight_homog_one_one`: boundary base cases
  and `(1, 1)` sharpness counterexamples.

## References

- A. Borodin, I. Corwin, and V. Gorin, *Stochastic six-vertex model*, Duke Math. J. 165 (2016),
  563–624, DOI `10.1215/00127094-3166843`.
- N. Reshetikhin and A. Sridhar, *Limit shapes of the stochastic six vertex model*, Comm. Math.
  Phys. 363 (2018), 741–765, DOI `10.1007/s00220-018-3253-2`.
- A. Aggarwal, *Limit shapes and local statistics for the stochastic six-vertex model*, Comm.
  Math. Phys. 376 (2020), 681–746, DOI `10.1007/s00220-019-03643-w`.
- L.-H. Gwa and H. Spohn, *Six-vertex model, roughened surfaces, and an asymmetric spin
  Hamiltonian*, Phys. Rev. Lett. 68 (1992), 725–728, DOI `10.1103/physrevlett.68.725`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Homogeneous Limit Shape Profile and Deterministic Properties -/

section HomogLimitShape

/-- Homogeneous step-initial S6V hydrodynamic limit shape profile `g_{b₁, b₂}(x, y)` guarded
against division by zero along `y = 0`, `b₁ = b₂`, and `b₂ = 1`. -/
noncomputable def s6vHomogLimitShape (b₁ b₂ x y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if x ≤ 0 then y
  else if b₁ < b₂ then
    if x * (1 - b₁) ≤ y * (1 - b₂) then y - x
    else if y * (1 - b₁) ≤ x * (1 - b₂) then 0
    else (Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂))) ^ 2 / (b₂ - b₁)
  else max (y - x) 0

/-- Definitional expansion of `s6vHomogLimitShape`. -/
theorem s6vHomogLimitShape_def (b₁ b₂ x y : ℝ) :
    s6vHomogLimitShape b₁ b₂ x y =
      if y ≤ 0 then 0
      else if x ≤ 0 then y
      else if b₁ < b₂ then
        if x * (1 - b₁) ≤ y * (1 - b₂) then y - x
        else if y * (1 - b₁) ≤ x * (1 - b₂) then 0
        else (Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂))) ^ 2 / (b₂ - b₁)
      else max (y - x) 0 := by rfl

@[simp]
theorem s6vHomogLimitShape_zero_right (b₁ b₂ x : ℝ) :
    s6vHomogLimitShape b₁ b₂ x 0 = 0 := by
  rw [s6vHomogLimitShape_def]; simp

@[simp]
theorem s6vHomogLimitShape_zero_left (b₁ b₂ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    s6vHomogLimitShape b₁ b₂ 0 y = y := by
  rw [s6vHomogLimitShape_def]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · simp [hy_pos.not_ge]

/-- When `b₂ ≤ b₁` and `0 ≤ x`, the homogeneous S6V limit shape simplifies to `max (y - x) 0`. -/
theorem s6vHomogLimitShape_of_le {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    s6vHomogLimitShape b₁ b₂ x y = max (y - x) 0 := by
  rw [s6vHomogLimitShape_def]
  by_cases hy0 : y ≤ 0
  · simp [hy0, max_eq_right (by linarith : y - x ≤ 0)]
  · by_cases hx0 : x ≤ 0
    · have : x = 0 := le_antisymm hx0 hx
      subst this; simp [hy0, max_eq_left (le_of_not_ge hy0)]
    · simp [hy0, hx0, hb.not_gt]

@[simp]
theorem s6vHomogLimitShape_self (b : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    s6vHomogLimitShape b b x y = max (y - x) 0 :=
  s6vHomogLimitShape_of_le le_rfl hx y

@[simp]
theorem s6vHomogLimitShape_b2_zero {b₁ : ℝ} (hb₁ : 0 ≤ b₁) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    s6vHomogLimitShape b₁ 0 x y = max (y - x) 0 :=
  s6vHomogLimitShape_of_le hb₁ hx y

@[simp]
theorem s6vHomogLimitShape_b2_one {b₁ : ℝ} (hb₁ : b₁ < 1) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    s6vHomogLimitShape b₁ 1 x y = y := by
  rw [s6vHomogLimitShape_def]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · by_cases hx0 : x ≤ 0
    · simp [hy_pos.not_ge, hx0]
    · have h1b : 0 < 1 - b₁ := sub_pos.mpr hb₁
      have h1 : ¬ x * (1 - b₁) ≤ 0 := not_le.mpr (mul_pos (lt_of_not_ge hx0) h1b)
      have h2 : ¬ y * (1 - b₁) ≤ 0 := not_le.mpr (mul_pos hy_pos h1b)
      simp [hy_pos.not_ge, hx0, hb₁, h1, h2, Real.sq_sqrt (mul_pos hy_pos h1b).le, h1b.ne']

private lemma sqrt_div_mul_eq {y a c : ℝ} (hy : 0 ≤ y) (ha : 0 < a) (hc : 0 ≤ c) :
    Real.sqrt (y / a) * c = Real.sqrt (y * c ^ 2 / a) := by
  conv_lhs => rw [← Real.sqrt_sq hc]
  rw [← Real.sqrt_mul (div_nonneg hy ha.le), div_mul_eq_mul_div]

private lemma sqrt_div_mul_self {y a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) :
    Real.sqrt (y / a) * a = Real.sqrt (y * a) := by
  rw [sqrt_div_mul_eq hy ha ha.le, sq, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne']

/-- Nonnegativity of `s6vHomogLimitShape b₁ b₂ x y` whenever `b₂ ≤ 1`. -/
theorem s6vHomogLimitShape_nonneg {b₁ b₂ : ℝ} (hb₂ : b₂ ≤ 1) (x y : ℝ) :
    0 ≤ s6vHomogLimitShape b₁ b₂ x y := by
  rw [s6vHomogLimitShape_def]
  split_ifs with hy0 _ hlt h1 _
  · exact le_rfl
  · exact (lt_of_not_ge hy0).le
  · have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
    have hle : x * (1 - b₁) ≤ y * (1 - b₁) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) (lt_of_not_ge hy0).le)
    linarith [le_of_mul_le_mul_right hle h1b₁]
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (sub_pos.mpr hlt).le
  · exact le_max_right _ _

/-- Upper bound `s6vHomogLimitShape b₁ b₂ x y ≤ y` whenever `b₂ ≤ 1` and `0 ≤ y`. -/
theorem s6vHomogLimitShape_le_right {b₁ b₂ : ℝ} (hb₂ : b₂ ≤ 1) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    s6vHomogLimitShape b₁ b₂ x y ≤ y := by
  rw [s6vHomogLimitShape_def]
  split_ifs with hy0 hx0 hlt h1 h2
  · exact hy
  · exact le_rfl
  · linarith [lt_of_not_ge hx0]
  · exact hy
  · have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
    have h1b₂ : 0 ≤ 1 - b₂ := sub_nonneg.mpr hb₂
    have hdiff : 0 < b₂ - b₁ := sub_pos.mpr hlt
    have hv_lt : y * (1 - b₂) < x * (1 - b₁) := lt_of_not_ge h1
    have hB_lt : x * (1 - b₂) < y * (1 - b₁) := lt_of_not_ge h2
    have hlow_sq : y * (1 - b₂) ^ 2 / (1 - b₁) ≤ x * (1 - b₂) := by
      rw [div_le_iff₀ h1b₁]; nlinarith [hv_lt.le]
    have hlow : Real.sqrt (y / (1 - b₁)) * (1 - b₂) ≤ Real.sqrt (x * (1 - b₂)) := by
      rw [sqrt_div_mul_eq hy h1b₁ h1b₂]; exact Real.sqrt_le_sqrt hlow_sq
    have hsub_le : Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂)) ≤
        Real.sqrt (y / (1 - b₁)) * (b₂ - b₁) := by
      rw [← sqrt_div_mul_self hy h1b₁]; linarith
    have hsq_le : (Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂))) ^ 2 ≤
        (y / (1 - b₁)) * (b₂ - b₁) ^ 2 := by
      calc (Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂))) ^ 2
          ≤ (Real.sqrt (y / (1 - b₁)) * (b₂ - b₁)) ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hB_lt.le)) hsub_le 2
        _ = (y / (1 - b₁)) * (b₂ - b₁) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hy h1b₁.le)]
    calc (Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂))) ^ 2 / (b₂ - b₁)
        ≤ ((y / (1 - b₁)) * (b₂ - b₁) ^ 2) / (b₂ - b₁) :=
          div_le_div_of_nonneg_right hsq_le hdiff.le
      _ = y * ((b₂ - b₁) / (1 - b₁)) := by field_simp
      _ ≤ y * 1 := mul_le_mul_of_nonneg_left ((div_le_one h1b₁).mpr (by linarith)) hy
      _ = y := mul_one y
  · exact max_le (by linarith [lt_of_not_ge hx0]) hy

/-- Lower bound `max (y - x) 0 ≤ s6vHomogLimitShape b₁ b₂ x y` whenever `b₂ ≤ 1` and `0 ≤ x`. -/
theorem max_sub_zero_le_s6vHomogLimitShape {b₁ b₂ : ℝ} (hb₂ : b₂ ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (y : ℝ) :
    max (y - x) 0 ≤ s6vHomogLimitShape b₁ b₂ x y := by
  rw [s6vHomogLimitShape_def]
  split_ifs with hy0 hx0 hlt h1 h2
  · exact max_le (by linarith) le_rfl
  · have : x = 0 := le_antisymm hx0 hx
    subst this; rw [sub_zero, max_eq_left (lt_of_not_ge hy0).le]
  · have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
    have hxy : x ≤ y := le_of_mul_le_mul_right
      (h1.trans (mul_le_mul_of_nonneg_left (by linarith) (lt_of_not_ge hy0).le)) h1b₁
    rw [max_eq_left (sub_nonneg.mpr hxy)]
  · have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
    have hyx : y ≤ x := le_of_mul_le_mul_right
      (h2.trans (mul_le_mul_of_nonneg_left (by linarith) (lt_of_not_ge hx0).le)) h1b₁
    rw [max_eq_right (sub_nonpos.mpr hyx)]
  · have hy_pos := lt_of_not_ge hy0; have hx_pos := lt_of_not_ge hx0
    have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
    have h1b₂ : 0 ≤ 1 - b₂ := sub_nonneg.mpr hb₂
    have hdiff : 0 < b₂ - b₁ := sub_pos.mpr hlt
    refine max_le ((le_div_iff₀ hdiff).mpr ?_) (div_nonneg (sq_nonneg _) hdiff.le)
    set A := y * (1 - b₁); set B := x * (1 - b₂); set u := x * (1 - b₁); set v := y * (1 - b₂)
    have hA : 0 ≤ A := mul_nonneg hy_pos.le h1b₁.le
    have hB : 0 ≤ B := mul_nonneg hx_pos.le h1b₂
    have hu : 0 ≤ u := mul_nonneg hx_pos.le h1b₁.le
    have hv : 0 ≤ v := mul_nonneg hy_pos.le h1b₂
    have hamgm : 2 * (Real.sqrt A * Real.sqrt B) ≤ u + v := by
      have hsqrt : Real.sqrt A * Real.sqrt B = Real.sqrt u * Real.sqrt v := by
        rw [← Real.sqrt_mul hA, show A * B = u * v by dsimp [A, B, u, v]; ring, Real.sqrt_mul hu]
      rw [hsqrt]
      nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]
    have hid : (y - x) * (b₂ - b₁) = A + B - (u + v) := by dsimp [A, B, u, v]; ring
    have hsq : (Real.sqrt A - Real.sqrt B) ^ 2 = A + B - 2 * (Real.sqrt A * Real.sqrt B) := by
      nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith only [hid, hsq, hamgm]
  · exact le_rfl

private theorem s6vHomogLimitShape_eq_curved_on {b₁ b₂ x y : ℝ} (hb₂ : b₂ ≤ 1) (hlt : b₁ < b₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : y * (1 - b₂) ≤ x * (1 - b₁))
    (h2 : x * (1 - b₂) ≤ y * (1 - b₁)) :
    s6vHomogLimitShape b₁ b₂ x y =
      (Real.sqrt (y * (1 - b₁)) - Real.sqrt (x * (1 - b₂))) ^ 2 / (b₂ - b₁) := by
  have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
  have h1b₂ : 0 ≤ 1 - b₂ := sub_nonneg.mpr hb₂
  rw [s6vHomogLimitShape_def]
  by_cases hy0 : y ≤ 0
  · have : y = 0 := le_antisymm hy0 hy
    subst this
    have hx0' : x * (1 - b₂) = 0 := le_antisymm (by simpa using h2) (mul_nonneg hx h1b₂)
    simp [hx0']
  · by_cases hx0 : x ≤ 0
    · have : x = 0 := le_antisymm hx0 hx; subst this
      have hy_pos := lt_of_not_ge hy0
      have hb2_eq : b₂ = 1 := by
        by_contra hne
        have : 0 < y * (1 - b₂) :=
          mul_pos hy_pos (lt_of_le_of_ne h1b₂ fun h ↦ hne (by linarith))
        linarith
      subst hb2_eq
      simp only [hy0, ↓reduceIte, le_refl, zero_mul, sub_self, Real.sqrt_zero, sub_zero]
      rw [Real.sq_sqrt (mul_pos hy_pos h1b₁).le, mul_div_cancel_right₀ y h1b₁.ne']
    · by_cases hle1 : x * (1 - b₁) ≤ y * (1 - b₂)
      · have hx_eq : x = y * (1 - b₂) / (1 - b₁) :=
          (eq_div_iff h1b₁.ne').mpr (le_antisymm hle1 h1)
        subst hx_eq
        have hsqrt2 : Real.sqrt (y * (1 - b₂) / (1 - b₁) * (1 - b₂)) =
            Real.sqrt (y / (1 - b₁)) * (1 - b₂) := by
          rw [sqrt_div_mul_eq hy h1b₁ h1b₂]; congr 1; ring
        simp only [hy0, ↓reduceIte, hx0, hlt, hle1]
        rw [← sqrt_div_mul_self hy h1b₁, hsqrt2, ← mul_sub,
          show (1 - b₁) - (1 - b₂) = b₂ - b₁ by ring, mul_pow,
          Real.sq_sqrt (div_nonneg hy h1b₁.le)]
        field_simp; ring
      · by_cases hle2 : y * (1 - b₁) ≤ x * (1 - b₂)
        · have h2eq : x * (1 - b₂) = y * (1 - b₁) := le_antisymm h2 hle2
          simp [hy0, hx0, hlt, hle1, h2eq]
        · simp [hy0, hx0, hlt, hle1, hle2]

/-- For any `b₁, b₂ : ℝ` with `b₂ ≤ 1` (in particular all `b₁, b₂ ∈ [0, 1]`), the homogeneous limit
shape profile `(x, y) ↦ s6vHomogLimitShape b₁ b₂ x y` is continuous on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_s6vHomogLimitShape {b₁ b₂ : ℝ} (hb₂ : b₂ ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ s6vHomogLimitShape b₁ b₂ p.1 p.2)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  let S : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
  have hS_closed : IsClosed S := isClosed_Ici.prod isClosed_Ici
  by_cases hlt : b₁ < b₂
  · let R₁ : Set (ℝ × ℝ) := {p ∈ S | p.1 * (1 - b₁) ≤ p.2 * (1 - b₂)}
    let R₂ : Set (ℝ × ℝ) := {p ∈ S | p.2 * (1 - b₁) ≤ p.1 * (1 - b₂)}
    let R₃ : Set (ℝ × ℝ) :=
      {p ∈ S | p.2 * (1 - b₂) ≤ p.1 * (1 - b₁) ∧ p.1 * (1 - b₂) ≤ p.2 * (1 - b₁)}
    have hc₁ : Continuous (fun p : ℝ × ℝ ↦ p.1 * (1 - b₁)) := continuous_fst.mul continuous_const
    have hc₂ : Continuous (fun p : ℝ × ℝ ↦ p.2 * (1 - b₂)) := continuous_snd.mul continuous_const
    have hc₃ : Continuous (fun p : ℝ × ℝ ↦ p.2 * (1 - b₁)) := continuous_snd.mul continuous_const
    have hc₄ : Continuous (fun p : ℝ × ℝ ↦ p.1 * (1 - b₂)) := continuous_fst.mul continuous_const
    have hR₁_closed : IsClosed R₁ := hS_closed.inter (isClosed_le hc₁ hc₂)
    have hR₂_closed : IsClosed R₂ := hS_closed.inter (isClosed_le hc₃ hc₄)
    have hR₃_closed : IsClosed R₃ :=
      hS_closed.inter ((isClosed_le hc₂ hc₁).inter (isClosed_le hc₄ hc₃))
    have hSunion : S = R₁ ∪ (R₂ ∪ R₃) := by
      ext ⟨x, y⟩
      simp only [mem_union, mem_ofPred_eq, S, mem_prod, mem_Ici, R₁, R₂, R₃]
      refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases h1 : x * (1 - b₁) ≤ y * (1 - b₂)
        · exact Or.inl ⟨⟨hx, hy⟩, h1⟩
        · by_cases h2 : y * (1 - b₁) ≤ x * (1 - b₂)
          · exact Or.inr (Or.inl ⟨⟨hx, hy⟩, h2⟩)
          · exact Or.inr (Or.inr ⟨⟨hx, hy⟩, (not_le.mp h1).le, (not_le.mp h2).le⟩)
      · rcases h with h | h | h <;> exact h.1
    have hC₁ : ContinuousOn (fun p : ℝ × ℝ ↦ s6vHomogLimitShape b₁ b₂ p.1 p.2) R₁ := by
      refine (continuous_snd.sub continuous_fst).continuousOn.congr ?_
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h1⟩; dsimp only
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
        simp only [zero_mul] at h1
        have : x = 0 := le_antisymm (by nlinarith only [h1, h1b₁]) hx; subst this; simp
      · by_cases hx0 : x ≤ 0
        · have : x = 0 := le_antisymm hx0 hx; subst this; simp [hy_pos.le]
        · rw [s6vHomogLimitShape_def]; simp [hy_pos.not_ge, hx0, hlt, h1]
    have hC₂ : ContinuousOn (fun p : ℝ × ℝ ↦ s6vHomogLimitShape b₁ b₂ p.1 p.2) R₂ := by
      refine (continuousOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h2⟩; dsimp only; rw [s6vHomogLimitShape_def]
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp
      · have h1b₁ : 0 < 1 - b₁ := sub_pos.mpr (lt_of_lt_of_le hlt hb₂)
        have hx0 : ¬ x ≤ 0 := fun hle ↦ by
          have : x = 0 := le_antisymm hle hx; subst this
          have : 0 < y * (1 - b₁) := mul_pos hy_pos h1b₁; linarith
        have hnot1 : ¬ x * (1 - b₁) ≤ y * (1 - b₂) := fun h1 ↦ by
          have hlt1 : y * (1 - b₂) < y * (1 - b₁) := mul_lt_mul_of_pos_left (by linarith) hy_pos
          have hlt2 : x * (1 - b₂) < x * (1 - b₁) :=
            mul_lt_mul_of_pos_left (by linarith) (lt_of_not_ge hx0)
          linarith
        simp [hy_pos.not_ge, hx0, hlt, hnot1, h2]
    have hC₃ : ContinuousOn (fun p : ℝ × ℝ ↦ s6vHomogLimitShape b₁ b₂ p.1 p.2) R₃ := by
      let F : ℝ × ℝ → ℝ := fun p ↦
        (Real.sqrt (p.2 * (1 - b₁)) - Real.sqrt (p.1 * (1 - b₂))) ^ 2 / (b₂ - b₁)
      have hFc : Continuous F :=
        (((Real.continuous_sqrt.comp hc₃).sub (Real.continuous_sqrt.comp hc₄)).pow 2).div_const _
      refine hFc.continuousOn.congr ?_
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h1, h2⟩
      exact s6vHomogLimitShape_eq_curved_on hb₂ hlt hx hy h1 h2
    change ContinuousOn _ S; rw [hSunion]
    exact hC₁.union_of_isClosed (hC₂.union_of_isClosed hC₃ hR₂_closed hR₃_closed)
      hR₁_closed (hR₂_closed.union hR₃_closed)
  · refine ((continuous_snd.sub continuous_fst).max
      (continuous_const (y := (0 : ℝ)))).continuousOn.congr ?_
    rintro ⟨x, y⟩ ⟨hx, _⟩; exact s6vHomogLimitShape_of_le (not_lt.mp hlt) hx y

end HomogLimitShape

/-! ### 2. Transfer from Convergence in Probability to Almost-Sure Convergence -/

section Transfer

private theorem tendsto_natFloor_mul_div {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 x) := by
  have hsub : Tendsto (fun n : ℕ ↦ x - (n : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * x)
    rw [le_div_iff₀ hnp, sub_mul, inv_mul_cancel₀ hnp.ne']; linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hnp).mpr (by simpa [mul_comm] using Nat.floor_le (mul_nonneg hnp.le hx))

/-- For arbitrary inhomogeneous weight fields `b₁, b₂ : ℕ → ℕ → ℝ`, if the rescaled step-initial
S6V height converges almost surely to `gval` and simultaneously converges in probability to
`fval`, then `gval = fval`. -/
theorem tendsto_ae_s6vHeight_of_tendstoInMeasure {b₁ b₂ : ℕ → ℕ → ℝ} {x y gval fval : ℝ}
    (h_ae : ∀ᵐ ω ∂s6vMeasure b₁ b₂,
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 gval))
    (h_prob : TendstoInMeasure (s6vMeasure b₁ b₂)
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ fval)) :
    gval = fval := by
  obtain ⟨ns, hns, hsub⟩ := h_prob.exists_seq_tendsto_ae
  obtain ⟨ω, hω_ae, hω_sub⟩ := (h_ae.and hsub).exists
  exact tendsto_nhds_unique (hω_ae.comp hns.tendsto_atTop) hω_sub

/-- Almost-sure limit identification: under the hypotheses of
`tendsto_ae_s6vHeight_of_tendstoInMeasure`, the rescaled S6V height converges almost surely to
`fval`. -/
theorem ae_tendsto_s6vHeight_eq_of_tendstoInMeasure {b₁ b₂ : ℕ → ℕ → ℝ} {x y gval fval : ℝ}
    (h_ae : ∀ᵐ ω ∂s6vMeasure b₁ b₂,
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 gval))
    (h_prob : TendstoInMeasure (s6vMeasure b₁ b₂)
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ fval)) :
    ∀ᵐ ω ∂s6vMeasure b₁ b₂,
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 fval) := by
  have heq : gval = fval := tendsto_ae_s6vHeight_of_tendstoInMeasure h_ae h_prob
  rwa [← heq]

/-- Simultaneous almost-sure limit identification: for arbitrary weight fields
`b₁, b₂ : ℕ → ℕ → ℝ`, if on a single full-measure event the rescaled step-initial S6V height
converges to `g x y` for all `x, y ≥ 0` and converges in probability to `f x y` at each
`x, y ≥ 0`, then `g x y = f x y` for all `x, y ≥ 0` and simultaneous almost-sure convergence
holds with limit `f x y`. -/
theorem ae_forall_tendsto_s6vHeight_eq_of_tendstoInMeasure {b₁ b₂ : ℕ → ℕ → ℝ}
    {g f : ℝ → ℝ → ℝ}
    (h_ae : ∀ᵐ ω ∂s6vMeasure b₁ b₂,
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
          atTop (𝓝 (g x y)))
    (h_prob : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      TendstoInMeasure (s6vMeasure b₁ b₂)
        (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (fun _ ↦ f x y)) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g x y = f x y) ∧
      ∀ᵐ ω ∂s6vMeasure b₁ b₂,
        ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
            atTop (𝓝 (f x y)) := by
  have heq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g x y = f x y := fun x y hx hy ↦
    tendsto_ae_s6vHeight_of_tendstoInMeasure (h_ae.mono fun _ hω ↦ hω x y hx hy)
      (h_prob x y hx hy)
  refine ⟨heq, h_ae.mono fun ω hω x y hx hy ↦ ?_⟩
  rw [← heq x y hx hy]
  exact hω x y hx hy

end Transfer

/-! ### 3. Boundary Base Cases and Sharpness Counterexample -/

section BoundaryBaseCases

private lemma aestronglyMeasurable_s6vHeight_rescaled (b₁ b₂ : ℕ → ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    AEStronglyMeasurable
      (fun ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      (s6vMeasure b₁ b₂) :=
  ((measurable_from_top.comp (measurable_s6vHeight ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊)).div_const
    (n : ℝ)).aestronglyMeasurable

/-- Base case `b₂ ≡ 0` (arbitrary `b₁`): almost-sure convergence of the rescaled S6V height to
`max (y - x) 0` for all `0 ≤ x` and `0 ≤ y`. -/
theorem ae_tendsto_s6vHeight_b2_zero (b₁ : ℕ → ℕ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 0),
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 (max (y - x) 0)) := by
  have hdet : Tendsto
      (fun n : ℕ ↦ max (((⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ)) - ((⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ))) 0)
      atTop (𝓝 (max (y - x) 0)) :=
    ((tendsto_natFloor_mul_div hy).sub (tendsto_natFloor_mul_div hx)).max tendsto_const_nhds
  filter_upwards [ae_s6vHeight_eq_sub_min_of_b2_zero b₁] with ω hω
  refine hdet.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hω]
  rcases le_total ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ with hxy | hyx
  · have hxy' : (⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ) ≤ (⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hxy) hnp.le
    rw [min_eq_left hxy, Nat.cast_sub hxy, sub_div, max_eq_left (sub_nonneg.mpr hxy')]
  · have hyx' : (⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ) ≤ (⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hyx) hnp.le
    rw [min_eq_right hyx, Nat.sub_self, Nat.cast_zero, zero_div, max_eq_right (sub_nonpos.mpr hyx')]

/-- **Unconditional base case (`b₂ ≡ 0`, arbitrary `b₁`)**: convergence in probability of the
rescaled S6V height to `max (y - x) 0` for all `0 ≤ x` and `0 ≤ y`. -/
theorem tendstoInMeasure_s6vHeight_b2_zero (b₁ : ℕ → ℕ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    TendstoInMeasure (s6vMeasure b₁ (fun _ _ ↦ 0))
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ max (y - x) 0) :=
  tendstoInMeasure_of_tendsto_ae (aestronglyMeasurable_s6vHeight_rescaled b₁ _ x y)
    (ae_tendsto_s6vHeight_b2_zero b₁ hx hy)

/-- **Unconditional homogeneous base case (`b₂ = 0`, `0 ≤ b₁`)**: almost-sure convergence to
`s6vHomogLimitShape b₁ 0 x y`. -/
theorem ae_tendsto_s6vHeight_homog_b2_zero {b₁ : ℝ} (hb₁ : 0 ≤ b₁) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    ∀ᵐ ω ∂s6vMeasure (fun _ _ ↦ b₁) (fun _ _ ↦ 0),
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 (s6vHomogLimitShape b₁ 0 x y)) := by
  simpa only [s6vHomogLimitShape_b2_zero hb₁ hx y] using
    ae_tendsto_s6vHeight_b2_zero (fun _ _ ↦ b₁) hx hy

/-- **Unconditional homogeneous base case (`b₂ = 0`, `0 ≤ b₁`)**: convergence in probability to
`s6vHomogLimitShape b₁ 0 x y`. -/
theorem tendstoInMeasure_s6vHeight_homog_b2_zero {b₁ : ℝ} (hb₁ : 0 ≤ b₁) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    TendstoInMeasure (s6vMeasure (fun _ _ ↦ b₁) (fun _ _ ↦ 0))
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ s6vHomogLimitShape b₁ 0 x y) := by
  simpa only [s6vHomogLimitShape_b2_zero hb₁ hx y] using
    tendstoInMeasure_s6vHeight_b2_zero (fun _ _ ↦ b₁) hx hy

/-- **Unconditional base case (`b₂ ≡ 1`, arbitrary `b₁`)**: almost-sure convergence of the rescaled
S6V height to `y` for all `x : ℝ` and `0 ≤ y`. -/
theorem ae_tendsto_s6vHeight_b2_one (b₁ : ℕ → ℕ → ℝ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 1),
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 y) := by
  filter_upwards [ae_s6vHeight_eq_of_b2_one b₁] with ω hω
  exact (tendsto_natFloor_mul_div hy).congr fun n ↦ by rw [hω]

/-- **Unconditional base case (`b₂ ≡ 1`, arbitrary `b₁`)**: convergence in probability of the
rescaled S6V height to `y` for all `x : ℝ` and `0 ≤ y`. -/
theorem tendstoInMeasure_s6vHeight_b2_one (b₁ : ℕ → ℕ → ℝ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    TendstoInMeasure (s6vMeasure b₁ (fun _ _ ↦ 1))
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ y) :=
  tendstoInMeasure_of_tendsto_ae (aestronglyMeasurable_s6vHeight_rescaled b₁ _ x y)
    (ae_tendsto_s6vHeight_b2_one b₁ x hy)

/-- **Unconditional homogeneous base case (`b₂ = 1`, `b₁ < 1`)**: almost-sure convergence to
`s6vHomogLimitShape b₁ 1 x y`. -/
theorem ae_tendsto_s6vHeight_homog_b2_one_of_b1_lt_one {b₁ : ℝ} (hb₁ : b₁ < 1) (x : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ ω ∂s6vMeasure (fun _ _ ↦ b₁) (fun _ _ ↦ 1),
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 (s6vHomogLimitShape b₁ 1 x y)) := by
  simpa only [s6vHomogLimitShape_b2_one hb₁ x hy] using
    ae_tendsto_s6vHeight_b2_one (fun _ _ ↦ b₁) x hy

/-- **Unconditional homogeneous base case (`b₂ = 1`, `b₁ < 1`)**: convergence in probability to
`s6vHomogLimitShape b₁ 1 x y`. -/
theorem tendstoInMeasure_s6vHeight_homog_b2_one_of_b1_lt_one {b₁ : ℝ} (hb₁ : b₁ < 1)
    {x y : ℝ} (hy : 0 ≤ y) :
    TendstoInMeasure (s6vMeasure (fun _ _ ↦ b₁) (fun _ _ ↦ 1))
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ s6vHomogLimitShape b₁ 1 x y) := by
  simpa only [s6vHomogLimitShape_b2_one hb₁ x hy] using
    tendstoInMeasure_s6vHeight_b2_one (fun _ _ ↦ b₁) x hy

/-- **Sharpness counterexample (`b₁ = b₂ = 1`, a.s. convergence)**: at `(b₁, b₂) = (1, 1)` and
`(x, y) = (1, 1)`, `s6vHomogLimitShape 1 1 1 1 = 0` whereas `s6vHeight ω n n / n = 1` almost
surely for all `n ≥ 1`, refuting almost-sure convergence to `s6vHomogLimitShape 1 1 1 1`. -/
theorem not_ae_tendsto_s6vHeight_homog_one_one :
    ¬ ∀ᵐ ω ∂s6vMeasure (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)),
      Tendsto (fun n : ℕ ↦ (s6vHeight ω ⌊(n : ℝ) * 1⌋₊ ⌊(n : ℝ) * 1⌋₊ : ℝ) / (n : ℝ))
        atTop (𝓝 (s6vHomogLimitShape 1 1 1 1)) := by
  intro h_ae
  have h1 := ae_tendsto_s6vHeight_b2_one (fun _ _ ↦ (1 : ℝ)) 1 zero_le_one
  obtain ⟨ω, hω0, hω1⟩ := (h_ae.and h1).exists
  have h01 : s6vHomogLimitShape 1 1 1 1 = 1 := tendsto_nhds_unique hω0 hω1
  simp at h01

/-- **Sharpness counterexample (`b₁ = b₂ = 1`, convergence in probability)**: at
`(b₁, b₂) = (1, 1)` and `(x, y) = (1, 1)`, `s6vHeight ω n n / n` fails to converge in
probability to `s6vHomogLimitShape 1 1 1 1 = 0`. -/
theorem not_tendstoInMeasure_s6vHeight_homog_one_one :
    ¬ TendstoInMeasure (s6vMeasure (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)))
      (fun (n : ℕ) ω ↦ (s6vHeight ω ⌊(n : ℝ) * 1⌋₊ ⌊(n : ℝ) * 1⌋₊ : ℝ) / (n : ℝ))
      atTop (fun _ ↦ s6vHomogLimitShape 1 1 1 1) := by
  intro h_prob
  have h01 : (1 : ℝ) = s6vHomogLimitShape 1 1 1 1 :=
    tendsto_ae_s6vHeight_of_tendstoInMeasure
      (ae_tendsto_s6vHeight_b2_one (fun _ _ ↦ (1 : ℝ)) 1 zero_le_one) h_prob
  simp at h01

end BoundaryBaseCases

end PaperLib.ProbabilityTheory
