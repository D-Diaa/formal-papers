module

public import PaperLib.Probability.SelfNormalized.BoundedMaximal
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi

/-!
# Self-Normalized Bounded-Increment Maximal Bound

Proves `ProbabilityTheory.bounded_selfNorm_max_bound`, the self-normalized maximal bound for i.i.d.
bounded real random variables with controlled first three moments, via quadratic exponential
tilting and slicing of the random denominator `selfNormSqSum`.

## Main declarations

- `ProbabilityTheory.infinitePi_map_fin`
- `ProbabilityTheory.walkPrefixMax_eq_finPartialSumMax`
- `ProbabilityTheory.measurable_finPartialSumMax`
- `ProbabilityTheory.bounded_selfNorm_max_bound`
-/

@[expose] public section

open Finset Filter MeasureTheory PaperLib.Probability Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Self-normalized bounded-increment maximal bound -/

section BoundedSelfNorm

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ ν)`, the first `k` coordinates have law
`Measure.pi (fun _ : Fin k ↦ ν)`. -/
theorem infinitePi_map_fin {ν : Measure ℝ} [IsProbabilityMeasure ν] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun (ω : ℕ → ℝ) (i : Fin k) ↦ ω i.val) =
      Measure.pi (fun _ : Fin k ↦ ν) := by
  have hind : iIndepFun (fun (i : Fin k) (ω : ℕ → ℝ) ↦ ω i.val)
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ u ↦ u) (fun _ ↦ measurable_id)).precomp
      Fin.val_injective
  have h1 := hind.map_fun_eq_infinitePi_map (fun (i : Fin k) ↦ measurable_pi_apply i.val)
  refine h1.trans ?_
  rw [Measure.infinitePi_eq_pi]
  congr 1; funext i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i.val).map_eq

/-- Identification of `walkPrefixMax f k a` with `finPartialSumMax (fun i : Fin k ↦ f i.val a)`
for `1 ≤ k`. -/
theorem walkPrefixMax_eq_finPartialSumMax {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    (f : ℕ → α → ℝ) (a : α) :
    walkPrefixMax f k a = finPartialSumMax (fun i : Fin k ↦ f i.val a) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  rw [walkPrefixMax_def, finPartialSumMax_def]
  refine Finset.sup'_congr _ rfl fun r hr ↦ ?_
  rw [walkSum_def]
  have hlt : r ≤ m + 1 := (Finset.mem_Icc.mp hr).2
  let emb : Fin r ↪ Fin (m + 1) := Fin.castLEEmb hlt
  have himg : Finset.univ.map emb = Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < r) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      emb, Fin.castLEEmb_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩⟩
  rw [← himg, Finset.sum_map]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ f j a) r).symm

/-- Measurability of `finPartialSumMax` on `Fin k → ℝ` for `1 ≤ k`. -/
theorem measurable_finPartialSumMax {k : ℕ} (hk : 1 ≤ k) :
    Measurable (fun y : Fin k → ℝ ↦ finPartialSumMax y) := by
  let f : ℕ → (Fin k → ℝ) → ℝ := fun j y ↦ if h : j < k then y ⟨j, h⟩ else 0
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ by
    dsimp only [f]
    split_ifs with hj
    · exact measurable_pi_apply (⟨j, hj⟩ : Fin k)
    · exact measurable_const
  have heq : (fun y : Fin k → ℝ ↦ finPartialSumMax y) = walkPrefixMax f k := by
    ext y
    rw [walkPrefixMax_eq_finPartialSumMax hk f y]
    congr 1; ext i; simp [f, i.isLt]
  rw [heq]
  exact measurable_walkPrefixMax hf_meas k

/-- Quadratic tilting decreases the second moment: for `s ≤ 0` and `φ(u) = s * min (u^2) (x⁻¹^2)`,
`∫ u^2 ∂ν_s ≤ ∫ u^2 ∂μ` when `|u| ≤ x⁻¹` `μ`-a.e. -/
private lemma quadTilt_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x s : ℝ} (hs : s ≤ 0) (hsupp : ∀ᵐ u ∂μ, |u| ≤ x⁻¹)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ u, |φ u| ≤ M)
    (hφ_ae : ∀ᵐ u ∂μ, φ u = s * u ^ 2) :
    let Z := ∫ u, Real.exp (φ u) ∂μ
    let ν := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
    ∫ u, u ^ 2 ∂ν ≤ ∫ u, u ^ 2 ∂μ := by
  intro Z ν
  set m2 := ∫ u, u ^ 2 ∂μ
  have hZ_int : Integrable (fun u ↦ Real.exp (φ u)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hφ_meas).aestronglyMeasurable
      (Real.exp M) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2)
  have hZ_pos : 0 < Z :=
    (Real.exp_pos (-M)).trans_le <|
      (by simp : Real.exp (-M) = ∫ _u, Real.exp (-M) ∂μ).trans_le
        (integral_mono (integrable_const _) hZ_int fun u ↦
          Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).1)
  have hu2_int : Integrable (fun u : ℝ ↦ u ^ 2) μ :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (x⁻¹ ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have hexp_u2_int : Integrable (fun u : ℝ ↦ Real.exp (φ u) * u ^ 2) μ :=
    Integrable.mono' (hu2_int.const_mul (Real.exp M))
      ((Real.continuous_exp.measurable.comp hφ_meas).mul
        (continuous_pow 2).measurable).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2) (sq_nonneg _))
  have hcov_nonpos : ∫ u, (u ^ 2 - m2) * (Real.exp (φ u) - Real.exp (s * m2)) ∂μ ≤ 0 := by
    have hpt : ∀ᵐ u ∂μ, (u ^ 2 - m2) * (Real.exp (φ u) - Real.exp (s * m2)) ≤ 0 :=
      hφ_ae.mono fun u hu ↦ by
        rw [hu]
        rcases le_or_gt (u ^ 2) m2 with hle | hgt
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle hs)))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le)
            (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hgt.le hs)))
    exact integral_nonpos_of_ae hpt
  have hexpand : ∫ u, (u ^ 2 - m2) * (Real.exp (φ u) - Real.exp (s * m2)) ∂μ =
      (∫ u, Real.exp (φ u) * u ^ 2 ∂μ) - m2 * Z := by
    have hfun : (fun u : ℝ ↦ (u ^ 2 - m2) * (Real.exp (φ u) - Real.exp (s * m2))) =
        fun u ↦ (Real.exp (φ u) * u ^ 2 - Real.exp (s * m2) * u ^ 2) -
          (m2 * Real.exp (φ u) - m2 * Real.exp (s * m2)) := by ext u; ring
    have hint1 : Integrable (fun u : ℝ ↦ Real.exp (φ u) * u ^ 2 - Real.exp (s * m2) * u ^ 2) μ :=
      hexp_u2_int.sub (hu2_int.const_mul _)
    have hint2 : Integrable (fun u : ℝ ↦ m2 * Real.exp (φ u) - m2 * Real.exp (s * m2)) μ :=
      (hZ_int.const_mul m2).sub (integrable_const _)
    rw [hfun, integral_sub hint1 hint2, integral_sub hexp_u2_int (hu2_int.const_mul _),
      integral_sub (hZ_int.const_mul m2) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [m2, Z]; ring
  rw [integral_expTilted (μ := μ) hφ_meas hφ_bd (fun u ↦ u ^ 2), div_le_iff₀ hZ_pos]
  linarith [hcov_nonpos, hexpand]

/-- Moment estimates under the quadratic tilt `φ(u) = s * min (u^2) (x⁻¹^2)` with
`s = -4 * x^2 / ν`. -/
private lemma quadTilt_moment_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {D x : ℝ} (hD : 1 ≤ D) (hx : 1 ≤ x)
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ x⁻¹)
    (hnu_lo : 1 / 2 ≤ (k : ℝ) * ∫ u, u ^ 2 ∂μ)
    (hmean : (k : ℝ) * |∫ u, u ∂μ| ≤ D / x)
    (hcube : (k : ℝ) * ∫ u, |u| ^ 3 ∂μ ≤ D / x ^ 3) :
    let ν0 := (k : ℝ) * ∫ u, u ^ 2 ∂μ
    let s := -4 * x ^ 2 / ν0
    let φ : ℝ → ℝ := fun u ↦ s * min (u ^ 2) (x⁻¹ ^ 2)
    let Z := ∫ u, Real.exp (φ u) ∂μ
    let ν := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
    Z ^ k ≤ Real.exp (-4 * x ^ 2 + 32 * D) ∧
    (k : ℝ) * ∫ u, u ^ 2 ∂ν ≤ ν0 ∧
    ν0 - 16 * Real.exp 8 * D / x ^ 2 ≤ (k : ℝ) * ∫ u, u ^ 2 ∂ν ∧
    (k : ℝ) * |∫ u, u ∂ν| ≤ (1 + 16 * Real.exp 8) * D / x ∧
    (k : ℝ) * ∫ u, |u| ^ 3 ∂ν ≤ Real.exp 8 * D / x ^ 3 := by
  intro ν0 s φ Z ν
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx_pos : 0 < x := by linarith
  have hν0_pos : 0 < ν0 := by linarith
  have hs_nonpos : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hν0_pos.le
  have hs_abs : |s| ≤ 8 * x ^ 2 := by
    rw [abs_of_nonpos hs_nonpos]
    have : 4 * x ^ 2 / ν0 ≤ 4 * x ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hnu_lo
    dsimp only [s]; linarith [show -(-4 * x ^ 2 / ν0) = 4 * x ^ 2 / ν0 by ring]
  have hφ_meas : Measurable φ :=
    ((continuous_pow 2).measurable.min measurable_const).const_mul s
  have hφ_nonpos : ∀ u, φ u ≤ 0 := fun u ↦
    mul_nonpos_of_nonpos_of_nonneg hs_nonpos (le_min (sq_nonneg u) (sq_nonneg _))
  have hφ_bd : ∀ u, |φ u| ≤ 8 := fun u ↦ by
    dsimp only [φ]
    rw [abs_mul, abs_of_nonneg (le_min (sq_nonneg u) (sq_nonneg _))]
    calc |s| * min (u ^ 2) (x⁻¹ ^ 2) ≤ (8 * x ^ 2) * (x⁻¹ ^ 2) :=
          mul_le_mul hs_abs (min_le_right _ _) (le_min (sq_nonneg _) (sq_nonneg _)) (by positivity)
      _ = 8 := by field_simp [hx_pos.ne']
  have hφ_ae : ∀ᵐ u ∂μ, φ u = s * u ^ 2 :=
    hsupp.mono fun u hu ↦ by
      have hsq : u ^ 2 ≤ x⁻¹ ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      dsimp only [φ]; rw [min_eq_left hsq]
  have hu1_int : Integrable (fun u : ℝ ↦ u) μ :=
    Integrable.of_bound aestronglyMeasurable_id x⁻¹
      (hsupp.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
  have hu2_int : Integrable (fun u : ℝ ↦ u ^ 2) μ :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (x⁻¹ ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have hu3_int : Integrable (fun u : ℝ ↦ |u| ^ 3) μ :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (x⁻¹ ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  have hu4_int : Integrable (fun u : ℝ ↦ u ^ 4) μ :=
    Integrable.of_bound (continuous_pow 4).aestronglyMeasurable (x⁻¹ ^ 4)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h4 : u ^ 4 = |u| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [h4]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 4)
  have hZ_int : Integrable (fun u ↦ Real.exp (φ u)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hφ_meas).aestronglyMeasurable
      (Real.exp 8) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2)
  have hZ_ge : Real.exp (-8) ≤ Z :=
    (by simp : Real.exp (-8) = ∫ _u, Real.exp (-8) ∂μ).trans_le
      (integral_mono (integrable_const _) hZ_int fun u ↦
        Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).1)
  have hZ_pos : 0 < Z := (Real.exp_pos (-8)).trans_le hZ_ge
  have h4th : (k : ℝ) * ∫ u, u ^ 4 ∂μ ≤ D / x ^ 4 := by
    have hpt : ∀ᵐ u ∂μ, u ^ 4 ≤ x⁻¹ * |u| ^ 3 :=
      hsupp.mono fun u hu ↦ by
        have h4eq : u ^ 4 = |u| * |u| ^ 3 := by
          have h1 : u ^ 4 = |u| ^ 4 := by
            rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
          rw [h1, show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
        rw [h4eq]
        exact mul_le_mul_of_nonneg_right hu (by positivity)
    have hm := integral_mono_ae hu4_int (hu3_int.const_mul x⁻¹) hpt
    rw [integral_const_mul] at hm
    calc (k : ℝ) * ∫ u, u ^ 4 ∂μ ≤ (k : ℝ) * (x⁻¹ * ∫ u, |u| ^ 3 ∂μ) :=
          mul_le_mul_of_nonneg_left hm hk_pos.le
      _ = x⁻¹ * ((k : ℝ) * ∫ u, |u| ^ 3 ∂μ) := by ring
      _ ≤ x⁻¹ * (D / x ^ 3) := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = D / x ^ 4 := by field_simp [hx_pos.ne']
  -- 1. MGF upper bound Z^k ≤ exp (-4 * x^2 + 32 * D)
  have hZk_le : Z ^ k ≤ Real.exp (-4 * x ^ 2 + 32 * D) := by
    have hZ_le : Z ≤ 1 + s * ∫ u, u ^ 2 ∂μ + s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ := by
      have hpt : ∀ᵐ u ∂μ, Real.exp (φ u) ≤ 1 + s * u ^ 2 + s ^ 2 / 2 * u ^ 4 :=
        hφ_ae.mono fun u hu ↦ by
          have hle := exp_le_one_add_add_sq_div_two_of_nonpos (hu ▸ hφ_nonpos u)
          rw [hu]; linarith [show (s * u ^ 2) ^ 2 / 2 = s ^ 2 / 2 * u ^ 4 by ring]
      have h12 : Integrable (fun u : ℝ ↦ (1 : ℝ) + s * u ^ 2) μ :=
        (integrable_const (1 : ℝ)).add (hu2_int.const_mul s)
      have hm := integral_mono_ae hZ_int (h12.add (hu4_int.const_mul _)) hpt
      change Z ≤ ∫ u, ((1 : ℝ) + s * u ^ 2 + s ^ 2 / 2 * u ^ 4) ∂μ at hm
      rw [integral_add h12 (hu4_int.const_mul _),
        integral_add (integrable_const (1 : ℝ)) (hu2_int.const_mul s), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hm
      exact hm
    have h1 : Z ≤ Real.exp (s * ∫ u, u ^ 2 ∂μ + s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ) :=
      hZ_le.trans (by
        have := Real.add_one_le_exp (s * ∫ u, u ^ 2 ∂μ + s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ)
        linarith)
    calc Z ^ k ≤ (Real.exp (s * ∫ u, u ^ 2 ∂μ + s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ)) ^ k :=
          pow_le_pow_left₀ hZ_pos.le h1 k
      _ = Real.exp ((k : ℝ) * (s * ∫ u, u ^ 2 ∂μ + s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ)) :=
          (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (-4 * x ^ 2 + 32 * D) := by
          refine Real.exp_le_exp.mpr ?_
          have ht1 : (k : ℝ) * (s * ∫ u, u ^ 2 ∂μ) = -4 * x ^ 2 := by
            have : (k : ℝ) * (s * ∫ u, u ^ 2 ∂μ) = s * ν0 := by dsimp only [ν0]; ring
            rw [this]; dsimp only [s]; field_simp [hν0_pos.ne']
          have hs2 : s ^ 2 ≤ 64 * x ^ 4 := by
            rw [← sq_abs s]
            calc |s| ^ 2 ≤ (8 * x ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
              _ = 64 * x ^ 4 := by ring
          have ht2 : (k : ℝ) * (s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ) ≤ 32 * D := by
            calc (k : ℝ) * (s ^ 2 / 2 * ∫ u, u ^ 4 ∂μ)
                = s ^ 2 / 2 * ((k : ℝ) * ∫ u, u ^ 4 ∂μ) := by ring
              _ ≤ (64 * x ^ 4) / 2 * (D / x ^ 4) := by gcongr
              _ = 32 * D := by field_simp [hx_pos.ne']; norm_num
          linarith
  -- 2. Upper bound on ν_s
  have hν_le : (k : ℝ) * ∫ u, u ^ 2 ∂ν ≤ ν0 :=
    mul_le_mul_of_nonneg_left (quadTilt_sq_le hs_nonpos hsupp hφ_meas hφ_bd hφ_ae) hk_pos.le
  -- Covariance bound under quadratic tilt
  have hcov_bd : ∀ (g : ℝ → ℝ), Integrable g μ → Integrable (fun u ↦ |g u| * u ^ 2) μ →
      Integrable (fun u ↦ Real.exp (φ u) * g u) μ →
      |∫ u, g u ∂ν - ∫ u, g u ∂μ| ≤
        Real.exp 8 * (8 * x ^ 2) *
          ((∫ u, |g u| * u ^ 2 ∂μ) + |∫ u, g u ∂μ| * (∫ u, u ^ 2 ∂μ)) := by
    intro g hg1 hgu2 hexpg
    set mg := ∫ u, g u ∂μ
    rw [integral_expTilted (μ := μ) hφ_meas hφ_bd g]
    have hdiff_eq : (∫ u, Real.exp (φ u) * g u ∂μ) / Z - mg =
        (∫ u, (g u - mg) * (Real.exp (φ u) - 1) ∂μ) / Z := by
      have hnum : ∫ u, (g u - mg) * (Real.exp (φ u) - 1) ∂μ =
          (∫ u, Real.exp (φ u) * g u ∂μ) - mg * Z := by
        have hfun : (fun u ↦ (g u - mg) * (Real.exp (φ u) - 1)) =
            fun u ↦ (Real.exp (φ u) * g u - g u) - (mg * Real.exp (φ u) - mg) := by ext u; ring
        have hint1 : Integrable (fun u : ℝ ↦ Real.exp (φ u) * g u - g u) μ := hexpg.sub hg1
        have hint2 : Integrable (fun u : ℝ ↦ mg * Real.exp (φ u) - mg) μ :=
          (hZ_int.const_mul mg).sub (integrable_const mg)
        rw [hfun, integral_sub hint1 hint2, integral_sub hexpg hg1,
          integral_sub (hZ_int.const_mul mg) (integrable_const mg),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        dsimp only [mg, Z]; ring
      rw [hnum]; field_simp [hZ_pos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos hZ_pos]
    have hnum_le : |∫ u, (g u - mg) * (Real.exp (φ u) - 1) ∂μ| ≤
        (8 * x ^ 2) * ((∫ u, |g u| * u ^ 2 ∂μ) + |mg| * ∫ u, u ^ 2 ∂μ) := by
      have hint_cov : Integrable (fun u ↦ (g u - mg) * (Real.exp (φ u) - 1)) μ := by
        have hfun : (fun u ↦ (g u - mg) * (Real.exp (φ u) - 1)) =
            fun u ↦ (Real.exp (φ u) * g u - g u) - (mg * Real.exp (φ u) - mg) := by ext u; ring
        rw [hfun]
        exact (hexpg.sub hg1).sub ((hZ_int.const_mul mg).sub (integrable_const mg))
      have hpt : ∀ᵐ u ∂μ, |(g u - mg) * (Real.exp (φ u) - 1)| ≤
          (8 * x ^ 2) * (|g u| * u ^ 2 + |mg| * u ^ 2) :=
        hφ_ae.mono fun u hu ↦ by
          rw [abs_mul]
          have he1 : |Real.exp (φ u) - 1| ≤ 8 * x ^ 2 * u ^ 2 := by
            rw [hu]
            have h1 := abs_exp_sub_one_le_of_nonpos (hu ▸ hφ_nonpos u)
            rw [abs_mul, abs_of_nonneg (sq_nonneg u)] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right hs_abs (sq_nonneg u))
          have h2 : |g u - mg| ≤ |g u| + |mg| := abs_sub _ _
          have h3 := mul_le_mul h2 he1 (abs_nonneg _) (by positivity)
          linarith [show (|g u| + |mg|) * (8 * x ^ 2 * u ^ 2) =
            8 * x ^ 2 * (|g u| * u ^ 2 + |mg| * u ^ 2) by ring]
      have hrhs_int : Integrable (fun u ↦ (8 * x ^ 2) * (|g u| * u ^ 2 + |mg| * u ^ 2)) μ :=
        (hgu2.add (hu2_int.const_mul |mg|)).const_mul _
      calc |∫ u, (g u - mg) * (Real.exp (φ u) - 1) ∂μ|
          ≤ ∫ u, |(g u - mg) * (Real.exp (φ u) - 1)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ u, (8 * x ^ 2) * (|g u| * u ^ 2 + |mg| * u ^ 2) ∂μ :=
            integral_mono_ae hint_cov.abs hrhs_int hpt
        _ = (8 * x ^ 2) * ((∫ u, |g u| * u ^ 2 ∂μ) + |mg| * ∫ u, u ^ 2 ∂μ) := by
            rw [integral_const_mul, integral_add hgu2 (hu2_int.const_mul _), integral_const_mul]
    calc |∫ u, (g u - mg) * (Real.exp (φ u) - 1) ∂μ| / Z
        ≤ ((8 * x ^ 2) * ((∫ u, |g u| * u ^ 2 ∂μ) + |mg| * ∫ u, u ^ 2 ∂μ)) / Real.exp (-8) :=
          div_le_div₀ (by positivity) hnum_le (Real.exp_pos _) hZ_ge
      _ = Real.exp 8 * (8 * x ^ 2) * ((∫ u, |g u| * u ^ 2 ∂μ) + |mg| * ∫ u, u ^ 2 ∂μ) := by
          rw [div_eq_mul_inv, Real.exp_neg, inv_inv]; ring
  -- 3. Lower bound on ν_s
  have hν_ge : ν0 - 16 * Real.exp 8 * D / x ^ 2 ≤ (k : ℝ) * ∫ u, u ^ 2 ∂ν := by
    have hexp2 : Integrable (fun u : ℝ ↦ Real.exp (φ u) * u ^ 2) μ :=
      Integrable.mono' (hu2_int.const_mul (Real.exp 8))
        ((Real.continuous_exp.measurable.comp hφ_meas).mul (continuous_pow 2).measurable
          ).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2)
            (sq_nonneg _))
    have hgu2 : Integrable (fun u : ℝ ↦ |u ^ 2| * u ^ 2) μ := by
      have : (fun u : ℝ ↦ |u ^ 2| * u ^ 2) = fun u ↦ u ^ 4 := by
        ext u; rw [abs_of_nonneg (sq_nonneg u)]; ring
      rwa [this]
    have hc := hcov_bd (fun u ↦ u ^ 2) hu2_int hgu2 hexp2
    have hsq_eq : (∫ u, |u ^ 2| * u ^ 2 ∂μ) = ∫ u, u ^ 4 ∂μ := by
      congr 1; ext u; rw [abs_of_nonneg (sq_nonneg u)]; ring
    have hcs : (∫ u, u ^ 2 ∂μ) ^ 2 ≤ ∫ u, u ^ 4 ∂μ := by
      have h1 : ∀ u, 2 * (∫ y, y ^ 2 ∂μ) * u ^ 2 ≤ u ^ 4 + (∫ y, y ^ 2 ∂μ) ^ 2 := fun u ↦ by
        nlinarith [sq_nonneg (u ^ 2 - ∫ y, y ^ 2 ∂μ)]
      have hm := integral_mono (hu2_int.const_mul _) (hu4_int.add (integrable_const _)) h1
      change ∫ u, 2 * (∫ y, y ^ 2 ∂μ) * u ^ 2 ∂μ ≤ ∫ u, (u ^ 4 + (∫ y, y ^ 2 ∂μ) ^ 2) ∂μ at hm
      rw [integral_const_mul, integral_add hu4_int (integrable_const _), integral_const,
        probReal_univ, one_smul] at hm
      linarith
    rw [hsq_eq, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← sq] at hc
    have hdiff : |∫ u, u ^ 2 ∂ν - ∫ u, u ^ 2 ∂μ| ≤ 16 * Real.exp 8 * x ^ 2 * ∫ u, u ^ 4 ∂μ := by
      have : Real.exp 8 * (8 * x ^ 2) * ((∫ u, u ^ 4 ∂μ) + (∫ u, u ^ 2 ∂μ) ^ 2) ≤
          Real.exp 8 * (8 * x ^ 2) * (2 * ∫ u, u ^ 4 ∂μ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hk_diff : (k : ℝ) * |∫ u, u ^ 2 ∂ν - ∫ u, u ^ 2 ∂μ| ≤ 16 * Real.exp 8 * D / x ^ 2 := by
      calc (k : ℝ) * |∫ u, u ^ 2 ∂ν - ∫ u, u ^ 2 ∂μ|
          ≤ (k : ℝ) * (16 * Real.exp 8 * x ^ 2 * ∫ u, u ^ 4 ∂μ) :=
            mul_le_mul_of_nonneg_left hdiff hk_pos.le
        _ = 16 * Real.exp 8 * x ^ 2 * ((k : ℝ) * ∫ u, u ^ 4 ∂μ) := by ring
        _ ≤ 16 * Real.exp 8 * x ^ 2 * (D / x ^ 4) :=
            mul_le_mul_of_nonneg_left h4th (by positivity)
        _ = 16 * Real.exp 8 * D / x ^ 2 := by field_simp [hx_pos.ne']
    have h2 : (k : ℝ) * (∫ u, u ^ 2 ∂μ - ∫ u, u ^ 2 ∂ν) ≤ 16 * Real.exp 8 * D / x ^ 2 := by
      have : ∫ u, u ^ 2 ∂μ - ∫ u, u ^ 2 ∂ν ≤ |∫ u, u ^ 2 ∂ν - ∫ u, u ^ 2 ∂μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact (mul_le_mul_of_nonneg_left this hk_pos.le).trans hk_diff
    dsimp only [ν0]; linarith
  -- 4. First moment bound under ν
  have hmean_ν : (k : ℝ) * |∫ u, u ∂ν| ≤ (1 + 16 * Real.exp 8) * D / x := by
    have hexp1 : Integrable (fun u : ℝ ↦ Real.exp (φ u) * u) μ :=
      Integrable.mono' (hu1_int.abs.const_mul (Real.exp 8))
        ((Real.continuous_exp.measurable.comp hφ_meas).mul measurable_id).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hφ_bd u)).2)
            (abs_nonneg _))
    have hgu2 : Integrable (fun u : ℝ ↦ |u| * u ^ 2) μ := by
      have : (fun u : ℝ ↦ |u| * u ^ 2) = fun u ↦ |u| ^ 3 := by
        ext u; rw [← sq_abs u]; ring
      rwa [this]
    have hc := hcov_bd id hu1_int hgu2 hexp1
    have hcube_eq : (∫ u, |u| * u ^ 2 ∂μ) = ∫ u, |u| ^ 3 ∂μ := by
      congr 1; ext u; rw [← sq_abs u]; ring
    have hmixed : |∫ u, u ∂μ| * ∫ u, u ^ 2 ∂μ ≤ ∫ u, |u| ^ 3 ∂μ := by
      set a := |∫ u, u ∂μ|
      have ha3 : a ^ 3 ≤ ∫ u, |u| ^ 3 ∂μ := abs_integral_pow_three_le hu1_int hu3_int
      have hyoung : ∀ u, a * u ^ 2 ≤ a ^ 3 / 3 + (2 / 3 : ℝ) * |u| ^ 3 := fun u ↦ by
        have h1 : 0 ≤ (|u| - a) ^ 2 * (2 * |u| + a) := by
          have := abs_nonneg u; have := abs_nonneg (∫ y, y ∂μ); positivity
        rw [← sq_abs u]; nlinarith
      have hm := integral_mono (hu2_int.const_mul a)
        ((integrable_const (a ^ 3 / 3)).add (hu3_int.const_mul (2 / 3))) hyoung
      change ∫ u, a * u ^ 2 ∂μ ≤ ∫ u, (a ^ 3 / 3 + (2 / 3 : ℝ) * |u| ^ 3) ∂μ at hm
      rw [integral_const_mul, integral_add (integrable_const _) (hu3_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hm
      linarith
    simp only [id_eq] at hc
    rw [hcube_eq] at hc
    have hdiff : |∫ u, u ∂ν - ∫ u, u ∂μ| ≤ 16 * Real.exp 8 * x ^ 2 * ∫ u, |u| ^ 3 ∂μ := by
      have : Real.exp 8 * (8 * x ^ 2) * ((∫ u, |u| ^ 3 ∂μ) + |∫ u, u ∂μ| * ∫ u, u ^ 2 ∂μ) ≤
          Real.exp 8 * (8 * x ^ 2) * (2 * ∫ u, |u| ^ 3 ∂μ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have htri : |∫ u, u ∂ν| ≤ |∫ u, u ∂μ| + |∫ u, u ∂ν - ∫ u, u ∂μ| := by
      have := abs_add_le (∫ u, u ∂μ) ((∫ u, u ∂ν) - ∫ u, u ∂μ)
      simpa using this
    calc (k : ℝ) * |∫ u, u ∂ν|
        ≤ (k : ℝ) * (|∫ u, u ∂μ| + 16 * Real.exp 8 * x ^ 2 * ∫ u, |u| ^ 3 ∂μ) :=
          mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
      _ = (k : ℝ) * |∫ u, u ∂μ| + 16 * Real.exp 8 * x ^ 2 * ((k : ℝ) * ∫ u, |u| ^ 3 ∂μ) := by ring
      _ ≤ D / x + 16 * Real.exp 8 * x ^ 2 * (D / x ^ 3) :=
          add_le_add hmean (mul_le_mul_of_nonneg_left hcube (by positivity))
      _ = (1 + 16 * Real.exp 8) * D / x := by field_simp [hx_pos.ne']
  -- 5. Third moment bound under ν
  have hcube_ν : (k : ℝ) * ∫ u, |u| ^ 3 ∂ν ≤ Real.exp 8 * D / x ^ 3 := by
    rw [integral_expTilted (μ := μ) hφ_meas hφ_bd (fun u ↦ |u| ^ 3)]
    have hnum : ∫ u, Real.exp (φ u) * |u| ^ 3 ∂μ ≤ ∫ u, |u| ^ 3 ∂μ := by
      have hint : Integrable (fun u ↦ Real.exp (φ u) * |u| ^ 3) μ :=
        Integrable.mono' hu3_int
          ((Real.continuous_exp.measurable.comp hφ_meas).mul
            (continuous_abs.pow 3).measurable).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]
            have hle1 : Real.exp (φ u) ≤ 1 := Real.exp_le_one_iff.mpr (hφ_nonpos u)
            simpa using mul_le_mul_of_nonneg_right hle1 (pow_nonneg (abs_nonneg u) 3))
      exact integral_mono hint hu3_int fun u ↦ by
        have hle1 : Real.exp (φ u) ≤ 1 := Real.exp_le_one_iff.mpr (hφ_nonpos u)
        simpa using mul_le_mul_of_nonneg_right hle1 (pow_nonneg (abs_nonneg u) 3)
    have hdiv : (∫ u, Real.exp (φ u) * |u| ^ 3 ∂μ) / Z ≤ Real.exp 8 * ∫ u, |u| ^ 3 ∂μ := by
      calc (∫ u, Real.exp (φ u) * |u| ^ 3 ∂μ) / Z
          ≤ (∫ u, |u| ^ 3 ∂μ) / Real.exp (-8) :=
            div_le_div₀ (integral_nonneg fun _ ↦ by positivity) hnum (Real.exp_pos _) hZ_ge
        _ = Real.exp 8 * ∫ u, |u| ^ 3 ∂μ := by
            rw [div_eq_mul_inv, Real.exp_neg, inv_inv, mul_comm]
    calc (k : ℝ) * ((∫ u, Real.exp (φ u) * |u| ^ 3 ∂μ) / Z)
        ≤ (k : ℝ) * (Real.exp 8 * ∫ u, |u| ^ 3 ∂μ) :=
          mul_le_mul_of_nonneg_left hdiv hk_pos.le
      _ = Real.exp 8 * ((k : ℝ) * ∫ u, |u| ^ 3 ∂μ) := by ring
      _ ≤ Real.exp 8 * (D / x ^ 3) := mul_le_mul_of_nonneg_left hcube (Real.exp_nonneg _)
      _ = Real.exp 8 * D / x ^ 3 := by ring
  exact ⟨hZk_le, hν_le, hν_ge, hmean_ν, hcube_ν⟩

/-- Geometric sum bound for the quadratic-tilting slices:
for `x ≥ 4` and `J0 = ⌊x^2⌋₊`,
`∑ j ∈ range J0, exp (-4 * j) * gaussianQ (√(x^2 - j - 1))`
`≤ 36 * exp 1 * (1 - exp (-3))⁻¹ * gaussianQ x`. -/
private lemma sum_slice_gaussianQ_le {x : ℝ} (hx4 : 4 ≤ x) :
    ∑ j ∈ Finset.range ⌊x ^ 2⌋₊,
      Real.exp (-4 * (j : ℝ)) * gaussianQ (Real.sqrt (x ^ 2 - (j : ℝ) - 1)) ≤
      36 * Real.exp 1 * (1 - Real.exp (-3))⁻¹ * gaussianQ x := by
  set J0 := ⌊x ^ 2⌋₊
  have hx_pos : 0 < x := by linarith
  have hJ0_le : (J0 : ℝ) ≤ x ^ 2 := Nat.floor_le (sq_nonneg x)
  have hterm_le : ∀ j ∈ Finset.range J0,
      Real.exp (-4 * (j : ℝ)) * gaussianQ (Real.sqrt (x ^ 2 - (j : ℝ) - 1)) ≤
      36 * Real.exp 1 * (Real.exp (-3)) ^ j * gaussianQ x := by
    intro j hj
    have hj_lt : j < J0 := Finset.mem_range.mp hj
    set yj := Real.sqrt (x ^ 2 - (j : ℝ) - 1)
    have hdiff_nn : 0 ≤ x ^ 2 - (j : ℝ) - 1 := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hj_lt
      push_cast at hj1; linarith
    have hyj_sq : x ^ 2 - yj ^ 2 = (j : ℝ) + 1 := by
      dsimp only [yj]; rw [Real.sq_sqrt hdiff_nn]; ring
    have hratio :=
      gaussianQ_le_ratio_mul_gaussianQ (y := yj) (x := x) (Real.sqrt_nonneg _) hx_pos.le
    rw [hyj_sq] at hratio
    have hQx_nn : 0 ≤ gaussianQ x := gaussianQ_nonneg x
    by_cases hhalf : (j : ℝ) + 1 ≤ x ^ 2 / 2
    · have hyj_ge : x / 2 ≤ yj := by
        rw [Real.le_sqrt (by positivity) hdiff_nn]; nlinarith
      have hfac : (1 + x) / (1 + yj) ≤ 2 := by
        rw [div_le_iff₀ (by linarith [Real.sqrt_nonneg (x ^ 2 - (j : ℝ) - 1)])]; linarith
      have hexp_le : Real.exp (-4 * (j : ℝ)) * Real.exp (((j : ℝ) + 1) / 2) ≤
          Real.exp 1 * (Real.exp (-3)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      calc Real.exp (-4 * (j : ℝ)) * gaussianQ yj
          ≤ Real.exp (-4 * (j : ℝ)) *
              (12 * ((1 + x) / (1 + yj)) * Real.exp (((j : ℝ) + 1) / 2) * gaussianQ x) :=
            mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
        _ ≤ Real.exp (-4 * (j : ℝ)) *
              (12 * 2 * Real.exp (((j : ℝ) + 1) / 2) * gaussianQ x) := by gcongr
        _ = 24 * (Real.exp (-4 * (j : ℝ)) * Real.exp (((j : ℝ) + 1) / 2)) * gaussianQ x := by ring
        _ ≤ 24 * (Real.exp 1 * (Real.exp (-3)) ^ j) * gaussianQ x := by gcongr
        _ ≤ 36 * Real.exp 1 * (Real.exp (-3)) ^ j * gaussianQ x := by
            have hnn : 0 ≤ Real.exp 1 * (Real.exp (-3)) ^ j * gaussianQ x := by positivity
            linarith
    · push Not at hhalf
      have hfac : (1 + x) / (1 + yj) ≤ 1 + x := by
        have : (1 : ℝ) ≤ 1 + yj := by linarith [Real.sqrt_nonneg (x ^ 2 - (j : ℝ) - 1)]
        exact div_le_self (by positivity) this
      have h1x_le : (1 + x) * Real.exp (-4 * (j : ℝ)) * Real.exp (((j : ℝ) + 1) / 2) ≤
          Real.exp 1 * (Real.exp (-3)) ^ j := by
        have h1x_exp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have hx_le_j : x ≤ (j : ℝ) / 2 + 1 / 2 := by nlinarith
        calc (1 + x) * Real.exp (-4 * (j : ℝ)) * Real.exp (((j : ℝ) + 1) / 2)
            ≤ Real.exp x * Real.exp (-4 * (j : ℝ)) * Real.exp (((j : ℝ) + 1) / 2) := by gcongr
          _ = Real.exp (x - 4 * (j : ℝ) + ((j : ℝ) + 1) / 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (1 + (j : ℝ) * (-3)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp 1 * (Real.exp (-3)) ^ j := by
              rw [Real.exp_add, Real.exp_nat_mul]
      calc Real.exp (-4 * (j : ℝ)) * gaussianQ yj
          ≤ Real.exp (-4 * (j : ℝ)) *
              (12 * ((1 + x) / (1 + yj)) * Real.exp (((j : ℝ) + 1) / 2) * gaussianQ x) :=
            mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
        _ ≤ Real.exp (-4 * (j : ℝ)) *
              (12 * (1 + x) * Real.exp (((j : ℝ) + 1) / 2) * gaussianQ x) := by gcongr
        _ = 12 * ((1 + x) * Real.exp (-4 * (j : ℝ)) * Real.exp (((j : ℝ) + 1) / 2)) *
              gaussianQ x := by ring
        _ ≤ 12 * (Real.exp 1 * (Real.exp (-3)) ^ j) * gaussianQ x := by gcongr
        _ ≤ 36 * Real.exp 1 * (Real.exp (-3)) ^ j * gaussianQ x := by
            have hnn : 0 ≤ Real.exp 1 * (Real.exp (-3)) ^ j * gaussianQ x := by positivity
            linarith
  have hgeom : ∑ j ∈ Finset.range J0, (Real.exp (-3)) ^ j ≤ (1 - Real.exp (-3))⁻¹ := by
    have hr_lt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1 : (∑ j ∈ Finset.range J0, (Real.exp (-3)) ^ j) * (1 - Real.exp (-3)) =
        1 - (Real.exp (-3)) ^ J0 := by
      have := mul_geom_sum (Real.exp (-3)) J0
      linarith
    rw [inv_eq_one_div, le_div_iff₀ (by linarith), h1]
    linarith [pow_nonneg (Real.exp_nonneg (-3)) J0]
  calc ∑ j ∈ Finset.range J0,
        Real.exp (-4 * (j : ℝ)) * gaussianQ (Real.sqrt (x ^ 2 - (j : ℝ) - 1))
      ≤ ∑ j ∈ Finset.range J0, 36 * Real.exp 1 * (Real.exp (-3)) ^ j * gaussianQ x :=
        Finset.sum_le_sum hterm_le
    _ = 36 * Real.exp 1 * (∑ j ∈ Finset.range J0, (Real.exp (-3)) ^ j) * gaussianQ x := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 36 * Real.exp 1 * (1 - Real.exp (-3))⁻¹ * gaussianQ x := by
        have hnn : 0 ≤ gaussianQ x := gaussianQ_nonneg x
        gcongr

/-- **Self-normalized bounded-increment maximal bound**: for any `D ≥ 1`, there exists `C > 0`
(depending only on `D`) such that for every probability space `(Ω, P)`, `k ≥ 1`, `x ≥ 1`,
and i.i.d. `ξ : ℕ → Ω → ℝ` satisfying `|ξ 0| ≤ x⁻¹` a.s., `1/2 ≤ k * E[ξ 0^2] ≤ 2`,
`k * |E[ξ 0]| ≤ D / x`, and `k * E[|ξ 0|^3] ≤ D / x^3`,
`P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω} ≤ C * gaussianQ x`.
The weak inequality includes the zero-denominator event `{selfNormScale ξ k = 0}`. -/
theorem bounded_selfNorm_max_bound {D : ℝ} (hD : 1 ≤ D) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {k : ℕ}, 1 ≤ k → ∀ {x : ℝ}, 1 ≤ x →
      ∀ {ξ : ℕ → Ω → ℝ}, iIndepFun ξ P →
      (∀ j, IdentDistrib (ξ j) (ξ 0) P P) →
      (∀ᵐ ω ∂P, |ξ 0 ω| ≤ x⁻¹) →
      1 / 2 ≤ (k : ℝ) * ∫ ω, ξ 0 ω ^ 2 ∂P →
      (k : ℝ) * ∫ ω, ξ 0 ω ^ 2 ∂P ≤ 2 →
      (k : ℝ) * |P[ξ 0]| ≤ D / x →
      (k : ℝ) * ∫ ω, |ξ 0 ω| ^ 3 ∂P ≤ D / x ^ 3 →
      P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω} ≤ C * gaussianQ x := by
  set D' : ℝ := (1 + 16 * Real.exp 8) * D
  have hD'_ge1 : 1 ≤ D' := by
    have : 1 ≤ 1 + 16 * Real.exp 8 := by linarith [Real.exp_pos 8]
    nlinarith
  obtain ⟨C1, hC1_pos, hC1⟩ := bounded_endpoint_max_bound hD
  obtain ⟨C2, hC2_pos, hC2⟩ := bounded_endpoint_max_bound hD'_ge1
  set x0 : ℝ := max 4 (Real.sqrt (64 * Real.exp 8 * D))
  have hx0_ge4 : 4 ≤ x0 := le_max_left _ _
  have hgeom_den : 0 < 1 - Real.exp (-3) := by
    have : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  set C_mid : ℝ := C2 * Real.exp (32 * D) * (36 * Real.exp 1 * (1 - Real.exp (-3))⁻¹)
  set C_low : ℝ := 6 * Real.exp (32 * D + 4)
  set C : ℝ := max ((gaussianQ x0)⁻¹) (C1 + C_mid + C_low)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (inv_pos.mpr (gaussianQ_pos _)) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ P _ k hk x hx ξ hind hident hbd hnu_lo hnu_hi hmean hcube
  by_cases hsmall : x ≤ x0
  · have hq_ge : gaussianQ x0 ≤ gaussianQ x := antitone_gaussianQ hsmall
    exact measureReal_le_one.trans <|
      calc (1 : ℝ) = (gaussianQ x0)⁻¹ * gaussianQ x0 :=
            (inv_mul_cancel₀ (gaussianQ_ne_zero _)).symm
        _ ≤ C * gaussianQ x :=
            mul_le_mul (le_max_left _ _) hq_ge (gaussianQ_nonneg _) hC_pos.le
  push Not at hsmall
  have hx_ge4 : 4 ≤ x := hx0_ge4.trans hsmall.le
  have hx_pos : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set ν0 := (k : ℝ) * ∫ ω, ξ 0 ω ^ 2 ∂P
  have hν0_pos : 0 < ν0 := by linarith
  have hsqν0_pos : 0 < Real.sqrt ν0 := Real.sqrt_pos.mpr hν0_pos
  have hsqν0_le2 : Real.sqrt ν0 ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  -- Part A: Q ≥ ν0
  have hpartA : P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧
      ν0 ≤ selfNormSqSum ξ k ω} ≤ C1 * gaussianQ x := by
    have hsub : {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧
        ν0 ≤ selfNormSqSum ξ k ω} ⊆ {ω | x * Real.sqrt ν0 ≤ walkPrefixMax ξ k ω} := by
      intro ω ⟨h1, h2⟩
      have hsq : Real.sqrt ν0 ≤ selfNormScale ξ k ω := by
        rw [selfNormScale_def]; exact Real.sqrt_le_sqrt h2
      exact (mul_le_mul_of_nonneg_left hsq hx_pos.le).trans h1
    have hbd_end := hC1 hk hx (mul_nonneg hx_pos.le hsqν0_pos.le)
      (by nlinarith [hsqν0_le2]) hind hident hbd (by linarith) (by linarith) hmean hcube
    have hdiv_eq : x * Real.sqrt ν0 / Real.sqrt ν0 = x := by
      field_simp [hsqν0_pos.ne']
    rw [hdiv_eq] at hbd_end
    exact (measureReal_mono hsub).trans hbd_end
  -- Push forward (ξ 0, ..., ξ (k-1)) to Measure.pi μ on Fin k → ℝ
  have hξ_aem : ∀ j, AEMeasurable (ξ j) P := fun j ↦ (hident j).aemeasurable_fst
  let μ : Measure ℝ := P.map (ξ 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ_aem 0)).mpr inferInstance
  have hξ_ind_fin : iIndepFun (fun (i : Fin k) ω ↦ ξ i.val ω) P := hind.precomp Fin.val_injective
  have hξ_map_fin : ∀ i : Fin k, P.map (ξ i.val) = μ := fun i ↦ (hident i.val).map_eq
  have hpi_map : P.map (fun ω (i : Fin k) ↦ ξ i.val ω) = Measure.pi (fun _ : Fin k ↦ μ) := by
    have h1 := hξ_ind_fin.map_fun_eq_infinitePi_map₀' (fun (i : Fin k) ↦ hξ_aem i.val)
    rw [Measure.infinitePi_eq_pi] at h1
    simpa only [hξ_map_fin] using h1
  have hμ_supp : ∀ᵐ u ∂μ, |u| ≤ x⁻¹ :=
    (ae_map_iff (hξ_aem 0) (measurableSet_le continuous_abs.measurable measurable_const)).mpr hbd
  have hμ_mean : ∫ u, u ∂μ = P[ξ 0] :=
    integral_map (hξ_aem 0) aestronglyMeasurable_id
  have hμ_sq : ∫ u, u ^ 2 ∂μ = ∫ ω, ξ 0 ω ^ 2 ∂P :=
    integral_map (hξ_aem 0) (continuous_pow 2).aestronglyMeasurable
  have hμ_cube : ∫ u, |u| ^ 3 ∂μ = ∫ ω, |ξ 0 ω| ^ 3 ∂P :=
    integral_map (hξ_aem 0) (continuous_abs.pow 3).aestronglyMeasurable
  -- Quadratic tilt parameters
  set s := -4 * x ^ 2 / ν0
  let φ : ℝ → ℝ := fun u ↦ s * min (u ^ 2) (x⁻¹ ^ 2)
  set Z := ∫ u, Real.exp (φ u) ∂μ
  set ν := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
  have hs_nonpos : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hν0_pos.le
  have hφ_meas : Measurable φ :=
    ((continuous_pow 2).measurable.min measurable_const).const_mul s
  have hφ_bd : ∀ u, |φ u| ≤ 8 := fun u ↦ by
    have hs_abs : |s| ≤ 8 * x ^ 2 := by
      rw [abs_of_nonpos hs_nonpos]
      have : 4 * x ^ 2 / ν0 ≤ 4 * x ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hnu_lo
      dsimp only [s]; linarith [show -(-4 * x ^ 2 / ν0) = 4 * x ^ 2 / ν0 by ring]
    dsimp only [φ]
    rw [abs_mul, abs_of_nonneg (le_min (sq_nonneg u) (sq_nonneg _))]
    calc |s| * min (u ^ 2) (x⁻¹ ^ 2) ≤ (8 * x ^ 2) * (x⁻¹ ^ 2) :=
          mul_le_mul hs_abs (min_le_right _ _) (le_min (sq_nonneg _) (sq_nonneg _)) (by positivity)
      _ = 8 := by field_simp [hx_pos.ne']
  have : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hφ_ae : ∀ᵐ u ∂μ, φ u = s * u ^ 2 :=
    hμ_supp.mono fun u hu ↦ by
      have hsq : u ^ 2 ≤ x⁻¹ ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      dsimp only [φ]; rw [min_eq_left hsq]
  have hqt := quadTilt_moment_bounds (μ := μ) hk hD hx hμ_supp
    (by rwa [hμ_sq]) (by rwa [hμ_mean]) (by rwa [hμ_cube])
  simp only [hμ_sq] at hqt
  obtain ⟨hZk_le, hνs_le, hνs_ge, hmean_ν, hcube_ν⟩ := hqt
  have hνs_lo : 1 / 4 ≤ (k : ℝ) * ∫ u, u ^ 2 ∂ν := by
    have h1 : 16 * Real.exp 8 * D / x ^ 2 ≤ 1 / 4 := by
      have hx2 : 64 * Real.exp 8 * D ≤ x ^ 2 := by
        have hle : Real.sqrt (64 * Real.exp 8 * D) ≤ x := (le_max_right _ _).trans hsmall.le
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith [hνs_ge, hnu_lo]
  have hνs_hi : (k : ℝ) * ∫ u, u ^ 2 ∂ν ≤ 4 := by linarith [hνs_le, hnu_hi]
  have hν_supp : ∀ᵐ u ∂ν, |u| ≤ x⁻¹ := (withDensity_absolutelyContinuous _ _) hμ_supp
  set Pinf := Measure.infinitePi (fun _ : ℕ ↦ ν)
  set Pν := Measure.pi (fun _ : Fin k ↦ ν)
  set Pμ := Measure.pi (fun _ : Fin k ↦ μ)
  have hφ_sum_ae : ∀ᵐ y ∂Pν, ∑ i : Fin k, φ (y i) = s * ∑ i : Fin k, y i ^ 2 := by
    have hcoord : ∀ i : Fin k, ∀ᵐ y ∂Pν, φ (y i) = s * y i ^ 2 := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ ν) i).quasiMeasurePreserving.ae
        ((withDensity_absolutelyContinuous _ _) hφ_ae)
    filter_upwards [ae_all_iff.mpr hcoord] with y hy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hy i
  have hmeas_sum_sq : Measurable (fun y : Fin k → ℝ ↦ ∑ i : Fin k, y i ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have hmeas_max : Measurable (fun y : Fin k → ℝ ↦ finPartialSumMax y) :=
    measurable_finPartialSumMax hk
  have hsq_eq : ∀ ω, selfNormSqSum ξ k ω = ∑ i : Fin k, ξ i.val ω ^ 2 := fun ω ↦ by
    rw [selfNormSqSum_def, ← Fin.sum_univ_eq_sum_range]
  -- Hoist `Pinf` properties out of the slice loop to keep elaboration fast
  have hmap_inf : Pinf.map (fun (ω : ℕ → ℝ) (i : Fin k) ↦ ω i.val) = Pν :=
    infinitePi_map_fin (ν := ν) k
  have hind_inf : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) Pinf :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
  have hident_inf : ∀ j : ℕ,
      IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0) Pinf Pinf := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) Pinf ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have hsupp0 : ∀ᵐ ω ∂Pinf, |ω 0| ≤ x⁻¹ := hmp0.quasiMeasurePreserving.ae hν_supp
  have hsq0 : ∫ ω, (ω 0) ^ 2 ∂Pinf = ∫ u, u ^ 2 ∂ν := by
    have hm := integral_map (μ := Pinf) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ u ^ 2)
      (measurable_pi_apply 0).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [hmp0.map_eq] at hm; exact hm.symm
  have hmean0 : ∫ ω, ω 0 ∂Pinf = ∫ u, u ∂ν := by
    have hm := integral_map (μ := Pinf) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ u)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
    rw [hmp0.map_eq] at hm; exact hm.symm
  have hcube0 : ∫ ω, |ω 0| ^ 3 ∂Pinf = ∫ u, |u| ^ 3 ∂ν := by
    have hm := integral_map (μ := Pinf) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ |u| ^ 3)
      (measurable_pi_apply 0).aemeasurable (continuous_abs.pow 3).aestronglyMeasurable
    rw [hmp0.map_eq] at hm; exact hm.symm
  have hcube_ν' : (k : ℝ) * ∫ u, |u| ^ 3 ∂ν ≤ D' / x ^ 3 :=
    hcube_ν.trans (div_le_div_of_nonneg_right
      (by dsimp only [D']; nlinarith [Real.exp_pos 8, hD]) (by positivity))
  have hPinf_sq_lo : 1 / 4 ≤ (k : ℝ) * ∫ ω, (ω 0) ^ 2 ∂Pinf := by rwa [hsq0]
  have hPinf_sq_hi : (k : ℝ) * ∫ ω, (ω 0) ^ 2 ∂Pinf ≤ 4 := by rwa [hsq0]
  have hPinf_mean : (k : ℝ) * |∫ ω, ω 0 ∂Pinf| ≤ D' / x := by rwa [hmean0]
  have hPinf_cube : (k : ℝ) * ∫ ω, |ω 0| ^ 3 ∂Pinf ≤ D' / x ^ 3 := by rwa [hcube0]
  have hνs_sq_le : Real.sqrt ((k : ℝ) * ∫ u, u ^ 2 ∂ν) ≤ Real.sqrt ν0 :=
    Real.sqrt_le_sqrt hνs_le
  have hνs_sq_pos : 0 < Real.sqrt ((k : ℝ) * ∫ u, u ^ 2 ∂ν) :=
    Real.sqrt_pos.mpr (by linarith)
  have hZ_nn : 0 ≤ Z ^ k := pow_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _) k
  have hφ_neg_int : Integrable (fun y : Fin k → ℝ ↦ Real.exp (-(∑ i, φ (y i)))) Pν :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ hφ_meas.comp (measurable_pi_apply i)).neg
        ).aestronglyMeasurable) (Real.exp ((k : ℝ) * 8)) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        have hsum_le : -(∑ i : Fin k, φ (y i)) ≤ ∑ _i : Fin k, (8 : ℝ) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hφ_bd (y i))).1]
        simpa using hsum_le)
  -- Slicing parameters: J0 = ⌊x^2⌋₊, u j = ν0 * (1 - j / x^2)
  set J0 : ℕ := ⌊x ^ 2⌋₊
  let u : ℕ → ℝ := fun j ↦ ν0 * (1 - (j : ℝ) / x ^ 2)
  have hJ0_le : (J0 : ℝ) ≤ x ^ 2 := Nat.floor_le (sq_nonneg x)
  have hJ0_gt : x ^ 2 - 1 < (J0 : ℝ) := by linarith [Nat.lt_floor_add_one (x ^ 2)]
  -- Bound on each intermediate slice 0 ≤ j < J0
  have hslice_le : ∀ j < J0,
      Pμ.real {y : Fin k → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ finPartialSumMax y ∧
        u (j + 1) < ∑ i, y i ^ 2 ∧ ∑ i, y i ^ 2 ≤ u j} ≤
      C2 * Real.exp (32 * D) * Real.exp (-4 * (j : ℝ)) *
        gaussianQ (Real.sqrt (x ^ 2 - (j : ℝ) - 1)) := by
    intro j hj
    set yj := Real.sqrt (x ^ 2 - (j : ℝ) - 1)
    have hdiff_nn : 0 ≤ x ^ 2 - (j : ℝ) - 1 := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hj
      push_cast at hj1; linarith
    have hyj_nn : 0 ≤ yj := Real.sqrt_nonneg _
    have hyj_le_x : yj ≤ x := by
      rw [Real.sqrt_le_iff]; exact ⟨hx_pos.le, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
    let Aj : Set (Fin k → ℝ) :=
      {y : Fin k → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ finPartialSumMax y ∧
        u (j + 1) < ∑ i, y i ^ 2 ∧ ∑ i, y i ^ 2 ≤ u j}
    have hAj_meas : MeasurableSet Aj :=
      (measurableSet_le ((hmeas_sum_sq.sqrt).const_mul x) hmeas_max).inter
        ((measurableSet_lt measurable_const hmeas_sum_sq).inter
          (measurableSet_le hmeas_sum_sq measurable_const))
    have hAj_sub : Aj ⊆ {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y} := by
      intro y ⟨h1, h2, _⟩
      have hu_eq : x ^ 2 * u (j + 1) = ν0 * (x ^ 2 - (j : ℝ) - 1) := by
        dsimp only [u]; push_cast; field_simp [hx_pos.ne']; ring
      have hsq_lt : Real.sqrt ν0 * yj ≤ x * Real.sqrt (∑ i, y i ^ 2) := by
        rw [← Real.sqrt_mul hν0_pos.le, ← hu_eq,
          Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx_pos.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2.le) hx_pos.le
      exact hsq_lt.trans h1
    rw [pi_measureReal_eq_expTilted k hφ_meas hφ_bd hAj_meas]
    have hint_le : ∫ y in Aj, Real.exp (-(∑ i, φ (y i))) ∂Pν ≤
        Real.exp (-(s * u j)) *
          Pν.real {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y} := by
      have hpt : ∀ᵐ y ∂(Pν.restrict Aj),
          Real.exp (-(∑ i, φ (y i))) ≤ Real.exp (-(s * u j)) := by
        filter_upwards [ae_restrict_of_ae hφ_sum_ae, ae_restrict_mem hAj_meas] with y hφy hy
        rw [hφy]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonpos_left hy.2.2 hs_nonpos))
      have h1 := integral_mono_ae hφ_neg_int.integrableOn (integrable_const _) hpt
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (measureReal_mono hAj_sub) (Real.exp_nonneg _))
    have hPν_le : Pν.real {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y} ≤
        C2 * gaussianQ yj := by
      have hset_meas : MeasurableSet {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y} :=
        measurableSet_le measurable_const hmeas_max
      have heq_inf : Pν.real {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y} =
          Pinf.real {ω : ℕ → ℝ | Real.sqrt ν0 * yj ≤ walkPrefixMax (fun j ω ↦ ω j) k ω} := by
        rw [← hmap_inf]
        simp only [Measure.real]
        congr 1
        rw [Measure.map_apply
          (Measurable.of_eval fun (i : Fin k) ↦ measurable_pi_apply i.val) hset_meas]
        congr 1; ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, walkPrefixMax_eq_finPartialSumMax hk]
      rw [heq_inf]
      have hbyj_le : Real.sqrt ν0 * yj ≤ 3 * x :=
        (mul_le_mul hsqν0_le2 hyj_le_x hyj_nn (by norm_num)).trans (by linarith)
      have hbd_inf := hC2 hk hx (mul_nonneg hsqν0_pos.le hyj_nn) hbyj_le hind_inf hident_inf hsupp0
        hPinf_sq_lo hPinf_sq_hi hPinf_mean hPinf_cube
      rw [hsq0] at hbd_inf
      have harg_ge : yj ≤ Real.sqrt ν0 * yj / Real.sqrt ((k : ℝ) * ∫ u, u ^ 2 ∂ν) := by
        rw [le_div_iff₀ hνs_sq_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right hνs_sq_le hyj_nn
      exact hbd_inf.trans (mul_le_mul_of_nonneg_left (antitone_gaussianQ harg_ge) hC2_pos.le)
    have hexp_comb : -4 * x ^ 2 + 32 * D - s * u j = 32 * D - 4 * (j : ℝ) := by
      dsimp only [s, u]; field_simp [hν0_pos.ne', hx_pos.ne']; ring
    have hZ_pref : Z ^ k * Real.exp (-(s * u j)) ≤
        Real.exp (32 * D) * Real.exp (-4 * (j : ℝ)) := by
      calc Z ^ k * Real.exp (-(s * u j))
          ≤ Real.exp (-4 * x ^ 2 + 32 * D) * Real.exp (-(s * u j)) :=
            mul_le_mul_of_nonneg_right hZk_le (Real.exp_nonneg _)
        _ = Real.exp (-4 * x ^ 2 + 32 * D - s * u j) := by
            rw [← Real.exp_add, ← sub_eq_add_neg]
        _ = Real.exp (32 * D - 4 * (j : ℝ)) := by rw [hexp_comb]
        _ = Real.exp (32 * D) * Real.exp (-4 * (j : ℝ)) := by
            rw [show 32 * D - 4 * (j : ℝ) = 32 * D + (-4 * (j : ℝ)) by ring, Real.exp_add]
    calc Z ^ k * ∫ y in Aj, Real.exp (-(∑ i, φ (y i))) ∂Pν
        ≤ Z ^ k * (Real.exp (-(s * u j)) *
            Pν.real {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y}) :=
          mul_le_mul_of_nonneg_left hint_le hZ_nn
      _ = (Z ^ k * Real.exp (-(s * u j))) *
            Pν.real {y : Fin k → ℝ | Real.sqrt ν0 * yj ≤ finPartialSumMax y} := by ring
      _ ≤ (Real.exp (32 * D) * Real.exp (-4 * (j : ℝ))) * (C2 * gaussianQ yj) :=
          mul_le_mul hZ_pref hPν_le measureReal_nonneg (by positivity)
      _ = C2 * Real.exp (32 * D) * Real.exp (-4 * (j : ℝ)) * gaussianQ yj := by ring
  -- Lowest layer bound: Pμ.real {∑ y_i^2 ≤ u J0} ≤ C_low * gaussianQ x
  have hlow_le : Pμ.real {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0} ≤ C_low * gaussianQ x := by
    let Alow : Set (Fin k → ℝ) := {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0}
    have hAlow_meas : MeasurableSet Alow := measurableSet_le hmeas_sum_sq measurable_const
    rw [pi_measureReal_eq_expTilted k hφ_meas hφ_bd hAlow_meas]
    have hint_le : ∫ y in Alow, Real.exp (-(∑ i, φ (y i))) ∂Pν ≤ Real.exp (-(s * u J0)) := by
      have hpt : ∀ᵐ y ∂(Pν.restrict Alow),
          Real.exp (-(∑ i, φ (y i))) ≤ Real.exp (-(s * u J0)) := by
        filter_upwards [ae_restrict_of_ae hφ_sum_ae, ae_restrict_mem hAlow_meas] with y hφy hy
        rw [hφy]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonpos_left hy hs_nonpos))
      have h1 := integral_mono_ae hφ_neg_int.integrableOn (integrable_const _) hpt
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans (by
        simpa using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := Pν) (s := Alow))
          (Real.exp_nonneg _))
    have hexp_comb : -4 * x ^ 2 + 32 * D - s * u J0 = 32 * D - 4 * (J0 : ℝ) := by
      dsimp only [s, u]; field_simp [hν0_pos.ne', hx_pos.ne']; ring
    have hmills := exp_neg_sq_div_two_div_le_gaussianQ hx_pos.le
    have h1x_exp : (1 + x) * Real.exp (-4 * x ^ 2) ≤ Real.exp (-x ^ 2 / 2) := by
      have h1 : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
      have h2 : x - 4 * x ^ 2 ≤ -x ^ 2 / 2 := by nlinarith only [hx_ge4]
      calc (1 + x) * Real.exp (-4 * x ^ 2) ≤ Real.exp x * Real.exp (-4 * x ^ 2) := by gcongr
        _ = Real.exp (x - 4 * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-x ^ 2 / 2) := Real.exp_le_exp.mpr h2
    have hexp4 : Real.exp (32 * D - 4 * (J0 : ℝ)) ≤
        Real.exp (32 * D + 4) * Real.exp (-4 * x ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hJ0_gt])
    have hdiv_le : Real.exp (-4 * x ^ 2) ≤ Real.exp (-x ^ 2 / 2) / (1 + x) := by
      rw [le_div_iff₀ (by linarith only [hx_pos])]
      linarith only [h1x_exp]
    calc Z ^ k * ∫ y in Alow, Real.exp (-(∑ i, φ (y i))) ∂Pν
        ≤ Z ^ k * Real.exp (-(s * u J0)) := mul_le_mul_of_nonneg_left hint_le hZ_nn
      _ ≤ Real.exp (-4 * x ^ 2 + 32 * D) * Real.exp (-(s * u J0)) :=
          mul_le_mul_of_nonneg_right hZk_le (Real.exp_nonneg _)
      _ = Real.exp (-4 * x ^ 2 + 32 * D - s * u J0) := by rw [← Real.exp_add, ← sub_eq_add_neg]
      _ = Real.exp (32 * D - 4 * (J0 : ℝ)) := by rw [hexp_comb]
      _ ≤ Real.exp (32 * D + 4) * Real.exp (-4 * x ^ 2) := hexp4
      _ ≤ Real.exp (32 * D + 4) * (Real.exp (-x ^ 2 / 2) / (1 + x)) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.exp_nonneg _)
      _ ≤ Real.exp (32 * D + 4) * (6 * gaussianQ x) :=
          mul_le_mul_of_nonneg_left hmills (Real.exp_nonneg _)
      _ = C_low * gaussianQ x := by dsimp only [C_low]; ring
  -- Part B: Q < ν0 via union of intermediate slices and lowest layer
  have hpartB : P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧
      selfNormSqSum ξ k ω < ν0} ≤ (C_mid + C_low) * gaussianQ x := by
    let Bset : Set (Fin k → ℝ) :=
      {y : Fin k → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ finPartialSumMax y ∧ ∑ i, y i ^ 2 < ν0}
    have hB_meas : MeasurableSet Bset :=
      (measurableSet_le ((hmeas_sum_sq.sqrt).const_mul x) hmeas_max).inter
        (measurableSet_lt hmeas_sum_sq measurable_const)
    have hB_eq : P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧
        selfNormSqSum ξ k ω < ν0} = Pμ.real Bset := by
      rw [show Pμ = P.map (fun ω (i : Fin k) ↦ ξ i.val ω) from hpi_map.symm]
      simp only [Measure.real]
      congr 1
      rw [Measure.map_apply_of_aemeasurable
        (aemeasurable_pi_iff.mpr fun (i : Fin k) ↦ hξ_aem i.val) hB_meas]
      congr 1; ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bset, selfNormScale_def, hsq_eq,
        walkPrefixMax_eq_finPartialSumMax hk]
    rw [hB_eq]
    let Slice : ℕ → Set (Fin k → ℝ) := fun j ↦
      {y : Fin k → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ finPartialSumMax y ∧
        u (j + 1) < ∑ i, y i ^ 2 ∧ ∑ i, y i ^ 2 ≤ u j}
    have hB_sub : Bset ⊆ (⋃ j ∈ Finset.range J0, Slice j) ∪
        {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0} := by
      intro y ⟨h1, h2⟩
      by_cases hlow : ∑ i, y i ^ 2 ≤ u J0
      · exact Or.inr hlow
      · push Not at hlow
        left
        simp only [Set.mem_iUnion, Finset.mem_range, Slice]
        -- Find j < J0 such that u (j + 1) < Q ≤ u j
        set Q := ∑ i : Fin k, y i ^ 2
        have hQ_lt_u0 : Q < u 0 := by
          have : u 0 = ν0 := by simp [u]
          rwa [this]
        let S : Finset ℕ := (Finset.range (J0 + 1)).filter (fun j ↦ Q ≤ u j)
        have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ J0), hQ_lt_u0.le⟩
        set j := S.max' ⟨0, h0_mem⟩
        have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
        have hj_le_J0 : j ≤ J0 :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
        have hj_Q : Q ≤ u j := (Finset.mem_filter.mp hj_mem).2
        have hj_lt : j < J0 := by
          rcases eq_or_lt_of_le hj_le_J0 with hj_eq | hlt
          · rw [hj_eq] at hj_Q
            exact absurd hj_Q (not_le.mpr hlow)
          · exact hlt
        have hj1_not : ¬(Q ≤ u (j + 1)) := by
          intro hle
          have hmem : j + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hle⟩
          have := Finset.le_max' S (j + 1) hmem
          omega
        exact ⟨j, hj_lt, h1, not_le.mp hj1_not, hj_Q⟩
    have hB_le : Pμ.real Bset ≤
        (∑ j ∈ Finset.range J0, Pμ.real (Slice j)) +
          Pμ.real {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0} := by
      calc Pμ.real Bset
          ≤ Pμ.real ((⋃ j ∈ Finset.range J0, Slice j) ∪
              {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0}) := measureReal_mono hB_sub
        _ ≤ Pμ.real (⋃ j ∈ Finset.range J0, Slice j) +
              Pμ.real {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0} := measureReal_union_le _ _
        _ ≤ (∑ j ∈ Finset.range J0, Pμ.real (Slice j)) +
              Pμ.real {y : Fin k → ℝ | ∑ i, y i ^ 2 ≤ u J0} :=
            add_le_add (measureReal_biUnion_finset_le (Finset.range J0) Slice) le_rfl
    have hmid_le : ∑ j ∈ Finset.range J0, Pμ.real (Slice j) ≤ C_mid * gaussianQ x :=
      calc ∑ j ∈ Finset.range J0, Pμ.real (Slice j)
          ≤ ∑ j ∈ Finset.range J0,
              C2 * Real.exp (32 * D) * Real.exp (-4 * (j : ℝ)) *
                gaussianQ (Real.sqrt (x ^ 2 - (j : ℝ) - 1)) :=
            Finset.sum_le_sum fun j hj ↦ hslice_le j (Finset.mem_range.mp hj)
        _ = C2 * Real.exp (32 * D) * ∑ j ∈ Finset.range J0,
              Real.exp (-4 * (j : ℝ)) * gaussianQ (Real.sqrt (x ^ 2 - (j : ℝ) - 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ C2 * Real.exp (32 * D) *
              (36 * Real.exp 1 * (1 - Real.exp (-3))⁻¹ * gaussianQ x) :=
            mul_le_mul_of_nonneg_left (sum_slice_gaussianQ_le hx_ge4) (by positivity)
        _ = C_mid * gaussianQ x := by dsimp only [C_mid]; ring
    linarith
  -- Combine Part A and Part B
  have hunion : {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω} ⊆
      {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧ ν0 ≤ selfNormSqSum ξ k ω} ∪
      {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧ selfNormSqSum ξ k ω < ν0} := by
    intro ω hω
    rcases le_or_gt ν0 (selfNormSqSum ξ k ω) with hge | hlt
    · exact Or.inl ⟨hω, hge⟩
    · exact Or.inr ⟨hω, hlt⟩
  have hC_ge : C1 + C_mid + C_low ≤ C := le_max_right _ _
  calc P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω}
      ≤ P.real ({ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧ ν0 ≤ selfNormSqSum ξ k ω} ∪
          {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧ selfNormSqSum ξ k ω < ν0}) :=
        measureReal_mono hunion
    _ ≤ P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧ ν0 ≤ selfNormSqSum ξ k ω} +
          P.real {ω | x * selfNormScale ξ k ω ≤ walkPrefixMax ξ k ω ∧ selfNormSqSum ξ k ω < ν0} :=
        measureReal_union_le _ _
    _ ≤ C1 * gaussianQ x + (C_mid + C_low) * gaussianQ x := add_le_add hpartA hpartB
    _ = (C1 + C_mid + C_low) * gaussianQ x := by ring
    _ ≤ C * gaussianQ x := mul_le_mul_of_nonneg_right hC_ge (gaussianQ_nonneg _)

end BoundedSelfNorm

end ProbabilityTheory
