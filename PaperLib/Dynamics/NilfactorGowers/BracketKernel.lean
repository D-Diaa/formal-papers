module

public import PaperLib.Dynamics.NilfactorGowers.TorusEquidistribution

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Periodic Bracket Cutoff Kernels and Lagrange Interpolation

Periodic Lipschitz cutoff and tent observables on $\mathbb{T}^m$ and $\mathbb{T}^{m+1}$ avoiding
the discontinuity of `Int.fract`, together with well-separated subsets and real-variable Newton
binomial polynomial interpolation bounds.

## Main declarations

* `AddCircle.torusCutoff`, `AddCircle.torusTent`, `AddCircle.bracketTestFunc`: $1$-periodic
  Lipschitz cutoff and tent observables on $\mathbb{T}^m$ and $\mathbb{T}^{m+1}$.
* `AddCircle.exists_well_separated_finset`: greedy extraction of a well-separated $(s+1)$-tuple.
* `AddCircle.realBinomPoly`, `AddCircle.abs_poly_sub_le_of_well_separated`: real-variable Newton
  binomial polynomial and Lagrange-interpolation Lipschitz bound.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators

namespace AddCircle

/-! ### Section 1: Periodic Cutoff, Tent, and Bracket Test Observables -/

/-- $1$-periodic Lipschitz cutoff vanishing on $\|x\|_{\mathbb{R}/\mathbb{Z}} \le \eta$ and equal
to $1$ on $\|x\|_{\mathbb{R}/\mathbb{Z}} \ge 2\eta$. -/
noncomputable def torusCutoff (η x : ℝ) : ℝ :=
  min 1 (max 0 ((‖(x : AddCircle (1 : ℝ))‖ - η) / η))

lemma torusCutoff_def (η x : ℝ) :
    torusCutoff η x = min 1 (max 0 ((‖(x : AddCircle (1 : ℝ))‖ - η) / η)) := rfl

lemma torusCutoff_nonneg (η x : ℝ) : 0 ≤ torusCutoff η x :=
  le_min zero_le_one (le_max_left _ _)

lemma torusCutoff_le_one (η x : ℝ) : torusCutoff η x ≤ 1 :=
  min_le_left _ _

lemma torusCutoff_eq_zero {η x : ℝ} (hη : 0 < η) (hx : ‖(x : AddCircle (1 : ℝ))‖ ≤ η) :
    torusCutoff η x = 0 := by
  rw [torusCutoff_def]
  have hle : (‖(x : AddCircle (1 : ℝ))‖ - η) / η ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [max_eq_left hle, min_eq_right zero_le_one]

lemma torusCutoff_eq_one {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ ‖(x : AddCircle (1 : ℝ))‖) :
    torusCutoff η x = 1 := by
  rw [torusCutoff_def]
  have hge : 1 ≤ (‖(x : AddCircle (1 : ℝ))‖ - η) / η := by
    rw [le_div_iff₀ hη]; linarith
  rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]

lemma torusCutoff_add_int (η x : ℝ) (k : ℤ) : torusCutoff η (x + (k : ℝ)) = torusCutoff η x := by
  have hk : ((x + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.mk_add, show ((k : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq_iff_sub_mem]
      simp [AddSubgroup.mem_zmultiples_iff], add_zero]
  simp only [torusCutoff_def, hk]

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_clamp01_sub_le (a b : ℝ) :
    |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have h2 (u v : ℝ) : |min 1 u - min 1 v| ≤ |u - v| := by
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_right hv]
  exact (h2 _ _).trans (abs_max_zero_sub_le a b)

lemma abs_torusCutoff_sub_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |torusCutoff η x - torusCutoff η y| ≤ η⁻¹ * ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [torusCutoff_def, torusCutoff_def]
  refine (abs_clamp01_sub_le _ _).trans ?_
  have hsub : (‖(x : AddCircle (1 : ℝ))‖ - η) / η - (‖(y : AddCircle (1 : ℝ))‖ - η) / η =
      (‖(x : AddCircle (1 : ℝ))‖ - ‖(y : AddCircle (1 : ℝ))‖) / η := by ring
  rw [hsub, abs_div, abs_of_pos hη, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [← QuotientAddGroup.mk_sub] using
    abs_norm_sub_norm_le (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ))

/-- $1$-periodic Lipschitz tent function equal to $1$ at $0$, $\ge 1/2$ on
$\|x\|_{\mathbb{R}/\mathbb{Z}} \le \tau/2$, and vanishing on
$\|x\|_{\mathbb{R}/\mathbb{Z}} \ge \tau$. -/
noncomputable def torusTent (τ x : ℝ) : ℝ :=
  max 0 (1 - ‖(x : AddCircle (1 : ℝ))‖ / τ)

lemma torusTent_def (τ x : ℝ) :
    torusTent τ x = max 0 (1 - ‖(x : AddCircle (1 : ℝ))‖ / τ) := rfl

lemma torusTent_nonneg (τ x : ℝ) : 0 ≤ torusTent τ x := le_max_left _ _

lemma torusTent_le_one {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : torusTent τ x ≤ 1 := by
  rw [torusTent_def]
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (norm_nonneg _) hτ.le))

lemma torusTent_ge_half {τ x : ℝ} (hτ : 0 < τ) (hx : ‖(x : AddCircle (1 : ℝ))‖ ≤ τ / 2) :
    (1 / 2 : ℝ) ≤ torusTent τ x := by
  rw [torusTent_def]
  refine le_max_of_le_right ?_
  have hle : ‖(x : AddCircle (1 : ℝ))‖ / τ ≤ 1 / 2 := by
    rw [div_le_iff₀ hτ]; linarith
  linarith

lemma torusTent_eq_zero {τ x : ℝ} (hτ : 0 < τ) (hx : τ ≤ ‖(x : AddCircle (1 : ℝ))‖) :
    torusTent τ x = 0 := by
  rw [torusTent_def]
  have hge : 1 ≤ ‖(x : AddCircle (1 : ℝ))‖ / τ := by
    rw [le_div_iff₀ hτ]; linarith
  exact max_eq_left (by linarith)

lemma torusTent_add_int (τ x : ℝ) (k : ℤ) : torusTent τ (x + (k : ℝ)) = torusTent τ x := by
  have hk : ((x + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.mk_add, show ((k : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq_iff_sub_mem]
      simp [AddSubgroup.mem_zmultiples_iff], add_zero]
  simp only [torusTent_def, hk]

lemma abs_torusTent_sub_le {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    |torusTent τ x - torusTent τ y| ≤ τ⁻¹ * ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [torusTent_def, torusTent_def]
  refine (abs_max_zero_sub_le _ _).trans ?_
  have hsub : (1 - ‖(x : AddCircle (1 : ℝ))‖ / τ) - (1 - ‖(y : AddCircle (1 : ℝ))‖ / τ) =
      -(‖(x : AddCircle (1 : ℝ))‖ - ‖(y : AddCircle (1 : ℝ))‖) / τ := by ring
  rw [hsub, abs_div, abs_neg, abs_of_pos hτ, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [← QuotientAddGroup.mk_sub] using
    abs_norm_sub_norm_le (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ))

lemma continuous_torusTent (τ : ℝ) : Continuous (torusTent τ) :=
  continuous_const.max
    (continuous_const.sub ((continuous_norm.comp continuous_quotient_mk').div_const τ))

lemma norm_addCircle_le_abs (x : ℝ) : ‖(x : AddCircle (1 : ℝ))‖ ≤ |x| := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  simpa using round_le x 0

lemma norm_addCircle_eq_min_fract (x : ℝ) :
    ‖(x : AddCircle (1 : ℝ))‖ = min (Int.fract x) (1 - Int.fract x) := by
  have hq : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨⌊x⌋, ?_⟩
    simp only [Int.fract, zsmul_eq_mul, mul_one]; ring
  rw [hq, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  set u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · simpa [abs_of_nonneg hu0] using round_le u 0
    · have h1 : |u - (round u : ℝ)| ≤ |u - 1| := by simpa using round_le u 1
      exact h1.trans_eq (by rw [abs_of_nonpos (by linarith)]; ring)
  · rcases le_or_gt (round u) 0 with hk | hk
    · have hkr : (round u : ℝ) ≤ 0 := by exact_mod_cast hk
      calc min u (1 - u) ≤ u := min_le_left _ _
        _ ≤ u - (round u : ℝ) := by linarith
        _ ≤ |u - (round u : ℝ)| := le_abs_self _
    · have hkr : (1 : ℝ) ≤ (round u : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk)
      calc min u (1 - u) ≤ 1 - u := min_le_right _ _
        _ ≤ -(u - (round u : ℝ)) := by linarith
        _ ≤ |u - (round u : ℝ)| := neg_le_abs _

lemma norm_addCircle_ge_of_mem_Ioc {τ t : ℝ} (hτ : 0 < τ)
    (ht1 : τ < t) (ht2 : t ≤ 1 - τ) : τ ≤ ‖(t : AddCircle (1 : ℝ))‖ := by
  rw [norm_addCircle_eq_min_fract, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact le_min ht1.le (by linarith)

lemma integral_torusTent_le {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) :
    ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ t ≤ 2 * τ := by
  have hpt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      torusTent τ t ≤ (Set.Ioc (0 : ℝ) τ).indicator (fun _ ↦ (1 : ℝ)) t +
        (Set.Ioc (1 - τ) 1).indicator (fun _ ↦ (1 : ℝ)) t := by
    by_cases h1 : t ≤ τ
    · have hm : t ∈ Set.Ioc (0 : ℝ) τ := ⟨ht.1, h1⟩
      rw [Set.indicator_of_mem hm]
      have hnn : 0 ≤ (Set.Ioc (1 - τ) 1).indicator (fun _ ↦ (1 : ℝ)) t :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
      linarith [torusTent_le_one hτ t]
    · by_cases h2 : 1 - τ < t
      · have hm : t ∈ Set.Ioc (1 - τ) 1 := ⟨h2, ht.2⟩
        rw [Set.indicator_of_mem hm]
        have hnn : 0 ≤ (Set.Ioc (0 : ℝ) τ).indicator (fun _ ↦ (1 : ℝ)) t :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
        linarith [torusTent_le_one hτ t]
      · push Not at h1 h2
        rw [torusTent_eq_zero hτ (norm_addCircle_ge_of_mem_Ioc hτ h1 h2)]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  have hvol_fin : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hint1 : IntegrableOn ((Set.Ioc (0 : ℝ) τ).indicator (fun _ ↦ (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) :=
    (integrableOn_const (hs := hvol_fin)).indicator measurableSet_Ioc
  have hint2 : IntegrableOn ((Set.Ioc (1 - τ) 1).indicator (fun _ ↦ (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) :=
    (integrableOn_const (hs := hvol_fin)).indicator measurableSet_Ioc
  have hmono := setIntegral_mono_on (continuous_torusTent τ).integrableOn_Ioc
    (hint1.add hint2) measurableSet_Ioc hpt
  refine hmono.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith)),
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by linarith)),
    setIntegral_const, setIntegral_const]
  simp [max_eq_left hτ.le]
  ring

lemma integral_torusTent_shift_le {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (c : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ (t + c) ≤ 2 * τ := by
  let h : (Fin 1 → ℝ) → ℝ := fun u ↦ torusTent τ (u 0)
  have hh_meas : AEStronglyMeasurable h (unitCubeMeasure 1) :=
    ((continuous_torusTent τ).comp (continuous_apply 0)).aestronglyMeasurable
  have hh_per (u : Fin 1 → ℝ) (k : Fin 1 → ℤ) : h (fun r ↦ u r + (k r : ℝ)) = h u :=
    torusTent_add_int τ (u 0) (k 0)
  have hmp := measurePreserving_piUnique (X := fun _ : Fin 1 ↦ ℝ)
    (fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
  have hsh := integral_unitCubeMeasure_shift_periodic hh_meas hh_per (fun _ ↦ c)
  have hL : ∫ t, h (fun r ↦ t r + c) ∂unitCubeMeasure 1 =
      ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ (t + c) := by
    rw [unitCubeMeasure_def]
    simpa [h] using hmp.integral_comp' (fun t : ℝ ↦ torusTent τ (t + c))
  have hR : ∫ t, h t ∂unitCubeMeasure 1 = ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ t := by
    rw [unitCubeMeasure_def]
    simpa [h] using hmp.integral_comp' (fun t : ℝ ↦ torusTent τ t)
  rw [← hL, hsh, hR]
  exact integral_torusTent_le hτ hτ4

lemma integral_torusTent_sub_le {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (c : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ (c - t) ≤ 2 * τ := by
  let h : (Fin 1 → ℝ) → ℝ := fun u ↦ torusTent τ (u 0)
  have hh_meas : AEStronglyMeasurable h (unitCubeMeasure 1) :=
    ((continuous_torusTent τ).comp (continuous_apply 0)).aestronglyMeasurable
  have hh_per (u : Fin 1 → ℝ) (k : Fin 1 → ℤ) : h (fun r ↦ u r + (k r : ℝ)) = h u :=
    torusTent_add_int τ (u 0) (k 0)
  have hmp := measurePreserving_piUnique (X := fun _ : Fin 1 ↦ ℝ)
    (fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
  have hsh := integral_unitCubeMeasure_sub_periodic hh_meas hh_per (fun _ ↦ c)
  have hL : ∫ t, h (fun r ↦ c - t r) ∂unitCubeMeasure 1 =
      ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ (c - t) := by
    rw [unitCubeMeasure_def]
    simpa [h] using hmp.integral_comp' (fun t : ℝ ↦ torusTent τ (c - t))
  have hR : ∫ t, h t ∂unitCubeMeasure 1 = ∫ t in Set.Ioc (0 : ℝ) 1, torusTent τ t := by
    rw [unitCubeMeasure_def]
    simpa [h] using hmp.integral_comp' (fun t : ℝ ↦ torusTent τ t)
  rw [← hL, hsh, hR]
  exact integral_torusTent_le hτ hτ4

lemma abs_fract_sub_eq_norm_addCircle {η x y : ℝ} (hη : 0 < η)
    (hx : η < ‖(x : AddCircle (1 : ℝ))‖) (hy : η < ‖(y : AddCircle (1 : ℝ))‖)
    (hxy : ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ < η / 2) :
    |Int.fract x - Int.fract y| = ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hbounds (u : ℝ) (hu : η < ‖(u : AddCircle (1 : ℝ))‖) :
      η < Int.fract u ∧ Int.fract u < 1 - η := by
    rw [norm_addCircle_eq_min_fract] at hu
    exact ⟨lt_of_lt_of_le hu (min_le_left _ _),
      by linarith [min_le_right (Int.fract u) (1 - Int.fract u)]⟩
  obtain ⟨hx1, hx2⟩ := hbounds x hx
  obtain ⟨hy1, hy2⟩ := hbounds y hy
  have hab : |Int.fract x - Int.fract y| < 1 - 2 * η := by
    rw [abs_lt]; constructor <;> linarith
  have heq_ac : ((Int.fract x - Int.fract y : ℝ) : AddCircle (1 : ℝ)) =
      ((x - y : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
    simp only [Int.fract, zsmul_eq_mul, mul_one, Int.cast_sub]; ring
  rw [← heq_ac] at hxy ⊢
  rw [norm_addCircle_eq_min_fract] at hxy ⊢
  by_cases hnn : 0 ≤ Int.fract x - Int.fract y
  · have hlt1 : Int.fract x - Int.fract y < 1 := by linarith [abs_of_nonneg hnn]
    have hfr : Int.fract (Int.fract x - Int.fract y) = Int.fract x - Int.fract y :=
      Int.fract_eq_self.mpr ⟨hnn, hlt1⟩
    rw [hfr] at hxy ⊢
    rw [abs_of_nonneg hnn]
    have hle : Int.fract x - Int.fract y ≤ 1 - (Int.fract x - Int.fract y) := by
      have : Int.fract x - Int.fract y < η / 2 ∨ 1 - (Int.fract x - Int.fract y) < η / 2 :=
        min_lt_iff.mp hxy
      rcases this with h | h <;> linarith [abs_of_nonneg hnn]
    exact (min_eq_left hle).symm
  · push Not at hnn
    have hgt : -1 < Int.fract x - Int.fract y := by linarith [abs_of_neg hnn]
    have hfl : ⌊Int.fract x - Int.fract y⌋ = -1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : Int.fract (Int.fract x - Int.fract y) = 1 + (Int.fract x - Int.fract y) := by
      rw [Int.fract, hfl]; push_cast; ring
    rw [hfr] at hxy ⊢
    rw [abs_of_neg hnn]
    have hle : 1 - (1 + (Int.fract x - Int.fract y)) ≤ 1 + (Int.fract x - Int.fract y) := by
      have : 1 + (Int.fract x - Int.fract y) < η / 2 ∨
          1 - (1 + (Int.fract x - Int.fract y)) < η / 2 := min_lt_iff.mp hxy
      rcases this with h | h <;> linarith [abs_of_neg hnn]
    rw [min_eq_right hle]; ring

/-- Bracket test function on $\mathbb{R}^m$:
$F(x) = (\prod_{r=0}^{m-1} \chi_\eta(x_r)) \Phi_\tau(c + \sum_r w_r \{x_r\})$. -/
noncomputable def bracketTestFunc (m : ℕ) (η τ : ℝ) (w : Fin m → ℝ) (c : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  (∏ r : Fin m, torusCutoff η (x r)) * torusTent τ (c + ∑ r : Fin m, w r * Int.fract (x r))

lemma bracketTestFunc_def (m : ℕ) (η τ : ℝ) (w : Fin m → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    bracketTestFunc m η τ w c x =
      (∏ r : Fin m, torusCutoff η (x r)) *
        torusTent τ (c + ∑ r : Fin m, w r * Int.fract (x r)) := rfl

@[simp]
lemma bracketTestFunc_add_int_c (m : ℕ) (η τ : ℝ) (w : Fin m → ℝ) (c : ℝ) (k : ℤ)
    (x : Fin m → ℝ) :
    bracketTestFunc m η τ w (c + (k : ℝ)) x = bracketTestFunc m η τ w c x := by
  simp only [bracketTestFunc_def]
  congr 1
  rw [show c + (k : ℝ) + ∑ r : Fin m, w r * Int.fract (x r) =
    (c + ∑ r : Fin m, w r * Int.fract (x r)) + (k : ℝ) by ring, torusTent_add_int]

lemma bracketTestFunc_nonneg (m : ℕ) (η τ : ℝ) (w : Fin m → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    0 ≤ bracketTestFunc m η τ w c x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ torusCutoff_nonneg η _) (torusTent_nonneg τ _)

lemma bracketTestFunc_le_one {m : ℕ} {η τ : ℝ} (hτ : 0 < τ) (w : Fin m → ℝ) (c : ℝ)
    (x : Fin m → ℝ) : bracketTestFunc m η τ w c x ≤ 1 := by
  have hprod : ∏ r : Fin m, torusCutoff η (x r) ≤ 1 := by
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simp
    | cons r s hr ih =>
        rw [Finset.prod_cons]
        exact (mul_le_mul (torusCutoff_le_one η _) ih
          (Finset.prod_nonneg fun _ _ ↦ torusCutoff_nonneg η _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul hprod (torusTent_le_one hτ _) (torusTent_nonneg τ _) zero_le_one).trans_eq
    (one_mul 1)

lemma bracketTestFunc_add_int (m : ℕ) (η τ : ℝ) (w : Fin m → ℝ) (c : ℝ)
    (x : Fin m → ℝ) (k : Fin m → ℤ) :
    bracketTestFunc m η τ w c (fun r ↦ x r + (k r : ℝ)) = bracketTestFunc m η τ w c x := by
  simp only [bracketTestFunc, torusCutoff_add_int, Int.fract_add_intCast]

private lemma prod_le_pow_of_nonneg_le {ι : Type*} (s : Finset ι) {M : ℝ} (hM : 0 ≤ M)
    {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ M) :
    ∏ i ∈ s, f i ≤ M ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b t hb ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    have hb1 := hf1 b (Finset.mem_cons_self b t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_cons_of_mem hi)
    have ht1 := ih (fun i hi ↦ hf0 i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul hb1 ht1 ht0 hM

private lemma abs_finset_prod_sub_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    have hpf0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hpf1 : ∏ i ∈ s, f i ≤ 1 :=
      (prod_le_pow_of_nonneg_le s zero_le_one
        (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))).trans_eq (one_pow _)
    have hga0 := hg0 a (Finset.mem_insert_self a s)
    have hga1 := hg1 a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi))
    calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
      _ ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := abs_add_le _ _
      _ = |f a - g a| * (∏ i ∈ s, f i) + g a * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpf0, abs_of_nonneg hga0]
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ s, |f i - g i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpf1 (abs_nonneg _))
            (mul_le_mul hga1 hih (abs_nonneg _) zero_le_one)
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

lemma abs_bracketTestFunc_sub_le {m : ℕ} {η τ W : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hW : 1 ≤ W)
    {w : Fin m → ℝ} (hw : ∀ r, |w r| ≤ W) (c c' : ℝ) (x y : Fin m → ℝ) :
    |bracketTestFunc m η τ w c x - bracketTestFunc m η τ w c' y| ≤
      (2 / η + W / τ) * (‖((c - c' : ℝ) : AddCircle (1 : ℝ))‖ +
        ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖) := by
  set D : ℝ := ‖((c - c' : ℝ) : AddCircle (1 : ℝ))‖ +
    ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖
  have hD_nn : 0 ≤ D := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hL_ge : 2 / η ≤ 2 / η + W / τ := le_add_of_nonneg_right (by positivity)
  by_cases hbig : ∃ r : Fin m, η / 2 ≤ ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖
  · obtain ⟨r₀, hr₀⟩ := hbig
    have hdiff1 : |bracketTestFunc m η τ w c x - bracketTestFunc m η τ w c' y| ≤ 1 := by
      rw [abs_le]; constructor <;>
        linarith [bracketTestFunc_nonneg m η τ w c x, bracketTestFunc_le_one (η := η) hτ w c x,
          bracketTestFunc_nonneg m η τ w c' y, bracketTestFunc_le_one (η := η) hτ w c' y]
    have hr₀D : ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ D := by
      refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
      exact Finset.single_le_sum (f := fun r : Fin m ↦ ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₀)
    have h1 : (1 : ℝ) ≤ (2 / η) * D := by
      have : (2 / η) * (η / 2) = 1 := by field_simp [hη.ne']
      calc (1 : ℝ) = (2 / η) * (η / 2) := this.symm
        _ ≤ (2 / η) * D := mul_le_mul_of_nonneg_left (hr₀.trans hr₀D) (by positivity)
    exact hdiff1.trans (h1.trans (mul_le_mul_of_nonneg_right hL_ge hD_nn))
  · push Not at hbig
    by_cases hzero : ∃ r : Fin m,
        ‖(x r : AddCircle (1 : ℝ))‖ ≤ η ∨ ‖(y r : AddCircle (1 : ℝ))‖ ≤ η
    · obtain ⟨r₀, hr₀ | hr₀⟩ := hzero
      · have hfx : bracketTestFunc m η τ w c x = 0 := by
          simp only [bracketTestFunc]
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (torusCutoff_eq_zero hη hr₀), zero_mul]
        rw [hfx, zero_sub, abs_neg, abs_of_nonneg (bracketTestFunc_nonneg m η τ w c' y)]
        have hpy : bracketTestFunc m η τ w c' y ≤ torusCutoff η (y r₀) := by
          have hrest : ∏ r ∈ Finset.univ.erase r₀, torusCutoff η (y r) ≤ 1 :=
            (prod_le_pow_of_nonneg_le _ zero_le_one
              (fun _ _ ↦ torusCutoff_nonneg η _)
              (fun _ _ ↦ torusCutoff_le_one η _)).trans_eq (one_pow _)
          simp only [bracketTestFunc]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          calc torusCutoff η (y r₀) * (∏ r ∈ Finset.univ.erase r₀, torusCutoff η (y r)) *
                torusTent τ (c' + ∑ r, w r * Int.fract (y r))
            _ ≤ torusCutoff η (y r₀) * 1 * 1 := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left hrest (torusCutoff_nonneg η _))
                  (torusTent_le_one hτ _) (torusTent_nonneg τ _)
                  (by linarith [torusCutoff_nonneg η (y r₀)])
            _ = torusCutoff η (y r₀) := by ring
        have hcut : torusCutoff η (y r₀) ≤ η⁻¹ * ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ := by
          calc torusCutoff η (y r₀) = |torusCutoff η (x r₀) - torusCutoff η (y r₀)| := by
                rw [torusCutoff_eq_zero hη hr₀, zero_sub, abs_neg,
                  abs_of_nonneg (torusCutoff_nonneg η _)]
            _ ≤ η⁻¹ * ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ := abs_torusCutoff_sub_le hη _ _
        have hr₀D : ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ D :=
          le_add_of_nonneg_of_le (norm_nonneg _)
            (Finset.single_le_sum (f := fun r : Fin m ↦ ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₀))
        calc bracketTestFunc m η τ w c' y ≤ η⁻¹ * D :=
              hpy.trans (hcut.trans (mul_le_mul_of_nonneg_left hr₀D (by positivity)))
          _ ≤ (2 / η + W / τ) * D := by
              refine mul_le_mul_of_nonneg_right ?_ hD_nn
              have : η⁻¹ ≤ 2 / η := by rw [inv_eq_one_div]; gcongr; norm_num
              linarith [show 0 ≤ W / τ by positivity]
      · have hfy : bracketTestFunc m η τ w c' y = 0 := by
          simp only [bracketTestFunc]
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (torusCutoff_eq_zero hη hr₀), zero_mul]
        rw [hfy, sub_zero, abs_of_nonneg (bracketTestFunc_nonneg m η τ w c x)]
        have hpx : bracketTestFunc m η τ w c x ≤ torusCutoff η (x r₀) := by
          have hrest : ∏ r ∈ Finset.univ.erase r₀, torusCutoff η (x r) ≤ 1 :=
            (prod_le_pow_of_nonneg_le _ zero_le_one
              (fun _ _ ↦ torusCutoff_nonneg η _)
              (fun _ _ ↦ torusCutoff_le_one η _)).trans_eq (one_pow _)
          simp only [bracketTestFunc]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          calc torusCutoff η (x r₀) * (∏ r ∈ Finset.univ.erase r₀, torusCutoff η (x r)) *
                torusTent τ (c + ∑ r, w r * Int.fract (x r))
            _ ≤ torusCutoff η (x r₀) * 1 * 1 := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left hrest (torusCutoff_nonneg η _))
                  (torusTent_le_one hτ _) (torusTent_nonneg τ _)
                  (by linarith [torusCutoff_nonneg η (x r₀)])
            _ = torusCutoff η (x r₀) := by ring
        have hcut : torusCutoff η (x r₀) ≤ η⁻¹ * ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ := by
          calc torusCutoff η (x r₀) = |torusCutoff η (x r₀) - torusCutoff η (y r₀)| := by
                rw [torusCutoff_eq_zero hη hr₀, sub_zero, abs_of_nonneg (torusCutoff_nonneg η _)]
            _ ≤ η⁻¹ * ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ := abs_torusCutoff_sub_le hη _ _
        have hr₀D : ‖((x r₀ - y r₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ D :=
          le_add_of_nonneg_of_le (norm_nonneg _)
            (Finset.single_le_sum (f := fun r : Fin m ↦ ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₀))
        calc bracketTestFunc m η τ w c x ≤ η⁻¹ * D :=
              hpx.trans (hcut.trans (mul_le_mul_of_nonneg_left hr₀D (by positivity)))
          _ ≤ (2 / η + W / τ) * D := by
              refine mul_le_mul_of_nonneg_right ?_ hD_nn
              have : η⁻¹ ≤ 2 / η := by rw [inv_eq_one_div]; gcongr; norm_num
              linarith [show 0 ≤ W / τ by positivity]
    · push Not at hzero
      set Px := ∏ r : Fin m, torusCutoff η (x r)
      set Py := ∏ r : Fin m, torusCutoff η (y r)
      set Tx := torusTent τ (c + ∑ r : Fin m, w r * Int.fract (x r))
      set Ty := torusTent τ (c' + ∑ r : Fin m, w r * Int.fract (y r))
      have hPy0 : 0 ≤ Py := Finset.prod_nonneg fun _ _ ↦ torusCutoff_nonneg η _
      have hPy1 : Py ≤ 1 :=
        (prod_le_pow_of_nonneg_le _ zero_le_one
          (fun _ _ ↦ torusCutoff_nonneg η _)
          (fun _ _ ↦ torusCutoff_le_one η _)).trans_eq (one_pow _)
      have hTx0 : 0 ≤ Tx := torusTent_nonneg τ _
      have hTx1 : Tx ≤ 1 := torusTent_le_one hτ _
      have hP_diff : |Px - Py| ≤ η⁻¹ * ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ := by
        refine (abs_finset_prod_sub_le Finset.univ
          (fun _ _ ↦ torusCutoff_nonneg η _) (fun _ _ ↦ torusCutoff_le_one η _)
          (fun _ _ ↦ torusCutoff_nonneg η _) (fun _ _ ↦ torusCutoff_le_one η _)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ ↦ abs_torusCutoff_sub_le hη (x r) (y r)
      have hT_diff : |Tx - Ty| ≤ (W / τ) * D := by
        refine (abs_torusTent_sub_le hτ _ _).trans ?_
        rw [div_eq_mul_inv, mul_comm W τ⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have harg : (c + ∑ r : Fin m, w r * Int.fract (x r)) -
              (c' + ∑ r : Fin m, w r * Int.fract (y r)) =
            (c - c') + ∑ r : Fin m, w r * (Int.fract (x r) - Int.fract (y r)) := by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
        rw [harg, QuotientAddGroup.mk_add]
        refine (norm_add_le _ _).trans ?_
        have hsum_norm : ‖((∑ r : Fin m, w r * (Int.fract (x r) - Int.fract (y r)) : ℝ) :
              AddCircle (1 : ℝ))‖ ≤ W * ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ := by
          refine (norm_addCircle_le_abs _).trans ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul, abs_fract_sub_eq_norm_addCircle hη (hzero r).1 (hzero r).2 (hbig r)]
          exact mul_le_mul_of_nonneg_right (hw r) (norm_nonneg _)
        calc ‖((c - c' : ℝ) : AddCircle (1 : ℝ))‖ +
              ‖((∑ r : Fin m, w r * (Int.fract (x r) - Int.fract (y r)) : ℝ) :
                AddCircle (1 : ℝ))‖
          _ ≤ W * ‖((c - c' : ℝ) : AddCircle (1 : ℝ))‖ +
              W * ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ :=
              add_le_add (le_mul_of_one_le_left (norm_nonneg _) hW) hsum_norm
          _ = W * D := by rw [← mul_add]
      have hsplit : Px * Tx - Py * Ty = (Px - Py) * Tx + Py * (Tx - Ty) := by ring
      change |Px * Tx - Py * Ty| ≤ (2 / η + W / τ) * D
      rw [hsplit]
      calc |(Px - Py) * Tx + Py * (Tx - Ty)|
        _ ≤ |(Px - Py) * Tx| + |Py * (Tx - Ty)| := abs_add_le _ _
        _ = |Px - Py| * Tx + Py * |Tx - Ty| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hTx0, abs_of_nonneg hPy0]
        _ ≤ |Px - Py| * 1 + 1 * |Tx - Ty| :=
            add_le_add (mul_le_mul_of_nonneg_left hTx1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hPy1 (abs_nonneg _))
        _ ≤ (η⁻¹ * D) + (W / τ) * D := by
            have hleD : ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ ≤ D :=
              le_add_of_nonneg_left (norm_nonneg _)
            linarith [hP_diff, hT_diff, mul_le_mul_of_nonneg_left hleD (by positivity : 0 ≤ η⁻¹)]
        _ ≤ (2 / η + W / τ) * D := by
            rw [add_mul]
            refine add_le_add ?_ le_rfl
            refine mul_le_mul_of_nonneg_right ?_ hD_nn
            rw [inv_eq_one_div]; gcongr; norm_num

lemma continuous_bracketTestFunc {m : ℕ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (w : Fin m → ℝ) (c : ℝ) : Continuous (bracketTestFunc m η τ w c) := by
  set W : ℝ := max 1 (∑ r : Fin m, |w r|)
  have hW : 1 ≤ W := le_max_left _ _
  have hw : ∀ r : Fin m, |w r| ≤ W := fun r ↦
    (Finset.single_le_sum (f := fun i : Fin m ↦ |w i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ r)).trans (le_max_right _ _)
  rw [Metric.continuous_iff]
  intro x ε hε
  set L : ℝ := 2 / η + W / τ
  have hL : 0 < L := by positivity
  refine ⟨ε / (L * ((m : ℝ) + 1)), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_bracketTestFunc_sub_le hη hτ hW hw c c y x).trans_lt ?_
  rw [sub_self, QuotientAddGroup.mk_zero, norm_zero, zero_add]
  have hsum : ∑ r : Fin m, ‖((y r - x r : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (m : ℝ) * (ε / (L * ((m : ℝ) + 1))) := by
    calc ∑ r : Fin m, ‖((y r - x r : ℝ) : AddCircle (1 : ℝ))‖
      _ ≤ ∑ _r : Fin m, (ε / (L * ((m : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun r _ ↦ (norm_addCircle_le_abs _).trans ?_
          exact (dist_le_pi_dist y x r).trans hy.le
      _ = (m : ℝ) * (ε / (L * ((m : ℝ) + 1))) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc L * ∑ r : Fin m, ‖((y r - x r : ℝ) : AddCircle (1 : ℝ))‖
    _ ≤ L * ((m : ℝ) * (ε / (L * ((m : ℝ) + 1)))) := mul_le_mul_of_nonneg_left hsum hL.le
    _ = ε * ((m : ℝ) / ((m : ℝ) + 1)) := by field_simp [hL.ne']
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

lemma continuous_bracketTestFunc_joint {m : ℕ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (w : Fin m → ℝ) :
    Continuous (fun z : Fin (m + 1) → ℝ ↦
      bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)) := by
  set W : ℝ := max 1 (∑ r : Fin m, |w r|)
  have hW : 1 ≤ W := le_max_left _ _
  have hw : ∀ r : Fin m, |w r| ≤ W := fun r ↦
    (Finset.single_le_sum (f := fun i : Fin m ↦ |w i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ r)).trans (le_max_right _ _)
  rw [Metric.continuous_iff]
  intro x ε hε
  set L : ℝ := 2 / η + W / τ
  have hL : 0 < L := by positivity
  refine ⟨ε / (L * ((m : ℝ) + 2)), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_bracketTestFunc_sub_le hη hτ hW hw _ _ _ _).trans_lt ?_
  have hlast : ‖((y (Fin.last m) - x (Fin.last m) : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ε / (L * ((m : ℝ) + 2)) :=
    (norm_addCircle_le_abs _).trans ((dist_le_pi_dist y x (Fin.last m)).trans hy.le)
  have hsum : ∑ r : Fin m, ‖((y r.castSucc - x r.castSucc : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (m : ℝ) * (ε / (L * ((m : ℝ) + 2))) := by
    calc ∑ r : Fin m, ‖((y r.castSucc - x r.castSucc : ℝ) : AddCircle (1 : ℝ))‖
      _ ≤ ∑ _r : Fin m, (ε / (L * ((m : ℝ) + 2))) := by
          refine Finset.sum_le_sum fun r _ ↦ (norm_addCircle_le_abs _).trans ?_
          exact (dist_le_pi_dist y x r.castSucc).trans hy.le
      _ = (m : ℝ) * (ε / (L * ((m : ℝ) + 2))) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc L * (‖((y (Fin.last m) - x (Fin.last m) : ℝ) : AddCircle (1 : ℝ))‖ +
        ∑ r : Fin m, ‖((y r.castSucc - x r.castSucc : ℝ) : AddCircle (1 : ℝ))‖)
    _ ≤ L * (((m : ℝ) + 1) * (ε / (L * ((m : ℝ) + 2)))) := by
        refine mul_le_mul_of_nonneg_left (by linarith) hL.le
    _ = ε * (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by field_simp [hL.ne']
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

lemma integral_bracketTestFunc_joint_le {m : ℕ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ4 : τ ≤ 1 / 4) (w : Fin m → ℝ) :
    ∫ z, bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)
      ∂unitCubeMeasure (m + 1) ≤ 2 * τ := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ₁)
      (μ₁.prod (Measure.pi fun _ : Fin m ↦ μ₁)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) (Fin.last m)
  let F : (Fin (m + 1) → ℝ) → ℝ := fun z ↦
    bracketTestFunc m η τ w (z (Fin.last m)) (fun r ↦ z r.castSucc)
  let G : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    bracketTestFunc m η τ w p.1 p.2
  have hcomp : ∀ z, G (e z) = F z := fun z ↦ by
    have he1 : (e z).1 = z (Fin.last m) := rfl
    have he2 : (e z).2 = fun r ↦ z r.castSucc := by
      ext r; change z ((Fin.last m).succAbove r) = z r.castSucc; rw [Fin.succAbove_last]
    dsimp only [G, F]; rw [he1, he2]
  have hF_int : Integrable F (Measure.pi fun _ : Fin (m + 1) ↦ μ₁) := by
    change Integrable F (unitCubeMeasure (m + 1))
    refine Integrable.of_bound (continuous_bracketTestFunc_joint hη hτ w).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg m η τ w _ _)]
    exact bracketTestFunc_le_one hτ w _ _
  have hG_int : Integrable G (μ₁.prod (Measure.pi fun _ : Fin m ↦ μ₁)) := by
    have hGe : (G ∘ e) = F := funext hcomp
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp (hGe ▸ hF_int)
  have hI_eq : ∫ z, F z ∂unitCubeMeasure (m + 1) =
      ∫ x, (∫ y in Set.Ioc (0 : ℝ) 1, bracketTestFunc m η τ w y x) ∂unitCubeMeasure m := by
    have h1 : ∫ z, F z ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ₁) =
        ∫ p, G p ∂(μ₁.prod (Measure.pi fun _ : Fin m ↦ μ₁)) := by
      have hGe : (fun z ↦ G (e z)) = F := funext hcomp
      rw [← hGe]
      exact hmp.integral_comp' G
    change ∫ z, F z ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ₁) = _
    rw [h1, MeasureTheory.integral_prod_symm G hG_int]; rfl
  rw [hI_eq]
  have hinner (x : Fin m → ℝ) :
      ∫ y in Set.Ioc (0 : ℝ) 1, bracketTestFunc m η τ w y x ≤ 2 * τ := by
    have hpt (y : ℝ) : bracketTestFunc m η τ w y x ≤
        torusTent τ (y + ∑ r : Fin m, w r * Int.fract (x r)) := by
      simp only [bracketTestFunc]
      have hprod : ∏ r : Fin m, torusCutoff η (x r) ≤ 1 :=
        (prod_le_pow_of_nonneg_le _ zero_le_one
          (fun _ _ ↦ torusCutoff_nonneg η _)
          (fun _ _ ↦ torusCutoff_le_one η _)).trans_eq (one_pow _)
      exact mul_le_of_le_one_left (torusTent_nonneg τ _) hprod
    have hcont1 : Continuous (fun y : ℝ ↦ bracketTestFunc m η τ w y x) :=
      continuous_const.mul ((continuous_torusTent τ).comp (continuous_id.add continuous_const))
    have hcont2 : Continuous (fun y : ℝ ↦
        torusTent τ (y + ∑ r : Fin m, w r * Int.fract (x r))) :=
      (continuous_torusTent τ).comp (continuous_id.add continuous_const)
    exact (setIntegral_mono_on hcont1.integrableOn_Ioc hcont2.integrableOn_Ioc
      measurableSet_Ioc (fun y _ ↦ hpt y)).trans (integral_torusTent_shift_le hτ hτ4 _)
  have hint_outer : Integrable (fun x : Fin m → ℝ ↦
      ∫ y in Set.Ioc (0 : ℝ) 1, bracketTestFunc m η τ w y x) (unitCubeMeasure m) :=
    hG_int.integral_prod_right
  refine (integral_mono hint_outer (integrable_const (2 * τ)) hinner).trans ?_
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

lemma integral_bracketTestFunc_unit_coord_le {m : ℕ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ4 : τ ≤ 1 / 4) {w : Fin m → ℝ} {r₀ : Fin m} (hr₀ : |w r₀| = 1) (c : ℝ) :
    ∫ x, bracketTestFunc m η τ w c x ∂unitCubeMeasure m ≤ 2 * τ := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  cases m with
  | zero => exact Fin.elim0 r₀
  | succ k =>
    let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) r₀
    have hmp' : MeasurePreserving e' (Measure.pi fun _ : Fin (k + 1) ↦ μ₁)
        (μ₁.prod (Measure.pi fun _ : Fin k ↦ μ₁)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₁) r₀
    let G' : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ bracketTestFunc (k + 1) η τ w c (e'.symm p)
    have hF_int : Integrable (bracketTestFunc (k + 1) η τ w c)
        (Measure.pi fun _ : Fin (k + 1) ↦ μ₁) := by
      change Integrable (bracketTestFunc (k + 1) η τ w c) (unitCubeMeasure (k + 1))
      refine Integrable.of_bound (continuous_bracketTestFunc hη hτ w c).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg (k + 1) η τ w c z)]
      exact bracketTestFunc_le_one hτ w c z
    have hGe' : G' ∘ e' = bracketTestFunc (k + 1) η τ w c :=
      funext fun x ↦ by dsimp only [Function.comp_def, G']; rw [e'.symm_apply_apply]
    have hG_int : Integrable G' (μ₁.prod (Measure.pi fun _ : Fin k ↦ μ₁)) :=
      (hmp'.integrable_comp_emb e'.measurableEmbedding).mp (hGe' ▸ hF_int)
    have hI_eq : ∫ x, bracketTestFunc (k + 1) η τ w c x ∂unitCubeMeasure (k + 1) =
        ∫ y, (∫ t in Set.Ioc (0 : ℝ) 1, G' (t, y)) ∂unitCubeMeasure k := by
      have h1 : ∫ x, bracketTestFunc (k + 1) η τ w c x ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ₁) =
          ∫ p, G' p ∂(μ₁.prod (Measure.pi fun _ : Fin k ↦ μ₁)) := by
        have hGe'_fun : (fun x ↦ G' (e' x)) = bracketTestFunc (k + 1) η τ w c := hGe'
        rw [← hGe'_fun]
        exact hmp'.integral_comp' G'
      change ∫ x, bracketTestFunc (k + 1) η τ w c x ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ₁) = _
      rw [h1, MeasureTheory.integral_prod_symm G' hG_int]; rfl
    rw [hI_eq]
    have hinner (y : Fin k → ℝ) : ∫ t in Set.Ioc (0 : ℝ) 1, G' (t, y) ≤ 2 * τ := by
      set c_rest : ℝ := c + ∑ j : Fin k, w (r₀.succAbove j) * Int.fract (y j)
      have hself (t : ℝ) : e'.symm (t, y) r₀ = t := by
        simp [e', MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]
      have hother (t : ℝ) (j : Fin k) : e'.symm (t, y) (r₀.succAbove j) = y j := by
        simp [e', MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
      have harg (t : ℝ) : c + ∑ r : Fin (k + 1), w r * Int.fract (e'.symm (t, y) r) =
          c_rest + w r₀ * Int.fract t := by
        rw [Fin.sum_univ_succAbove _ r₀]
        simp_rw [hself t, hother t, c_rest]; ring
      have hle_tent (t : ℝ) : G' (t, y) ≤ torusTent τ (c_rest + w r₀ * t) := by
        dsimp only [G', bracketTestFunc]
        have hprod : ∏ r : Fin (k + 1), torusCutoff η (e'.symm (t, y) r) ≤ 1 := by
          induction (Finset.univ : Finset (Fin (k + 1))) using Finset.cons_induction with
          | empty => simp
          | cons r s hr ih =>
            rw [Finset.prod_cons]
            exact (mul_le_mul (torusCutoff_le_one η _) ih
              (Finset.prod_nonneg fun _ _ ↦ torusCutoff_nonneg η _) zero_le_one).trans_eq
              (one_mul 1)
        refine (mul_le_of_le_one_left (torusTent_nonneg τ _) hprod).trans_eq ?_
        rw [harg t]
        rcases eq_or_eq_neg_of_abs_eq hr₀ with hw1 | hw1
        · rw [hw1, one_mul, one_mul, Int.fract]
          have : c_rest + (t - (⌊t⌋ : ℝ)) = (c_rest + t) + ((-⌊t⌋ : ℤ) : ℝ) := by
            push_cast; ring
          rw [this, torusTent_add_int]
        · rw [hw1, neg_one_mul, neg_one_mul, Int.fract]
          have : c_rest + -(t - (⌊t⌋ : ℝ)) = (c_rest + -t) + ((⌊t⌋ : ℤ) : ℝ) := by ring
          rw [this, torusTent_add_int]
      have hcont_slice : Continuous (fun t : ℝ ↦ e'.symm (t, y)) := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = r₀
        · subst hj
          have hfun : (fun t : ℝ ↦ e'.symm (t, y) j) = id := funext hself
          rw [hfun]; exact continuous_id
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa only [hother] using continuous_const
      have hint_L : IntegrableOn (fun t : ℝ ↦ G' (t, y)) (Set.Ioc (0 : ℝ) 1) := by
        refine Integrable.of_bound
          ((continuous_bracketTestFunc hη hτ w c).comp hcont_slice).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg _ η τ w c _)]
        exact bracketTestFunc_le_one hτ w c _
      have hint_R : IntegrableOn (fun t : ℝ ↦ torusTent τ (c_rest + w r₀ * t))
          (Set.Ioc (0 : ℝ) 1) :=
        ((continuous_torusTent τ).comp
          (continuous_const.add (continuous_const.mul continuous_id))).integrableOn_Ioc
      refine (setIntegral_mono_on hint_L hint_R measurableSet_Ioc (fun t _ ↦ hle_tent t)).trans ?_
      rcases eq_or_eq_neg_of_abs_eq hr₀ with hw1 | hw1
      · simp_rw [hw1, one_mul, add_comm c_rest]
        exact integral_torusTent_shift_le hτ hτ4 c_rest
      · simp_rw [hw1, neg_one_mul, ← sub_eq_add_neg]
        exact integral_torusTent_sub_le hτ hτ4 c_rest
    have hint_outer : Integrable (fun y : Fin k → ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, G' (t, y))
        (unitCubeMeasure k) := hG_int.integral_prod_right
    refine (integral_mono hint_outer (integrable_const (2 * τ)) hinner).trans ?_
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

/-! ### Section 2: Well-Separated Points and Lagrange-Interpolation Lipschitz Bound -/

/-- Greedy selection of $s + 1$ points in $S \subseteq \mathbb{N}$ with pairwise distance at least
$\Delta$, whenever $s(2\Delta + 1) < |S|$. -/
lemma exists_well_separated_finset {S : Finset ℕ} {s Δ : ℕ} (hcard : s * (2 * Δ + 1) < S.card) :
    ∃ x : Fin (s + 1) → ℕ, (∀ i, x i ∈ S) ∧
      ∀ i j, i ≠ j → (Δ : ℝ) ≤ |(x i : ℝ) - (x j : ℝ)| := by
  classical
  suffices hrec : ∀ k ≤ s + 1, ∃ x : Fin k → ℕ, (∀ i, x i ∈ S) ∧
      ∀ i j, i ≠ j → (Δ : ℝ) ≤ |(x i : ℝ) - (x j : ℝ)| from hrec (s + 1) le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x, hxS, hxsep⟩ := ih (by omega)
    let bad : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion
      fun i ↦ Finset.Icc (x i - Δ) (x i + Δ)
    have hbad_card : bad.card ≤ k * (2 * Δ + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i : Fin k, (Finset.Icc (x i - Δ) (x i + Δ)).card
        _ ≤ ∑ _i : Fin k, (2 * Δ + 1) := Finset.sum_le_sum fun i _ ↦ by
            rw [Nat.card_Icc]; omega
        _ = k * (2 * Δ + 1) := by simp [Finset.sum_const]
    have hlt : bad.card < S.card := by
      have hk_le : k ≤ s := by omega
      exact lt_of_le_of_lt (hbad_card.trans (Nat.mul_le_mul_right _ hk_le)) hcard
    have hne : (S \ bad).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter S bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := bad))
      omega)
    obtain ⟨a, ha⟩ := hne
    obtain ⟨haS, habad⟩ := Finset.mem_sdiff.mp ha
    refine ⟨Fin.snoc x a, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa using haS
      · simpa using hxS i'
    · have ha_far (i' : Fin k) : (Δ : ℝ) ≤ |(a : ℝ) - (x i' : ℝ)| := by
        have hnot : a ∉ Finset.Icc (x i' - Δ) (x i' + Δ) := fun hm ↦
          habad (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hm⟩)
        rw [Finset.mem_Icc] at hnot
        by_cases hle : a ≤ x i'
        · have h1 : (a : ℝ) + (Δ : ℝ) < (x i' : ℝ) := by exact_mod_cast (by omega : a + Δ < x i')
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have h1 : (x i' : ℝ) + (Δ : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : x i' + Δ < a)
          rw [abs_of_nonneg (by linarith)]; linarith
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        simpa using ha_far j'
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
        · simpa [abs_sub_comm] using ha_far i'
        · have hne' : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h)
          simpa using hxsep i' j' hne'

/-- Real-variable Newton binomial polynomial
$P_{s, b}(x) = \sum_{j=0}^s \frac{\prod_{i=0}^{j-1}(x - i)}{j!} b_j$. -/
noncomputable def realBinomPoly (s : ℕ) (b : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (s + 1),
    Polynomial.C (b j / (j.factorial : ℝ)) *
      ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

private lemma poly_eval_sum {ι : Type*} (t : Finset ι) (f : ι → Polynomial ℝ) (r : ℝ) :
    (∑ i ∈ t, f i).eval r = ∑ i ∈ t, (f i).eval r :=
  map_sum (Polynomial.evalRingHom r) f t

lemma natDegree_realBinomPoly_le (s : ℕ) (b : ℕ → ℝ) :
    (realBinomPoly s b).natDegree ≤ s := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le s, fun j hj ↦ ?_⟩
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∑ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ)).natDegree ≤ j := by
    calc ∑ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ)).natDegree
      _ ≤ ∑ _i ∈ Finset.range j, 1 := Finset.sum_le_sum
          (f := fun i : ℕ ↦ (Polynomial.X - Polynomial.C (i : ℝ)).natDegree)
          fun i _ ↦ by rw [Polynomial.natDegree_X_sub_C]
      _ = j := by simp
  exact hterm.trans hjs

lemma eval_realBinomPoly_int (s : ℕ) (b : ℕ → ℝ) (n : ℤ) :
    (realBinomPoly s b).eval (n : ℝ) =
      ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * b j := by
  rw [realBinomPoly, poly_eval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have hch : ∏ i ∈ Finset.range j, ((n : ℝ) - (i : ℝ)) =
      ((Ring.choose n j : ℤ) : ℝ) * (j.factorial : ℝ) := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose n j
    rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range, nsmul_eq_mul] at h1
    have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
    push_cast at h2
    linarith
  rw [hch]
  field_simp [hfac]

private lemma abs_finset_prod_sub_le_scaled {ι : Type*} (s : Finset ι) {M : ℝ} (hM : 0 ≤ M)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (∑ i ∈ s, |f i - g i|) * M ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit, Nat.add_sub_cancel]
    have hpf : |∏ i ∈ s, f i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      exact prod_le_pow_of_nonneg_le s hM (fun _ _ ↦ abs_nonneg _)
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hga : |g a| ≤ M := hg a (Finset.mem_insert_self a s)
    cases hs : s.card with
    | zero =>
      have hempty : s = ∅ := Finset.card_eq_zero.mp hs
      subst hempty; simp
    | succ k =>
      have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      rw [hs, Nat.add_sub_cancel] at hih
      calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
        _ ≤ |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
            simpa [abs_mul] using abs_add_le ((f a - g a) * ∏ i ∈ s, f i)
              (g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i))
        _ ≤ |f a - g a| * M ^ (k + 1) + M * ((∑ i ∈ s, |f i - g i|) * M ^ k) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (hs ▸ hpf) (abs_nonneg _))
              (mul_le_mul hga hih (abs_nonneg _) hM)
        _ = (|f a - g a| + ∑ i ∈ s, |f i - g i|) * M ^ (k + 1) := by
            rw [pow_succ]; ring

/-- Lagrange-interpolation Lipschitz bound: any degree-$\le s$ polynomial bounded by $B_P$ at
$s + 1$ points in $[0, H]$ separated by at least $\kappa H$ is Lipschitz on $[0, H]$ with constant
$(s + 1) s B_P / (\kappa^s H)$. -/
lemma abs_poly_sub_le_of_well_separated {s : ℕ} (hs : 1 ≤ s) {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ s) {H κ B_P : ℝ} (hH : 0 < H) (hκ0 : 0 < κ) (hB : 0 ≤ B_P)
    {x : Fin (s + 1) → ℝ}
    (hx_rng : ∀ i, 0 ≤ x i ∧ x i ≤ H)
    (hx_sep : ∀ i j, i ≠ j → κ * H ≤ |x i - x j|)
    (hx_bdd : ∀ i, |P.eval (x i)| ≤ B_P)
    {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) :
    |P.eval a - P.eval b| ≤
      ((s + 1 : ℝ) * (s : ℝ) * B_P / (κ ^ s * H)) * |a - b| := by
  classical
  let L : Fin (s + 1) → Polynomial ℝ := fun i ↦
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((x i - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))
  let Q : Polynomial ℝ := ∑ i : Fin (s + 1), Polynomial.C (P.eval (x i)) * L i
  have hQ_deg : Q.natDegree ≤ s := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le s, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i,
          (Polynomial.C (x i - x j)⁻¹ * (Polynomial.X - Polynomial.C (x j))).natDegree
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum
          (f := fun j ↦
            (Polynomial.C (x i - x j)⁻¹ * (Polynomial.X - Polynomial.C (x j))).natDegree)
          fun j _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
      _ = s := by simp [Finset.card_erase_of_mem]
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (P - Q).natDegree ≤ s :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le hdeg hQ_deg)
    have hroots : ∀ i : Fin (s + 1), x i ∈ (P - Q).roots := fun i ↦ by
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      dsimp only [Q]
      rw [poly_eval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hLi : (L i).eval (x i) = 1 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hne_x : x i - x j ≠ 0 := by
          have := hx_sep i j (Finset.mem_erase.mp hj).1.symm
          intro h0; rw [h0, abs_zero] at this; linarith [mul_pos hκ0 hH]
        exact inv_mul_cancel₀ hne_x
      have hLj (j : Fin (s + 1)) (hj : j ∈ Finset.univ.erase i) : (L j).eval (x i) = 0 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm,
          Finset.mem_univ i⟩) ?_
        simp
      rw [hLi, mul_one, Finset.sum_eq_zero fun j hj ↦ by rw [hLj j hj, mul_zero], add_zero]
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      by_contra hne_ij
      have := hx_sep i j hne_ij
      rw [hij, sub_self, abs_zero] at this; linarith [mul_pos hκ0 hH]
    have hcard : s + 1 ≤ (P - Q).roots.card := by
      have hsub_le : ((Finset.univ : Finset (Fin (s + 1))).image x).val ≤ (P - Q).roots :=
        (Multiset.le_iff_subset ((Finset.univ.image x).nodup)).mpr fun y hy ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
          exact hroots i
      have hc := Multiset.card_le_card hsub_le
      rw [Finset.card_val, Finset.card_image_of_injective _ hx_inj, Finset.card_fin] at hc
      exact hc
    have hle := Polynomial.card_roots' (P - Q)
    omega
  rw [hPQ]
  dsimp only [Q]
  rw [poly_eval_sum, poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hLi_lip (i : Fin (s + 1)) :
      |(L i).eval a - (L i).eval b| ≤ ((s : ℝ) / (κ ^ s * H)) * |a - b| := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hterm_bd (t : ℝ) (ht : 0 ≤ t ∧ t ≤ H) (j : Fin (s + 1)) (hj : j ∈ Finset.univ.erase i) :
        |(x i - x j)⁻¹ * (t - x j)| ≤ κ⁻¹ := by
      have hsep : κ * H ≤ |x i - x j| := hx_sep i j (Finset.mem_erase.mp hj).1.symm
      have hnum : |t - x j| ≤ H := by
        rw [abs_le]; constructor <;> linarith [(hx_rng j).1, (hx_rng j).2, ht.1, ht.2]
      rw [abs_mul, abs_inv, ← div_eq_inv_mul]
      calc |t - x j| / |x i - x j| ≤ H / (κ * H) :=
            div_le_div₀ hH.le hnum (by positivity) hsep
        _ = κ⁻¹ := by field_simp [hH.ne', hκ0.ne']
    have hprod := abs_finset_prod_sub_le_scaled (Finset.univ.erase i) (by positivity : 0 ≤ κ⁻¹)
      (fun j hj ↦ hterm_bd a ha j hj) (fun j hj ↦ hterm_bd b hb j hj)
    have hcard_er : (Finset.univ.erase i).card = s := by simp [Finset.card_erase_of_mem]
    rw [hcard_er] at hprod
    refine hprod.trans ?_
    have hsum_diff : ∑ j ∈ Finset.univ.erase i,
          |(x i - x j)⁻¹ * (a - x j) - (x i - x j)⁻¹ * (b - x j)| ≤
        (s : ℝ) * (|a - b| / (κ * H)) := by
      calc ∑ j ∈ Finset.univ.erase i,
            |(x i - x j)⁻¹ * (a - x j) - (x i - x j)⁻¹ * (b - x j)|
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (|a - b| / (κ * H)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hsep : κ * H ≤ |x i - x j| := hx_sep i j (Finset.mem_erase.mp hj).1.symm
            rw [show (x i - x j)⁻¹ * (a - x j) - (x i - x j)⁻¹ * (b - x j) =
              (a - b) / (x i - x j) by ring, abs_div]
            exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsep
        _ = (s : ℝ) * (|a - b| / (κ * H)) := by
            rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
    calc (∑ j ∈ Finset.univ.erase i,
            |(x i - x j)⁻¹ * (a - x j) - (x i - x j)⁻¹ * (b - x j)|) * (κ⁻¹) ^ (s - 1)
      _ ≤ (s : ℝ) * (|a - b| / (κ * H)) * (κ⁻¹) ^ (s - 1) :=
          mul_le_mul_of_nonneg_right hsum_diff (by positivity)
      _ = ((s : ℝ) / (κ ^ s * H)) * |a - b| := by
          have hpow : κ * κ ^ (s - 1) = κ ^ s := by
            rw [← pow_succ', Nat.sub_add_cancel hs]
          rw [inv_pow]
          field_simp [hκ0.ne', hH.ne', pow_ne_zero (s - 1) hκ0.ne', pow_ne_zero s hκ0.ne']
          rw [mul_assoc, hpow]
  calc ∑ i : Fin (s + 1), |P.eval (x i) * ((L i).eval a - (L i).eval b)|
    _ ≤ ∑ _i : Fin (s + 1), (B_P * (((s : ℝ) / (κ ^ s * H)) * |a - b|)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hx_bdd i) (hLi_lip i) (abs_nonneg _) hB
    _ = ((s + 1 : ℝ) * (s : ℝ) * B_P / (κ ^ s * H)) * |a - b| := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
/-! ### Section 3: Linear Smoothness Norm and Sub-Interval Torus Reductions -/

private lemma natCast_le_pow_two_of_ge_two {R : ℝ} (hR : 2 ≤ R) (n : ℕ) : (n : ℝ) ≤ R ^ n :=
  (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ (2 : ℝ) ^ n).trans
    (pow_le_pow_left₀ (by norm_num) hR n)

/-- The degree-$1$ smoothness norm of an affine phase $n \mapsto c_0 + n c_1 \pmod 1$ over
$[1, H]$ equals $H \|c_1\|_{\mathbb{R}/\mathbb{Z}}$. -/
theorem smoothnessNorm_one_linear (H : ℕ) (c₀ c₁ : ℝ) :
    smoothnessNorm 1 H (fun n : ℤ ↦ ((c₀ + (n : ℝ) * c₁ : ℝ) : AddCircle (1 : ℝ))) =
      (H : ℝ) * ‖(c₁ : AddCircle (1 : ℝ))‖ := by
  rw [smoothnessNorm_def]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.fold_singleton, pow_one, max_eq_left (by positivity)]
  congr 1
  rw [iterFwdDiff_succ, iterFwdDiff_zero, iterFwdDiff_zero]
  simp only [Int.cast_zero, Int.cast_one, zero_mul, add_zero, one_mul, zero_add,
    ← QuotientAddGroup.mk_sub, add_sub_cancel_left]

/-- 1D small-coordinate helper: if a linear progression $(h_0 + t)\alpha_0$ lands within
$2\eta$ of $0 \pmod 1$ at least $\rho' H'$ times for $t \in [1, H']$ with $\eta = \rho' / 32$,
then $H' \|k_0 \alpha_0\|_{\mathbb{R}/\mathbb{Z}}$ is polynomially small for some nonzero
bounded $k_0$. -/
theorem bracket_small_coord_dichotomy :
    ∃ C_sm : ℕ, 1 ≤ C_sm ∧
      ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ 1 → ∀ (H' : ℕ), 1 ≤ H' → ∀ (h₀ : ℤ) (α₀ : ℝ),
        let η := ρ' / 32
        ρ' * (H' : ℝ) ≤ ((Finset.Icc 1 H').filter fun t : ℕ ↦
          ‖(((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀ : AddCircle (1 : ℝ))‖ < 2 * η).card →
        ∃ k₀ : ℤ, k₀ ≠ 0 ∧ ((k₀).natAbs : ℝ) ≤ (2 / ρ') ^ C_sm ∧
          (H' : ℝ) * ‖((k₀ : ℝ) * α₀ : AddCircle (1 : ℝ))‖ ≤ (2 / ρ') ^ C_sm := by
  obtain ⟨C₁, hC₁1, htorus⟩ := torus_coord_dichotomy (s := 1) (d := 1) le_rfl le_rfl
  refine ⟨7 * C₁, by omega, fun ρ' hρ0 hρ1 H' hH' h₀ α₀ hcard ↦ ?_⟩
  set η : ℝ := ρ' / 32
  set τ : ℝ := 4 * η
  have hτ0 : 0 < τ := by dsimp only [τ, η]; positivity
  have hτ4 : τ ≤ 1 / 4 := by dsimp only [τ, η]; linarith
  let g : (Fin 1 → ℝ) → ℂ := fun x ↦ (torusTent τ (x 0) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_torusTent τ).comp (continuous_apply 0))
  have hg_per (x : Fin 1 → ℝ) (k : Fin 1 → ℤ) : g (fun r ↦ x r + (k r : ℝ)) = g x := by
    simp only [g, torusTent_add_int]
  have hg_bdd (x : Fin 1 → ℝ) : ‖g x‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (torusTent_nonneg τ _)]
    exact torusTent_le_one hτ0 _
  have hg_lip (x y : Fin 1 → ℝ) :
      ‖g x - g y‖ ≤ τ⁻¹ * ∑ r : Fin 1, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ := by
    simp only [g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Fin.sum_univ_one]
    exact abs_torusTent_sub_le hτ0 (x 0) (y 0)
  have hint_le : ∫ u, torusTent τ (u 0) ∂unitCubeMeasure 1 ≤ 2 * τ := by
    have hmp := measurePreserving_piUnique (X := fun _ : Fin 1 ↦ ℝ)
      (fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
    rw [unitCubeMeasure_def]
    have heq := hmp.integral_comp' (fun t : ℝ ↦ torusTent τ t)
    have hpi : (fun u : Fin 1 → ℝ ↦
        torusTent τ ((MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) u)) =
        fun u ↦ torusTent τ (u 0) := funext fun _ ↦ rfl
    rw [← hpi, heq]
    exact integral_torusTent_le hτ0 hτ4
  have hH'_pos : (0 : ℝ) < H' := by positivity
  let a : Fin 1 → ℕ → ℝ := fun _ j ↦ match j with | 0 => (h₀ : ℝ) * α₀ | _ => α₀
  have havg_ge : ρ' / 2 ≤ (H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
      torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) := by
    set F := (Finset.Icc 1 H').filter fun t : ℕ ↦
      ‖(((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀ : AddCircle (1 : ℝ))‖ < 2 * η
    have hsum : (F.card : ℝ) * (1 / 2) ≤ ∑ t ∈ Finset.Icc 1 H',
        torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) := by
      calc (F.card : ℝ) * (1 / 2) = ∑ _t ∈ F, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ F, torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) :=
            Finset.sum_le_sum fun t ht ↦ torusTent_ge_half hτ0 (by
              have := (Finset.mem_filter.mp ht).2
              dsimp only [τ]; linarith)
        _ ≤ ∑ t ∈ Finset.Icc 1 H', torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ torusTent_nonneg τ _
    calc ρ' / 2 = (H' : ℝ)⁻¹ * (ρ' * (H' : ℝ) * (1 / 2)) := by field_simp [hH'_pos.ne']
      _ ≤ (H' : ℝ)⁻¹ * ((F.card : ℝ) * (1 / 2)) := by gcongr
      _ ≤ (H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
            torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  set δ : ℝ := ρ' ^ 2 / 64
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; nlinarith
  have hfail : δ * (1 + τ⁻¹) <
      ‖(H' : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
          g (fun r ↦ ∑ j ∈ Finset.range 2,
            ((Ring.choose (t : ℤ) j : ℤ) : ℝ) * a r j) -
        ∫ u, g u ∂unitCubeMeasure 1‖ := by
    have hp (t : ℕ) : (∑ j ∈ Finset.range 2, ((Ring.choose (t : ℤ) j : ℤ) : ℝ) * a 0 j) =
        ((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀ := by
      simp [Finset.sum_range_succ, a]; ring
    have hre_eq : (H' : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
          g (fun r ↦ ∑ j ∈ Finset.range 2,
            ((Ring.choose (t : ℤ) j : ℤ) : ℝ) * a r j) -
          ∫ u, g u ∂unitCubeMeasure 1 =
        (((H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
            torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) -
          ∫ u, torusTent τ (u 0) ∂unitCubeMeasure 1 : ℝ) : ℂ) := by
      have hint_g :
          Integrable (fun u : Fin 1 → ℝ ↦ torusTent τ (u 0)) (unitCubeMeasure 1) := by
        refine Integrable.of_bound
          ((continuous_torusTent τ).comp (continuous_apply 0)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (torusTent_nonneg τ _)]
        exact torusTent_le_one hτ0 _
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_g
      have hI : ∫ u, g u ∂unitCubeMeasure 1 =
          ((∫ u, torusTent τ (u 0) ∂unitCubeMeasure 1 : ℝ) : ℂ) := by
        simpa [g] using hcomm
      rw [hI]
      simp only [g, hp, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
    have hgap : ρ' / 4 ≤ (H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
        torusTent τ (((h₀ + (t : ℤ) : ℤ) : ℝ) * α₀) -
        ∫ u, torusTent τ (u 0) ∂unitCubeMeasure 1 := by
      have h2τ : 2 * τ = ρ' / 4 := by dsimp only [τ, η]; ring
      linarith
    have hδL : δ * (1 + τ⁻¹) < ρ' / 4 := by
      have hτinv : τ⁻¹ = 8 / ρ' := by dsimp only [τ, η]; field_simp [hρ0.ne']; ring
      rw [hτinv]; dsimp only [δ]
      have : ρ' ^ 2 / 64 * (1 + 8 / ρ') = ρ' ^ 2 / 64 + ρ' / 8 := by
        field_simp [hρ0.ne']; ring
      rw [this]; nlinarith
    exact hδL.trans_le (hgap.trans (le_abs_self _))
  obtain ⟨k, hk_ne, hk_bd, hk_sm⟩ := htorus δ hδ0 hδ1 H' hH' a g 1 τ⁻¹ zero_le_one
    (by positivity) hg_cont hg_per hg_bdd hg_lip hfail
  have h2δ : 2 / δ ≤ (2 / ρ') ^ 7 := by
    have hR2 : 2 ≤ 2 / ρ' := (le_div_iff₀ hρ0).mpr (by linarith)
    have h1 : 2 / δ = 32 * (2 / ρ') ^ 2 := by dsimp only [δ]; field_simp [hρ0.ne']; ring
    rw [h1]
    have h32 : (32 : ℝ) ≤ (2 / ρ') ^ 5 := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 / ρ') ^ 5 := pow_le_pow_left₀ (by norm_num) hR2 5
    calc 32 * (2 / ρ') ^ 2 ≤ (2 / ρ') ^ 5 * (2 / ρ') ^ 2 :=
          mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = (2 / ρ') ^ 7 := by ring
  have hpow : (2 / δ) ^ C₁ ≤ (2 / ρ') ^ (7 * C₁) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2δ C₁
  refine ⟨k 0, fun h0 ↦ hk_ne (funext fun r ↦ by fin_cases r; exact h0),
    (hk_bd 0).trans hpow, ?_⟩
  have hlin : (fun n : ℤ ↦ ((∑ r : Fin 1, (k r : ℝ) *
      ∑ j ∈ Finset.range 2, ((Ring.choose n j : ℤ) : ℝ) * a r j : ℝ) :
        AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((((k 0 : ℝ) * ((h₀ : ℝ) * α₀) +
        (n : ℝ) * ((k 0 : ℝ) * α₀) : ℝ)) : AddCircle (1 : ℝ)) := funext fun n ↦ by
    congr 1; simp [Finset.sum_range_succ, a]; ring
  rw [hlin, smoothnessNorm_one_linear H'] at hk_sm
  exact hk_sm.trans hpow

/-- Torus-equidistribution finish for Step 5 of the bracket-polynomial dichotomy on a
well-behaved sub-interval $[h_{\mathrm{base}}+1, h_{\mathrm{base}}+H']$. -/
theorem bracket_real_step5_torus {m C_m E_L E_δ E_sub E_tor C₅ H M_sub H' h_base : ℕ}
    (hm : 1 ≤ m) (hH'_ge1 : 1 ≤ H')
    (hE_L : E_L = 256 * m + 33 + 1) (hE_δ : E_δ = 16 + E_L + 2)
    (hE_tor : E_tor = C_m * E_δ + E_sub + 1) (hE_tor_le : E_tor ≤ C₅)
    {ρ₁ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1)
    (hM_sub_le : (M_sub : ℝ) ≤ (2 / ρ₁) ^ E_sub)
    (hH_le_2MH' : (H : ℝ) ≤ 2 * (M_sub : ℝ) * (H' : ℝ))
    (α u : Fin m → ℝ) (hu1 : ∀ r, |u r| ≤ 1) {r₀ : Fin m} (hr₀ : |u r₀| = 1)
    (c_I : ℝ) (S₂_good : Finset ℕ) (hS₂_sub : S₂_good ⊆ Finset.Icc 1 H')
    (hgood : (ρ₁ / 4) * (H' : ℝ) ≤ (S₂_good.card : ℝ))
    (hfar : ∀ t ∈ S₂_good, ∀ r : Fin m,
      2 * (ρ₁ / (128 * (m : ℝ))) ≤
        ‖(((h_base + t : ℕ) : ℝ) * α r : AddCircle (1 : ℝ))‖)
    (herr : ∀ t ∈ S₂_good,
      ‖((c_I + ∑ r : Fin m, u r * Int.fract (((h_base + t : ℕ) : ℝ) * α r) : ℝ) :
        AddCircle (1 : ℝ))‖ ≤ ρ₁ / 64)
    (htorus : ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (N : ℕ), 1 ≤ N →
      ∀ (a : Fin m → ℕ → ℝ) (g : (Fin m → ℝ) → ℂ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
      Continuous g → (∀ x (k : Fin m → ℤ), g (fun r ↦ x r + (k r : ℝ)) = g x) →
      (∀ x, ‖g x‖ ≤ B) →
      (∀ x y, ‖g x - g y‖ ≤ L * ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖) →
      δ * (B + L) < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        g (fun r ↦ ∑ j ∈ Finset.range 2, ((Ring.choose (n : ℤ) j : ℤ) : ℝ) * a r j) -
        ∫ u, g u ∂unitCubeMeasure m‖ →
      ∃ k : Fin m → ℤ, k ≠ 0 ∧ (∀ r : Fin m, ((k r).natAbs : ℝ) ≤ (2 / δ) ^ C_m) ∧
        smoothnessNorm 1 N (fun n : ℤ ↦ ((∑ r : Fin m, (k r : ℝ) *
          ∑ j ∈ Finset.range 2, ((Ring.choose n j : ℤ) : ℝ) * a r j : ℝ) :
          AddCircle (1 : ℝ))) ≤ (2 / δ) ^ C_m) :
    ∃ l : Fin m → ℤ, l ≠ 0 ∧
      (∀ r : Fin m, ((l r).natAbs : ℝ) ≤ (2 / ρ₁) ^ C₅) ∧
      (H : ℝ) * ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (2 / ρ₁) ^ C₅ := by
  set R₁ : ℝ := 2 / ρ₁
  have hR₁2 : 2 ≤ R₁ := (le_div_iff₀ hρ₁0).mpr (by linarith)
  have hR₁_pos : 0 < R₁ := by linarith
  have hH'_pos : (0 : ℝ) < H' := by positivity
  set τ₂ : ℝ := ρ₁ / 32
  set η₂ : ℝ := ρ₁ / (128 * (m : ℝ))
  have hτ₂0 : 0 < τ₂ := by positivity
  have hτ₂4 : τ₂ ≤ 1 / 4 := by dsimp only [τ₂]; linarith
  have hη₂0 : 0 < η₂ := by positivity
  let g₂ : (Fin m → ℝ) → ℂ := fun x ↦ (bracketTestFunc m η₂ τ₂ u c_I x : ℂ)
  set L₂ : ℝ := 2 / η₂ + 1 / τ₂
  have hL₂0 : 0 ≤ L₂ := by positivity
  have hg₂_cont : Continuous g₂ :=
    Complex.continuous_ofReal.comp (continuous_bracketTestFunc hη₂0 hτ₂0 u c_I)
  have hg₂_per (x : Fin m → ℝ) (k : Fin m → ℤ) :
      g₂ (fun r ↦ x r + (k r : ℝ)) = g₂ x := by
    simp only [g₂, bracketTestFunc_add_int]
  have hg₂_bdd (x : Fin m → ℝ) : ‖g₂ x‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg _ _ _ _ _ _)]
    exact bracketTestFunc_le_one hτ₂0 u c_I x
  have hg₂_lip (x y : Fin m → ℝ) :
      ‖g₂ x - g₂ y‖ ≤ L₂ * ∑ r : Fin m, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ := by
    simp only [g₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_bracketTestFunc_sub_le hη₂0 hτ₂0 le_rfl hu1 c_I c_I x y
    simpa only [sub_self, QuotientAddGroup.mk_zero, norm_zero, zero_add] using h
  let a₂ : Fin m → ℕ → ℝ := fun r j ↦ match j with | 0 => (h_base : ℝ) * α r | _ => α r
  have hp₂ (t : ℕ) (r : Fin m) :
      (∑ j ∈ Finset.range 2, ((Ring.choose (t : ℤ) j : ℤ) : ℝ) * a₂ r j) =
        ((h_base + t : ℕ) : ℝ) * α r := by
    simp [Finset.sum_range_succ, a₂]; ring
  have havg_ge : ρ₁ / 8 ≤ (H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
      bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) := by
    have hsum : (S₂_good.card : ℝ) * (1 / 2) ≤ ∑ t ∈ Finset.Icc 1 H',
        bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) := by
      calc (S₂_good.card : ℝ) * (1 / 2) = ∑ _t ∈ S₂_good, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ S₂_good,
              bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            simp only [bracketTestFunc_def]
            rw [Finset.prod_eq_one fun r _ ↦ torusCutoff_eq_one hη₂0 (hfar t ht r), one_mul]
            exact torusTent_ge_half hτ₂0 (by have := herr t ht; dsimp only [τ₂]; linarith)
        _ ≤ ∑ t ∈ Finset.Icc 1 H',
              bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub
              fun _ _ _ ↦ bracketTestFunc_nonneg _ _ _ _ _ _
    calc ρ₁ / 8 = (H' : ℝ)⁻¹ * (((ρ₁ / 4) * (H' : ℝ)) * (1 / 2)) := by
          field_simp [hH'_pos.ne']; ring
      _ ≤ (H' : ℝ)⁻¹ * ((S₂_good.card : ℝ) * (1 / 2)) := by gcongr
      _ ≤ (H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
            bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hint_le : ∫ x, bracketTestFunc m η₂ τ₂ u c_I x ∂unitCubeMeasure m ≤ ρ₁ / 16 :=
    (integral_bracketTestFunc_unit_coord_le hη₂0 hτ₂0 hτ₂4 hr₀ c_I).trans_eq
      (by dsimp only [τ₂]; ring)
  set δ₂ : ℝ := ρ₁ / (32 * (1 + L₂))
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₂1 : δ₂ ≤ 1 := by dsimp only [δ₂]; rw [div_le_one (by positivity)]; nlinarith
  have hfail : δ₂ * (1 + L₂) <
      ‖(H' : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
          g₂ (fun r ↦ ∑ j ∈ Finset.range 2,
            ((Ring.choose (t : ℤ) j : ℤ) : ℝ) * a₂ r j) -
        ∫ x, g₂ x ∂unitCubeMeasure m‖ := by
    have hint_real : Integrable (bracketTestFunc m η₂ τ₂ u c_I) (unitCubeMeasure m) := by
      refine Integrable.of_bound
        (continuous_bracketTestFunc hη₂0 hτ₂0 u c_I).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (bracketTestFunc_nonneg _ _ _ _ _ _)]
      exact bracketTestFunc_le_one hτ₂0 u c_I z
    have hI : ∫ x, g₂ x ∂unitCubeMeasure m =
        ((∫ x, bracketTestFunc m η₂ τ₂ u c_I x ∂unitCubeMeasure m : ℝ) : ℂ) := by
      simpa [g₂] using Complex.ofRealCLM.integral_comp_comm hint_real
    have hre_eq : (H' : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
          g₂ (fun r ↦ ∑ j ∈ Finset.range 2,
            ((Ring.choose (t : ℤ) j : ℤ) : ℝ) * a₂ r j) -
          ∫ x, g₂ x ∂unitCubeMeasure m =
        (((H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
            bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) -
          ∫ x, bracketTestFunc m η₂ τ₂ u c_I x ∂unitCubeMeasure m : ℝ) : ℂ) := by
      rw [hI]
      simp only [g₂, hp₂, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
    have hgap : ρ₁ / 16 ≤ (H' : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 H',
        bracketTestFunc m η₂ τ₂ u c_I (fun r ↦ ((h_base + t : ℕ) : ℝ) * α r) -
        ∫ x, bracketTestFunc m η₂ τ₂ u c_I x ∂unitCubeMeasure m := by linarith
    have hδL : δ₂ * (1 + L₂) = ρ₁ / 32 := by
      dsimp only [δ₂]; field_simp [(by positivity : 1 + L₂ ≠ 0)]
    rw [hδL]; exact lt_of_lt_of_le (by linarith) (hgap.trans (le_abs_self _))
  obtain ⟨l, hl_ne, hl_bd, hl_sm⟩ := htorus δ₂ hδ₂0 hδ₂1 H' hH'_ge1 a₂ g₂ 1 L₂
    zero_le_one hL₂0 hg₂_cont hg₂_per hg₂_bdd hg₂_lip hfail
  have h1L₂ : 1 + L₂ ≤ R₁ ^ E_L := by
    have h1 : 1 + L₂ = 1 + (128 * (m : ℝ) + 16) * R₁ := by
      dsimp only [L₂, η₂, τ₂, R₁]; field_simp [hρ₁0.ne']; ring
    rw [h1]
    have h2 : 1 + (128 * (m : ℝ) + 16) * R₁ ≤ ((256 * m + 33 : ℕ) : ℝ) * R₁ := by
      push_cast; nlinarith
    calc 1 + (128 * (m : ℝ) + 16) * R₁ ≤ ((256 * m + 33 : ℕ) : ℝ) * R₁ := h2
      _ ≤ R₁ ^ (256 * m + 33) * R₁ :=
          mul_le_mul_of_nonneg_right (natCast_le_pow_two_of_ge_two hR₁2 _) hR₁_pos.le
      _ = R₁ ^ E_L := by rw [← pow_succ, ← hE_L]
  have h2δ₂ : 2 / δ₂ ≤ R₁ ^ E_δ := by
    have h1 : 2 / δ₂ = 32 * R₁ * (1 + L₂) := by
      dsimp only [δ₂, R₁]; field_simp [hρ₁0.ne']
    rw [h1]
    have h32 : (32 : ℝ) ≤ R₁ ^ 16 := by
      calc (32 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
        _ ≤ R₁ ^ 16 := pow_le_pow_left₀ (by norm_num) hR₁2 16
    calc 32 * R₁ * (1 + L₂) ≤ R₁ ^ 16 * R₁ * R₁ ^ E_L := by gcongr
      _ = R₁ ^ (16 + 1 + E_L) := by rw [← pow_succ, ← pow_add]
      _ ≤ R₁ ^ E_δ := pow_le_pow_right₀ (by linarith) (by omega)
  have hpow_tor : (2 / δ₂) ^ C_m ≤ R₁ ^ (C_m * E_δ) := by
    rw [mul_comm C_m E_δ, pow_mul]; exact pow_le_pow_left₀ (by positivity) h2δ₂ C_m
  have hlin : (fun n : ℤ ↦ ((∑ r : Fin m, (l r : ℝ) *
      ∑ j ∈ Finset.range 2, ((Ring.choose n j : ℤ) : ℝ) * a₂ r j : ℝ) :
        AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ (((∑ r : Fin m, (l r : ℝ) * ((h_base : ℝ) * α r)) +
        (n : ℝ) * (∑ r : Fin m, (l r : ℝ) * α r) : ℝ) : AddCircle (1 : ℝ)) :=
    funext fun n ↦ by
      congr 1; simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, a₂]
      simp only [zero_add, Ring.choose_zero_right, Int.cast_one, one_mul,
        Ring.choose_one_right, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hlin, smoothnessNorm_one_linear H'] at hl_sm
  refine ⟨l, hl_ne, fun r ↦ (hl_bd r).trans (hpow_tor.trans (pow_le_pow_right₀ (by linarith)
    (by omega))), ?_⟩
  calc (H : ℝ) * ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖
    _ ≤ (2 * (M_sub : ℝ) * (H' : ℝ)) *
          ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ :=
        mul_le_mul_of_nonneg_right hH_le_2MH' (norm_nonneg _)
    _ = 2 * (M_sub : ℝ) * ((H' : ℝ) *
          ‖((∑ r : Fin m, (l r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖) := by ring
    _ ≤ R₁ * R₁ ^ E_sub * R₁ ^ (C_m * E_δ) :=
        mul_le_mul (mul_le_mul hR₁2 hM_sub_le (by positivity) (by positivity))
          (hl_sm.trans hpow_tor) (by positivity) (by positivity)
    _ = R₁ ^ E_tor := by
        rw [mul_comm R₁ (R₁ ^ E_sub), ← pow_succ, ← pow_add]
        congr 1; omega
    _ ≤ R₁ ^ C₅ := pow_le_pow_right₀ (by linarith) hE_tor_le

end AddCircle
