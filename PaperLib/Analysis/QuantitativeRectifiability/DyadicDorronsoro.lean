module

public import PaperLib.Analysis.QuantitativeRectifiability.FourierTaylor
public import PaperLib.Analysis.QuantitativeRectifiability.SlopeMartingale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic Dorronsoro Carleson Packing and L-infinity Oscillation Bound

This module completes the dyadic Dorronsoro theorem for compactly supported `1`-Lipschitz maps
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))` vanishing outside `(1/8, 7/8)^n`,
proving both the Carleson packing inequality `dorronsoro_carleson_packing` and the self-contained
`L^∞` oscillation bound `dorronsoro_linf_bound` on `11`-dilates inside `[0, 1)^n`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace MeasureTheory

section GeometricSeriesAndScalarPacking

variable {n : ℕ}

lemma sum_four_pow_range (k : ℕ) :
    3 * ∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ j = (4 : ℝ) ^ (k + 1) - 1 := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma sum_inv_four_pow_range (N : ℕ) :
    ∑ r ∈ Finset.range N, ((4 : ℝ) ^ r)⁻¹ ≤ 4 / 3 := by
  have h : 3 * ∑ r ∈ Finset.range N, ((4 : ℝ) ^ r)⁻¹ = 4 - 4 * ((4 : ℝ) ^ N)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ, mul_inv]
      ring
  have hnonneg : 0 ≤ 4 * ((4 : ℝ) ^ N)⁻¹ := by positivity
  linarith

lemma highFreq_geom_bound (N : ℕ) (ξ : Fin n → ℤ) :
    ∑ j ∈ Finset.range N, (if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j) ≤
      (4 / 3 : ℝ) * kappaSq ξ := by
  let S : Finset ℕ := (Finset.range N).filter fun j ↦ ξ ∉ freqBox n j
  have hsum_eq : ∑ j ∈ Finset.range N, (if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j) =
      ∑ j ∈ S, (4 : ℝ) ^ j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : ξ ∈ freqBox n j <;> simp [h]
  rw [hsum_eq]
  by_cases hne : S.Nonempty
  · let k : ℕ := S.max' hne
    have hk_mem : k ∈ S := Finset.max'_mem S hne
    have hk_not : ξ ∉ freqBox n k := (Finset.mem_filter.mp hk_mem).2
    rw [mem_freqBox_iff] at hk_not
    push Not at hk_not
    rcases hk_not with ⟨m, hm⟩
    have hpow_le : (4 : ℝ) ^ k ≤ (ξ m : ℝ) ^ 2 := by
      have h2k_lt : (2 : ℝ) ^ k < |(ξ m : ℝ)| := by
        by_cases hle : -(2 : ℤ) ^ k ≤ ξ m
        · have hgt : (2 : ℤ) ^ k < ξ m := hm hle
          have hgt' : (2 : ℝ) ^ k < (ξ m : ℝ) := by exact_mod_cast hgt
          exact hgt'.trans_le (le_abs_self _)
        · have hlt : ξ m < -(2 : ℤ) ^ k := not_le.mp hle
          have hlt' : (ξ m : ℝ) < -(2 : ℝ) ^ k := by exact_mod_cast hlt
          have habs : -(ξ m : ℝ) ≤ |(ξ m : ℝ)| := neg_le_abs _
          linarith
      have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ |(ξ m : ℝ)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2k_lt.le 2
      rw [sq_abs] at hsq
      have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    have hsub : S ⊆ Finset.range (k + 1) := by
      intro j hj
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' S j hj)
    have h1 : ∑ j ∈ S, (4 : ℝ) ^ j ≤ ∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by positivity
    have h2 : ∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ j ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ k := by
      have h3 := sum_four_pow_range k
      have h4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
      linarith
    have h3 : (ξ m : ℝ) ^ 2 ≤ kappaSq ξ :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg (ξ l : ℝ)) (Finset.mem_univ m)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (kappaSq_nonneg ξ)

lemma lowFreq_geom_bound (N : ℕ) (ξ : Fin n → ℤ) :
    ∑ j ∈ Finset.range N,
      (if ξ ∈ freqBox n j then ((4 : ℝ) ^ j)⁻¹ * (kappaSq ξ) ^ 2 else 0) ≤
      (4 / 3 : ℝ) * (n : ℝ) * kappaSq ξ := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp
  · have hne_coord : ∃ m : Fin n, ξ m ≠ 0 := Function.ne_iff.mp hξ0
    let M : ℕ := Finset.univ.sup fun m : Fin n ↦ (ξ m).natAbs
    have hM_pos : 0 < M := by
      rcases hne_coord with ⟨m, hm⟩
      exact lt_of_lt_of_le (Int.natAbs_pos.mpr hm)
        (Finset.le_sup (f := fun l : Fin n ↦ (ξ l).natAbs) (Finset.mem_univ m))
    have hkappa_le : kappaSq ξ ≤ (n : ℝ) * (M : ℝ) ^ 2 := by
      calc kappaSq ξ = ∑ m : Fin n, (ξ m : ℝ) ^ 2 := rfl
        _ ≤ ∑ _m : Fin n, (M : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm : (ξ m).natAbs ≤ M :=
            Finset.le_sup (f := fun l : Fin n ↦ (ξ l).natAbs) (Finset.mem_univ m)
          have hm' : |(ξ m : ℝ)| ≤ (M : ℝ) := by
            have : ((ξ m).natAbs : ℝ) = |(ξ m : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [← this]
            exact_mod_cast hm
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hm' 2
        _ = (n : ℝ) * (M : ℝ) ^ 2 := by simp
    let S : Finset ℕ := (Finset.range N).filter fun j ↦ ξ ∈ freqBox n j
    have hsum_eq : ∑ j ∈ Finset.range N,
        (if ξ ∈ freqBox n j then ((4 : ℝ) ^ j)⁻¹ * (kappaSq ξ) ^ 2 else 0) =
        (∑ j ∈ S, ((4 : ℝ) ^ j)⁻¹) * (kappaSq ξ) ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_filter]
    rw [hsum_eq]
    by_cases hne : S.Nonempty
    · let j₀ : ℕ := S.min' hne
      have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
      have hj₀_in : ξ ∈ freqBox n j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ j₀ := by
        have hM_nat : M ≤ 2 ^ j₀ := by
          refine Finset.sup_le fun m _ ↦ ?_
          have hm := (mem_freqBox_iff.mp hj₀_in) m
          have habs : |ξ m| ≤ (2 : ℤ) ^ j₀ := abs_le.mpr hm
          rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
          push_cast
          exact habs
        exact_mod_cast hM_nat
      have hMsq_le : (M : ℝ) ^ 2 ≤ (4 : ℝ) ^ j₀ := by
        have h1 : (M : ℝ) ^ 2 ≤ ((2 : ℝ) ^ j₀) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_pow 2
        have h2 : ((2 : ℝ) ^ j₀) ^ 2 = (4 : ℝ) ^ j₀ := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      have hsum_inv : ∑ j ∈ S, ((4 : ℝ) ^ j)⁻¹ ≤ (4 / 3 : ℝ) * ((M : ℝ) ^ 2)⁻¹ := by
        have hsub : S ⊆ (Finset.range N).image (fun r ↦ j₀ + r) := by
          intro j hj
          have hj_ge : j₀ ≤ j := Finset.min'_le S j hj
          have hj_lt : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          rw [Finset.mem_image]
          exact ⟨j - j₀, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ j ∈ S, ((4 : ℝ) ^ j)⁻¹
            ≤ ∑ j ∈ (Finset.range N).image (fun r ↦ j₀ + r), ((4 : ℝ) ^ j)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = ∑ r ∈ Finset.range N, ((4 : ℝ) ^ (j₀ + r))⁻¹ :=
              Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h
          _ = ((4 : ℝ) ^ j₀)⁻¹ * ∑ r ∈ Finset.range N, ((4 : ℝ) ^ r)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [pow_add, mul_inv]
          _ ≤ ((4 : ℝ) ^ j₀)⁻¹ * (4 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_inv_four_pow_range N) (by positivity)
          _ ≤ ((M : ℝ) ^ 2)⁻¹ * (4 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) hMsq_le) (by norm_num)
          _ = (4 / 3 : ℝ) * ((M : ℝ) ^ 2)⁻¹ := mul_comm _ _
      have hMsq_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      calc (∑ j ∈ S, ((4 : ℝ) ^ j)⁻¹) * (kappaSq ξ) ^ 2
          ≤ ((4 / 3 : ℝ) * ((M : ℝ) ^ 2)⁻¹) * (kappaSq ξ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_inv (sq_nonneg _)
        _ = (4 / 3 : ℝ) * (((M : ℝ) ^ 2)⁻¹ * kappaSq ξ) * kappaSq ξ := by ring
        _ ≤ (4 / 3 : ℝ) * (n : ℝ) * kappaSq ξ := by
            have hdiv : ((M : ℝ) ^ 2)⁻¹ * kappaSq ξ ≤ (n : ℝ) := by
              rw [inv_mul_le_iff₀ hMsq_pos]
              linarith
            have h1 : (4 / 3 : ℝ) * (((M : ℝ) ^ 2)⁻¹ * kappaSq ξ) ≤ (4 / 3 : ℝ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hdiv (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 (kappaSq_nonneg ξ)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (kappaSq_nonneg ξ)

lemma finset_sum_tsum_eq {α : Type*} (N : ℕ) (F : ℕ → α → ℝ)
    (hs : ∀ j < N, Summable (F j)) :
    ∑ j ∈ Finset.range N, (∑' a : α, F j a) = ∑' a : α, ∑ j ∈ Finset.range N, F j a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))]
    have hs1 : Summable (fun a : α ↦ ∑ j ∈ Finset.range N, F j a) :=
      summable_sum fun j hj ↦ hs j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hs2 : Summable (F N) := hs N (Nat.lt_succ_self N)
    rw [← hs1.tsum_add hs2]
    congr 1; funext a
    rw [Finset.sum_range_succ]

/-- Scalar Dorronsoro Carleson packing constant for dimension `n`. -/
def scalarDorronsoroConstBound (n : ℕ) : ℝ :=
  3 * (11 : ℝ) ^ n * (n : ℝ) +
    3 * (11 : ℝ) ^ 4 * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 4 * (22 : ℝ) ^ n

lemma scalarDorronsoroConstBound_nonneg (n : ℕ) : 0 ≤ scalarDorronsoroConstBound n := by
  unfold scalarDorronsoroConstBound
  positivity

lemma scalar_dorronsoro_packing {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf_lip : LipschitzWith K f)
    (hf_deriv : ∀ (m : Fin n) (x : Fin n → ℝ), |lineDeriv ℝ f x (Pi.single m (1 : ℝ))| ≤ 1)
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ dyadicGrid n j,
      ((dyadicScale j) ^ 2)⁻¹ *
        ∫ x in dyadicDilate11 n j k,
          (periodicExt f x - (scalarDorronsoroConst f j k +
            ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2 ≤
      scalarDorronsoroConstBound n := by
  let c := UnitAddTorus.mFourierCoeff (torusLift f)
  have henergy := hasSum_energy_of_lipschitz hf_lip hf_deriv hf_supp
  have hscale_inv : ∀ j : ℕ, ((dyadicScale j) ^ 2)⁻¹ = (4 : ℝ) ^ j := by
    intro j
    have h1 : (dyadicScale j) ^ 2 = ((4 : ℝ) ^ j)⁻¹ := by
      have h2 : (dyadicScale j) ^ 2 * (4 : ℝ) ^ j = 1 := by
        have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4, ← mul_pow, dyadicScale_mul_two_pow j, one_pow]
      exact eq_inv_of_mul_eq_one_left h2
    rw [h1, inv_inv]
  have hbdd_f : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Fin n → ℝ, |f x| ≤ B := by
    have hcomp := hasCompactSupport_of_vanish_outside hf_supp
    have hbdd_range := hf_lip.continuous.norm.bounded_above_of_compact_support hcomp.norm
    rcases hbdd_range with ⟨B, hB⟩
    refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
    exact (by simpa [Real.norm_eq_abs] using hB x : |f x| ≤ B).trans (le_max_left _ _)
  rcases hbdd_f with ⟨Bf, hBf_nonneg, hBf⟩
  have hper_meas : Measurable (periodicExt f) :=
    hf_lip.continuous.measurable.comp
      (Measurable.of_eval fun m ↦ measurable_fract.comp (measurable_pi_apply m))
  have hper_bdd : ∀ x : Fin n → ℝ, |periodicExt f x| ≤ Bf := fun x ↦ hBf _
  have hpi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hstep_j : ∀ j : ℕ,
      ∑ k ∈ dyadicGrid n j,
        ((dyadicScale j) ^ 2)⁻¹ *
          ∫ x in dyadicDilate11 n j k,
            (periodicExt f x - (scalarDorronsoroConst f j k +
              ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2 ≤
        2 * (11 : ℝ) ^ n * (4 : ℝ) ^ j *
            (∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2) +
          2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (11 : ℝ) ^ n *
            (((4 : ℝ) ^ j)⁻¹ *
              ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2) := by
    intro j
    let G_hi : (Fin n → ℝ) → ℝ := fun x ↦ ‖(periodicExt f x : ℂ) - trigPoly n j c x‖ ^ 2
    let G_lo : (Fin n → ℝ) → ℝ := trigPolyHessNormSq n j c
    have hG_hi_per : ∀ (x : Fin n → ℝ) (q : Fin n → ℤ),
        G_hi (fun m ↦ x m + (q m : ℝ)) = G_hi x := by
      intro x q
      simp only [G_hi, periodicExt_add_int, trigPoly_add_int]
    have hG_lo_per : ∀ (x : Fin n → ℝ) (q : Fin n → ℤ),
        G_lo (fun m ↦ x m + (q m : ℝ)) = G_lo x :=
      trigPolyHessNormSq_add_int n j c
    have hG_hi_int : ∀ (U : Set (Fin n → ℝ)) (KU : Set (Fin n → ℝ)),
        MeasurableSet U → IsCompact KU → U ⊆ KU → IntegrableOn G_hi U volume := by
      intro U KU hU_meas hKU_comp hUKU
      rcases hKU_comp.exists_bound_of_continuousOn (continuous_trigPoly n j c).continuousOn with
        ⟨Bp, hBp⟩
      have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hUKU) hKU_comp.measure_lt_top⟩
      have hmeas : AEStronglyMeasurable G_hi (volume.restrict U) :=
        (((Complex.continuous_ofReal.measurable.comp hper_meas).sub
          (continuous_trigPoly n j c).measurable).norm.pow_const 2).aestronglyMeasurable
      refine Integrable.of_bound hmeas ((Bf + max Bp 0) ^ 2) ?_
      filter_upwards [ae_restrict_mem hU_meas] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖(periodicExt f x : ℂ) - trigPoly n j c x‖ ≤ Bf + max Bp 0 := by
        calc ‖(periodicExt f x : ℂ) - trigPoly n j c x‖
            ≤ ‖(periodicExt f x : ℂ)‖ + ‖trigPoly n j c x‖ := norm_sub_le _ _
          _ ≤ Bf + max Bp 0 := add_le_add
              (by simpa [Complex.norm_real, Real.norm_eq_abs] using hper_bdd x)
              ((hBp x (hUKU hx)).trans (le_max_left _ _))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hG_hi_int_ioc : IntegrableOn G_hi (unitIocCube n) volume :=
      hG_hi_int (unitIocCube n) (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1)
        (measurableSet_unitIocCube n) (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        (fun x hx m _ ↦ Set.Ioc_subset_Icc_self ((mem_unitIocCube_iff.mp hx) m))
    have hG_lo_int_ioc : IntegrableOn G_lo (unitIocCube n) volume :=
      ((continuous_trigPolyHessNormSq n j c).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (fun x hx m _ ↦ Set.Ioc_subset_Icc_self ((mem_unitIocCube_iff.mp hx) m))
    have hcube_bound : ∀ k : Fin n → ℤ,
        ∫ x in dyadicDilate11 n j k,
          (periodicExt f x - (scalarDorronsoroConst f j k +
            ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2 ≤
          (2 * ∫ x in dyadicDilate11 n j k, G_hi x) +
            2 * ((n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * (2 : ℝ) ^ n *
              ∫ z in dyadicDilate11 n j k, G_lo z) := by
      intro k
      let D := dyadicDilate11 n j k
      let KD : Set (Fin n → ℝ) :=
        Set.univ.pi fun m ↦ Set.Icc (((k m : ℝ) - 5) * dyadicScale j)
          (((k m : ℝ) + 6) * dyadicScale j)
      have hKD_comp : IsCompact KD := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hDK : D ⊆ KD := fun x hx m _ ↦
        Set.Ico_subset_Icc_self ((mem_dyadicDilate11_iff.mp hx) m)
      let y := dorronsoroTaylorPoint n j k c
      have hcont_t : Continuous (trigPolyTaylor n j c y) :=
        continuous_trigPolyTaylor n j c y
      have hint_tay : IntegrableOn (fun x ↦ ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2)
          D volume :=
        (((continuous_trigPoly n j c).sub hcont_t).norm.pow 2).continuousOn.integrableOn_compact
          hKD_comp |>.mono_set hDK
      have hint_hi : IntegrableOn G_hi D volume :=
        hG_hi_int D KD (measurableSet_dyadicDilate11 n j k) hKD_comp hDK
      have hint_lhs : IntegrableOn (fun x ↦
          (periodicExt f x - (scalarDorronsoroConst f j k +
            ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2) D volume := by
        have hmeas : AEStronglyMeasurable (fun x ↦
            (periodicExt f x - (scalarDorronsoroConst f j k +
              ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2) (volume.restrict D) := by
          have haff_cont : Continuous (fun x : Fin n → ℝ ↦
              scalarDorronsoroConst f j k +
                ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m) := by
            fun_prop
          exact ((hper_meas.sub haff_cont.measurable).pow_const 2).aestronglyMeasurable
        refine (hint_hi.const_mul 2 |>.add (hint_tay.const_mul 2)).mono' hmeas ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _), scalarDorronsoro_eq_taylor_re f j k x]
        have hre : |periodicExt f x - (trigPolyTaylor n j c y x).re| ≤
            ‖(periodicExt f x : ℂ) - trigPolyTaylor n j c y x‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm
            ((periodicExt f x : ℂ) - trigPolyTaylor n j c y x)
        have htri : ‖(periodicExt f x : ℂ) - trigPolyTaylor n j c y x‖ ≤
            ‖(periodicExt f x : ℂ) - trigPoly n j c x‖ +
            ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hsq : (periodicExt f x - (trigPolyTaylor n j c y x).re) ^ 2 ≤
            (‖(periodicExt f x : ℂ) - trigPoly n j c x‖ +
              ‖trigPoly n j c x - trigPolyTaylor n j c y x‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hre.trans htri) 2
        have htwo : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
          nlinarith [sq_nonneg (a - b)]
        exact hsq.trans (htwo _ _)
      have h1 : ∫ x in D, (periodicExt f x - (scalarDorronsoroConst f j k +
            ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2 ≤
          ∫ x in D, (2 * G_hi x + 2 * ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2) := by
        refine setIntegral_mono_on hint_lhs
          ((hint_hi.const_mul 2).add (hint_tay.const_mul 2))
          (measurableSet_dyadicDilate11 n j k) fun x _ ↦ ?_
        rw [scalarDorronsoro_eq_taylor_re f j k x]
        have hre : |periodicExt f x - (trigPolyTaylor n j c y x).re| ≤
            ‖(periodicExt f x : ℂ) - trigPolyTaylor n j c y x‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm
            ((periodicExt f x : ℂ) - trigPolyTaylor n j c y x)
        have htri : ‖(periodicExt f x : ℂ) - trigPolyTaylor n j c y x‖ ≤
            ‖(periodicExt f x : ℂ) - trigPoly n j c x‖ +
            ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hsq : (periodicExt f x - (trigPolyTaylor n j c y x).re) ^ 2 ≤
            (‖(periodicExt f x : ℂ) - trigPoly n j c x‖ +
              ‖trigPoly n j c x - trigPolyTaylor n j c y x‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hre.trans htri) 2
        nlinarith [sq_nonneg (‖(periodicExt f x : ℂ) - trigPoly n j c x‖ -
          ‖trigPoly n j c x - trigPolyTaylor n j c y x‖)]
      rw [integral_add (hint_hi.const_mul 2) (hint_tay.const_mul 2),
        integral_const_mul, integral_const_mul] at h1
      have hspec := (dorronsoroTaylorPoint_spec n j k c).2
      linarith
    have hsum1 : ∑ k ∈ dyadicGrid n j,
        ((dyadicScale j) ^ 2)⁻¹ *
          ∫ x in dyadicDilate11 n j k,
            (periodicExt f x - (scalarDorronsoroConst f j k +
              ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2 ≤
        2 * (4 : ℝ) ^ j * (∑ k ∈ dyadicGrid n j, ∫ x in dyadicDilate11 n j k, G_hi x) +
        2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * ((4 : ℝ) ^ j)⁻¹ *
          (∑ k ∈ dyadicGrid n j, ∫ z in dyadicDilate11 n j k, G_lo z) := by
      have hscale4 : ((dyadicScale j) ^ 2)⁻¹ * (11 * dyadicScale j) ^ 4 =
          (11 : ℝ) ^ 4 * ((4 : ℝ) ^ j)⁻¹ := by
        have hsq : (dyadicScale j) ^ 2 = ((4 : ℝ) ^ j)⁻¹ := by
          have := hscale_inv j
          rw [← inv_inv ((dyadicScale j) ^ 2), this]
        calc ((dyadicScale j) ^ 2)⁻¹ * (11 * dyadicScale j) ^ 4
            = (11 : ℝ) ^ 4 * (((dyadicScale j) ^ 2)⁻¹ * (dyadicScale j) ^ 2 *
                (dyadicScale j) ^ 2) := by ring
          _ = (11 : ℝ) ^ 4 * (1 * (dyadicScale j) ^ 2) := by
              rw [inv_mul_cancel₀ (pow_ne_zero 2 (dyadicScale_pos j).ne')]
          _ = (11 : ℝ) ^ 4 * ((4 : ℝ) ^ j)⁻¹ := by rw [one_mul, hsq]
      calc ∑ k ∈ dyadicGrid n j,
            ((dyadicScale j) ^ 2)⁻¹ *
              ∫ x in dyadicDilate11 n j k,
                (periodicExt f x - (scalarDorronsoroConst f j k +
                  ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2
          ≤ ∑ k ∈ dyadicGrid n j,
              (((dyadicScale j) ^ 2)⁻¹ * (2 * ∫ x in dyadicDilate11 n j k, G_hi x) +
                ((dyadicScale j) ^ 2)⁻¹ *
                  (2 * ((n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * (2 : ℝ) ^ n *
                    ∫ z in dyadicDilate11 n j k, G_lo z))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hcube_bound k) (by positivity)
        _ = (∑ k ∈ dyadicGrid n j, 2 * (4 : ℝ) ^ j * ∫ x in dyadicDilate11 n j k, G_hi x) +
            (∑ k ∈ dyadicGrid n j,
              2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * ((4 : ℝ) ^ j)⁻¹ *
                ∫ z in dyadicDilate11 n j k, G_lo z) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hscale_inv j]; ring
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              have h := hscale4
              calc ((dyadicScale j) ^ 2)⁻¹ *
                    (2 * ((n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * (2 : ℝ) ^ n *
                      ∫ z in dyadicDilate11 n j k, G_lo z))
                  = 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n *
                      (((dyadicScale j) ^ 2)⁻¹ * (11 * dyadicScale j) ^ 4) *
                      ∫ z in dyadicDilate11 n j k, G_lo z := by ring
                _ = 2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * ((4 : ℝ) ^ j)⁻¹ *
                      ∫ z in dyadicDilate11 n j k, G_lo z := by rw [h]; ring
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [sum_dyadicDilate11_integral_periodic hG_hi_per hG_hi_int_ioc,
      sum_dyadicDilate11_integral_periodic hG_lo_per hG_lo_int_ioc] at hsum1
    have hhi_eq : ∫ x in unitIocCube n, G_hi x =
        ∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2 :=
      highFreq_l2_parseval hf_lip hf_supp j
    have hlo_eq : ∫ z in unitIocCube n, G_lo z =
        ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2 :=
      integral_trigPolyHessNormSq n j c
    rw [hhi_eq, hlo_eq] at hsum1
    linarith
  have hs_hi : ∀ j < N,
      Summable (fun ξ : Fin n → ℤ ↦
        if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j * ‖c ξ‖ ^ 2) := by
    intro j _
    refine Summable.of_nonneg_of_le (fun ξ ↦ by split_ifs <;> positivity) (fun ξ ↦ ?_)
      (henergy.1.mul_left ((4 : ℝ) ^ j))
    split_ifs with h
    · exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by positivity) (kappaSq_nonneg ξ)) (sq_nonneg _))
    · have hge1 : (1 : ℝ) ≤ kappaSq ξ := by
        rw [mem_freqBox_iff] at h
        push Not at h
        rcases h with ⟨m, hm⟩
        have hne : ξ m ≠ 0 := by
          intro hz
          have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
          have := hm (by omega)
          omega
        have h1 : (1 : ℝ) ≤ (ξ m : ℝ) ^ 2 := by
          have habs1 : (1 : ℤ) ≤ |ξ m| := Int.one_le_abs hne
          have hsq1 : (1 : ℤ) ≤ (ξ m) ^ 2 := by nlinarith [sq_abs (ξ m)]
          exact_mod_cast hsq1
        exact h1.trans (Finset.single_le_sum (fun l _ ↦ sq_nonneg (ξ l : ℝ)) (Finset.mem_univ m))
      have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 * kappaSq ξ := by nlinarith
      have h2 : ‖c ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2 := by
        nlinarith [sq_nonneg ‖c ξ‖]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) j]
  have hsum_hi : ∑ j ∈ Finset.range N, (4 : ℝ) ^ j *
        (∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2) ≤
      (4 / 3 : ℝ) * (n : ℝ) := by
    have hmul : ∀ j : ℕ, (4 : ℝ) ^ j *
        (∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2) =
        ∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j * ‖c ξ‖ ^ 2 := by
      intro j
      rw [← tsum_mul_left]
      congr 1; funext ξ
      split_ifs <;> ring
    simp_rw [hmul]
    rw [finset_sum_tsum_eq N _ hs_hi]
    have hle_pt : ∀ ξ : Fin n → ℤ,
        (∑ j ∈ Finset.range N, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j * ‖c ξ‖ ^ 2) ≤
          (4 / 3 : ℝ) * ((2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2) := by
      intro ξ
      have hpull : (∑ j ∈ Finset.range N,
            if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j * ‖c ξ‖ ^ 2) =
          (∑ j ∈ Finset.range N, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j) *
            ‖c ξ‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hpull]
      have h1 := highFreq_geom_bound N ξ
      have h2 : kappaSq ξ ≤ (2 * Real.pi) ^ 2 * kappaSq ξ := by
        nlinarith [kappaSq_nonneg ξ]
      have h3 : (∑ j ∈ Finset.range N, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j) ≤
          (4 / 3 : ℝ) * ((2 * Real.pi) ^ 2 * kappaSq ξ) := by linarith
      calc (∑ j ∈ Finset.range N, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j) * ‖c ξ‖ ^ 2
          ≤ ((4 / 3 : ℝ) * ((2 * Real.pi) ^ 2 * kappaSq ξ)) * ‖c ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = (4 / 3 : ℝ) * ((2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2) := by ring
    have hs_lhs : Summable (fun ξ : Fin n → ℤ ↦
        ∑ j ∈ Finset.range N, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j * ‖c ξ‖ ^ 2) :=
      summable_sum fun j hj ↦ hs_hi j (Finset.mem_range.mp hj)
    calc (∑' ξ : Fin n → ℤ,
            ∑ j ∈ Finset.range N, if ξ ∈ freqBox n j then (0 : ℝ) else (4 : ℝ) ^ j * ‖c ξ‖ ^ 2)
        ≤ ∑' ξ : Fin n → ℤ, (4 / 3 : ℝ) * ((2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2) :=
          hs_lhs.tsum_le_tsum hle_pt (henergy.1.mul_left _)
      _ = (4 / 3 : ℝ) * ∑' ξ : Fin n → ℤ, (2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2 :=
          tsum_mul_left
      _ ≤ (4 / 3 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left henergy.2 (by norm_num)
  have hsum_lo : ∑ j ∈ Finset.range N,
        ((4 : ℝ) ^ j)⁻¹ *
          ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2 ≤
      (4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 := by
    let F_lo : ℕ → (Fin n → ℤ) → ℝ := fun j ξ ↦
      if ξ ∈ freqBox n j then
        ((4 : ℝ) ^ j)⁻¹ * ((2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2)
      else 0
    have htsum_j : ∀ j : ℕ,
        ((4 : ℝ) ^ j)⁻¹ * ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2 =
          ∑' ξ : Fin n → ℤ, F_lo j ξ := by
      intro j
      rw [tsum_eq_sum (s := freqBox n j) (fun ξ hξ ↦ by simp [F_lo, hξ]), Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ hξ ↦ by simp [F_lo, hξ]
    have hs_lo : ∀ j < N, Summable (F_lo j) := by
      intro j _
      exact summable_of_ne_finset_zero (s := freqBox n j) fun ξ hξ ↦ by simp [F_lo, hξ]
    simp_rw [htsum_j]
    rw [finset_sum_tsum_eq N F_lo hs_lo]
    have hle_pt : ∀ ξ : Fin n → ℤ,
        (∑ j ∈ Finset.range N, F_lo j ξ) ≤
          ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ)) *
            ((2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2) := by
      intro ξ
      have hpull : ∑ j ∈ Finset.range N, F_lo j ξ =
          (∑ j ∈ Finset.range N,
            if ξ ∈ freqBox n j then ((4 : ℝ) ^ j)⁻¹ * (kappaSq ξ) ^ 2 else 0) *
          ((2 * Real.pi) ^ 4 * ‖c ξ‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F_lo]
        split_ifs <;> ring
      rw [hpull]
      calc (∑ j ∈ Finset.range N,
              if ξ ∈ freqBox n j then ((4 : ℝ) ^ j)⁻¹ * (kappaSq ξ) ^ 2 else 0) *
            ((2 * Real.pi) ^ 4 * ‖c ξ‖ ^ 2)
          ≤ ((4 / 3 : ℝ) * (n : ℝ) * kappaSq ξ) * ((2 * Real.pi) ^ 4 * ‖c ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (lowFreq_geom_bound N ξ) (by positivity)
        _ = ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ)) *
              ((2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2) := by ring
    have hs_lhs : Summable (fun ξ : Fin n → ℤ ↦ ∑ j ∈ Finset.range N, F_lo j ξ) :=
      summable_sum fun j hj ↦ hs_lo j (Finset.mem_range.mp hj)
    calc (∑' ξ : Fin n → ℤ, ∑ j ∈ Finset.range N, F_lo j ξ)
        ≤ ∑' ξ : Fin n → ℤ,
            ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ)) *
              ((2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2) :=
          hs_lhs.tsum_le_tsum hle_pt (henergy.1.mul_left _)
      _ = ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ)) *
            ∑' ξ : Fin n → ℤ, (2 * Real.pi) ^ 2 * kappaSq ξ * ‖c ξ‖ ^ 2 := tsum_mul_left
      _ ≤ ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left henergy.2 (by positivity)
      _ = (4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 := by ring
  calc ∑ j ∈ Finset.range N, ∑ k ∈ dyadicGrid n j,
        ((dyadicScale j) ^ 2)⁻¹ *
          ∫ x in dyadicDilate11 n j k,
            (periodicExt f x - (scalarDorronsoroConst f j k +
              ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m)) ^ 2
      ≤ ∑ j ∈ Finset.range N,
          (2 * (11 : ℝ) ^ n * ((4 : ℝ) ^ j *
              (∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2)) +
            2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (11 : ℝ) ^ n *
              (((4 : ℝ) ^ j)⁻¹ *
                ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := hstep_j j
        linarith
    _ = 2 * (11 : ℝ) ^ n *
          (∑ j ∈ Finset.range N, (4 : ℝ) ^ j *
            (∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2)) +
        2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (11 : ℝ) ^ n *
          (∑ j ∈ Finset.range N, ((4 : ℝ) ^ j)⁻¹ *
            ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (11 : ℝ) ^ n * ((4 / 3 : ℝ) * (n : ℝ)) +
        2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (11 : ℝ) ^ n *
          ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_hi (by positivity))
          (mul_le_mul_of_nonneg_left hsum_lo (by positivity))
    _ ≤ scalarDorronsoroConstBound n := by
        unfold scalarDorronsoroConstBound
        have h22 : (2 : ℝ) ^ n * (11 : ℝ) ^ n = (22 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        have hterm1 : 2 * (11 : ℝ) ^ n * ((4 / 3 : ℝ) * (n : ℝ)) ≤
            3 * (11 : ℝ) ^ n * (n : ℝ) := by
          have hpos : 0 ≤ (11 : ℝ) ^ n * (n : ℝ) := by positivity
          linarith
        have hterm2 : 2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (11 : ℝ) ^ n *
              ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2) ≤
            3 * (11 : ℝ) ^ 4 * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 4 * (22 : ℝ) ^ n := by
          have hrew : 2 * (11 : ℝ) ^ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (11 : ℝ) ^ n *
                ((4 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2) =
              (8 / 3 : ℝ) * ((11 : ℝ) ^ 4 * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 4 * (22 : ℝ) ^ n) := by
            rw [← h22]; ring
          rw [hrew]
          have hpos : 0 ≤ (11 : ℝ) ^ 4 * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 4 * (22 : ℝ) ^ n := by
            positivity
          linarith
        linarith

end GeometricSeriesAndScalarPacking

section VectorDorronsoro

variable {n : ℕ}

/-- The `ℤ^n`-periodic extension of a vector-valued map
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))`. -/
def periodicExtVec (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  g (WithLp.toLp 2 fun m ↦ Int.fract (x m))

@[simp]
lemma periodicExtVec_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : Fin n → ℝ) (i : Fin (n + 1)) :
    periodicExtVec g x i = periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x := rfl

lemma periodicExtVec_eq_of_mem_unitIco
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {x : Fin n → ℝ} (hx : x ∈ unitIcoCube n) :
    periodicExtVec g x = g (WithLp.toLp 2 x) := by
  ext i
  exact periodicExt_eq_of_mem_unitIco (fun y ↦ g (WithLp.toLp 2 y) i) hx

/-- Constant vector of the Dorronsoro affine approximation on `11 Q`. -/
def dorronsoroAffineConst (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : ℕ) (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ scalarDorronsoroConst (fun x ↦ g (WithLp.toLp 2 x) i) j k

@[simp]
lemma dorronsoroAffineConst_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : ℕ) (k : Fin n → ℤ) (i : Fin (n + 1)) :
    dorronsoroAffineConst g j k i =
      scalarDorronsoroConst (fun x ↦ g (WithLp.toLp 2 x) i) j k := rfl

/-- Linear part of the Dorronsoro affine approximation on `11 Q`. -/
def dorronsoroAffineLinear (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : ℕ) (k : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  matrixToCLM fun i m ↦ scalarDorronsoroSlope (fun x ↦ g (WithLp.toLp 2 x) i) j k m

@[simp]
lemma dorronsoroAffineLinear_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : ℕ) (k : Fin n → ℤ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) :
    dorronsoroAffineLinear g j k v i =
      ∑ m : Fin n, scalarDorronsoroSlope (fun x ↦ g (WithLp.toLp 2 x) i) j k m * v m :=
  matrixToCLM_apply _ v i

/-- Normalized squared `L^2` Dorronsoro oscillation `ω²(Q)` of `g` on `11 Q`. -/
def dorronsoroOscSq (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : ℕ) (k : Fin n → ℤ) : ℝ :=
  ((dyadicScale j) ^ (n + 2))⁻¹ *
    ∫ x in dyadicDilate11 n j k,
      ‖periodicExtVec g x -
        (dorronsoroAffineConst g j k + dorronsoroAffineLinear g j k (WithLp.toLp 2 x))‖ ^ 2

lemma dorronsoroOscSq_nonneg (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : ℕ) (k : Fin n → ℤ) :
    0 ≤ dorronsoroOscSq g j k :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (dyadicScale_nonneg j) _))
    (setIntegral_nonneg (measurableSet_dyadicDilate11 n j k) fun _ _ ↦ sq_nonneg _)

/-- Dimension-dependent Carleson packing constant for `dorronsoro_carleson_packing`. -/
def dorronsoroConst (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * scalarDorronsoroConstBound n + 1

lemma dorronsoroConst_pos (n : ℕ) : 0 < dorronsoroConst n := by
  unfold dorronsoroConst
  have h := scalarDorronsoroConstBound_nonneg n
  positivity

/-- Dyadic Dorronsoro Carleson packing theorem for compactly supported `1`-Lipschitz maps
`g : ℝ^n → ℝ^(n+1)` vanishing outside `(1/8, 7/8)^n`. -/
theorem dorronsoro_carleson_packing
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g x = 0)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ dyadicGrid n j,
      dorronsoroOscSq g j k * (dyadicScale j) ^ n ≤ dorronsoroConst n := by
  have hcoord_supp : ∀ (i : Fin (n + 1)) (x : Fin n → ℝ),
      (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g (WithLp.toLp 2 x) i = 0 := by
    intro i x hx
    have h0 := hsupp (WithLp.toLp 2 x) hx
    simp [h0]
  have hcoord_int : ∀ (i : Fin (n + 1)) (j : ℕ) (k : Fin n → ℤ),
      IntegrableOn (fun x : Fin n → ℝ ↦
        (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
          (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
            ∑ m : Fin n, scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2)
        (dyadicDilate11 n j k) volume := by
    intro i j k
    let f : (Fin n → ℝ) → ℝ := fun y ↦ g (WithLp.toLp 2 y) i
    have hf_lip := lipschitzWith_coord_comp_toLp hg i
    have hcomp := hasCompactSupport_of_vanish_outside (hcoord_supp i)
    rcases hf_lip.continuous.norm.bounded_above_of_compact_support hcomp.norm with ⟨Bf, hBf⟩
    let KD : Set (Fin n → ℝ) :=
      Set.univ.pi fun m ↦ Set.Icc (((k m : ℝ) - 5) * dyadicScale j)
        (((k m : ℝ) + 6) * dyadicScale j)
    have hKD_comp : IsCompact KD := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hDK : dyadicDilate11 n j k ⊆ KD := fun x hx m _ ↦
      Set.Ico_subset_Icc_self ((mem_dyadicDilate11_iff.mp hx) m)
    let aff : (Fin n → ℝ) → ℝ := fun x ↦
      scalarDorronsoroConst f j k + ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m
    have haff_cont : Continuous aff := by
      fun_prop
    rcases hKD_comp.exists_bound_of_continuousOn haff_cont.continuousOn with ⟨Ba, hBa⟩
    have hper_meas : Measurable (periodicExt f) :=
      hf_lip.continuous.measurable.comp
        (Measurable.of_eval fun m ↦ measurable_fract.comp (measurable_pi_apply m))
    have hfin : IsFiniteMeasure (volume.restrict (dyadicDilate11 n j k)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_dyadicDilate11]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      ((hper_meas.sub haff_cont.measurable).pow_const 2).aestronglyMeasurable
      ((max Bf 0 + max Ba 0) ^ 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_dyadicDilate11 n j k)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |periodicExt f x - aff x| ≤ max Bf 0 + max Ba 0 := by
      calc |periodicExt f x - aff x|
          ≤ |periodicExt f x| + |aff x| := abs_sub _ _
        _ ≤ max Bf 0 + max Ba 0 := add_le_add
            ((by simpa [Real.norm_eq_abs] using hBf _ : |periodicExt f x| ≤ Bf).trans
              (le_max_left _ _))
            ((by simpa [Real.norm_eq_abs] using hBa x (hDK hx) : |aff x| ≤ Ba).trans
              (le_max_left _ _))
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hdecomp : ∀ (j : ℕ) (k : Fin n → ℤ),
      dorronsoroOscSq g j k * (dyadicScale j) ^ n =
        ∑ i : Fin (n + 1), ((dyadicScale j) ^ 2)⁻¹ *
          ∫ x in dyadicDilate11 n j k,
            (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
              (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
                ∑ m : Fin n,
                  scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2 := by
    intro j k
    unfold dorronsoroOscSq
    have hpow : ((dyadicScale j) ^ (n + 2))⁻¹ * (dyadicScale j) ^ n =
        ((dyadicScale j) ^ 2)⁻¹ := by
      rw [pow_add, mul_inv]
      have hne : (dyadicScale j) ^ n ≠ 0 := pow_ne_zero n (dyadicScale_pos j).ne'
      field_simp [hne]
    have hnorm_sq : ∀ x : Fin n → ℝ,
        ‖periodicExtVec g x -
          (dorronsoroAffineConst g j k + dorronsoroAffineLinear g j k (WithLp.toLp 2 x))‖ ^ 2 =
        ∑ i : Fin (n + 1),
          (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
            (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
              ∑ m : Fin n,
                scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, PiLp.add_apply, periodicExtVec_apply, dorronsoroAffineConst_apply,
        dorronsoroAffineLinear_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_sq]
    rw [integral_finsetSum _ fun i _ ↦ hcoord_int i j k]
    calc ((dyadicScale j) ^ (n + 2))⁻¹ *
          (∑ i : Fin (n + 1), ∫ x in dyadicDilate11 n j k,
            (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
              (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
                ∑ m : Fin n,
                  scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2) *
          (dyadicScale j) ^ n
        = (((dyadicScale j) ^ (n + 2))⁻¹ * (dyadicScale j) ^ n) *
            ∑ i : Fin (n + 1), ∫ x in dyadicDilate11 n j k,
              (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
                (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
                  ∑ m : Fin n,
                    scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2 := by
          ring
      _ = _ := by rw [hpow, Finset.mul_sum]
  simp_rw [hdecomp]
  calc ∑ j ∈ Finset.range N, ∑ k ∈ dyadicGrid n j, ∑ i : Fin (n + 1),
        ((dyadicScale j) ^ 2)⁻¹ *
          ∫ x in dyadicDilate11 n j k,
            (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
              (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
                ∑ m : Fin n,
                  scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2
      = ∑ j ∈ Finset.range N, ∑ i : Fin (n + 1), ∑ k ∈ dyadicGrid n j,
          ((dyadicScale j) ^ 2)⁻¹ *
            ∫ x in dyadicDilate11 n j k,
              (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
                (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
                  ∑ m : Fin n,
                    scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin (n + 1), ∑ j ∈ Finset.range N, ∑ k ∈ dyadicGrid n j,
          ((dyadicScale j) ^ 2)⁻¹ *
            ∫ x in dyadicDilate11 n j k,
              (periodicExt (fun y ↦ g (WithLp.toLp 2 y) i) x -
                (scalarDorronsoroConst (fun y ↦ g (WithLp.toLp 2 y) i) j k +
                  ∑ m : Fin n,
                    scalarDorronsoroSlope (fun y ↦ g (WithLp.toLp 2 y) i) j k m * x m)) ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ _i : Fin (n + 1), scalarDorronsoroConstBound n := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact scalar_dorronsoro_packing (lipschitzWith_coord_comp_toLp hg i)
          (fun m x ↦ abs_partialDeriv_le_one hg i m x) (hcoord_supp i) N
    _ = ((n : ℝ) + 1) * scalarDorronsoroConstBound n := by simp
    _ ≤ dorronsoroConst n := by unfold dorronsoroConst; linarith

private lemma dorronsoro_linf_linear_bound
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    {b : EuclideanSpace ℝ (Fin (n + 1))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {j : ℕ} {k : Fin n → ℤ}
    (hsq_int_le :
      ∫ x in dyadicDilate11 n j k,
        ‖g (WithLp.toLp 2 x) - (b + L (WithLp.toLp 2 x))‖ ^ 2 ≤
      (dyadicScale j) ^ (n + 2))
    (m : Fin n) :
    ‖L (WithLp.toLp 2 (Pi.single m (1 : ℝ)))‖ ≤ 3 := by
  let s : ℝ := dyadicScale j
  let D : Set (Fin n → ℝ) := dyadicDilate11 n j k
  let A : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ b + L (WithLp.toLp 2 x)
  let err : (Fin n → ℝ) → ℝ := fun x ↦ ‖g (WithLp.toLp 2 x) - A x‖
  have hs_pos : 0 < s := dyadicScale_pos j
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
  have herr_cont : Continuous err :=
    ((hg.continuous.comp htoLp_cont).sub (continuous_const.add (L.continuous.comp htoLp_cont))).norm
  let KD : Set (Fin n → ℝ) :=
    Set.univ.pi fun l ↦ Set.Icc (((k l : ℝ) - 5) * s) (((k l : ℝ) + 6) * s)
  have hKD_comp : IsCompact KD := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hDK : D ⊆ KD := fun x hx l _ ↦
    Set.Ico_subset_Icc_self ((mem_dyadicDilate11_iff.mp hx) l)
  have herr_sq_intD : IntegrableOn (fun x ↦ (err x) ^ 2) D volume :=
    ((herr_cont.pow 2).continuousOn.integrableOn_compact hKD_comp).mono_set hDK
  have herr_intD : IntegrableOn err D volume :=
    (herr_cont.continuousOn.integrableOn_compact hKD_comp).mono_set hDK
  have hcs_sub : ∀ (S : Set (Fin n → ℝ)), MeasurableSet S → S ⊆ D → volume.real S = s ^ n →
      ∫ x in S, err x ≤ s ^ (n + 1) := by
    intro S hS_meas hSD hS_vol
    have hS_int : IntegrableOn err S volume := herr_intD.mono_set hSD
    have hS_sq_int : IntegrableOn (fun x ↦ (err x) ^ 2) S volume := herr_sq_intD.mono_set hSD
    have hS_fin : volume S ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (hSD.trans hDK)) hKD_comp.measure_lt_top)
    let μ0 : ℝ := (volume.real S)⁻¹ * ∫ x in S, err x
    have hnonneg : 0 ≤ ∫ x in S, (err x - μ0) ^ 2 :=
      setIntegral_nonneg hS_meas fun _ _ ↦ sq_nonneg _
    have hexpand : ∫ x in S, (err x - μ0) ^ 2 =
        (∫ x in S, (err x) ^ 2) - volume.real S * μ0 ^ 2 := by
      have h1 : (fun x ↦ (err x - μ0) ^ 2) = fun x ↦ (err x) ^ 2 - (2 * μ0) * err x + μ0 ^ 2 := by
        funext x; ring
      have hsub_int : IntegrableOn (fun x ↦ (err x) ^ 2 - (2 * μ0) * err x) S volume :=
        hS_sq_int.fun_sub (hS_int.const_mul (2 * μ0))
      rw [h1, integral_add hsub_int (integrableOn_const hS_fin),
        integral_sub hS_sq_int (hS_int.const_mul (2 * μ0)), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      have hmul : volume.real S * μ0 = ∫ x in S, err x := by
        simp only [μ0]
        rw [mul_inv_cancel_left₀ (by rw [hS_vol]; positivity)]
      rw [← hmul]
      ring
    have hsq_le : (∫ x in S, err x) ^ 2 ≤ volume.real S * ∫ x in S, (err x) ^ 2 := by
      have hmul : volume.real S * μ0 = ∫ x in S, err x := by
        simp only [μ0]
        rw [mul_inv_cancel_left₀ (by rw [hS_vol]; positivity)]
      have hvol_pos : 0 < volume.real S := by rw [hS_vol]; positivity
      have h1 : volume.real S * μ0 ^ 2 ≤ ∫ x in S, (err x) ^ 2 := by linarith
      calc (∫ x in S, err x) ^ 2 = (volume.real S * μ0) ^ 2 := by rw [hmul]
        _ = volume.real S * (volume.real S * μ0 ^ 2) := by ring
        _ ≤ volume.real S * ∫ x in S, (err x) ^ 2 := mul_le_mul_of_nonneg_left h1 hvol_pos.le
    have hmono : ∫ x in S, (err x) ^ 2 ≤ ∫ x in D, (err x) ^ 2 :=
      setIntegral_mono_set herr_sq_intD (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hSD)
    have hsq_bd : (∫ x in S, err x) ^ 2 ≤ (s ^ (n + 1)) ^ 2 := by
      calc (∫ x in S, err x) ^ 2
          ≤ s ^ n * ∫ x in D, (err x) ^ 2 := by
            rw [← hS_vol]
            exact hsq_le.trans (mul_le_mul_of_nonneg_left hmono (by rw [hS_vol]; positivity))
        _ ≤ s ^ n * s ^ (n + 2) :=
            mul_le_mul_of_nonneg_left hsq_int_le (pow_nonneg hs_pos.le _)
        _ = (s ^ (n + 1)) ^ 2 := by ring
    have hnonneg_int : 0 ≤ ∫ x in S, err x :=
      setIntegral_nonneg hS_meas fun _ _ ↦ norm_nonneg _
    nlinarith [hnonneg_int, pow_nonneg hs_pos.le (n + 1)]
  let Q := dyadicCube n j k
  let e : Fin n → ℝ := Pi.single m (1 : ℝ)
  let Q' : Set (Fin n → ℝ) := (fun x ↦ x + s • e) '' Q
  have hQD : Q ⊆ D := dyadicCube_subset_dyadicDilate11 n j k
  have hQ'D : Q' ⊆ D := by
    rintro y ⟨x, hx, rfl⟩
    rw [mem_dyadicDilate11_iff]
    intro l
    have hxl := (mem_dyadicCube_iff.mp hx) l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Set.mem_Ico] at hxl ⊢
    by_cases hlm : l = m
    · subst hlm
      simp only [Pi.single_eq_same, mul_one]
      constructor <;> nlinarith
    · simp only [Pi.single_eq_of_ne hlm, mul_zero, add_zero]
      constructor <;> nlinarith
  have hpt : ∀ x : Fin n → ℝ,
      s * ‖L (WithLp.toLp 2 e)‖ ≤ err (x + s • e) + s + err x := by
    intro x
    have hdiff : s • L (WithLp.toLp 2 e) =
        (A (x + s • e) - g (WithLp.toLp 2 (x + s • e))) +
        (g (WithLp.toLp 2 (x + s • e)) - g (WithLp.toLp 2 x)) +
        (g (WithLp.toLp 2 x) - A x) := by
      have hA : A (x + s • e) - A x = s • L (WithLp.toLp 2 e) := by
        have hv : WithLp.toLp 2 (x + s • e) - WithLp.toLp 2 x = s • WithLp.toLp 2 e := by
          ext l; simp
        simp only [A]
        rw [add_sub_add_left_eq_sub, ← map_sub, hv, map_smul]
      rw [← hA]
      abel
    have hnorm_s : ‖s • L (WithLp.toLp 2 e)‖ = s * ‖L (WithLp.toLp 2 e)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hlip_s : ‖g (WithLp.toLp 2 (x + s • e)) - g (WithLp.toLp 2 x)‖ ≤ s := by
      have h1 : ‖g (WithLp.toLp 2 (x + s • e)) - g (WithLp.toLp 2 x)‖ ≤
          ‖WithLp.toLp 2 (x + s • e) - WithLp.toLp 2 x‖ := by
        simpa using hg.norm_sub_le (WithLp.toLp 2 (x + s • e)) (WithLp.toLp 2 x)
      have h2 : ‖WithLp.toLp 2 (x + s • e) - WithLp.toLp 2 x‖ = s := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ l : Fin n, ‖(WithLp.toLp 2 (x + s • e) - WithLp.toLp 2 x) l‖ ^ 2 =
            s ^ 2 := by
          rw [Finset.sum_eq_single m]
          · simp [e, Real.norm_eq_abs, sq_abs]
          · intro l _ hlm; simp [e, hlm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [hsum, Real.sqrt_sq hs_pos.le]
      exact h1.trans_eq h2
    rw [← hnorm_s, hdiff]
    calc ‖(A (x + s • e) - g (WithLp.toLp 2 (x + s • e))) +
            (g (WithLp.toLp 2 (x + s • e)) - g (WithLp.toLp 2 x)) +
            (g (WithLp.toLp 2 x) - A x)‖
        ≤ ‖A (x + s • e) - g (WithLp.toLp 2 (x + s • e))‖ +
          ‖g (WithLp.toLp 2 (x + s • e)) - g (WithLp.toLp 2 x)‖ +
          ‖g (WithLp.toLp 2 x) - A x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = err (x + s • e) + ‖g (WithLp.toLp 2 (x + s • e)) - g (WithLp.toLp 2 x)‖ + err x := by
          rw [norm_sub_rev]
      _ ≤ err (x + s • e) + s + err x := by linarith
  have hshift : ∫ x in Q, err (x + s • e) = ∫ y in Q', err y := by
    have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (s • e)
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (s • e)) err Q'
    rw [Set.preimage_image_eq _ (add_left_injective _)] at h1
    exact h1
  have hQ'_meas : MeasurableSet Q' :=
    (measurableEmbedding_addRight (s • e)).measurableSet_image.mpr
      (measurableSet_dyadicCube n j k)
  have hQ'_vol : volume.real Q' = s ^ n := by
    have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (s • e)
    have h1 := hmp.measure_preimage hQ'_meas.nullMeasurableSet
    rw [Set.preimage_image_eq _ (add_left_injective _)] at h1
    rw [Measure.real, ← h1, volume_dyadicCube, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le n)]
  have hint_shift : IntegrableOn (fun x ↦ err (x + s • e)) Q volume := by
    have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (s • e)
    have hpre : (fun x : Fin n → ℝ ↦ x + s • e) ⁻¹' Q' = Q :=
      Set.preimage_image_eq _ (add_left_injective _)
    have h2 := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight (s • e))
      (f := err) (s := Q')).mpr (herr_intD.mono_set hQ'D)
    rw [hpre] at h2
    exact h2
  have hQ_fin : volume Q ≠ ⊤ := by rw [volume_dyadicCube]; exact ENNReal.ofReal_ne_top
  have hadd1 : IntegrableOn (fun x ↦ err (x + s • e) + s) Q volume :=
    hint_shift.fun_add (integrableOn_const hQ_fin)
  have hadd2 : IntegrableOn (fun x ↦ err (x + s • e) + s + err x) Q volume :=
    hadd1.fun_add (herr_intD.mono_set hQD)
  have hint_all : ∫ _x in Q, (s * ‖L (WithLp.toLp 2 e)‖) ≤
      ∫ x in Q, (err (x + s • e) + s + err x) :=
    setIntegral_mono_on (integrableOn_const hQ_fin) hadd2
      (measurableSet_dyadicCube n j k) fun x _ ↦ hpt x
  rw [setIntegral_const, smul_eq_mul, volume_real_dyadicCube,
    integral_add hadd1 (herr_intD.mono_set hQD),
    integral_add hint_shift (integrableOn_const hQ_fin), setIntegral_const, smul_eq_mul,
    volume_real_dyadicCube, hshift] at hint_all
  have h1 := hcs_sub Q' hQ'_meas hQ'D hQ'_vol
  have h2 := hcs_sub Q (measurableSet_dyadicCube n j k) hQD (volume_real_dyadicCube n j k)
  have h3 : s ^ (n + 1) * ‖L (WithLp.toLp 2 e)‖ ≤ 3 * s ^ (n + 1) := by
    change s ^ n * (s * ‖L (WithLp.toLp 2 e)‖) ≤
      (∫ y in Q', err y) + s ^ n * s + ∫ a in Q, err a at hint_all
    have hpow : s ^ n * s = s ^ (n + 1) := by ring
    have hmul_lhs : s ^ n * (s * ‖L (WithLp.toLp 2 e)‖) = s ^ (n + 1) * ‖L (WithLp.toLp 2 e)‖ := by
      ring
    linarith
  have hpow_pos : 0 < s ^ (n + 1) := pow_pos hs_pos (n + 1)
  nlinarith

private lemma dorronsoro_linf_err_lip (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    {b : EuclideanSpace ℝ (Fin (n + 1))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hL_basis : ∀ m : Fin n, ‖L (WithLp.toLp 2 (Pi.single m (1 : ℝ)))‖ ≤ 3)
    (x y : Fin n → ℝ) :
    |‖g (WithLp.toLp 2 x) - (b + L (WithLp.toLp 2 x))‖ -
      ‖g (WithLp.toLp 2 y) - (b + L (WithLp.toLp 2 y))‖| ≤ (4 * (n : ℝ)) * dist x y := by
  let A : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦ b + L (WithLp.toLp 2 z)
  have h1 : |‖g (WithLp.toLp 2 x) - A x‖ - ‖g (WithLp.toLp 2 y) - A y‖| ≤
      ‖(g (WithLp.toLp 2 x) - A x) - (g (WithLp.toLp 2 y) - A y)‖ :=
    abs_norm_sub_norm_le _ _
  have h2 : (g (WithLp.toLp 2 x) - A x) - (g (WithLp.toLp 2 y) - A y) =
      (g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)) - L (WithLp.toLp 2 (x - y)) := by
    have hsub_toLp : WithLp.toLp 2 x - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) := rfl
    simp only [A]
    rw [← hsub_toLp, map_sub]
    abel
  have hg_d : ‖g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)‖ ≤ (n : ℝ) * dist x y := by
    have ha : ‖g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)‖ ≤
        ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
      simpa using hg.norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    have hb : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ Real.sqrt n * dist x y := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2 ≤
          (n : ℝ) * (dist x y) ^ 2 := by
        calc ∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2
            ≤ ∑ _m : Fin n, (dist x y) ^ 2 := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hm : ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ≤ dist x y := by
                rw [dist_eq_norm]
                simpa [PiLp.sub_apply] using norm_le_pi_norm (x - y) m
              exact pow_le_pow_left₀ (norm_nonneg _) hm 2
          _ = (n : ℝ) * (dist x y) ^ 2 := by simp
      calc √(∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2)
          ≤ √((n : ℝ) * (dist x y) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = √n * dist x y := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (dist_nonneg : 0 ≤ dist x y)]
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    exact ha.trans (hb.trans (mul_le_mul_of_nonneg_right hsqrt_le dist_nonneg))
  have hL_d : ‖L (WithLp.toLp 2 (x - y))‖ ≤ (3 * (n : ℝ)) * dist x y := by
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun m ↦ WithLp.toLp 2 (Pi.single m (1 : ℝ))
    have hdecomp : WithLp.toLp 2 (x - y) = ∑ m : Fin n, (x m - y m) • e m := by
      ext l
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Pi.sub_apply, e]
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [Pi.single_eq_of_ne hml.symm]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hdecomp, map_sum]
    have hns : ‖∑ m : Fin n, L ((x m - y m) • e m)‖ ≤
        ∑ m : Fin n, ‖L ((x m - y m) • e m)‖ :=
      norm_sum_le Finset.univ (fun m : Fin n ↦ L ((x m - y m) • e m))
    calc ‖∑ m : Fin n, L ((x m - y m) • e m)‖
        ≤ ∑ m : Fin n, ‖L ((x m - y m) • e m)‖ := hns
      _ ≤ ∑ _m : Fin n, (3 * dist x y) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          have hm : |x m - y m| ≤ dist x y := by
            rw [dist_eq_norm]
            simpa [Pi.sub_apply] using norm_le_pi_norm (x - y) m
          calc |x m - y m| * ‖L (e m)‖
              ≤ dist x y * 3 := mul_le_mul hm (hL_basis m) (norm_nonneg _) dist_nonneg
            _ = 3 * dist x y := mul_comm _ _
      _ = (3 * (n : ℝ)) * dist x y := by simp; ring
  have h3 : ‖(g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)) - L (WithLp.toLp 2 (x - y))‖ ≤
      (4 * (n : ℝ)) * dist x y := by
    calc ‖(g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)) - L (WithLp.toLp 2 (x - y))‖
        ≤ ‖g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)‖ + ‖L (WithLp.toLp 2 (x - y))‖ :=
          norm_sub_le _ _
      _ ≤ (n : ℝ) * dist x y + (3 * (n : ℝ)) * dist x y := add_le_add hg_d hL_d
      _ = (4 * (n : ℝ)) * dist x y := by ring
  exact h1.trans (by rw [h2]; exact h3)

/-- Self-contained `L^∞` oscillation bound on any `11`-dilate contained in `[0, 1)^n`
with `dorronsoroOscSq g j k ≤ 1`. -/
theorem dorronsoro_linf_bound (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    {j : ℕ} {k : Fin n → ℤ}
    (hsub : dyadicDilate11 n j k ⊆ unitIcoCube n)
    (hosc : dorronsoroOscSq g j k ≤ 1)
    {u : Fin n → ℝ} (hu : u ∈ dyadicDilate11 n j k) :
    ‖g (WithLp.toLp 2 u) -
      (dorronsoroAffineConst g j k + dorronsoroAffineLinear g j k (WithLp.toLp 2 u))‖ ≤
      (16 * (n : ℝ)) * (dorronsoroOscSq g j k) ^ ((1 : ℝ) / ((n : ℝ) + 2)) * dyadicScale j := by
  let b := dorronsoroAffineConst g j k
  let L := dorronsoroAffineLinear g j k
  let s : ℝ := dyadicScale j
  let ω2 : ℝ := dorronsoroOscSq g j k
  let D : Set (Fin n → ℝ) := dyadicDilate11 n j k
  let A : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ b + L (WithLp.toLp 2 x)
  let err : (Fin n → ℝ) → ℝ := fun x ↦ ‖g (WithLp.toLp 2 x) - A x‖
  have hs_pos : 0 < s := dyadicScale_pos j
  have hω2_nonneg : 0 ≤ ω2 := dorronsoroOscSq_nonneg g j k
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
  have herr_cont : Continuous err :=
    ((hg.continuous.comp htoLp_cont).sub (continuous_const.add (L.continuous.comp htoLp_cont))).norm
  let KD : Set (Fin n → ℝ) :=
    Set.univ.pi fun m ↦ Set.Icc (((k m : ℝ) - 5) * s) (((k m : ℝ) + 6) * s)
  have hKD_comp : IsCompact KD := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hDK : D ⊆ KD := fun x hx m _ ↦
    Set.Ico_subset_Icc_self ((mem_dyadicDilate11_iff.mp hx) m)
  have herr_sq_intD : IntegrableOn (fun x ↦ (err x) ^ 2) D volume :=
    ((herr_cont.pow 2).continuousOn.integrableOn_compact hKD_comp).mono_set hDK
  have herr_sq_eq : ∫ x in D, (err x) ^ 2 = s ^ (n + 2) * ω2 := by
    have hcongr : ∫ x in D, (err x) ^ 2 =
        ∫ x in D, ‖periodicExtVec g x - (b + L (WithLp.toLp 2 x))‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_dyadicDilate11 n j k) fun x hx ↦ ?_
      rw [periodicExtVec_eq_of_mem_unitIco g (hsub hx)]
    rw [hcongr]
    have hdef : ω2 = (s ^ (n + 2))⁻¹ *
        ∫ x in D, ‖periodicExtVec g x - (b + L (WithLp.toLp 2 x))‖ ^ 2 := rfl
    rw [hdef]
    field_simp [pow_ne_zero (n + 2) hs_pos.ne']
  have hsq_le_one : ∫ x in D, (err x) ^ 2 ≤ s ^ (n + 2) := by
    rw [herr_sq_eq]
    exact mul_le_of_le_one_right (pow_nonneg hs_pos.le _) hosc
  have hL_basis : ∀ m : Fin n, ‖L (WithLp.toLp 2 (Pi.single m (1 : ℝ)))‖ ≤ 3 :=
    fun m ↦ dorronsoro_linf_linear_bound hg hsq_le_one m
  have herr_lip : ∀ x y : Fin n → ℝ, |err x - err y| ≤ (4 * (n : ℝ)) * dist x y :=
    fun x y ↦ dorronsoro_linf_err_lip hn hg hL_basis x y
  let M : ℝ := err u
  change M ≤ (16 * (n : ℝ)) * ω2 ^ ((1 : ℝ) / ((n : ℝ) + 2)) * s
  by_cases hM0 : M = 0
  · rw [hM0]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hω2_nonneg _)) hs_pos.le
  · have hM_pos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let K : ℝ := 4 * (n : ℝ)
    have hK_pos : 0 < K := by positivity
    let r : ℝ := min (11 * s) (M / (2 * K))
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hr_le_11s : r ≤ 11 * s := min_le_left _ _
    have hr_le_M : r ≤ M / (2 * K) := min_le_right _ _
    let J : Set (Fin n → ℝ) :=
      Set.univ.pi fun m ↦
        if u m + r / 2 ≤ ((k m : ℝ) + 6) * s then Set.Ico (u m) (u m + r / 2)
        else Set.Ico (u m - r / 2) (u m)
    have hJ_meas : MeasurableSet J :=
      MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ico
    have hJD : J ⊆ D := by
      intro x hx
      rw [mem_dyadicDilate11_iff]
      intro m
      have hxm := hx m (Set.mem_univ m)
      have hum := (mem_dyadicDilate11_iff.mp hu) m
      simp only [Set.mem_Ico] at hum ⊢
      by_cases hfit : u m + r / 2 ≤ ((k m : ℝ) + 6) * s
      · simp only [hfit, ↓reduceIte, Set.mem_Ico] at hxm
        exact ⟨by linarith, by linarith⟩
      · simp only [hfit, ↓reduceIte, Set.mem_Ico] at hxm
        exact ⟨by linarith, by linarith⟩
    have hJ_vol : volume.real J = (r / 2) ^ n := by
      have hv : volume J = ENNReal.ofReal ((r / 2) ^ n) := by
        rw [volume_pi_pi]
        have hprod : (∏ m : Fin n, volume
            (if u m + r / 2 ≤ ((k m : ℝ) + 6) * s then Set.Ico (u m) (u m + r / 2)
            else Set.Ico (u m - r / 2) (u m))) =
            ∏ _m : Fin n, ENNReal.ofReal (r / 2) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          split_ifs
          · rw [Real.volume_Ico]; congr 1; ring
          · rw [Real.volume_Ico]; congr 1; ring
        rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]
      rw [Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]
    have hJ_err : ∀ x ∈ J, M ^ 2 / 4 ≤ (err x) ^ 2 := by
      intro x hx
      have hdist : dist x u ≤ r / 2 := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro m
        have hxm := hx m (Set.mem_univ m)
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        by_cases hfit : u m + r / 2 ≤ ((k m : ℝ) + 6) * s
        · simp only [hfit, ↓reduceIte, Set.mem_Ico] at hxm
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [hfit, ↓reduceIte, Set.mem_Ico] at hxm
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hlip_u := herr_lip x u
      have hKdist : K * dist x u ≤ M / 2 := by
        have h1 : K * dist x u ≤ K * (r / 2) := mul_le_mul_of_nonneg_left hdist hK_pos.le
        have h2 : K * (r / 2) ≤ K * ((M / (2 * K)) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
        have h3 : K * ((M / (2 * K)) / 2) = M / 4 := by field_simp [hK_pos.ne']; ring
        linarith
      have hge : M / 2 ≤ err x := by
        have habs := abs_le.mp hlip_u
        linarith
      nlinarith
    have hvol_bd : (r / 2) ^ n * (M ^ 2 / 4) ≤ s ^ (n + 2) * ω2 := by
      have h1 : ∫ _x in J, (M ^ 2 / 4) ≤ ∫ x in J, (err x) ^ 2 := by
        have hJ_fin : volume J ≠ ⊤ := by
          exact ne_of_lt (lt_of_le_of_lt (measure_mono (hJD.trans hDK)) hKD_comp.measure_lt_top)
        exact setIntegral_mono_on (integrableOn_const hJ_fin) (herr_sq_intD.mono_set hJD)
          hJ_meas hJ_err
      rw [setIntegral_const, smul_eq_mul, hJ_vol] at h1
      have h2 : ∫ x in J, (err x) ^ 2 ≤ ∫ x in D, (err x) ^ 2 :=
        setIntegral_mono_set herr_sq_intD (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hJD)
      linarith
    by_cases hbranch : M / (2 * K) ≤ 11 * s
    · have hr_eq : r / 2 = M / (16 * (n : ℝ)) := by
        have hmin : r = M / (2 * K) := min_eq_right hbranch
        rw [hmin]
        simp only [K]
        ring
      rw [hr_eq] at hvol_bd
      have hpow_bd : M ^ (n + 2) ≤ ((16 * (n : ℝ)) * s) ^ (n + 2) * ω2 := by
        have h16_pos : (0 : ℝ) < 16 * (n : ℝ) := by positivity
        have hrewrite : (M / (16 * (n : ℝ))) ^ n * (M ^ 2 / 4) =
            M ^ (n + 2) / (4 * (16 * (n : ℝ)) ^ n) := by
          rw [div_pow, pow_add]
          ring
        rw [hrewrite, div_le_iff₀ (by positivity)] at hvol_bd
        have h4le : (4 : ℝ) * (16 * (n : ℝ)) ^ n ≤ (16 * (n : ℝ)) ^ (n + 2) := by
          rw [pow_add]
          have h16sq : (4 : ℝ) ≤ (16 * (n : ℝ)) ^ 2 := by nlinarith
          nlinarith [pow_nonneg h16_pos.le n]
        calc M ^ (n + 2)
            ≤ s ^ (n + 2) * ω2 * (4 * (16 * (n : ℝ)) ^ n) := hvol_bd
          _ ≤ s ^ (n + 2) * ω2 * (16 * (n : ℝ)) ^ (n + 2) :=
              mul_le_mul_of_nonneg_left h4le (by positivity)
          _ = ((16 * (n : ℝ)) * s) ^ (n + 2) * ω2 := by rw [mul_pow]; ring
      have hexp_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; rfl
      have h1 : (M ^ ((n : ℝ) + 2)) ^ ((1 : ℝ) / ((n : ℝ) + 2)) ≤
          (((16 * (n : ℝ)) * s) ^ ((n : ℝ) + 2) * ω2) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [← hcast, Real.rpow_natCast, Real.rpow_natCast]
        exact hpow_bd
      rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hexp_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) hω2_nonneg,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at h1
      linarith
    · have hr_eq : r = 11 * s := min_eq_left (le_of_not_ge hbranch)
      have hs_le_r2 : s ≤ r / 2 := by rw [hr_eq]; linarith
      have hM2_le : M ^ 2 ≤ 4 * s ^ 2 * ω2 := by
        have hsn_le : s ^ n ≤ (r / 2) ^ n := pow_le_pow_left₀ hs_pos.le hs_le_r2 n
        have h1 : s ^ n * (M ^ 2 / 4) ≤ s ^ (n + 2) * ω2 :=
          (mul_le_mul_of_nonneg_right hsn_le (by positivity)).trans hvol_bd
        have hpow_pos : 0 < s ^ n := pow_pos hs_pos n
        have h2 : s ^ (n + 2) * ω2 = s ^ n * (s ^ 2 * ω2) := by rw [pow_add]; ring
        rw [h2] at h1
        have h3 : M ^ 2 / 4 ≤ s ^ 2 * ω2 := by nlinarith
        linarith
      have hM_le_sqrt : M ≤ 2 * s * Real.sqrt ω2 := by
        have hsq : M ^ 2 ≤ (2 * s * Real.sqrt ω2) ^ 2 := by
          have heq : (2 * s * Real.sqrt ω2) ^ 2 = 4 * s ^ 2 * ω2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hω2_nonneg]; ring
          linarith
        have hnn : 0 ≤ 2 * s * Real.sqrt ω2 := mul_nonneg (by positivity) (Real.sqrt_nonneg ω2)
        nlinarith [hM_pos, hnn]
      have hsqrt_le : Real.sqrt ω2 ≤ ω2 ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
        rw [Real.sqrt_eq_rpow]
        by_cases hω0 : ω2 = 0
        · rw [hω0, Real.zero_rpow (by norm_num), Real.zero_rpow (by positivity)]
        · have hω_pos : 0 < ω2 := lt_of_le_of_ne hω2_nonneg (Ne.symm hω0)
          refine Real.rpow_le_rpow_of_exponent_ge hω_pos hosc ?_
          rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          linarith
      calc M ≤ 2 * s * Real.sqrt ω2 := hM_le_sqrt
        _ ≤ 2 * s * ω2 ^ ((1 : ℝ) / ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ (16 * (n : ℝ)) * ω2 ^ ((1 : ℝ) / ((n : ℝ) + 2)) * s := by
            have h2le : (2 : ℝ) ≤ 16 * (n : ℝ) := by linarith
            have hrpow_nn : 0 ≤ ω2 ^ ((1 : ℝ) / ((n : ℝ) + 2)) :=
              Real.rpow_nonneg hω2_nonneg _
            have hprod := mul_le_mul_of_nonneg_right h2le (mul_nonneg hs_pos.le hrpow_nn)
            linarith

end VectorDorronsoro

end MeasureTheory
