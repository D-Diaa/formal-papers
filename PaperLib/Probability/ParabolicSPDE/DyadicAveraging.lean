module

public import PaperLib.Probability.ParabolicSPDE.SpatialPredictable
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Dyadic Spatial Averaging and Predictable Square-Root Pairings

This module proves elementary $L^1$ convergence of dyadic step averages on `[-R, R)`
(`tendsto_dyadAvg_L1`), deduces $L^2$ convergence of square roots against any $L^2$ test function
(`tendsto_sqrt_dyadAvg_mul_integral`), and constructs raw-`ℱ` strongly predictable versions of
`(s, ω) ↦ ∫ x, √(u s ω x) * (b k : ℝ → ℝ) x * φ x` (`exists_predictable_pairing_sqrt`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary $L^2$ Cauchy–Schwarz helper -/

section L2CauchySchwarz

/-- Cauchy–Schwarz inequality for two real-valued $L^2$ functions on an arbitrary measure space. -/
theorem abs_integral_mul_le_sqrt_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := hu.integrable_sq
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := hv.integrable_sq
  have huv : Integrable (fun x ↦ u x * v x) μ := hu.integrable_mul hv
  have habs_uv : Integrable (fun x ↦ |u x * v x|) μ := huv.norm
  let A : ℝ := ∫ x, u x ^ 2 ∂μ
  let B : ℝ := ∫ x, v x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hbound : |∫ x, u x * v x ∂μ| ≤ ∫ x, |u x * v x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x ↦ u x * v x)
  have hquad (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      2 * a * b * ∫ x, |u x * v x| ∂μ ≤ a ^ 2 * A + b ^ 2 * B := by
    have h1 : Integrable (fun x ↦ a ^ 2 * u x ^ 2 + b ^ 2 * v x ^ 2) μ :=
      (hu2.const_mul (a ^ 2)).add (hv2.const_mul (b ^ 2))
    have hle : ∫ x, (2 * a * b * |u x * v x|) ∂μ ≤
        ∫ x, (a ^ 2 * u x ^ 2 + b ^ 2 * v x ^ 2) ∂μ := by
      refine integral_mono (habs_uv.const_mul (2 * a * b)) h1 fun x ↦ ?_
      have hsq : 0 ≤ (a * |u x| - b * |v x|) ^ 2 := sq_nonneg _
      have habs : |u x * v x| = |u x| * |v x| := abs_mul _ _
      rw [habs]
      nlinarith [sq_abs (u x), sq_abs (v x)]
    rw [integral_const_mul, integral_add (hu2.const_mul (a ^ 2)) (hv2.const_mul (b ^ 2)),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hzero : ∫ x, |u x * v x| ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
      by_contra hpos
      have hIpos : 0 < ∫ x, |u x * v x| ∂μ := lt_of_not_ge hpos
      let a : ℝ := (B + 1) / (2 * ∫ x, |u x * v x| ∂μ)
      have ha : 0 ≤ a := by positivity
      have hq := hquad a 1 ha zero_le_one
      rw [← hA0, mul_zero, zero_add, one_pow, one_mul] at hq
      have hval : 2 * a * 1 * ∫ x, |u x * v x| ∂μ = B + 1 := by
        dsimp only [a]; field_simp
      linarith
    have h0 : |∫ x, u x * v x ∂μ| = 0 := le_antisymm (hbound.trans_eq hzero) (abs_nonneg _)
    rw [h0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · have hzero : ∫ x, |u x * v x| ∂μ = 0 := by
        refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
        by_contra hpos
        have hIpos : 0 < ∫ x, |u x * v x| ∂μ := lt_of_not_ge hpos
        let b : ℝ := (A + 1) / (2 * ∫ x, |u x * v x| ∂μ)
        have hb : 0 ≤ b := by positivity
        have hq := hquad 1 b zero_le_one hb
        rw [← hB0, mul_zero, add_zero, one_pow, one_mul] at hq
        have hval : 2 * 1 * b * ∫ x, |u x * v x| ∂μ = A + 1 := by
          dsimp only [b]; field_simp
        linarith
      have h0 : |∫ x, u x * v x ∂μ| = 0 := le_antisymm (hbound.trans_eq hzero) (abs_nonneg _)
      rw [h0]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hq := hquad (Real.sqrt B) (Real.sqrt A) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn] at hq
      have hspos : 0 < 2 * Real.sqrt A * Real.sqrt B := by positivity
      have hI_le : ∫ x, |u x * v x| ∂μ ≤ Real.sqrt A * Real.sqrt B := by
        nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn,
          Real.sqrt_pos.mpr hApos, Real.sqrt_pos.mpr hBpos]
      exact hbound.trans hI_le

end L2CauchySchwarz

/-! ### 2. Dyadic spatial averaging ($L^1 \to L^2$) and predictable $\sqrt{u_s} b_k \phi$ -/

section DyadicAveragingSqrt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `i`-th dyadic subinterval of `[-R, R)` at dyadic level `m`. -/
def dyadI (R m i : ℕ) : Set ℝ :=
  Set.Ico (-(R : ℝ) + (i : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ)))
    (-(R : ℝ) + ((i : ℝ) + 1) * (2 * (R : ℝ) / (2 ^ m : ℝ)))

/-- Dyadic step-average operator on `[-R, R)` at level `m`. -/
def dyadAvg (R m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ m),
    (dyadI R m i).indicator (fun _ ↦ (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, f y) x

private lemma dyadI_pairwiseDisjoint (R m : ℕ) (hR : 0 < R) :
    Set.PairwiseDisjoint (Finset.range (2 ^ m) : Set ℕ) (dyadI R m) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hδ : 0 < 2 * (R : ℝ) / (2 ^ m : ℝ) := by positivity
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : -(R : ℝ) + ((i : ℝ) + 1) * (2 * (R : ℝ) / (2 ^ m : ℝ)) ≤
        -(R : ℝ) + (j : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ)) := by nlinarith
    linarith [hxi.2, hxj.1]
  · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : -(R : ℝ) + ((j : ℝ) + 1) * (2 * (R : ℝ) / (2 ^ m : ℝ)) ≤
        -(R : ℝ) + (i : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ)) := by nlinarith
    linarith [hxj.2, hxi.1]

private lemma biUnion_dyadI (R m : ℕ) (hR : 0 < R) :
    (⋃ i ∈ Finset.range (2 ^ m), dyadI R m i) = Set.Ico (-(R : ℝ)) (R : ℝ) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hδ : 0 < 2 * (R : ℝ) / (2 ^ m : ℝ) := by positivity
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico, dyadI]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have hi_le : (i : ℝ) + 1 ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have htop : -(R : ℝ) + (2 ^ m : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ)) = (R : ℝ) := by
      field_simp; ring
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i], by nlinarith⟩
  · rintro ⟨h1, h2⟩
    let r : ℝ := (x + (R : ℝ)) / (2 * (R : ℝ) / (2 ^ m : ℝ))
    have hr_nn : 0 ≤ r := div_nonneg (by linarith) hδ.le
    have hr_lt : r < (2 ^ m : ℝ) := by
      dsimp only [r]
      rw [div_lt_iff₀ hδ]
      have htop : (2 ^ m : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ)) = 2 * (R : ℝ) := by field_simp
      linarith
    let i : ℕ := Nat.floor r
    have hi_lt : i < 2 ^ m := by
      exact_mod_cast (Nat.floor_le hr_nn).trans_lt hr_lt
    refine ⟨i, hi_lt, ?_, ?_⟩
    · have hle : (i : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ)) ≤ x + (R : ℝ) :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le hr_nn) hδ.le).trans_eq
          (div_mul_cancel₀ _ hδ.ne')
      linarith
    · have hlt : x + (R : ℝ) < ((i : ℝ) + 1) * (2 * (R : ℝ) / (2 ^ m : ℝ)) :=
        (div_mul_cancel₀ _ hδ.ne').symm.trans_lt
          (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one r) hδ)
      linarith

private lemma dyadI_subset_Ico (R m i : ℕ) (hR : 0 < R) (hi : i < 2 ^ m) :
    dyadI R m i ⊆ Set.Ico (-(R : ℝ)) (R : ℝ) := by
  rw [← biUnion_dyadI R m hR]
  exact Set.subset_biUnion_of_mem (Finset.mem_range.mpr hi)

private lemma volume_real_dyadI (R m i : ℕ) (hR : 0 < R) :
    (volume : Measure ℝ).real (dyadI R m i) = 2 * (R : ℝ) / (2 ^ m : ℝ) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  dsimp only [dyadI]
  have hsub : (-(R : ℝ) + ((i : ℝ) + 1) * (2 * (R : ℝ) / (2 ^ m : ℝ))) -
      (-(R : ℝ) + (i : ℝ) * (2 * (R : ℝ) / (2 ^ m : ℝ))) = 2 * (R : ℝ) / (2 ^ m : ℝ) := by ring
  rw [Measure.real, Real.volume_Ico, hsub, ENNReal.toReal_ofReal (by positivity)]

private lemma dyadAvg_eq_on_dyadI (R m i : ℕ) (hR : 0 < R) (hi : i < 2 ^ m) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ dyadI R m i) :
    dyadAvg R m f x = (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, f y := by
  dsimp only [dyadAvg]
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hx]
  · intro j hj hne
    have hnot : x ∉ dyadI R m j := fun hxj ↦
      Set.disjoint_left.mp (dyadI_pairwiseDisjoint R m hR hj (Finset.mem_range.mpr hi) hne)
        hxj hx
    rw [Set.indicator_of_notMem hnot]
  · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot

private lemma dyadAvg_L1_contraction (R m : ℕ) (hR : 0 < R) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico (-(R : ℝ)) (R : ℝ)) volume) :
    ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m h x| ≤
      ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |h x| := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hδ : 0 < 2 * (R : ℝ) / (2 ^ m : ℝ) := by positivity
  have hint_lhs (i : ℕ) (hi : i ∈ Finset.range (2 ^ m)) :
      IntegrableOn (fun x ↦ |dyadAvg R m h x|) (dyadI R m i) volume := by
    refine (integrableOn_const (C := |(2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, h y|)
      (hs := by dsimp only [dyadI]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx ↦ by rw [dyadAvg_eq_on_dyadI R m i hR (Finset.mem_range.mp hi) h hx])
      measurableSet_Ico
  have hint_rhs (i : ℕ) (hi : i ∈ Finset.range (2 ^ m)) :
      IntegrableOn (fun x ↦ |h x|) (dyadI R m i) volume :=
    (hh.mono_set (dyadI_subset_Ico R m i hR (Finset.mem_range.mp hi))).norm
  rw [← biUnion_dyadI R m hR,
    integral_biUnion_finset (s := dyadI R m) (Finset.range (2 ^ m)) (fun _ _ ↦ measurableSet_Ico)
      (dyadI_pairwiseDisjoint R m hR) hint_lhs,
    integral_biUnion_finset (s := dyadI R m) (Finset.range (2 ^ m)) (fun _ _ ↦ measurableSet_Ico)
      (dyadI_pairwiseDisjoint R m hR) hint_rhs]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hcongr : ∫ x in dyadI R m i, |dyadAvg R m h x| =
      ∫ _ in dyadI R m i, |(2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, h y| :=
    setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      rw [dyadAvg_eq_on_dyadI R m i hR (Finset.mem_range.mp hi) h hx]
  rw [hcongr, setIntegral_const, smul_eq_mul, volume_real_dyadI R m i hR, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hδ.le), ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := h)

/-- Elementary $L^1$ convergence of dyadic step averages `dyadAvg R m f → f` on `[-R, R)`. -/
theorem tendsto_dyadAvg_L1 (R : ℕ) (hR : 0 < R) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (-(R : ℝ)) (R : ℝ)) volume) :
    Tendsto (fun m ↦ ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m f x - f x|)
      atTop (𝓝 0) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hint_avg (m : ℕ) (q : ℝ → ℝ) :
      IntegrableOn (dyadAvg R m q) (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := by
    rw [← biUnion_dyadI R m hR]
    refine integrableOn_finset_iUnion.mpr fun i hi ↦ ?_
    refine (integrableOn_const (C := (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, q y)
      (hs := by dsimp only [dyadI]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx ↦ (dyadAvg_eq_on_dyadI R m i hR (Finset.mem_range.mp hi) q hx).symm)
      measurableSet_Ico
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rw [Filter.eventually_atTop]
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_glob⟩ :=
    (hf.integrable_indicator measurableSet_Ico).exists_hasCompactSupport_integral_sub_le
      (show 0 < ε / 4 by linarith)
  have hg_int : IntegrableOn g (Set.Ico (-(R : ℝ)) (R : ℝ)) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hfg_le : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |f x - g x| ≤ ε / 4 := by
    have h1 : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |f x - g x| =
        ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ),
          ‖(Set.Ico (-(R : ℝ)) (R : ℝ)).indicator f x - g x‖ :=
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
    rw [h1]
    have hnorm : Integrable
        (fun x ↦ ‖(Set.Ico (-(R : ℝ)) (R : ℝ)).indicator f x - g x‖) volume :=
      ((hf.integrable_indicator measurableSet_Ico).sub hg_glob).norm
    exact (setIntegral_le_integral hnorm (.of_forall fun _ ↦ norm_nonneg _)).trans hg_dist
  have huc : UniformContinuousOn g (Set.Icc (-(R : ℝ)) (R : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * (2 * (R : ℝ))))
    (by positivity)
  have hpow : Tendsto (fun m : ℕ ↦ 2 * (R : ℝ) / (2 ^ m : ℝ)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    have hinv : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa only [mul_zero] using hinv.const_mul (2 * (R : ℝ))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hpow) η hη_pos)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _)]
  have hδ_pos : 0 < 2 * (R : ℝ) / (2 ^ m : ℝ) := by positivity
  have hδ_lt : 2 * (R : ℝ) / (2 ^ m : ℝ) < η := by
    have h := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hδ_pos.le] at h
  have hgg : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m g x - g x| ≤ ε / 4 := by
    have hpt (x : ℝ) (hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)) :
        |dyadAvg R m g x - g x| ≤ ε / (4 * (2 * (R : ℝ))) := by
      have hx' : x ∈ ⋃ i ∈ Finset.range (2 ^ m), dyadI R m i := by
        rwa [biUnion_dyadI R m hR]
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
      rw [dyadAvg_eq_on_dyadI R m i hR (Finset.mem_range.mp hi) g hxi]
      have hconst : g x = (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ _ in dyadI R m i, g x := by
        rw [setIntegral_const, smul_eq_mul, volume_real_dyadI R m i hR, ← mul_assoc,
          inv_mul_cancel₀ hδ_pos.ne', one_mul]
      have hgi : IntegrableOn g (dyadI R m i) volume :=
        hg_int.mono_set (dyadI_subset_Ico R m i hR (Finset.mem_range.mp hi))
      have hci : IntegrableOn (fun _ : ℝ ↦ g x) (dyadI R m i) volume :=
        integrableOn_const
          (hs := by dsimp only [dyadI]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      rw [hconst, ← mul_sub, ← integral_sub hgi hci, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      have hint_le : |∫ y in dyadI R m i, (g y - g x)| ≤
          (2 * (R : ℝ) / (2 ^ m : ℝ)) * (ε / (4 * (2 * (R : ℝ)))) := by
        have hle1 : |∫ y in dyadI R m i, (g y - g x)| ≤
            ∫ y in dyadI R m i, |g y - g x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun y ↦ g y - g x)
        have hle2 : ∫ y in dyadI R m i, |g y - g x| ≤
            ∫ _ in dyadI R m i, (ε / (4 * (2 * (R : ℝ)))) := by
          refine setIntegral_mono_on (hgi.sub hci).norm
            (integrableOn_const (hs := by
              dsimp only [dyadI]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico fun y hy ↦ ?_
          have hsub_i := dyadI_subset_Ico R m i hR (Finset.mem_range.mp hi)
          have hdist : dist y x < η := by
            rw [Real.dist_eq, abs_lt]
            dsimp only [dyadI] at hy hxi
            exact ⟨by linarith [hy.1, hxi.2], by linarith [hy.2, hxi.1]⟩
          have hlt := hη y (Set.Ico_subset_Icc_self (hsub_i hy))
            x (Set.Ico_subset_Icc_self hx) hdist
          rw [Real.dist_eq] at hlt
          exact hlt.le
        rw [setIntegral_const, smul_eq_mul, volume_real_dyadI R m i hR] at hle2
        exact hle1.trans hle2
      calc (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * |∫ y in dyadI R m i, (g y - g x)|
          ≤ (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ *
              ((2 * (R : ℝ) / (2 ^ m : ℝ)) * (ε / (4 * (2 * (R : ℝ))))) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ_pos.le)
        _ = ε / (4 * (2 * (R : ℝ))) := by field_simp
    calc ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m g x - g x|
        ≤ ∫ _ in Set.Ico (-(R : ℝ)) (R : ℝ), (ε / (4 * (2 * (R : ℝ)))) :=
          setIntegral_mono_on ((hint_avg m g).sub hg_int).norm
            (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico hpt
      _ = ε / 4 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
            show (R : ℝ) - -(R : ℝ) = 2 * (R : ℝ) by ring,
            ENNReal.toReal_ofReal (by positivity)]
          have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
          field_simp
  have hlin (x : ℝ) : dyadAvg R m f x - dyadAvg R m g x = dyadAvg R m (fun y ↦ f y - g y) x := by
    dsimp only [dyadAvg]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hx : x ∈ dyadI R m i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← mul_sub,
        ← integral_sub (hf.mono_set (dyadI_subset_Ico R m i hR (Finset.mem_range.mp hi)))
          (hg_int.mono_set (dyadI_subset_Ico R m i hR (Finset.mem_range.mp hi)))]
    · simp [hx]
  have htri : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m f x - f x| ≤
      (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m (fun y ↦ f y - g y) x|) +
      (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m g x - g x|) +
      (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |f x - g x|) := by
    have ha : IntegrableOn (fun x ↦ |dyadAvg R m (fun y ↦ f y - g y) x|)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := (hint_avg m (fun y ↦ f y - g y)).norm
    have hb : IntegrableOn (fun x ↦ |dyadAvg R m g x - g x|)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := ((hint_avg m g).sub hg_int).norm
    have hc : IntegrableOn (fun x ↦ |f x - g x|)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := (hf.sub hg_int).norm
    have hab : IntegrableOn (fun x ↦ |dyadAvg R m (fun y ↦ f y - g y) x| + |dyadAvg R m g x - g x|)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := ha.add hb
    have hle : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m f x - f x| ≤
        ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ),
          ((|dyadAvg R m (fun y ↦ f y - g y) x| + |dyadAvg R m g x - g x|) + |f x - g x|) := by
      refine setIntegral_mono_on ((hint_avg m f).sub hf).norm (hab.add hc)
        measurableSet_Ico fun x _ ↦ ?_
      rw [← hlin x]
      have hsplit : dyadAvg R m f x - f x =
          (dyadAvg R m f x - dyadAvg R m g x) + (dyadAvg R m g x - g x) + (g x - f x) := by ring
      have h1 := abs_add_le ((dyadAvg R m f x - dyadAvg R m g x) + (dyadAvg R m g x - g x))
        (g x - f x)
      have h2 := abs_add_le (dyadAvg R m f x - dyadAvg R m g x) (dyadAvg R m g x - g x)
      rw [hsplit]
      rw [abs_sub_comm (g x) (f x)] at h1
      linarith
    refine hle.trans_eq ?_
    rw [integral_add hab hc, integral_add ha hb]
  have hcon : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m (fun y ↦ f y - g y) x| ≤
      ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |f x - g x| :=
    dyadAvg_L1_contraction R m hR (hf.sub hg_int)
  linarith

/-- Convergence of the finite dyadic square-root pairing sums to `∫_{[-R, R)} √f * g` for
nonnegative `f ∈ L¹([-R, R))` and `g ∈ L²([-R, R))`. -/
theorem tendsto_sqrt_dyadAvg_mul_integral (R : ℕ) (hR : 0 < R) {f g : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (Set.Ico (-(R : ℝ)) (R : ℝ)) volume)
    (hg : MemLp g 2 (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ)))) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (2 ^ m),
        Real.sqrt ((2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, f y) *
          ∫ x in dyadI R m i, g x)
      atTop (𝓝 (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), Real.sqrt (f x) * g x)) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have havg_nn (m : ℕ) (x : ℝ) : 0 ≤ dyadAvg R m f x := by
    refine Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ?_) x
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (setIntegral_nonneg measurableSet_Ico fun y _ ↦ hf_nn y)
  have hsqrt_f_L2 : MemLp (fun x ↦ Real.sqrt (f x)) 2
      (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)]
    refine hf.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hf_nn x)]
  have havg_L1 (m : ℕ) : IntegrableOn (dyadAvg R m f) (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := by
    rw [← biUnion_dyadI R m hR]
    refine integrableOn_finset_iUnion.mpr fun i hi ↦ ?_
    refine (integrableOn_const (C := (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, f y)
      (hs := by dsimp only [dyadI]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx ↦ (dyadAvg_eq_on_dyadI R m i hR (Finset.mem_range.mp hi) f hx).symm)
      measurableSet_Ico
  have hsqrt_avg_L2 (m : ℕ) : MemLp (fun x ↦ Real.sqrt (dyadAvg R m f x)) 2
      (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable
      (havg_L1 m).aestronglyMeasurable)]
    refine (havg_L1 m).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (havg_nn m x)]
  have hsum_eq (m : ℕ) :
      (∑ i ∈ Finset.range (2 ^ m),
        Real.sqrt ((2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, f y) *
          ∫ x in dyadI R m i, g x) =
        ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), Real.sqrt (dyadAvg R m f x) * g x := by
    have hint_m : IntegrableOn (fun x ↦ Real.sqrt (dyadAvg R m f x) * g x)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := (hsqrt_avg_L2 m).integrable_mul hg
    rw [← biUnion_dyadI R m hR,
      integral_biUnion_finset (s := dyadI R m) (Finset.range (2 ^ m)) (fun _ _ ↦ measurableSet_Ico)
        (dyadI_pairwiseDisjoint R m hR) (fun i hi ↦
          hint_m.mono_set (dyadI_subset_Ico R m i hR (Finset.mem_range.mp hi)))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      rw [dyadAvg_eq_on_dyadI R m i hR (Finset.mem_range.mp hi) f hx]
  simp_rw [hsum_eq]
  have hL1 := tendsto_dyadAvg_L1 R hR hf
  have hbound_m (m : ℕ) :
      |(∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), Real.sqrt (dyadAvg R m f x) * g x) -
        (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), Real.sqrt (f x) * g x)| ≤
        Real.sqrt (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m f x - f x|) *
          Real.sqrt (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), g x ^ 2) := by
    have hint1 : IntegrableOn (fun x ↦ Real.sqrt (dyadAvg R m f x) * g x)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := (hsqrt_avg_L2 m).integrable_mul hg
    have hint2 : IntegrableOn (fun x ↦ Real.sqrt (f x) * g x)
        (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := hsqrt_f_L2.integrable_mul hg
    rw [← integral_sub hint1 hint2]
    have hfac : (fun x ↦ Real.sqrt (dyadAvg R m f x) * g x - Real.sqrt (f x) * g x) =
        fun x ↦ (Real.sqrt (dyadAvg R m f x) - Real.sqrt (f x)) * g x := by
      ext x; ring
    rw [hfac]
    have hdiff_L2 : MemLp (fun x ↦ Real.sqrt (dyadAvg R m f x) - Real.sqrt (f x)) 2
        (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ))) := (hsqrt_avg_L2 m).sub hsqrt_f_L2
    have hcs := abs_integral_mul_le_sqrt_sq hdiff_L2 hg
    have hsq_le : (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ),
        (Real.sqrt (dyadAvg R m f x) - Real.sqrt (f x)) ^ 2) ≤
        ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m f x - f x| := by
      refine setIntegral_mono_on hdiff_L2.integrable_sq ((havg_L1 m).sub hf).norm
        measurableSet_Ico fun x _ ↦ ?_
      have ha := havg_nn m x
      have hb := hf_nn x
      rcases le_total (dyadAvg R m f x) (f x) with hle | hle
      · have hs : Real.sqrt (dyadAvg R m f x) ≤ Real.sqrt (f x) := Real.sqrt_le_sqrt hle
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (dyadAvg R m f x),
          Real.sqrt_nonneg (f x)]
      · have hs : Real.sqrt (f x) ≤ Real.sqrt (dyadAvg R m f x) := Real.sqrt_le_sqrt hle
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (dyadAvg R m f x),
          Real.sqrt_nonneg (f x)]
    exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_nonneg _))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ ↦ norm_nonneg _)
    (fun m ↦ by simpa only [Real.norm_eq_abs] using hbound_m m) ?_)
  have hsq_tend : Tendsto
      (fun m ↦ Real.sqrt (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), |dyadAvg R m f x - f x|))
      atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hL1
  simpa only [zero_mul] using
    hsq_tend.mul_const (Real.sqrt (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), g x ^ 2))

/-- Raw-`ℱ` predictable spatial pairing for `x ↦ √(u s ω x) * (b k : ℝ → ℝ) x * φ x` via dyadic
spatial averaging of `u s ω`. -/
theorem exists_predictable_pairing_sqrt {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ → ℝ} (R : ℕ) (hR : 0 < R)
    (hu_nn : ∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x)
    (hu_int : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ico (-(R : ℝ)) (R : ℝ)) volume)
    (hsmooth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * φ x)
    (bk : Lp ℝ 2 (volume : Measure ℝ)) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → φ x = 0) :
    ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
        G s ω = ∫ x, Real.sqrt (u s ω x) * (bk : ℝ → ℝ) x * φ x := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hu_int_Ioo : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume :=
    hu_int.mono fun _ hω ↦ hω.mono fun _ hs ↦ hs.mono_set Set.Ioo_subset_Ico_self
  have hI_step (m i : ℕ) := exists_predictable_pairing_indicator_Ioo R hu_nn hu_int_Ioo hsmooth
    (E := dyadI R m i) measurableSet_Ico
  choose Gi hGi_sp hGi_0 hGi_ae using hI_step
  let S (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ i ∈ Finset.range (2 ^ m),
      Real.sqrt (max 0 ((2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * Gi m i s ω)) *
        ∫ x in dyadI R m i, (bk : ℝ → ℝ) x * φ x
  have hS_sp (m : ℕ) : IsStronglyPredictable ℱ (S m) := by
    refine isStronglyPredictable_finsetSum (Finset.range (2 ^ m)) fun i _ ↦ ?_
    have hc_sp : IsStronglyPredictable ℱ
        (fun s ω ↦ (2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * Gi m i s ω) :=
      stronglyMeasurable_const.mul (hGi_sp m i)
    have h1 : IsStronglyPredictable ℱ
        (fun s ω ↦ Real.sqrt (max 0 ((2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * Gi m i s ω))) :=
      (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).comp_stronglyMeasurable hc_sp
    exact h1.mul stronglyMeasurable_const
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then (Filter.limsup (fun m ↦ (S m s ω : EReal)) Filter.atTop).toReal else 0
  refine ⟨G, isStronglyPredictable_Iic_indicator (isStronglyPredictable_limsup_ereal hS_sp) T,
    fun s ω hs ↦ by simp [G, not_le.mpr hs], ?_⟩
  have hGi_all : ∀ᵐ ω ∂P, ∀ m i, ∀ᵐ s ∂(timeMeasure T),
      Gi m i s ω = ∫ x, u s ω x * (dyadI R m i ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ hGi_ae m i
  have hg_L2 : MemLp (fun x ↦ (bk : ℝ → ℝ) x * φ x) 2
      (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(R : ℝ)) (b := (R : ℝ))).exists_bound_of_continuousOn
      hφ_cont.continuousOn
    have hbk : MemLp (bk : ℝ → ℝ) 2 (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ))) :=
      (Lp.memLp bk).restrict (Set.Ico (-(R : ℝ)) (R : ℝ))
    have hsm : AEStronglyMeasurable (fun x ↦ (bk : ℝ → ℝ) x * φ x)
        (volume.restrict (Set.Ico (-(R : ℝ)) (R : ℝ))) :=
      hbk.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable.restrict
    refine (hbk.const_mul (max M 0)).mono hsm
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ?_)
    have hφx : ‖φ x‖ ≤ max M 0 := (hM x (Set.Ico_subset_Icc_self hx)).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |(bk : ℝ → ℝ) x| * |φ x| ≤ |(bk : ℝ → ℝ) x| * max M 0 :=
          mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hφx) (abs_nonneg _)
      _ = ‖max M 0 * (bk : ℝ → ℝ) x‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right M 0), mul_comm]
  filter_upwards [hu_int, hGi_all] with ω hω_int hω_Gi
  have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
  have hs_Gi_all : ∀ᵐ s ∂(timeMeasure T), ∀ m i,
      Gi m i s ω = ∫ x, u s ω x * (dyadI R m i ∩ Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator 1 x :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ hω_Gi m i
  filter_upwards [hω_int, hs_Gi_all, hmem_T] with s hs_int hs_Gi hsT
  have hGi_eq (m i : ℕ) (hi : i < 2 ^ m) : Gi m i s ω = ∫ y in dyadI R m i, u s ω y := by
    have hmeas_dyad : MeasurableSet (dyadI R m i) := measurableSet_Ico
    rw [hs_Gi m i, ← integral_indicator hmeas_dyad]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -(R : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hxne
    by_cases hx : x ∈ dyadI R m i
    · have hsub := dyadI_subset_Ico R m i hR hi hx
      have hxIoo : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ) :=
        ⟨lt_of_le_of_ne hsub.1 hxne.symm, hsub.2⟩
      simp [hx, hxIoo]
    · simp [hx]
  have hS_eq (m : ℕ) : S m s ω = ∑ i ∈ Finset.range (2 ^ m),
      Real.sqrt ((2 * (R : ℝ) / (2 ^ m : ℝ))⁻¹ * ∫ y in dyadI R m i, u s ω y) *
        ∫ x in dyadI R m i, (bk : ℝ → ℝ) x * φ x := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hGi_eq m i (Finset.mem_range.mp hi), max_eq_right]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (setIntegral_nonneg measurableSet_Ico fun y _ ↦ hu_nn s hsT ω y)
  have htarget_eq : (∫ x in Set.Ico (-(R : ℝ)) (R : ℝ),
      Real.sqrt (u s ω x) * ((bk : ℝ → ℝ) x * φ x)) =
      ∫ x, Real.sqrt (u s ω x) * (bk : ℝ → ℝ) x * φ x := by
    rw [← integral_indicator measurableSet_Ico]
    congr 1; ext x
    by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
    · rw [Set.indicator_of_mem hx, mul_assoc]
    · have hx' : x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) := fun h ↦ hx (Set.Ioo_subset_Ico_self h)
      rw [Set.indicator_of_notMem hx, hφ_supp x hx', mul_zero]
  have hlim : Tendsto (fun m ↦ S m s ω) atTop
      (𝓝 (∫ x, Real.sqrt (u s ω x) * (bk : ℝ → ℝ) x * φ x)) := by
    simp_rw [hS_eq]
    rw [← htarget_eq]
    exact tendsto_sqrt_dyadAvg_mul_integral R hR (hu_nn s hsT ω) hs_int hg_L2
  simp only [G, ite_eq_left hsT]
  exact toReal_limsup_coe_eq hlim

end DyadicAveragingSqrt

end ProbabilityTheory
