module

public import PaperLib.Analysis.Fourier.FourierDimension.Basic
public import PaperLib.MeasureTheory.Integral.PeriodicCube

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Countable Stability, Hyperplane Vanishing, and Periodicity for Fourier Dimension

This module extends the basic API of `PaperLib.Analysis.Fourier.FourierDimension.Basic` with three
structural theorems:

1. **Countable stability on closed sets** (`fourierDim_inter_iUnion_of_isClosed`,
   `fourierDim_iUnion_of_isClosed` in `PaperLib.MeasureTheory.FourierDimension`): for any countable
   family of closed sets `A : ι → Set (EuclideanSpace ℝ (Fin d))` and any set `E`,
   `fourierDim (E ∩ ⋃ i, A i) = ⨆ i, fourierDim (E ∩ A i)`. The proof restricts to the Baire
   metric subspace `μ.support`, applies Baire's category theorem to locate an open ball inside some
   `A i₀`, and localizes `μ` with a smooth bump function.
2. **Coordinate-hyperplane vanishing** (`measure_hyperplane_eq_zero_of_hasFourierDecay`):
   every finite Borel measure with `HasFourierDecay μ β` for `β > 0` assigns measure zero to every
   coordinate hyperplane `{x : EuclideanSpace ℝ (Fin d) | x i = c}`. The proof pushes `μ` forward
   to `ℝ` along coordinate `i` and evaluates the Cesàro-type average of the characteristic function
   via Fubini's theorem and dominated convergence.
3. **$\mathbb{Z}^d$-periodicity invariance**
   (`fourierDim_eq_inter_unitCube_of_periodic`,
   `measFourierDim_eq_inter_unitCube_of_periodic`): if `E` is invariant under
   translations by `WithLp.toLp 2 (fun i ↦ (k i : ℝ))` for all `k : Fin d → ℤ`, then both
   `fourierDim E` and `measFourierDim E` equal the corresponding dimension of `E ∩ unitCube d`
   (reusing `MeasureTheory.unitCube` from `PaperLib.MeasureTheory.Integral.PeriodicCube`).

## Main declarations

* `fourierDim_inter_iUnion_of_isClosed`, `fourierDim_iUnion_of_isClosed`
* `measure_hyperplane_eq_zero_of_hasFourierDecay`
* `fourierDim_eq_inter_unitCube_of_periodic`, `measFourierDim_eq_inter_unitCube_of_periodic`

## References

* Pertti Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781316227619`.
* Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
* Thomas William Körner, *Hausdorff and Fourier dimension*, Studia Mathematica (2011),
  `doi:10.4064/sm206-1-3`.
* Fredrik Ekström, *Fourier dimension of random images*, Arkiv för Matematik (2016),
  `doi:10.1007/s11512-016-0237-3`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory.FourierDimension

/-! ### Countable stability on closed sets -/

section CountableStability

variable {d : ℕ}

private lemma withDensity_normalized_cutoff {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {β : ℝ} (hβ0 : 0 ≤ β) (hdec : HasFourierDecay μ β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int_pos : 0 < ∫ x, f x ∂μ) :
    let c : ℝ := ∫ x, f x ∂μ
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.withDensity (fun x ↦ ENNReal.ofReal (f x / c))
    IsProbabilityMeasure ν ∧ HasFourierDecay ν β ∧ ν.support ⊆ μ.support ∩ tsupport f := by
  intro c ν
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x / c
  have hg_smooth : ContDiff ℝ ∞ g := hf_smooth.div_const c
  have hg_supp : HasCompactSupport g :=
    hf_supp.comp_left (g := fun t : ℝ ↦ t / c) (zero_div c)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (hf_nonneg x) hf_int_pos.le
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hg_int : Integrable g μ := hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all μ hg_nonneg)]
    have h_int_eq : ∫ x, g x ∂μ = 1 := by
      simp_rw [g, div_eq_mul_inv, integral_mul_const]
      exact mul_inv_cancel₀ hf_int_pos.ne'
    rw [h_int_eq, ENNReal.ofReal_one]
  have hν_decay : HasFourierDecay ν β :=
    (hasFourierDecay_withDensity_of_contDiff_hasCompactSupport hβ0 hdec hg_smooth hg_supp
      hg_nonneg).2
  have hts : tsupport g ⊆ tsupport f :=
    tsupport_comp_subset (g := fun t : ℝ ↦ t / c) (zero_div c) f
  have hν_supp : ν.support ⊆ μ.support ∩ tsupport f :=
    (support_withDensity_ofReal_subset μ g).trans (Set.inter_subset_inter_right _ hts)
  exact ⟨hν_prob, hν_decay, hν_supp⟩

/-- **Countable stability of topological-support Fourier dimension on closed sets.**
For any countable family of closed sets `A : ι → Set (EuclideanSpace ℝ (Fin d))` and any set `E`,
`fourierDim (E ∩ ⋃ i, A i) = ⨆ i, fourierDim (E ∩ A i)`. -/
theorem fourierDim_inter_iUnion_of_isClosed {ι : Type*} [Countable ι]
    (E : Set (EuclideanSpace ℝ (Fin d))) (A : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ i, IsClosed (A i)) :
    fourierDim (E ∩ ⋃ i, A i) = ⨆ i, fourierDim (E ∩ A i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h_empty : (⋃ i, A i) = ∅ := Set.iUnion_of_empty A
    rw [h_empty, Set.inter_empty, fourierDim_empty, iSup_of_empty', Real.sSup_empty]
  have hge : ⨆ i, fourierDim (E ∩ A i) ≤ fourierDim (E ∩ ⋃ i, A i) :=
    ciSup_le fun i ↦ fourierDim_mono (Set.inter_subset_inter_right E (Set.subset_iUnion A i))
  refine le_antisymm ?_ hge
  have hsup_nonneg : 0 ≤ ⨆ i, fourierDim (E ∩ A i) :=
    le_trans (fourierDim_nonneg _)
      (le_ciSup ⟨(d : ℝ), Set.forall_mem_range.mpr fun _ ↦ fourierDim_le_dim _⟩ hι.some)
  refine fourierDim_le_of_forall hsup_nonneg
    fun β hβ0 hβd ⟨μ, hμ, hsupp, hdec⟩ ↦ ?_
  have hne_supp : μ.support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have : Nonempty μ.support := hne_supp.to_subtype
  have : CompleteSpace μ.support := Measure.isClosed_support.completeSpace_coe
  have : BaireSpace μ.support := BaireSpace.of_completelyPseudoMetrizable
  let F : ι → Set μ.support :=
    fun i ↦ (Subtype.val : μ.support → EuclideanSpace ℝ (Fin d)) ⁻¹' A i
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦ (hA i).preimage continuous_subtype_val
  have hF_cover : ⋃ i, F i = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, F]
    have hx' := (hsupp hx).2
    simpa only [Set.mem_iUnion] using hx'
  obtain ⟨i₀, ⟨⟨x₀, hx₀_supp⟩, hx₀_int⟩⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  have hmem_nhds : F i₀ ∈ 𝓝 (⟨x₀, hx₀_supp⟩ : μ.support) := mem_interior_iff_mem_nhds.mp hx₀_int
  rw [Metric.mem_nhds_iff] at hmem_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hmem_nhds
  let b : ContDiffBump x₀ := ⟨r / 3, 2 * r / 3, by linarith, by linarith⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := b
  have hf_smooth : ContDiff ℝ ∞ f := b.contDiff
  have hf_supp : HasCompactSupport f := b.hasCompactSupport
  have hf_nonneg : ∀ x, 0 ≤ f x := fun _ ↦ b.nonneg
  have hf_int_pos : 0 < ∫ x, f x ∂μ := by
    have hf_int : Integrable f μ := hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp
    rw [integral_pos_iff_support_of_nonneg hf_nonneg hf_int]
    have hball_pos : 0 < μ (Metric.ball x₀ (r / 3)) :=
      (Measure.mem_support_iff_forall x₀).mp hx₀_supp _ (Metric.ball_mem_nhds x₀ (by linarith))
    refine hball_pos.trans_le (measure_mono fun y hy ↦ ?_)
    have hy1 : f y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [Function.mem_support, hy1]
  obtain ⟨hν_prob, hν_decay, hν_supp_raw⟩ :=
    withDensity_normalized_cutoff hβ0 hdec hf_smooth hf_supp hf_nonneg hf_int_pos
  have hν_supp :
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x / ∫ y, f y ∂μ))).support ⊆ E ∩ A i₀ := by
    refine hν_supp_raw.trans ?_
    rintro y ⟨hy_supp, hy_tsupp⟩
    refine ⟨(hsupp hy_supp).1, ?_⟩
    rw [b.tsupport_eq] at hy_tsupp
    have hy_dist : dist (⟨y, hy_supp⟩ : μ.support) ⟨x₀, hx₀_supp⟩ < r := by
      change dist y x₀ < r
      have hle : dist y x₀ ≤ 2 * r / 3 := Metric.mem_closedBall.mp hy_tsupp
      linarith
    exact hr_sub hy_dist
  refine (le_fourierDim_of_exists_measure hβ0 hβd ⟨_, hν_prob, hν_supp, hν_decay⟩).trans ?_
  exact le_ciSup (f := fun i ↦ fourierDim (E ∩ A i))
    ⟨(d : ℝ), Set.forall_mem_range.mpr fun _ ↦ fourierDim_le_dim _⟩ i₀

/-- Countable union of closed sets has topological-support Fourier dimension equal to the supremum
of the individual Fourier dimensions. -/
theorem fourierDim_iUnion_of_isClosed {ι : Type*} [Countable ι]
    (A : ι → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, IsClosed (A i)) :
    fourierDim (⋃ i, A i) = ⨆ i, fourierDim (A i) := by
  simpa using fourierDim_inter_iUnion_of_isClosed Set.univ A hA

end CountableStability

/-! ### Coordinate-hyperplane vanishing for decaying measures -/

section HyperplaneVanishing

variable {d : ℕ}

/-- Every finite Borel measure on `EuclideanSpace ℝ (Fin d)` with polynomial Fourier decay of order
`β > 0` assigns measure zero to every coordinate hyperplane `{x | x i = c}`. -/
theorem measure_hyperplane_eq_zero_of_hasFourierDecay
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) (hμ : HasFourierDecay μ β) (i : Fin d) (c : ℝ) :
    μ {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let ν : Measure ℝ := μ.map proj
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ proj
  have hproj_eq : ∀ x : EuclideanSpace ℝ (Fin d), proj x = x i := fun _ ↦ rfl
  have hchar : ∀ t : ℝ, charFun ν t =
      fourierMeasure μ ((-(2 * Real.pi)⁻¹ * t) • EuclideanSpace.single i (1 : ℝ)) := by
    intro t
    rw [charFun_apply_real, integral_map proj.continuous.aemeasurable (by fun_prop),
      fourierMeasure_def]
    congr 1; ext x
    rw [expChar_def, hproj_eq, inner_smul_left, EuclideanSpace.inner_single_left]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [starRingEnd_apply, star_trivial]
    push_cast
    field_simp [hpi]
  obtain ⟨C, hC⟩ := hμ
  have htend_char : Tendsto (fun t : ℝ ↦ ‖charFun ν t‖) atTop (𝓝 0) := by
    have he_ne : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h0
      simp at this
    have he_norm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖charFun ν t‖ ≤ max C 0 * (2 * Real.pi) ^ (β / 2) * t ^ (-β / 2) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hξ_ne : ((-(2 * Real.pi)⁻¹ * t) • EuclideanSpace.single i (1 : ℝ)) ≠ 0 :=
        smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by positivity))) ht.ne') he_ne
      have h1 := hC _ hξ_ne
      rw [← hchar t] at h1
      have hnorm : ‖(-(2 * Real.pi)⁻¹ * t) • EuclideanSpace.single i (1 : ℝ)‖ =
          t / (2 * Real.pi) := by
        rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (inv_pos.mpr (by positivity)), abs_of_pos ht, inv_mul_eq_div]
      rw [hnorm] at h1
      have hpow : (t / (2 * Real.pi)) ^ (-β / 2) = (2 * Real.pi) ^ (β / 2) * t ^ (-β / 2) := by
        rw [Real.div_rpow ht.le (by positivity), div_eq_mul_inv,
          show -β / 2 = -(β / 2) by ring, Real.rpow_neg ht.le, Real.rpow_neg (by positivity)]
        have hinv : ((2 * Real.pi) ^ (β / 2))⁻¹⁻¹ = (2 * Real.pi) ^ (β / 2) := inv_inv _
        rw [hinv, mul_comm]
      rw [hpow] at h1
      refine h1.trans ?_
      have hC_le : C ≤ max C 0 := le_max_left C 0
      have hpow_nonneg : 0 ≤ (2 * Real.pi) ^ (β / 2) * t ^ (-β / 2) := by positivity
      calc C * ((2 * Real.pi) ^ (β / 2) * t ^ (-β / 2))
          ≤ max C 0 * ((2 * Real.pi) ^ (β / 2) * t ^ (-β / 2)) :=
            mul_le_mul_of_nonneg_right hC_le hpow_nonneg
        _ = max C 0 * (2 * Real.pi) ^ (β / 2) * t ^ (-β / 2) := by ring
    have htend_rpow : Tendsto (fun t : ℝ ↦ max C 0 * (2 * Real.pi) ^ (β / 2) * t ^ (-β / 2))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (-(β / 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < β / 2)
      have h1 : (fun t : ℝ ↦ max C 0 * (2 * Real.pi) ^ (β / 2) * t ^ (-β / 2)) =
          fun t : ℝ ↦ max C 0 * (2 * Real.pi) ^ (β / 2) * t ^ (-(β / 2)) := by
        ext t; congr 2; ring
      rw [h1]
      simpa using h0.const_mul (max C 0 * (2 * Real.pi) ^ (β / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rpow
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  have havg_eq : ∀ T : ℝ, 0 < T →
      ((2 * T)⁻¹ : ℂ) * ∫ t in (-T)..T, Complex.exp (-(t * c * Complex.I)) * charFun ν t =
        ∫ y, (Real.sinc (T * (y - c)) : ℂ) ∂ν := fun T hT ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (-T) T)) := by
      rw [Set.uIoc_of_le (by linarith)]
      exact Real.isFiniteMeasure_restrict_Ioc (-T) T
    have h_int : Integrable (Function.uncurry fun (t y : ℝ) ↦
        Complex.exp ((t * (y - c)) * Complex.I))
        ((volume.restrict (Set.uIoc (-T) T)).prod ν) := by
      rw [← integrable_norm_iff (by fun_prop)]
      have h1 : (fun p : ℝ × ℝ ↦ ‖Function.uncurry
          (fun t y : ℝ ↦ Complex.exp ((t * (y - c)) * Complex.I)) p‖) = fun _ ↦ 1 := by
        ext p
        rw [Function.uncurry_apply_pair, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
          Complex.norm_exp_ofReal_mul_I]
      rw [h1]
      exact integrable_const 1
    have hswap : ∫ t in (-T)..T, Complex.exp (-(t * c * Complex.I)) * charFun ν t =
        ∫ y, ∫ t in (-T)..T, Complex.exp ((t * (y - c)) * Complex.I) ∂volume ∂ν := by
      have hrew : ∀ t : ℝ, Complex.exp (-(t * c * Complex.I)) * charFun ν t =
          ∫ y, Complex.exp ((t * (y - c)) * Complex.I) ∂ν := fun t ↦ by
        rw [charFun_apply_real, ← integral_const_mul]
        congr 1; ext y
        rw [← Complex.exp_add]
        congr 1
        ring
      simp_rw [hrew]
      exact intervalIntegral_integral_swap h_int
    rw [hswap]
    have hinner : ∀ y : ℝ,
        ∫ t in (-T)..T, Complex.exp ((t * (y - c)) * Complex.I) =
          (2 * (T : ℂ)) * (Real.sinc (T * (y - c)) : ℂ) := fun y ↦ by
      by_cases hy : y = c
      · simp [hy, two_mul]
      · have hyc : y - c ≠ 0 := sub_ne_zero.mpr hy
        have hsub : ∫ t in (-T)..T, Complex.exp ((t * (y - c)) * Complex.I) =
            ((y - c)⁻¹ : ℂ) *
              ∫ x in (-((y - c) * T))..((y - c) * T), Complex.exp (x * Complex.I) := by
          have h := intervalIntegral.integral_deriv_smul_comp (E := ℂ) (a := -T) (b := T)
            (f := fun t ↦ (y - c) * t) (f' := fun _ ↦ y - c)
            (g := fun x ↦ Complex.exp (x * Complex.I))
            (fun x _ ↦ by simpa [mul_comm (y - c)] using hasDerivAt_mul_const (y - c))
            (by fun_prop) (by fun_prop)
          simp only [Function.comp_apply, Complex.ofReal_mul, Complex.real_smul,
            intervalIntegral.integral_const_mul, mul_neg] at h
          rw [← h, ← mul_assoc]
          norm_cast
          simp [mul_comm _ (y - c), mul_inv_cancel₀ hyc]
        rw [hsub, integral_exp_mul_I_eq_sinc]
        push_cast
        have hyc' : ((y : ℂ) - c) ≠ 0 := by
          rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hyc
        rw [mul_comm (y - c) T]
        calc ((y : ℂ) - c)⁻¹ * (2 * (((y : ℂ) - c) * (T : ℂ)) * (Real.sinc (T * (y - c)) : ℂ))
            = (((y : ℂ) - c)⁻¹ * ((y : ℂ) - c)) *
                (2 * (T : ℂ) * (Real.sinc (T * (y - c)) : ℂ)) := by
              ring
          _ = 2 * (T : ℂ) * (Real.sinc (T * (y - c)) : ℂ) := by
              rw [inv_mul_cancel₀ hyc', one_mul]
    simp_rw [hinner, integral_const_mul]
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hT'), one_mul]
  have htend_rhs : Tendsto (fun n : ℕ ↦ ∫ y, (Real.sinc ((n + 1 : ℝ) * (y - c)) : ℂ) ∂ν)
      atTop (𝓝 ((ν.real {c} : ℝ) : ℂ)) := by
    have hlim_pt : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ (Real.sinc ((n + 1 : ℝ) * (y - c)) : ℂ))
        atTop (𝓝 (if y = c then (1 : ℂ) else 0)) := fun y ↦ by
      by_cases hy : y = c
      · simp [hy]
      · have hyc : y - c ≠ 0 := sub_ne_zero.mpr hy
        simp only [hy, ↓reduceIte]
        have h_real : Tendsto (fun n : ℕ ↦ Real.sinc ((n + 1 : ℝ) * (y - c))) atTop (𝓝 0) := by
          have hbound : ∀ n : ℕ, |Real.sinc ((n + 1 : ℝ) * (y - c))| ≤
              ((n + 1 : ℝ) * |y - c|)⁻¹ := fun n ↦ by
            have hne : (n + 1 : ℝ) * (y - c) ≠ 0 := mul_ne_zero (by positivity) hyc
            rw [Real.sinc_of_ne_zero hne, abs_div, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_eq_mul_inv]
            exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
          have htend0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * |y - c|)⁻¹) atTop (𝓝 0) := by
            have hmul : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * |y - c|) atTop atTop :=
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
                (abs_pos.mpr hyc)
            exact tendsto_inv_atTop_zero.comp hmul
          exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
            squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend0
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h_real
    have h_dct : Tendsto (fun n : ℕ ↦ ∫ y, (Real.sinc ((n + 1 : ℝ) * (y - c)) : ℂ) ∂ν)
        atTop (𝓝 (∫ y, (if y = c then (1 : ℂ) else 0) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all ν fun y ↦ by
          simpa using Real.abs_sinc_le_one ((n + 1 : ℝ) * (y - c)))
        (ae_of_all ν hlim_pt)
    have h_int_ind : ∫ y, (if y = c then (1 : ℂ) else 0) ∂ν = (ν.real {c} : ℝ) := by
      have hind : (fun y : ℝ ↦ if y = c then (1 : ℂ) else 0) =
          ({c} : Set ℝ).indicator (fun _ ↦ (1 : ℂ)) := by
        ext y; by_cases hy : y = c <;> simp [hy]
      rw [hind, integral_indicator (measurableSet_singleton c), setIntegral_const,
        Complex.real_smul, mul_one]
    rwa [h_int_ind] at h_dct
  have htend_lhs : Tendsto (fun n : ℕ ↦
      ((2 * (n + 1 : ℝ))⁻¹ : ℂ) *
        ∫ t in (-(n + 1 : ℝ))..(n + 1 : ℝ), Complex.exp (-(t * c * Complex.I)) * charFun ν t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_norm_le : ∀ n : ℕ,
        ‖((2 * (n + 1 : ℝ))⁻¹ : ℂ) *
          ∫ t in (-(n + 1 : ℝ))..(n + 1 : ℝ),
            Complex.exp (-(t * c * Complex.I)) * charFun ν t‖ ≤
        (2 * (n + 1 : ℝ))⁻¹ *
          ((∫ t in (-(n + 1 : ℝ))..0, ‖charFun ν t‖) +
           (∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖)) := fun n ↦ by
      rw [norm_mul, norm_inv]
      have hnorm2n : ‖(2 * ((n : ℂ) + 1))‖ = 2 * (n + 1 : ℝ) := by
        have hcoe : (2 * ((n : ℂ) + 1)) = ((2 * (n + 1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcoe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcoe2 : (2 * ((n : ℂ) + 1)) = 2 * ↑(n + 1 : ℝ) := by push_cast; ring
      rw [← hcoe2, hnorm2n]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint_norm1 : IntervalIntegrable (fun t ↦ ‖charFun ν t‖) volume (-(n + 1 : ℝ)) 0 :=
        (continuous_charFun (μ := ν)).norm.intervalIntegrable _ _
      have hint_norm2 : IntervalIntegrable (fun t ↦ ‖charFun ν t‖) volume 0 (n + 1 : ℝ) :=
        (continuous_charFun (μ := ν)).norm.intervalIntegrable _ _
      have h1 : ‖∫ t in (-(n + 1 : ℝ))..(n + 1 : ℝ),
            Complex.exp (-(t * c * Complex.I)) * charFun ν t‖ ≤
          ∫ t in (-(n + 1 : ℝ))..(n + 1 : ℝ),
            ‖Complex.exp (-(t * c * Complex.I)) * charFun ν t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have h2 : (fun t : ℝ ↦ ‖Complex.exp (-(t * c * Complex.I)) * charFun ν t‖) =
          fun t ↦ ‖charFun ν t‖ := by
        ext t
        rw [norm_mul]
        have hexp : ‖Complex.exp (-(t * c * Complex.I))‖ = 1 := by
          rw [show -(t * c * Complex.I) = ((-(t * c) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
      rw [h2] at h1
      exact h1.trans_eq
        (intervalIntegral.integral_add_adjacent_intervals hint_norm1 hint_norm2).symm
    have h_cesaro_pos : Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_char (ε / 2) (half_pos hε)
      set M₀ : ℝ := max M 1
      have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hM_bound : ∀ t : ℝ, M₀ ≤ t → ‖charFun ν t‖ ≤ ε / 2 := fun t ht ↦ by
        have h := hM t (le_trans (le_max_left M 1) ht)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
        exact h.le
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M₀ * (ν.real Set.univ + 1)) / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _))]
      have hn_ge : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hN_pos : 2 * (M₀ * (ν.real Set.univ + 1)) / ε < (n + 1 : ℝ) :=
        lt_of_lt_of_le hN (by linarith)
      have hmul_lt : 2 * (M₀ * (ν.real Set.univ + 1)) < (n + 1 : ℝ) * ε :=
        (div_lt_iff₀ hε).mp hN_pos
      have hlt1 : (n + 1 : ℝ)⁻¹ * (M₀ * ν.real Set.univ) < ε / 2 := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
      rcases le_or_gt (n + 1 : ℝ) M₀ with hle | hgt
      · have hint_val : ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖ ≤
            (n + 1 : ℝ) * ν.real Set.univ := by
          have h := intervalIntegral.integral_mono_on (by positivity)
            ((continuous_charFun (μ := ν)).norm.intervalIntegrable 0 (n + 1 : ℝ))
            (intervalIntegrable_const (μ := volume) (c := ν.real Set.univ))
            fun t _ ↦ norm_charFun_le _
          simpa using h
        have h_est : (n + 1 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖ ≤
            (n + 1 : ℝ)⁻¹ * (M₀ * ν.real Set.univ) := by
          refine mul_le_mul_of_nonneg_left (hint_val.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hle measureReal_nonneg
        linarith
      · have hint1 : ∫ t in (0 : ℝ)..M₀, ‖charFun ν t‖ ≤ M₀ * ν.real Set.univ := by
          have h := intervalIntegral.integral_mono_on hM₀_pos.le
            ((continuous_charFun (μ := ν)).norm.intervalIntegrable _ _)
            (intervalIntegrable_const (μ := volume)) fun t _ ↦ norm_charFun_le _
          simpa using h
        have hint2 : ∫ t in M₀..(n + 1 : ℝ), ‖charFun ν t‖ ≤ ((n + 1 : ℝ) - M₀) * (ε / 2) := by
          have h := intervalIntegral.integral_mono_on hgt.le
            ((continuous_charFun (μ := ν)).norm.intervalIntegrable _ _)
            (intervalIntegrable_const (μ := volume) (c := ε / 2)) fun t ht ↦ hM_bound t ht.1
          simpa [mul_div_assoc] using h
        have hsplit : ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖ =
            (∫ t in (0 : ℝ)..M₀, ‖charFun ν t‖) + ∫ t in M₀..(n + 1 : ℝ), ‖charFun ν t‖ :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((continuous_charFun (μ := ν)).norm.intervalIntegrable _ _)
            ((continuous_charFun (μ := ν)).norm.intervalIntegrable _ _)).symm
        have h2 : (n + 1 : ℝ)⁻¹ * (((n + 1 : ℝ) - M₀) * (ε / 2)) ≤ ε / 2 := by
          rw [inv_mul_le_iff₀ (by positivity)]
          nlinarith
        calc (n + 1 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖
            ≤ (n + 1 : ℝ)⁻¹ * (M₀ * ν.real Set.univ + ((n + 1 : ℝ) - M₀) * (ε / 2)) := by
              rw [hsplit]
              exact mul_le_mul_of_nonneg_left (add_le_add hint1 hint2) (by positivity)
          _ = (n + 1 : ℝ)⁻¹ * (M₀ * ν.real Set.univ) +
                (n + 1 : ℝ)⁻¹ * (((n + 1 : ℝ) - M₀) * (ε / 2)) := mul_add _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hlt1 h2
          _ = ε := add_halves ε
    have h_cesaro_neg : Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ)⁻¹ * ∫ t in (-(n + 1 : ℝ))..0, ‖charFun ν t‖) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ t in (-(n + 1 : ℝ))..0, ‖charFun ν t‖ =
          ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖ := fun n ↦ by
        have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (n + 1 : ℝ))
          (fun t ↦ ‖charFun ν t‖)
        simpa [charFun_neg] using h.symm
      simpa only [heq] using h_cesaro_pos
    have h_sum_lim : Tendsto (fun n : ℕ ↦
        (2 * (n + 1 : ℝ))⁻¹ *
          ((∫ t in (-(n + 1 : ℝ))..0, ‖charFun ν t‖) +
           (∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖))) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦ (2 * (n + 1 : ℝ))⁻¹ *
          ((∫ t in (-(n + 1 : ℝ))..0, ‖charFun ν t‖) +
           (∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖))) =
          fun n : ℕ ↦ (2 : ℝ)⁻¹ * (((n + 1 : ℝ)⁻¹ * ∫ t in (-(n + 1 : ℝ))..0, ‖charFun ν t‖) +
            ((n + 1 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n + 1 : ℝ), ‖charFun ν t‖)) := by
        ext n
        rw [mul_inv_rev, mul_comm ((n + 1 : ℝ)⁻¹) (2 : ℝ)⁻¹]
        ring
      rw [hrew]
      have hadd := h_cesaro_neg.add h_cesaro_pos
      rw [add_zero] at hadd
      have hmul := hadd.const_mul (2 : ℝ)⁻¹
      rwa [mul_zero] at hmul
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h_norm_le h_sum_lim
  have heq_seq : (fun n : ℕ ↦
      ((2 * (n + 1 : ℝ))⁻¹ : ℂ) *
        ∫ t in (-(n + 1 : ℝ))..(n + 1 : ℝ), Complex.exp (-(t * c * Complex.I)) * charFun ν t) =
      fun n : ℕ ↦ ∫ y, (Real.sinc ((n + 1 : ℝ) * (y - c)) : ℂ) ∂ν := by
    ext n
    simpa [Complex.ofReal_inv, Complex.ofReal_mul] using havg_eq (n + 1 : ℝ) (by positivity)
  rw [heq_seq] at htend_lhs
  have hzero_c : ((ν.real {c} : ℝ) : ℂ) = 0 := tendsto_nhds_unique htend_rhs htend_lhs
  have hzero_r : ν.real {c} = 0 := Complex.ofReal_eq_zero.mp hzero_c
  have hzero_enn : ν {c} = 0 := by
    have hlt : ν {c} ≠ ⊤ := (measure_lt_top ν {c}).ne
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hlt] using hzero_r
  have hpre : proj ⁻¹' {c} = {x : EuclideanSpace ℝ (Fin d) | x i = c} := by
    ext x; simp [hproj_eq]
  rw [← hpre, ← Measure.map_apply proj.continuous.measurable (measurableSet_singleton c)]
  exact hzero_enn

end HyperplaneVanishing

/-! ### $\mathbb{Z}^d$-periodicity invariance -/

section Periodicity

variable {d : ℕ}

private def intVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (k i : ℝ))

private lemma intVec_apply (k : Fin d → ℤ) (i : Fin d) : intVec k i = (k i : ℝ) := rfl

private lemma isClosed_shiftedCube (k : Fin d → ℤ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i + (k i : ℝ) ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i + (k i : ℝ) ∈ Set.Icc (0 : ℝ) 1} =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i + (k i : ℝ)) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage ((EuclideanSpace.proj i).continuous.add continuous_const)

/-- For a $\mathbb{Z}^d$-periodic set `E`, the topological-support Fourier dimension equals the
topological-support Fourier dimension of `E ∩ unitCube d`. -/
theorem fourierDim_eq_inter_unitCube_of_periodic {E : Set (EuclideanSpace ℝ (Fin d))}
    (hper : ∀ (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ E ↔ x - WithLp.toLp 2 (fun i ↦ (k i : ℝ)) ∈ E) :
    fourierDim E = fourierDim (E ∩ unitCube d) := by
  let A : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ {x | ∀ i, x i + (k i : ℝ) ∈ Set.Icc (0 : ℝ) 1}
  have hcover : ⋃ k : Fin d → ℤ, A k = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A]
    refine ⟨fun i ↦ -⌊x i⌋, fun i ↦ ?_⟩
    simp only [Int.cast_neg, ← sub_eq_add_neg, Set.mem_Icc]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  have hE_eq : E = E ∩ ⋃ k : Fin d → ℤ, A k := by rw [hcover, Set.inter_univ]
  have hpiece : ∀ k : Fin d → ℤ, fourierDim (E ∩ A k) = fourierDim (E ∩ unitCube d) := fun k ↦ by
    have himg : (· + intVec k) '' (E ∩ A k) = E ∩ unitCube d := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, unitCube_def]
      constructor
      · rintro ⟨x, ⟨hxE, hxA⟩, rfl⟩
        refine ⟨?_, fun i ↦ ?_⟩
        · have hx' := (hper (-k) x).mp hxE
          have heq : x - WithLp.toLp 2 (fun i ↦ ((-k) i : ℝ)) = x + intVec k := by
            ext i; simp [intVec_apply, sub_eq_add_neg]
          rwa [heq] at hx'
        · simpa [intVec_apply] using hxA i
      · rintro ⟨hyE, hyC⟩
        refine ⟨y - intVec k, ⟨(hper k y).mp hyE, fun i ↦ ?_⟩, sub_add_cancel y _⟩
        have hy' := hyC i
        simpa [intVec_apply, sub_add_cancel] using hy'
    rw [← himg, fourierDim_image_add_const]
  conv_lhs => rw [hE_eq]
  rw [fourierDim_inter_iUnion_of_isClosed E A isClosed_shiftedCube]
  simp_rw [hpiece]
  exact ciSup_const

private lemma isCompact_closedBox (k : Fin d → ℤ) {ε : ℝ} :
    IsCompact {x : EuclideanSpace ℝ (Fin d) |
      ∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε)} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) |
      ∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε)} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) |
        ∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε)} =
        ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  let R : ℝ := ∑ i : Fin d, (|(k i : ℝ) + ε| + |(k i : ℝ) + 1 - ε|)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    hclosed fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcoord : ∀ i : Fin d, |x i| ≤ |(k i : ℝ) + ε| + |(k i : ℝ) + 1 - ε| := fun i ↦ by
    have hxi := hx i
    rcases abs_cases (x i) with ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩
    · have h1 : x i ≤ |(k i : ℝ) + 1 - ε| := hxi.2.trans (le_abs_self _)
      linarith [abs_nonneg ((k i : ℝ) + ε)]
    · have h1 : -x i ≤ |(k i : ℝ) + ε| := by
        linarith [hxi.1, neg_le_abs ((k i : ℝ) + ε)]
      linarith [abs_nonneg ((k i : ℝ) + 1 - ε)]
  have h1 : ∑ i : Fin d, ‖x i‖ ^ 2 ≤
      ∑ i : Fin d, (|(k i : ℝ) + ε| + |(k i : ℝ) + 1 - ε|) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
    have hle : |x i| ≤ |(k i : ℝ) + ε| + |(k i : ℝ) + 1 - ε| := hcoord i
    have hlo : -(|(k i : ℝ) + ε| + |(k i : ℝ) + 1 - ε|) ≤ |x i| := by
      linarith [abs_nonneg (x i), abs_nonneg ((k i : ℝ) + ε), abs_nonneg ((k i : ℝ) + 1 - ε)]
    exact sq_le_sq' hlo hle
  exact h1.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity)

private lemma exists_product_bump_on_openCube (k : Fin d → ℤ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, (∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε)) → f x = 1) ∧
      tsupport f ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (k i : ℝ) (k i + 1)} := by
  let b : Fin d → ContDiffBump (0 : ℝ) := fun _ ↦
    ⟨1 / 2 - ε, 1 / 2 - ε / 2, by linarith, by linarith⟩
  let φ : Fin d → ℝ → ℝ := fun i t ↦ b i (t - ((k i : ℝ) + 1 / 2))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ i : Fin d, φ i (x i)
  have hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i) := fun i ↦
    (b i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_prod fun i _ ↦ (hφ_smooth i).comp (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff
  have hφ_nonneg : ∀ i t, 0 ≤ φ i t := fun i t ↦ (b i).nonneg
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ Finset.prod_nonneg fun i _ ↦ hφ_nonneg i (x i)
  have hφ_one : ∀ i t, t ∈ Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε) → φ i t = 1 :=
    fun i t ht ↦ by
      apply (b i).one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      have h1 : -(1 / 2 - ε) ≤ t - ((k i : ℝ) + 1 / 2) := by linarith [ht.1]
      have h2 : t - ((k i : ℝ) + 1 / 2) ≤ 1 / 2 - ε := by linarith [ht.2]
      exact ⟨h1, h2⟩
  have hf_one : ∀ x, (∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε) ((k i : ℝ) + 1 - ε)) → f x = 1 :=
    fun x hx ↦ Finset.prod_eq_one fun i _ ↦ hφ_one i (x i) (hx i)
  have hφ_zero : ∀ i t, t ∉ Set.Icc ((k i : ℝ) + ε / 2) ((k i : ℝ) + 1 - ε / 2) → φ i t = 0 :=
    fun i t ht ↦ by
      apply (b i).zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · have h1 : 1 / 2 - ε / 2 ≤ -(t - ((k i : ℝ) + 1 / 2)) := by linarith
        exact h1.trans (neg_le_abs _)
      · have h1 : 1 / 2 - ε / 2 ≤ t - ((k i : ℝ) + 1 / 2) := by linarith
        exact h1.trans (le_abs_self _)
  have htsupp_sub : tsupport f ⊆ {x : EuclideanSpace ℝ (Fin d) |
      ∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε / 2) ((k i : ℝ) + 1 - ε / 2)} := by
    refine closure_minimal ?_ ?_
    · intro x hx i
      by_contra hnot
      have h0 : φ i (x i) = 0 := hφ_zero i (x i) hnot
      have hfx0 : f x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      exact hx hfx0
    · have heq : {x : EuclideanSpace ℝ (Fin d) |
          ∀ i, x i ∈ Set.Icc ((k i : ℝ) + ε / 2) ((k i : ℝ) + 1 - ε / 2)} =
          ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹'
            Set.Icc ((k i : ℝ) + ε / 2) ((k i : ℝ) + 1 - ε / 2) := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hf_supp : HasCompactSupport f :=
    IsCompact.of_isClosed_subset
      (isCompact_closedBox k (ε := ε / 2)) (isClosed_tsupport f) htsupp_sub
  have htsupp_open : tsupport f ⊆ {x : EuclideanSpace ℝ (Fin d) |
      ∀ i, x i ∈ Set.Ioo (k i : ℝ) (k i + 1)} := by
    intro x hx i
    have hx' := htsupp_sub hx i
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  exact ⟨f, hf_smooth, hf_supp, hf_nonneg, hf_one, htsupp_open⟩

/-- For a $\mathbb{Z}^d$-periodic set `E`, the measure-theoretic Fourier dimension equals the
measure-theoretic Fourier dimension of `E ∩ unitCube d`. -/
theorem measFourierDim_eq_inter_unitCube_of_periodic {E : Set (EuclideanSpace ℝ (Fin d))}
    (hper : ∀ (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ E ↔ x - WithLp.toLp 2 (fun i ↦ (k i : ℝ)) ∈ E) :
    measFourierDim E = measFourierDim (E ∩ unitCube d) := by
  refine le_antisymm ?_ (measFourierDim_mono Set.inter_subset_left)
  refine measFourierDim_le_of_forall (measFourierDim_nonneg _)
    fun β hβ0 hβd ⟨μ, hμ, hcompl, hdec⟩ ↦ ?_
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact measFourierDim_nonneg _
  let H : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ (i : Fin d) (m : ℤ), {x : EuclideanSpace ℝ (Fin d) | x i = (m : ℝ)}
  have hH_zero : μ H = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun m ↦
      measure_hyperplane_eq_zero_of_hasFourierDecay hβ_pos hdec i m
  let U : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ {x | ∀ i, x i ∈ Set.Ioo (k i : ℝ) (k i + 1)}
  have hcover_union : Hᶜ ⊆ ⋃ k : Fin d → ℤ, U k := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, H] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, U]
    refine ⟨fun i ↦ ⌊x i⌋, fun i ↦ ?_⟩
    have hne : x i ≠ (⌊x i⌋ : ℝ) := hx i ⌊x i⌋
    exact ⟨lt_of_le_of_ne (Int.floor_le (x i)) hne.symm, Int.lt_floor_add_one (x i)⟩
  have hU_union_one : μ (⋃ k : Fin d → ℤ, U k) = 1 := by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq hμ.measure_univ) ?_
    have hHc : μ Hᶜ = 1 := by
      have hH_meas : MeasurableSet H :=
        MeasurableSet.iUnion fun (i : Fin d) ↦ MeasurableSet.iUnion fun (m : ℤ) ↦
          (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).measurableSet
      have hsum := measure_add_measure_compl (μ := μ) hH_meas
      rwa [hH_zero, zero_add, hμ.measure_univ] at hsum
    exact hHc.symm.trans_le (measure_mono hcover_union)
  have hexists_k : ∃ k : Fin d → ℤ, 0 < μ (U k) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k, μ (U k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hnone k)
    have hzero_union : μ (⋃ k : Fin d → ℤ, U k) = 0 := measure_iUnion_null hzero
    rw [hU_union_one] at hzero_union
    exact one_ne_zero hzero_union
  obtain ⟨k₀, hk₀_pos⟩ := hexists_k
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {x | ∀ i, x i ∈ Set.Icc ((k₀ i : ℝ) + 1 / (n + 3 : ℝ)) ((k₀ i : ℝ) + 1 - 1 / (n + 3 : ℝ))}
  have hK_union : ⋃ n : ℕ, K n = U k₀ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo, K, U]
    constructor
    · rintro ⟨n, hn⟩ i
      have hpos : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
      exact ⟨by linarith [(hn i).1], by linarith [(hn i).2]⟩
    · intro hx
      have hfin : (Finset.univ : Finset (Fin d)).Nonempty ∨ IsEmpty (Fin d) := by
        rcases isEmpty_or_nonempty (Fin d) with h | h
        · exact Or.inr h
        · exact Or.inl Finset.univ_nonempty
      rcases hfin with hne | hempty
      · let δ : ℝ := Finset.univ.inf' hne fun i ↦ min (x i - (k₀ i : ℝ)) ((k₀ i : ℝ) + 1 - x i)
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_inf'_iff]
          intro i _
          exact lt_min (by linarith [(hx i).1]) (by linarith [(hx i).2])
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
        refine ⟨n, fun i ↦ ?_⟩
        have h1 : 1 / ((n : ℝ) + 3) < δ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
        have h2 : δ ≤ min (x i - (k₀ i : ℝ)) ((k₀ i : ℝ) + 1 - x i) :=
          Finset.inf'_le _ (Finset.mem_univ i)
        exact ⟨by linarith [h1, h2, min_le_left (x i - (k₀ i : ℝ)) ((k₀ i : ℝ) + 1 - x i)],
          by linarith [h1, h2, min_le_right (x i - (k₀ i : ℝ)) ((k₀ i : ℝ) + 1 - x i)]⟩
      · exact ⟨0, fun i ↦ (hempty.false i).elim⟩
  have hexists_n : ∃ n : ℕ, 0 < μ (K n) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ n, μ (K n) = 0 := fun n ↦ nonpos_iff_eq_zero.mp (hnone n)
    have hzero_union : μ (U k₀) = 0 := by rw [← hK_union]; exact measure_iUnion_null hzero
    exact hk₀_pos.ne' hzero_union
  obtain ⟨n₀, hn₀_pos⟩ := hexists_n
  let ε : ℝ := 1 / (n₀ + 3 : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  obtain ⟨f, hf_smooth, hf_supp, hf_nonneg, hf_one, htsupp_sub⟩ :=
    exists_product_bump_on_openCube k₀ hε0 hε1
  have hf_int_pos : 0 < ∫ x, f x ∂μ := by
    have hf_int : Integrable f μ := hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp
    rw [integral_pos_iff_support_of_nonneg hf_nonneg hf_int]
    refine hn₀_pos.trans_le (measure_mono fun x hx ↦ ?_)
    simp [Function.mem_support, hf_one x hx]
  obtain ⟨hν_prob, hν_decay, hν_supp_raw⟩ :=
    withDensity_normalized_cutoff hβ0 hdec hf_smooth hf_supp hf_nonneg hf_int_pos
  let c : ℝ := ∫ x, f x ∂μ
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x / c
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hν_supp_U : ν.support ⊆ U k₀ :=
    hν_supp_raw.trans (Set.inter_subset_right.trans htsupp_sub)
  have hν_compl : ν (E ∩ U k₀)ᶜ = 0 := by
    rw [Set.compl_inter]
    refine measure_union_null (withDensity_ofReal_compl_eq_zero hcompl g) ?_
    exact measure_mono_null (Set.compl_subset_compl.mpr hν_supp_U) Measure.measure_compl_support
  have h_le_piece : β ≤ measFourierDim (E ∩ U k₀) :=
    le_measFourierDim_of_exists_measure hβ0 hβd ⟨ν, hν_prob, hν_compl, hν_decay⟩
  have himg_sub : (· - intVec k₀) '' (E ∩ U k₀) ⊆ E ∩ unitCube d := by
    rintro y ⟨x, ⟨hxE, hxU⟩, rfl⟩
    refine ⟨(hper k₀ x).mp hxE, fun i ↦ ?_⟩
    have hxi := hxU i
    simp only [PiLp.sub_apply, intVec_apply, Set.mem_Icc]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  calc β ≤ measFourierDim (E ∩ U k₀) := h_le_piece
    _ = measFourierDim ((· - intVec k₀) '' (E ∩ U k₀)) :=
        (measFourierDim_image_sub_const (E ∩ U k₀) (intVec k₀)).symm
    _ ≤ measFourierDim (E ∩ unitCube d) := measFourierDim_mono himg_sub

end Periodicity

end PaperLib.MeasureTheory.FourierDimension
