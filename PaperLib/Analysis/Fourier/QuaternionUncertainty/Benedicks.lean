module

public import PaperLib.Analysis.Fourier.QuaternionFourier

import PaperLib.Analysis.Fourier.QuaternionUncertainty.EntireZeros
import PaperLib.Analysis.Fourier.QuaternionUncertainty.QFTCalculus
import Mathlib.Analysis.PSeries

/-!
# Benedicks–Amrein–Berthier Uncertainty Principle for the Two-Sided QFT

This module proves the Benedicks–Amrein–Berthier uncertainty principle for the two-sided
Quaternionic Fourier Transform (`Quaternion.twoSidedQFT`) on `EuclideanSpace ℝ (Fin 2)` with
values in Hamilton's quaternions `ℍ := Quaternion ℝ`, together with continuous, finite-support
`L^p` (`1 ≤ p ≤ ∞`), unitary `L²` (`Quaternion.twoSidedQFTL2`), and classical 2D complex Fourier
(`Complex.ae_eq_zero_of_measure_mul_measure_fourier_lt_top`) forms, as well as sharpness witnesses.

## Main declarations

* `Quaternion.ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top`: if `f ∈ L¹(ℝ², ℍ)` and
  `vol({x | f x ≠ 0}) * vol({ξ | twoSidedQFT f ξ ≠ 0}) < ⊤`, then `f = 0` almost everywhere.
* `Quaternion.twoSidedQFT_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top`: under the same
  hypotheses, `twoSidedQFT f` vanishes identically.
* `Quaternion.eq_zero_of_continuous_of_measure_mul_measure_twoSidedQFT_lt_top`: if `f` is also
  continuous, then `f = 0` everywhere.
* `Quaternion.ae_eq_zero_of_memLp_of_measure_lt_top`: finite-support `L^p` version (`1 ≤ p ≤ ∞`)
  yielding both `Integrable f volume` and `f =ᵐ[volume] 0`.
* `Quaternion.eq_zero_of_measure_mul_measure_twoSidedQFTL2_lt_top`: unitary `L²` form for
  `f : Lp ℍ 2 volume` and `twoSidedQFTL2 f`.
* `Complex.ae_eq_zero_of_measure_mul_measure_fourier_lt_top`: classical 2D complex Fourier
  Benedicks theorem deduced via `Quaternion.recombineMinusCLM` and `Quaternion.splitMinusCLM`.
* `Quaternion.twoSidedQFT_gaussian_infinite_supports`,
  `Quaternion.exists_integrable_finite_support_infinite_twoSidedQFT_support`,
  `Quaternion.exists_memLp_not_integrable_of_one_lt`,
  `Quaternion.exists_memLp_top_distributional_dirac`: sharpness witnesses for the hypotheses.
-/

public section

open MeasureTheory Filter Set
open scoped Quaternion FourierTransform Real ENNReal SchwartzMap

namespace Quaternion

/-! ### 1. Private auxiliary lemmas -/

private lemma volume_univ_eq_top :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  have htsum : (∑' _ : ℤ × ℤ, (1 : ℝ≥0∞)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  calc volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      = ∫⁻ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ≥0∞) := lintegral_one.symm
    _ = ∫⁻ _ in unitCube, ∑' _ : ℤ × ℤ, (1 : ℝ≥0∞) :=
        (lintegral_tsum_shift_unitCube aemeasurable_const).symm
    _ = ∫⁻ _ in unitCube, (⊤ : ℝ≥0∞) := by simp_rw [htsum]
    _ = ⊤ := by rw [setLIntegral_const, volume_unitCube, mul_one]

private lemma nullMeasurableSet_support_of_aestronglyMeasurable
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : AEStronglyMeasurable f volume) :
    NullMeasurableSet {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} volume := by
  obtain ⟨g, hg_meas, hfg⟩ := hf.norm.aemeasurable
  have hg_set : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | g x ≠ 0} :=
    (hg_meas (measurableSet_singleton (0 : ℝ))).compl
  have hae : ({x : EuclideanSpace ℝ (Fin 2) | g x ≠ 0} : Set _) =ᵐ[volume]
      {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} :=
    hfg.mono fun x hx ↦ by
      change g x ≠ 0 ↔ f x ≠ 0
      dsimp only at hx
      rw [← hx, norm_ne_zero_iff]
  exact hg_set.nullMeasurableSet.congr hae

private lemma twoSidedQFT_eq_zero_of_measure_support_eq_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (h0 : volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} = 0) :
    twoSidedQFT f = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | twoSidedQFT f ξ ≠ 0}
  have hB_open : IsOpen B :=
    ((isClosed_singleton (x := (0 : ℍ))).preimage (continuous_twoSidedQFT hf)).isOpen_compl
  have hB_empty : B = ∅ := (hB_open.measure_eq_zero_iff (μ := volume)).mp h0
  funext ξ
  by_contra hne
  have hmem : ξ ∈ B := hne
  rw [hB_empty] at hmem
  exact hmem

private lemma ae_eq_zero_of_measure_twoSidedQFT_support_eq_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (h0 : volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} = 0) :
    f =ᵐ[volume] 0 := by
  have hqft0 : twoSidedQFT f = 0 := twoSidedQFT_eq_zero_of_measure_support_eq_zero hf h0
  have hF_int : Integrable (twoSidedQFT f) volume := by
    rw [hqft0]
    exact integrable_zero _ _ volume
  have hinv := twoSidedQFTInv_twoSidedQFT_ae hf hF_int
  have hinv0 : twoSidedQFTInv (twoSidedQFT f) = 0 := by
    funext x
    rw [twoSidedQFTInv_def, hqft0]
    simp
  rw [hinv0] at hinv
  exact hinv.symm

private lemma integrable_of_memLp_of_measure_lt_top {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f p volume)
    (hA : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} < ⊤) :
    Integrable f volume := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | f x ≠ 0}
  let M : Set (EuclideanSpace ℝ (Fin 2)) := toMeasurable volume A
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume A
  have hM_lt : volume M < ⊤ := by simpa only [M, measure_toMeasurable] using hA
  have hfin : IsFiniteMeasure (volume.restrict M) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hM_lt⟩
  have hf_res : MemLp f 1 (volume.restrict M) := (hf.restrict M).mono_exponent hp
  have hf_on : IntegrableOn f M volume := memLp_one_iff_integrable.mp hf_res
  have hind_eq : M.indicator f = f := by
    funext x
    by_cases hx : x ∈ M
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx]
      by_contra hfx
      exact hx (subset_toMeasurable volume A (Ne.symm hfx))
  rw [← hind_eq]
  exact (integrable_indicator_iff hM_meas).mpr hf_on

/-! ### 2. Benedicks–Amrein–Berthier uncertainty principle for `twoSidedQFT` -/

/-- **Benedicks–Amrein–Berthier uncertainty principle for `twoSidedQFT` (`L¹` form)**: if
`f ∈ L¹(ℝ², ℍ)` satisfies `vol({x | f x ≠ 0}) * vol({ξ | twoSidedQFT f ξ ≠ 0}) < ⊤`, then
`f = 0` almost everywhere. -/
theorem ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (hfin : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} *
      volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} < ⊤) :
    f =ᵐ[volume] 0 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | f x ≠ 0}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | twoSidedQFT f ξ ≠ 0}
  by_cases hA0 : volume A = 0
  · exact ae_iff.mpr hA0
  · by_cases hB0 : volume B = 0
    · exact ae_eq_zero_of_measure_twoSidedQFT_support_eq_zero hf hB0
    · have hA_lt : volume A < ⊤ :=
        lt_top_iff_ne_top.mpr fun h ↦ hfin.ne (by rw [h, ENNReal.top_mul hB0])
      have hB_lt : volume B < ⊤ :=
        lt_top_iff_ne_top.mpr fun h ↦ hfin.ne (by rw [h, ENNReal.mul_top hA0])
      let R : ℝ := (volume A).toReal + 1
      have hR_pos : 0 < R :=
        add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
      let k₁ : ℝ := 2 * R
      have hk₁_pos : 0 < k₁ := by positivity
      let f₁ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ f (dilateVec k₁ 1 x)
      let suppf : Set (EuclideanSpace ℝ (Fin 2)) := {x | f₁ x ≠ 0}
      let suppF : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | twoSidedQFT f₁ ξ ≠ 0}
      have hf₁ : Integrable f₁ volume :=
        integrable_comp_dilateVec hk₁_pos.ne' one_ne_zero hf
      have hsuppf_null : NullMeasurableSet suppf volume :=
        nullMeasurableSet_support_of_aestronglyMeasurable hf₁.aestronglyMeasurable
      have hsuppF_open : IsOpen suppF :=
        ((isClosed_singleton (x := (0 : ℍ))).preimage (continuous_twoSidedQFT hf₁)).isOpen_compl
      have hsuppF_null : NullMeasurableSet suppF volume :=
        hsuppF_open.measurableSet.nullMeasurableSet
      have hsuppf_lt_one : volume suppf < 1 := by
        have hpre : suppf = dilateVec k₁ 1 ⁻¹' A := rfl
        rw [hpre, volume_preimage_dilateVec hk₁_pos.ne' one_ne_zero A,
          ← ENNReal.ofReal_toReal hA_lt.ne, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
          mul_one, abs_of_pos hk₁_pos, inv_mul_lt_one₀ hk₁_pos]
        dsimp only [k₁, R]
        linarith [ENNReal.toReal_nonneg (a := volume A)]
      have hsuppF_lt_top : volume suppF < ⊤ := by
        have hpre : suppF = dilateVec k₁⁻¹ 1 ⁻¹' B := by
          ext ξ
          have hdil := twoSidedQFT_dilate hk₁_pos zero_lt_one f ξ
          have hvec : WithLp.toLp 2 ![ξ 0 / k₁, ξ 1 / 1] = dilateVec k₁⁻¹ 1 ξ := by
            rw [dilateVec_def]
            ext i
            fin_cases i <;> simp [inv_mul_eq_div]
          rw [hvec] at hdil
          change twoSidedQFT f₁ ξ ≠ 0 ↔ twoSidedQFT f (dilateVec k₁⁻¹ 1 ξ) ≠ 0
          rw [hdil, smul_ne_zero_iff]
          exact ⟨fun h ↦ ⟨mul_ne_zero hk₁_pos.ne' one_ne_zero, h⟩, fun h ↦ h.2⟩
        rw [hpre, volume_preimage_dilateVec (inv_ne_zero hk₁_pos.ne') one_ne_zero B]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_lt
      let F : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x ∈ unitCube | ∀ m : ℤ × ℤ, x + intShift m ∉ suppf}
      have hF_ne : volume F ≠ 0 :=
        measure_zero_lattice_hits_ne_zero_of_measure_lt_one hsuppf_null hsuppf_lt_one
      have hF_sub : F ⊆ unitCube := fun _ hx ↦ hx.1
      have hF_van : ∀ x ∈ F, ∀ m : ℤ × ℤ, f₁ (x + intShift m) = 0 := fun x hx m ↦
        not_not.mp (hx.2 m)
      have hae_fin : ∀ᵐ a ∂volume.restrict unitCube, {m : ℤ × ℤ | a + intShift m ∈ suppF}.Finite :=
        ae_finite_lattice_hits_of_measure_lt_top hsuppF_null hsuppF_lt_top
      have hae_zero : ∀ᵐ a ∂volume.restrict unitCube, ∀ m : ℤ × ℤ, a + intShift m ∉ suppF := by
        filter_upwards [hae_fin] with a hfin_a
        let S : Finset (ℤ × ℤ) := hfin_a.toFinset
        let c : ℤ × ℤ → ℍ := fun m ↦ twoSidedQFT f₁ (a + intShift m)
        let g : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦
          NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI) * f₁ t *
            NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ)
        let φ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ ∑' m : ℤ × ℤ, g (x + intShift m)
        let P : EuclideanSpace ℝ (Fin 2) → ℍ := trigPolyQ S c
        have hg_int : Integrable g volume := integrable_modulate a hf₁
        have hφ_int : IntegrableOn φ unitCube volume := integrableOn_tsum_shift_unitCube hg_int
        have hφ_per : IsCoordPeriodicBox (1 / 2) φ := by
          rw [isCoordPeriodicBox_half_iff]
          intro x k
          dsimp only [φ]
          have hshift : (fun m : ℤ × ℤ ↦ g (x + intShift k + intShift m)) =
              fun m ↦ g (x + intShift (k + m)) := funext fun m ↦ by
            rw [add_assoc, intShift_add]
          rw [hshift]
          exact (Equiv.addLeft k).tsum_eq (fun m ↦ g (x + intShift m))
        have hφ_box_int : IntegrableOn φ (boxSet (1 / 2)) volume :=
          (integrableOn_unitCube_iff_boxSet_half ((isCoordPeriodicBox_half_iff φ).mp hφ_per)).mp
            hφ_int
        have hφ_van : ∀ x ∈ F, φ x = 0 := fun x hx ↦ by
          have h0 : ∀ m : ℤ × ℤ, g (x + intShift m) = 0 := fun m ↦ by
            simp [g, hF_van x hx m]
          simp [φ, h0]
        have hφ_coeff (r s : ℤ) : qftBoxCoeff (1 / 2) φ r s = c (r, s) := by
          rw [qftBoxCoeff_half_eq_integral_unitCube hφ_per r s]
          have hqft := integral_qft_tsum_shift_unitCube hg_int (r, s)
          dsimp only at hqft
          rw [hqft, twoSidedQFT_modulate, add_comm (intShift (r, s)) a]
        have hP_int : IntegrableOn P unitCube volume := by
          refine (integrable_trigPolyQ_on_unitCube S c).mono_set fun x hx ↦ ?_
          rw [mem_unitCube_iff] at hx
          exact ⟨Set.Ico_subset_Icc_self hx.1, Set.Ico_subset_Icc_self hx.2⟩
        have hP_per : IsCoordPeriodicBox (1 / 2) P := by
          rw [isCoordPeriodicBox_half_iff]
          intro x k
          dsimp only [P]
          rw [intShift_def]
          exact trigPolyQ_add_intShift S c x k
        have hP_box_int : IntegrableOn P (boxSet (1 / 2)) volume :=
          (integrableOn_unitCube_iff_boxSet_half ((isCoordPeriodicBox_half_iff P).mp hP_per)).mp
            hP_int
        have hP_coeff (r s : ℤ) : qftBoxCoeff (1 / 2) P r s = c (r, s) := by
          have hbox : qftBoxCoeff (1 / 2) P r s = if (r, s) ∈ S then c (r, s) else 0 := by
            refine qftBoxCoeff_finset_trigSeries (by norm_num : (0 : ℝ) < 1 / 2) S c
              (fun x _ ↦ ?_) r s
            dsimp only [P]
            rw [trigPolyQ_def]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show (m.1 : ℝ) * Real.pi * x 0 / (1 / 2) = 2 * Real.pi * x 0 * (m.1 : ℝ) by ring,
              show (m.2 : ℝ) * Real.pi * x 1 / (1 / 2) = 2 * Real.pi * x 1 * (m.2 : ℝ) by ring]
          rw [hbox]
          split_ifs with hm
          · rfl
          · have hm' : (r, s) ∉ hfin_a.toFinset := hm
            rw [Set.Finite.mem_toFinset] at hm'
            exact (not_not.mp hm').symm
        have hsub_per : IsCoordPeriodicBox (1 / 2) (φ - P) := by
          rw [isCoordPeriodicBox_half_iff]
          intro x m
          simp only [Pi.sub_apply]
          rw [(isCoordPeriodicBox_half_iff φ).mp hφ_per x m,
            (isCoordPeriodicBox_half_iff P).mp hP_per x m]
        have hsub_coeff (k : ℤ × ℤ) : ∫ x in unitCube,
            NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * (φ - P) x *
              NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) = 0 := by
          rw [← qftBoxCoeff_half_eq_integral_unitCube hsub_per k.1 k.2,
            show φ - P = φ + (-1 : ℝ) • P from funext fun x ↦ by simp [sub_eq_add_neg],
            qftBoxCoeff_add hφ_box_int (hP_box_int.smul (-1 : ℝ)) k.1 k.2,
            qftBoxCoeff_smul, hφ_coeff, hP_coeff, neg_one_smul, add_neg_cancel]
        have hae_sub :=
          ae_eq_zero_unitCube_of_forall_qftCoeff_eq_zero (hφ_int.sub hP_int) hsub_coeff
        let N : Set (EuclideanSpace ℝ (Fin 2)) := {x | φ x ≠ P x}
        have hN_null : volume.restrict unitCube N = 0 :=
          ae_iff.mp (hae_sub.mono fun _ hx ↦ sub_eq_zero.mp hx)
        let N' : Set (EuclideanSpace ℝ (Fin 2)) := toMeasurable (volume.restrict unitCube) N
        have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable (volume.restrict unitCube) N
        have hN'_null : volume (N' ∩ unitCube) = 0 := by
          rw [← Measure.restrict_apply hN'_meas]
          exact (measure_toMeasurable N).trans hN_null
        let F' : Set (EuclideanSpace ℝ (Fin 2)) := F \ N'
        have hF'_ne : volume F' ≠ 0 := by
          intro h0
          apply hF_ne
          have hcov : F ⊆ F' ∪ (N' ∩ unitCube) := fun x hx ↦ by
            by_cases hxN : x ∈ N'
            · exact Or.inr ⟨hxN, hF_sub hx⟩
            · exact Or.inl ⟨hx, hxN⟩
          exact measure_mono_null hcov (measure_union_null h0 hN'_null)
        have hP_van : ∀ x ∈ F', P x = 0 := fun x hx ↦ by
          have hxN : x ∉ N := fun h ↦ hx.2 (subset_toMeasurable (volume.restrict unitCube) N h)
          rw [← not_not.mp hxN]
          exact hφ_van x hx.1
        have hP_zero : ∀ x, P x = 0 := eq_zero_of_trigPolyQ_eq_zero_on hF'_ne hP_van
        intro m
        rcases m with ⟨r, s⟩
        have hc0 := hP_coeff r s
        have hqft0 : qftBoxCoeff (1 / 2) P r s = 0 := by
          rw [qftBoxCoeff_def]
          simp only [hP_zero, mul_zero, zero_mul, integral_zero, smul_zero]
        intro hmem
        exact hmem (by change c (r, s) = 0; rw [← hc0, hqft0])
      have hsuppF_vol0 : volume suppF = 0 := by
        have hind_meas :
            AEMeasurable (suppF.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ≥0∞)) volume :=
          (measurable_const.indicator hsuppF_open.measurableSet).aemeasurable
        have htsum_ae : (fun a : EuclideanSpace ℝ (Fin 2) ↦
            ∑' m : ℤ × ℤ, suppF.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + intShift m)) =ᵐ[
              volume.restrict unitCube] (fun _ ↦ (0 : ℝ≥0∞)) :=
          hae_zero.mono fun a ha ↦ by
            dsimp only
            rw [tsum_congr fun m ↦ Set.indicator_of_notMem (ha m) (fun _ ↦ (1 : ℝ≥0∞)), tsum_zero]
        rw [← setLIntegral_one suppF, ← lintegral_indicator hsuppF_open.measurableSet,
          ← lintegral_tsum_shift_unitCube hind_meas, lintegral_congr_ae htsum_ae, lintegral_zero]
      have hf₁_ae : f₁ =ᵐ[volume] 0 :=
        ae_eq_zero_of_measure_twoSidedQFT_support_eq_zero hf₁ hsuppF_vol0
      have hsuppf_vol0 : volume suppf = 0 := ae_iff.mp hf₁_ae
      have hA_pre : A = dilateVec k₁⁻¹ 1 ⁻¹' suppf := by
        ext x
        change f x ≠ 0 ↔ f (dilateVec k₁ 1 (dilateVec k₁⁻¹ 1 x)) ≠ 0
        rw [dilateVec_comp, mul_inv_cancel₀ hk₁_pos.ne', mul_one, dilateVec_one_one]
      have hA_vol0 : volume A = 0 := by
        rw [hA_pre, volume_preimage_dilateVec (inv_ne_zero hk₁_pos.ne') one_ne_zero suppf,
          hsuppf_vol0, mul_zero]
      exact ae_iff.mpr hA_vol0

/-- Under the hypotheses of `ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top`, the two-sided
QFT `twoSidedQFT f` vanishes identically. -/
theorem twoSidedQFT_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (hfin : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} *
      volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} < ⊤)
    (ξ : EuclideanSpace ℝ (Fin 2)) : twoSidedQFT f ξ = 0 := by
  have hf_ae := ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top hf hfin
  rw [twoSidedQFT_congr_ae hf_ae ξ, twoSidedQFT_def]
  simp

/-- Continuous form of the Benedicks–Amrein–Berthier uncertainty principle for `twoSidedQFT`: an
integrable continuous function `f : EuclideanSpace ℝ (Fin 2) → ℍ` with finite-measure support
product is identically zero. -/
theorem eq_zero_of_continuous_of_measure_mul_measure_twoSidedQFT_lt_top
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume) (hcont : Continuous f)
    (hfin : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} *
      volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} < ⊤) :
    f = 0 :=
  (hcont.ae_eq_iff_eq volume continuous_zero).mp
    (ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top hf hfin)

/-- Finite-support `L^p` (`1 ≤ p ≤ ∞`) form of the Benedicks–Amrein–Berthier uncertainty principle
for `twoSidedQFT`: if `f ∈ L^p(ℝ², ℍ)` and both `{x | f x ≠ 0}` and `{ξ | twoSidedQFT f ξ ≠ 0}`
have finite Lebesgue measure, then `f` is integrable and zero almost everywhere. -/
theorem ae_eq_zero_of_memLp_of_measure_lt_top {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f p volume)
    (hA : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} < ⊤)
    (hB : volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} < ⊤) :
    Integrable f volume ∧ f =ᵐ[volume] 0 := by
  have hf₁ : Integrable f volume := integrable_of_memLp_of_measure_lt_top hp hf hA
  exact ⟨hf₁, ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top hf₁ (ENNReal.mul_lt_top hA hB)⟩

/-- Unitary `L²` form of the Benedicks–Amrein–Berthier uncertainty principle for `twoSidedQFTL2`:
if `f : Lp ℍ 2 volume` satisfies
`vol({x | f x ≠ 0}) * vol({ξ | twoSidedQFTL2 f ξ ≠ 0}) < ⊤`, then `f = 0`. -/
theorem eq_zero_of_measure_mul_measure_twoSidedQFTL2_lt_top
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hfin : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} *
      volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFTL2 f ξ ≠ 0} < ⊤) :
    f = 0 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | f x ≠ 0}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | twoSidedQFTL2 f ξ ≠ 0}
  by_cases hA0 : volume A = 0
  · ext1
    filter_upwards [ae_iff.mpr hA0, Lp.coeFn_zero ℍ 2 volume] with x hx h0
    rw [hx, h0]; rfl
  · by_cases hB0 : volume B = 0
    · apply twoSidedQFTL2.injective
      rw [map_zero]
      ext1
      filter_upwards [ae_iff.mpr hB0, Lp.coeFn_zero ℍ 2 volume] with ξ hξ h0
      rw [hξ, h0]; rfl
    · have hA_lt : volume A < ⊤ :=
        lt_top_iff_ne_top.mpr fun h ↦ hfin.ne (by rw [h, ENNReal.top_mul hB0])
      have hB_lt : volume B < ⊤ :=
        lt_top_iff_ne_top.mpr fun h ↦ hfin.ne (by rw [h, ENNReal.mul_top hA0])
      have hf₂ : MemLp (⇑f) 2 volume := Lp.memLp f
      have hf₁ : Integrable (⇑f) volume :=
        integrable_of_memLp_of_measure_lt_top (by norm_num) hf₂ hA_lt
      have htoLp : hf₂.toLp (⇑f) = f := by
        ext1
        exact hf₂.coeFn_toLp
      have hae_qft : ⇑(twoSidedQFTL2 f) =ᵐ[volume] twoSidedQFT (⇑f) := by
        have h := coeFn_twoSidedQFTL2_toLp hf₁ hf₂
        rwa [htoLp] at h
      have hQFT_le :
          volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT (⇑f) ξ ≠ 0} ≤ volume B := by
        have hsub : {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT (⇑f) ξ ≠ 0} ⊆
            B ∪ {ξ | twoSidedQFTL2 f ξ ≠ twoSidedQFT (⇑f) ξ} := fun ξ hξ ↦ by
          by_cases heq : twoSidedQFTL2 f ξ = twoSidedQFT (⇑f) ξ
          · left; change twoSidedQFTL2 f ξ ≠ 0; rwa [heq]
          · right; exact heq
        have hnull :
            volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFTL2 f ξ ≠ twoSidedQFT (⇑f) ξ} = 0 :=
          ae_iff.mp hae_qft
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      have hf_zero : (⇑f) =ᵐ[volume] 0 := ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top
        hf₁ (ENNReal.mul_lt_top hA_lt (hQFT_le.trans_lt hB_lt))
      ext1
      exact hf_zero.trans (Lp.coeFn_zero ℍ 2 volume).symm

end Quaternion

/-! ### 3. Two-dimensional complex Fourier Benedicks theorem -/

namespace Complex

/-- **Benedicks–Amrein–Berthier uncertainty principle for the 2D complex Fourier transform**: if
`g ∈ L¹(ℝ², ℂ)` satisfies `vol({x | g x ≠ 0}) * vol({ξ | 𝓕 g ξ ≠ 0}) < ⊤`, then `g = 0` almost
everywhere. -/
theorem ae_eq_zero_of_measure_mul_measure_fourier_lt_top
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g volume)
    (hfin : volume {x : EuclideanSpace ℝ (Fin 2) | g x ≠ 0} *
      volume {ξ : EuclideanSpace ℝ (Fin 2) | 𝓕 g ξ ≠ 0} < ⊤) :
    g =ᵐ[volume] 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ Quaternion.recombineMinusCLM (g x)
  have hf : Integrable f volume := Quaternion.recombineMinusCLM.integrable_comp hg
  have hsymm (z : ℂ) : Quaternion.splitEquiv.symm (WithLp.toLp 2 (0, z)) =
      Quaternion.recombineMinusCLM z := by
    rw [Quaternion.splitEquiv_symm_apply, Quaternion.recombineMinusCLM_apply]
    simp [Quaternion.coeComplex_zero]
  have hsplitP (z : ℂ) : Quaternion.splitPlusCLM (Quaternion.recombineMinusCLM z) = 0 := by
    have happ := congrArg Quaternion.splitEquiv (hsymm z)
    rw [Quaternion.splitEquiv.apply_symm_apply, Quaternion.splitEquiv_apply] at happ
    simpa using (congrArg WithLp.fst happ).symm
  have hsplitM (z : ℂ) : Quaternion.splitMinusCLM (Quaternion.recombineMinusCLM z) = z := by
    have happ := congrArg Quaternion.splitEquiv (hsymm z)
    rw [Quaternion.splitEquiv.apply_symm_apply, Quaternion.splitEquiv_apply] at happ
    simpa using (congrArg WithLp.snd happ).symm
  have hrecomb_ne_iff (z : ℂ) : Quaternion.recombineMinusCLM z ≠ 0 ↔ z ≠ 0 := by
    refine ⟨fun hz h0 ↦ hz (by rw [h0, map_zero]), fun hnz h0 ↦ hnz ?_⟩
    have hz := congrArg Quaternion.splitMinusCLM h0
    rwa [hsplitM, map_zero] at hz
  have hqft (ξ : EuclideanSpace ℝ (Fin 2)) :
      Quaternion.twoSidedQFT f ξ = Quaternion.recombineMinusCLM (𝓕 g ξ) := by
    have hP : Quaternion.splitPlusCLM (Quaternion.twoSidedQFT f ξ) = 0 := by
      rw [Quaternion.splitPlusCLM_twoSidedQFT hf ξ,
        show (fun x ↦ Quaternion.splitPlusCLM (f x)) = 0 from funext fun x ↦ hsplitP (g x)]
      simp [Real.fourier_eq']
    have hM : Quaternion.splitMinusCLM (Quaternion.twoSidedQFT f ξ) = 𝓕 g ξ := by
      rw [Quaternion.splitMinusCLM_twoSidedQFT hf ξ,
        show (fun x ↦ Quaternion.splitMinusCLM (f x)) = g from funext fun x ↦ hsplitM (g x)]
    rw [Quaternion.eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus
      (Quaternion.twoSidedQFT f ξ), hP, hM]
    simp [Quaternion.recombineMinusCLM_apply, Quaternion.coeComplex_zero]
  have hset1 : {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} = {x | g x ≠ 0} := by
    ext x
    exact hrecomb_ne_iff (g x)
  have hset2 : {ξ : EuclideanSpace ℝ (Fin 2) | Quaternion.twoSidedQFT f ξ ≠ 0} =
      {ξ | 𝓕 g ξ ≠ 0} := by
    ext ξ
    change Quaternion.twoSidedQFT f ξ ≠ 0 ↔ 𝓕 g ξ ≠ 0
    rw [hqft ξ, hrecomb_ne_iff]
  have hf_ae := Quaternion.ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top hf
    (by rwa [hset1, hset2])
  refine hf_ae.mono fun x hx ↦ ?_
  dsimp only [Pi.zero_apply] at hx ⊢
  have hx' := congrArg Quaternion.splitMinusCLM hx
  rwa [hsplitM, map_zero] at hx'

end Complex

/-! ### 4. Sharpness witnesses -/

namespace Quaternion

/-- Sharpness witness: the self-dual Gaussian `g x = exp (-π ‖x‖²)` is integrable and has
infinite-measure support in both space and QFT frequency. -/
theorem twoSidedQFT_gaussian_infinite_supports :
    let g : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
    Integrable g volume ∧
      volume {x : EuclideanSpace ℝ (Fin 2) | g x ≠ 0} = ⊤ ∧
      volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT g ξ ≠ 0} = ⊤ := by
  intro g
  have hc_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 (0 : EuclideanSpace ℝ (Fin 2))
  have hg_cont : Continuous g :=
    Quaternion.continuous_coe.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))
  have hg_int : Integrable g volume := by
    refine hc_int.norm.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hre : (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2).re = -Real.pi * ‖x‖ ^ 2 := by
      norm_cast
    rw [Complex.norm_exp, hre, norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hg_supp : {x : EuclideanSpace ℝ (Fin 2) | g x ≠ 0} = Set.univ := by
    ext x
    refine iff_true_intro fun h ↦ (Real.exp_pos (-Real.pi * ‖x‖ ^ 2)).ne' ?_
    simpa [g] using congrArg QuaternionAlgebra.re h
  have hqft_supp : {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT g ξ ≠ 0} = Set.univ := by
    ext ξ
    refine iff_true_intro fun h ↦ (Real.exp_pos (-Real.pi * ‖ξ‖ ^ 2)).ne' ?_
    dsimp only [g] at h
    rw [twoSidedQFT_gaussian] at h
    simpa using congrArg QuaternionAlgebra.re h
  exact ⟨hg_int, by rw [hg_supp, volume_univ_eq_top], by rw [hqft_supp, volume_univ_eq_top]⟩

/-- Sharpness witness: there exists an integrable function with unit-measure spatial support
(`unitCube.indicator 1`) whose two-sided QFT has infinite-measure support. -/
theorem exists_integrable_finite_support_infinite_twoSidedQFT_support :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℍ,
      Integrable f volume ∧
      volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} = 1 ∧
      volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} = ⊤ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := unitCube.indicator fun _ ↦ (1 : ℍ)
  have hf_int : Integrable f volume := (integrable_indicator_iff measurableSet_unitCube).mpr
    (integrableOn_const (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
  have hsupp : {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} = unitCube := by
    ext x
    change f x ≠ 0 ↔ x ∈ unitCube
    by_cases hx : x ∈ unitCube
    · exact ⟨fun _ ↦ hx, fun _ ↦ by
        dsimp only [f]; rw [Set.indicator_of_mem hx]; exact one_ne_zero⟩
    · exact ⟨fun h ↦ False.elim (h (by dsimp only [f]; rw [Set.indicator_of_notMem hx])),
        fun h ↦ False.elim (hx h)⟩
  have hA : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} = 1 := by
    rw [hsupp, volume_unitCube]
  have hB : volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} = ⊤ := by
    by_contra hne
    have hlt : volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    have hfin : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} *
        volume {ξ : EuclideanSpace ℝ (Fin 2) | twoSidedQFT f ξ ≠ 0} < ⊤ :=
      ENNReal.mul_lt_top (by rw [hA]; exact ENNReal.one_lt_top) hlt
    have hf_ae := ae_eq_zero_of_measure_mul_measure_twoSidedQFT_lt_top hf_int hfin
    have h0 : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} = 0 := ae_iff.mp hf_ae
    rw [hA] at h0
    exact one_ne_zero h0
  exact ⟨f, hf_int, hA, hB⟩

/-- Sharpness witness for `L^p` (`p > 1`): without a finite spatial-support hypothesis, for every
`1 < p` there exists `f ∈ L^p(ℝ², ℍ) \ L¹(ℝ², ℍ)`. -/
theorem exists_memLp_not_integrable_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℍ, MemLp f p volume ∧ ¬ Integrable f volume := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    refine ⟨fun _ ↦ (1 : ℍ), memLp_top_const (1 : ℍ), fun hf ↦ ?_⟩
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) volume := by
      simpa using hf.norm
    rcases integrable_const_iff.mp h1 with hzero | hfin
    · exact one_ne_zero hzero
    · exact hfin.measure_univ_lt_top.ne volume_univ_eq_top
  · let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun n ↦ {x | x 0 ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) ∧ x 1 ∈ Set.Ico (0 : ℝ) 1}
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1}
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ if 0 ≤ x 0 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1 then ((⌊x 0⌋₊ + 1 : ℕ) : ℝ)⁻¹ else 0
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (g x : ℍ)
    have hS_pre (n : ℕ) :
        S n = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - intShift (n, 0)) ⁻¹' unitCube := by
      ext x
      simp only [S, Set.mem_preimage, mem_unitCube_iff, PiLp.sub_apply, intShift_apply_zero,
        intShift_apply_one, Int.cast_natCast, Int.cast_zero, sub_zero, Set.mem_Ico,
        Set.mem_ofPred_eq]
      constructor <;> rintro ⟨⟨h0a, h0b⟩, h1⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h1⟩
    have hS_meas (n : ℕ) : MeasurableSet (S n) := by
      rw [hS_pre n]
      exact measurableSet_unitCube.preimage (measurable_id.sub measurable_const)
    have hS_vol (n : ℕ) : volume (S n) = 1 := by
      rw [hS_pre n, (measurePreserving_sub_right volume
        (intShift (n, 0))).measure_preimage measurableSet_unitCube.nullMeasurableSet,
        volume_unitCube]
    have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      have h1 : (i : ℝ) < (j : ℝ) + 1 := hi.1.1.trans_lt hj.1.2
      have h2 : (j : ℝ) < (i : ℝ) + 1 := hj.1.1.trans_lt hi.1.2
      have h1' : i < j + 1 := Nat.cast_lt.mp (by exact_mod_cast h1)
      have h2' : j < i + 1 := Nat.cast_lt.mp (by exact_mod_cast h2)
      omega
    have hU_meas : MeasurableSet U :=
      (measurableSet_Ici.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
        (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
    have hg_meas : Measurable g := by
      refine Measurable.ite hU_meas ?_ measurable_const
      exact (measurable_of_countable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹).comp
        (Nat.floor_mono.measurable.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)
    have hf_aesm : AEStronglyMeasurable f volume :=
      Quaternion.continuous_coe.comp_aestronglyMeasurable hg_meas.aestronglyMeasurable
    have hf_enorm (r : ℝ) (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
        ‖f x‖ₑ ^ r = ∑' n : ℕ, (S n).indicator
          (fun _ ↦ (ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) ^ r) x := by
      by_cases hx : 0 ≤ x 0 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1
      · set n₀ : ℕ := ⌊x 0⌋₊
        have hxS : x ∈ S n₀ :=
          ⟨⟨Nat.floor_le hx.1, Nat.lt_floor_add_one (x 0)⟩, hx.2⟩
        have htsum : (∑' n : ℕ, (S n).indicator
            (fun _ ↦ (ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) ^ r) x) =
            (ENNReal.ofReal ((n₀ + 1 : ℕ) : ℝ)⁻¹) ^ r := by
          rw [tsum_eq_single n₀ fun n hn ↦ Set.indicator_of_notMem
              (fun hmem ↦ Set.disjoint_left.mp (hS_disj hn) hmem hxS) _,
            Set.indicator_of_mem hxS]
        rw [htsum]
        have hg_x : g x = ((n₀ + 1 : ℕ) : ℝ)⁻¹ := ite_eq_left hx
        rw [← ofReal_norm (f x), show f x = (g x : ℍ) from rfl, hg_x, Quaternion.norm_coe,
          Real.norm_of_nonneg (by positivity)]
      · have h0 (n : ℕ) : x ∉ S n :=
          fun hmem ↦ hx ⟨(Nat.cast_nonneg n).trans hmem.1.1, hmem.2⟩
        have htsum : (∑' n : ℕ, (S n).indicator
            (fun _ ↦ (ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) ^ r) x) = 0 := by
          rw [tsum_congr fun n ↦ Set.indicator_of_notMem (h0 n) _, tsum_zero]
        rw [htsum]
        have hg_x : g x = 0 := ite_eq_right hx
        rw [show f x = (g x : ℍ) from rfl, hg_x, Quaternion.coe_zero, eNorm_zero,
          ENNReal.zero_rpow_of_pos hr]
    have hlint (r : ℝ) (hr : 0 < r) : ∫⁻ x, ‖f x‖ₑ ^ r =
        ∑' n : ℕ, (ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) ^ r := by
      simp_rw [hf_enorm r hr]
      rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (hS_meas n)).aemeasurable)]
      congr 1
      funext n
      rw [lintegral_indicator (hS_meas n), setLIntegral_const, hS_vol n, mul_one]
    refine ⟨f, ?_, ?_⟩
    · have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
      have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hq : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono hp_top hp
      have hs : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p.toReal)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hq)
      have hs_nn : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ p.toReal)⁻¹).toNNReal) :=
        hs.toNNReal
      have htsum_ne :
          (∑' n : ℕ, (ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) ^ p.toReal) ≠ ⊤ := by
        have hcoe (n : ℕ) : (ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) ^ p.toReal =
            (((((n + 1 : ℕ) : ℝ) ^ p.toReal)⁻¹).toNNReal : ℝ≥0∞) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
            Real.inv_rpow (by positivity), ENNReal.ofReal]
        simp_rw [hcoe]
        exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hs_nn
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_aesm, one_div,
        hlint p.toReal hq_pos]
      exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq_pos.le) htsum_ne
    · intro hf
      have hlt : ∫⁻ x, ‖f x‖ₑ < ⊤ := hf.2
      have hlint1 := hlint 1 one_pos
      simp only [ENNReal.rpow_one] at hlint1
      rw [hlint1] at hlt
      have hcoe (n : ℕ) : ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ =
          ((((n + 1 : ℕ) : ℝ)⁻¹).toNNReal : ℝ≥0∞) := rfl
      simp_rw [hcoe] at hlt
      have hs_nn := ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne
      have hs_real : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
        have hs' := NNReal.summable_coe.mpr hs_nn
        refine hs'.congr fun n ↦ ?_
        exact Real.coe_toNNReal _ (by positivity)
      exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs_real)

/-- Sharpness witness for `L^∞`: the constant function `f ≡ 1` lies in `L^∞(ℝ², ℍ)` and is
nonzero a.e., yet pairs with `twoSidedQFT ψ` for every Schwartz test function
`ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` as the Dirac distribution `ψ 0` supported on `{0}` of
measure `0` (hence vanishing on all test functions with `ψ 0 = 0`, while nonvanishing on a
smooth compactly supported bump at `0`). -/
theorem exists_memLp_top_distributional_dirac :
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun _ ↦ (1 : ℍ)
    MemLp f ⊤ volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      volume ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 ∧
      (∀ ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ),
        ∫ x : EuclideanSpace ℝ (Fin 2), f x * twoSidedQFT ψ x = ψ 0) ∧
      (∀ ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ),
        ψ 0 = 0 → ∫ x : EuclideanSpace ℝ (Fin 2), f x * twoSidedQFT ψ x = 0) ∧
      (∃ ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ),
        ∫ x : EuclideanSpace ℝ (Fin 2), f x * twoSidedQFT ψ x ≠ 0) := by
  intro f
  have hnot_ae : ¬ (f =ᵐ[volume] 0) := by
    intro h0
    have hnull : volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} = 0 := ae_iff.mp h0
    have hle : volume unitCube ≤ volume {x : EuclideanSpace ℝ (Fin 2) | f x ≠ 0} :=
      measure_mono fun _ _ ↦ one_ne_zero
    rw [volume_unitCube, hnull] at hle
    exact one_ne_zero (le_antisymm hle zero_le)
  have hpair (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
      ∫ x : EuclideanSpace ℝ (Fin 2), f x * twoSidedQFT ψ x = ψ 0 := by
    have h := twoSidedQFTInv_twoSidedQFT_schwartz ψ 0
    rw [twoSidedQFTInv_def] at h
    refine Eq.trans ?_ h
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [f]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let ι : ℝ →L[ℝ] ℍ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : ℍ)
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := SchwartzMap.postcompCLM ι φ
  have hψ₀ : ψ₀ 0 ≠ 0 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    have hval : ψ₀ 0 = (1 : ℍ) := by
      change ι (φ 0) = 1
      change (b 0) • (1 : ℍ) = 1
      rw [hb0, one_smul]
    rw [hval]
    exact one_ne_zero
  exact ⟨memLp_top_const (1 : ℍ), hnot_ae, measure_singleton (0 : EuclideanSpace ℝ (Fin 2)),
    hpair, fun ψ h0 ↦ (hpair ψ).trans h0, ⟨ψ₀, by rw [hpair ψ₀]; exact hψ₀⟩⟩

end Quaternion
