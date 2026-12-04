module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import PaperLib.Analysis.NonlinearKineticDecoupling.FluxDoubling

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.NormDuality

/-!
# One-Dimensional Two-Flux Cone Stability and Invariant-Region Maximum Principle

Establishes the 1D `distributionalTV` ↔ `TauCeti.totalVariationOn` bridge, the finite-speed
two-flux cone $L^1$ inequality on intervals, and the invariant-region and $L^\infty$ maximum
principles for 1D scalar conservation laws with locally Lipschitz flux.

## Main declarations

- `distributionalTV_euclid1_eq_totalVariationOn`, `distributionalTV_euclid1_le_eVariationOn`.
- `kruzkov1D_twoFlux_cone_l1_bound`.
- `kruzkov1D_ae_mem_Icc_locLip`, `kruzkov1D_ae_abs_le_locLip`.
-/

public section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Distributions

namespace MeasureTheory

open TauCeti.PDE

/-! ### Section 1: 1D `distributionalTV` ↔ `TauCeti.totalVariationOn` Bridge -/

section DistributionalTVBridge

private lemma locallyIntegrable_euclid1 {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ euclid1Equiv (v x)) volume := fun x ↦
  let ⟨U, hU, hi⟩ := hv x
  ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩

private lemma locallyIntegrable_abs_1d {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ |v x|) volume := fun x ↦
  let ⟨U, hU, hi⟩ := hv x; ⟨U, hU, hi.abs⟩

private lemma eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) {v : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) :
    eLpNorm (fun x ↦ spatialShift h (fun y ↦ euclid1Equiv (v y)) x - euclid1Equiv (v x)) 1
        volume = eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume :=
  eLpNorm_congr_norm_ae
    ((((locallyIntegrable_spatialShift_iff h (fun y ↦ euclid1Equiv (v y))).mpr
      (locallyIntegrable_euclid1 hv)).sub (locallyIntegrable_euclid1 hv)).aestronglyMeasurable)
    ((((locallyIntegrable_spatialShift_iff h v).mpr hv).sub hv).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [spatialShift_apply, ← map_sub euclid1Equiv, euclid1Equiv.norm_map])

/-- One-dimensional distributional total variation via `euclid1Equiv` coincides with whole-line
distributional variation `TauCeti.totalVariationOn volume ⊤`. -/
theorem distributionalTV_euclid1_eq_totalVariationOn {v : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) :
    distributionalTV (fun x ↦ euclid1Equiv (v x)) = TauCeti.totalVariationOn volume ⊤ v := by
  refine le_antisymm ?_ ?_
  · rw [distributionalTV_apply]; refine sSup_le ?_; rintro _ ⟨ψ₀, hψ₀, rfl⟩
    by_cases htop : TauCeti.totalVariationOn volume ⊤ v = ⊤
    · rw [htop]; exact le_top
    let φ : ℝ → ℝ := fun x ↦ euclid1Equiv.symm (ψ₀ x)
    have hφ : ContDiff ℝ 1 φ := euclid1Equiv.symm.contDiff.comp hψ₀.contDiff
    have hcs : HasCompactSupport φ :=
      HasCompactSupport.comp_left (g := euclid1Equiv.symm) hψ₀.hasCompactSupport (map_zero _)
    have hbd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
      rw [← Real.norm_eq_abs]
      exact (euclid1Equiv.symm.norm_map (ψ₀ x)).trans_le (hψ₀.norm_le_one x)
    set K : Set ℝ := Metric.cthickening 1 (tsupport φ)
    have hK_comp : IsCompact K := hcs.isCompact.cthickening
    have hφK : tsupport φ ⊆ K := Metric.self_subset_cthickening _
    have hvK : IntegrableOn v K volume := hv.integrableOn_isCompact hK_comp
    set M : ℝ := ∫ x in K, ‖v x‖
    set V : ℝ := (TauCeti.totalVariationOn volume ⊤ v).toReal
    have hV_eq : ENNReal.ofReal V = TauCeti.totalVariationOn volume ⊤ v :=
      ENNReal.ofReal_toReal htop
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    have hd_eq : ∀ x, inner ℝ (euclid1Equiv (v x)) (deriv ψ₀ x) = v x * deriv φ x := fun x ↦ by
      have hd : deriv φ x = deriv ψ₀ x 0 := by
        simpa [Function.comp_def, φ] using
          (euclid1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
            |>.comp_hasDerivAt x (hψ₀.contDiff.differentiable one_ne_zero x).hasDerivAt).deriv
      rw [hd, euclid1Equiv_apply, EuclideanSpace.inner_single_left]; simp
    simp_rw [hd_eq]; rw [← hV_eq]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    set η : ℝ := ε / (V + M + 1)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨ψ, hψK, hψ⟩ := hφ.exists_testFunction_dist_le_and_dist_fderiv_le
      (Ω := (⊤ : TopologicalSpace.Opens ℝ)) hcs.isCompact subset_rfl zero_lt_one
      (fun _ _ ↦ trivial) hη_pos
    have hc_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hc_cont.continuousOn
    have hφ'_int : Integrable (fun x ↦ v x * deriv φ x) volume :=
      (integrableOn_iff_integrable_of_support_subset fun x hx ↦
        hφK (tsupport_deriv_subset (subset_tsupport (deriv φ) fun h0 ↦ hx (by simp [h0])))).mp
        (hvK.mul_bdd (c := C) hc_cont.aestronglyMeasurable.restrict
          ((ae_restrict_mem hK_comp.isClosed.measurableSet).mono hC))
    have hψ'_int : Integrable (fun x ↦ v x * deriv (ψ : ℝ → ℝ) x) volume :=
      (TestFunction.integrable_smul (TestFunction.divergenceCLM ψ)
        (hv.locallyIntegrableOn _)).congr (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [smul_eq_mul, TestFunction.divergenceCLM_apply_eq_deriv, mul_comm])
    have hdiff_bound : |(∫ x, v x * deriv φ x) - ∫ x, v x * deriv (ψ : ℝ → ℝ) x| ≤ η * M := by
      rw [← integral_sub hφ'_int hψ'_int,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφK (tsupport_deriv_subset hm)),
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψK (tsupport_deriv_subset hm))],
        setIntegral_congr_fun hK_comp.isClosed.measurableSet fun x _ ↦ (mul_sub _ _ _).symm,
        ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on (((hφ'_int.sub hψ'_int).integrableOn (s := K)).congr_fun
          (fun x _ ↦ (mul_sub _ _ _).symm) hK_comp.isClosed.measurableSet).norm
          (hvK.norm.const_mul η) hK_comp.isClosed.measurableSet fun x _ ↦ ?_).trans_eq
          (integral_const_mul η _))
      rw [norm_mul, mul_comm ‖v x‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hsub : ‖deriv φ x - deriv (ψ : ℝ → ℝ) x‖ =
          ‖(fderiv ℝ (ψ : ℝ → ℝ) x - fderiv ℝ φ x) 1‖ := by
        rw [norm_sub_rev, sub_apply, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
      exact (hsub.trans_le (ContinuousLinearMap.le_opNorm _ 1)).trans
        (by simpa [dist_eq_norm] using (hψ x).2)
    have hψ_norm : ∀ x, ‖(ψ : ℝ → ℝ) x‖ ≤ 1 + η := fun x ↦ by
      have h1 : ‖(ψ : ℝ → ℝ) x‖ ≤ ‖φ x‖ + dist (ψ x) (φ x) := by
        simpa [dist_eq_norm] using norm_le_insert' (ψ x) (φ x)
      linarith [(hψ x).1, show ‖φ x‖ ≤ 1 by simpa [Real.norm_eq_abs] using hbd x]
    have hψ_var : |∫ x, v x * deriv (ψ : ℝ → ℝ) x| ≤ (1 + η) * V := by
      have htv := TauCeti.ofReal_abs_integral_le_ofReal_mul_totalVariationOn
        (μ := volume) (u := v) ψ hψ_norm
      rw [show ENNReal.ofReal (1 + η) * TauCeti.totalVariationOn volume ⊤ v =
          ENNReal.ofReal ((1 + η) * V) by rw [← hV_eq, ENNReal.ofReal_mul (by linarith)],
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at htv
      exact (le_of_eq (by
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [TestFunction.divergenceCLM_apply_eq_deriv, mul_comm]))).trans htv
    have hη_mul : η * (V + M) ≤ ε := by
      dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc ∫ x, v x * deriv φ x
        = ((∫ x, v x * deriv φ x) - ∫ x, v x * deriv (ψ : ℝ → ℝ) x) +
            ∫ x, v x * deriv (ψ : ℝ → ℝ) x := by ring
      _ ≤ η * M + (1 + η) * V :=
          add_le_add ((le_abs_self _).trans hdiff_bound) ((le_abs_self _).trans hψ_var)
      _ = V + η * (V + M) := by ring
      _ ≤ V + ε := by linarith
  · refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
    rw [distributionalTV_apply]
    let ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ euclid1Equiv (φ x)
    have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by exact_mod_cast le_top)
    have hψ : IsAdmissibleTVTest ψ := ⟨euclid1Equiv.contDiff.comp hφ1,
      HasCompactSupport.comp_left (g := euclid1Equiv) φ.hasCompactSupport (map_zero _),
      fun x ↦ by simpa [ψ, euclid1Equiv.norm_map] using hφ x⟩
    refine le_sSup ⟨ψ, hψ, ?_⟩; dsimp only; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    have hd : deriv ψ x = euclid1Equiv (deriv (φ : ℝ → ℝ) x) :=
      (euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        x (hφ1.differentiable one_ne_zero x).hasDerivAt).deriv
    rw [hd, LinearIsometryEquiv.inner_map_map, TestFunction.divergenceCLM_apply_eq_deriv]
    simp [mul_comm]

/-- Whole-line distributional total variation via `euclid1Equiv` is bounded above by classical
pointwise variation `eVariationOn v Set.univ`. -/
theorem distributionalTV_euclid1_le_eVariationOn {v : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) :
    distributionalTV (fun x ↦ euclid1Equiv (v x)) ≤ eVariationOn v Set.univ := by
  rw [distributionalTV_eq_iSup (locallyIntegrable_euclid1 hv)]
  refine iSup_le fun h ↦ ?_
  have hh : 0 < (h : ℝ) := h.2
  rw [eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) hv,
    show (fun x ↦ spatialShift (h : ℝ) v x - v x) = spatialShift (h : ℝ) v - v from rfl,
    eLpNorm_one_eq_lintegral_eNorm
      (((locallyIntegrable_spatialShift_iff (h : ℝ) v).mpr hv).sub hv).aestronglyMeasurable]
  suffices hbound : ∫⁻ x : ℝ, ‖spatialShift (h : ℝ) v x - v x‖ₑ ≤
      ENNReal.ofReal (h : ℝ) * eVariationOn v Set.univ by
    exact (mul_le_mul_of_nonneg_left hbound zero_le).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top, one_mul])
  let g : ℝ → ℝ≥0∞ := fun x ↦ edist (v x) (v (x - (h : ℝ)))
  have hg_eq : ∀ x, ‖spatialShift (h : ℝ) v x - v x‖ₑ = g x := fun x ↦ by
    rw [spatialShift_apply, ← eDist_eq_eNorm_sub, edist_comm]
  simp_rw [hg_eq]
  have hcover : (⋃ k : ℤ, Set.Ico ((k : ℝ) * (h : ℝ)) (((k + 1 : ℤ) : ℝ) * (h : ℝ))) =
      Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true, Int.cast_add,
      Int.cast_one]
    exact ⟨⌊x / (h : ℝ)⌋, (le_div_iff₀ hh).mp (Int.floor_le _),
      (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Set.Ico ((k : ℝ) * (h : ℝ)) (((k + 1 : ℤ) : ℝ) * (h : ℝ))) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hxi.2, hxj.1, mul_le_mul_of_nonneg_right
        (show ((i + 1 : ℤ) : ℝ) ≤ (j : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hlt) hh.le]
    · linarith [hxj.2, hxi.1, mul_le_mul_of_nonneg_right
        (show ((j + 1 : ℤ) : ℝ) ≤ (i : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt) hh.le]
  have hg_aem : AEMeasurable g volume := (funext hg_eq) ▸
    ((((locallyIntegrable_spatialShift_iff (h : ℝ) v).mpr hv).sub
      hv).aestronglyMeasurable).eNorm
  have hsplit : ∫⁻ x : ℝ, g x =
      ∫⁻ y in Set.Ico (0 : ℝ) (h : ℝ), ∑' k : ℤ, g (y + (k : ℝ) * (h : ℝ)) := by
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := volume), ← hcover,
        lintegral_iUnion (s := fun k : ℤ ↦
          Set.Ico ((k : ℝ) * (h : ℝ)) (((k + 1 : ℤ) : ℝ) * (h : ℝ)))
          (fun _ ↦ measurableSet_Ico) hdisj]
    refine (tsum_congr fun k ↦ ?_).trans (lintegral_tsum
      (f := fun (k : ℤ) (y : ℝ) ↦ g (y + (k : ℝ) * (h : ℝ))) fun k ↦
        (((measurePreserving_add_right volume ((k : ℝ) * (h : ℝ))).aemeasurable_comp_iff
          (Homeomorph.addRight _).measurableEmbedding).mpr hg_aem).restrict).symm
    have hpre : (fun y : ℝ ↦ y + (k : ℝ) * (h : ℝ)) ⁻¹'
        Set.Ico ((k : ℝ) * (h : ℝ)) (((k + 1 : ℤ) : ℝ) * (h : ℝ)) = Set.Ico 0 (h : ℝ) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico, Int.cast_add, Int.cast_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp := (measurePreserving_add_right volume ((k : ℝ) * (h : ℝ))).restrict_preimage
      (s := Set.Ico ((k : ℝ) * (h : ℝ)) (((k + 1 : ℤ) : ℝ) * (h : ℝ))) measurableSet_Ico
    rw [hpre] at hmp
    exact (hmp.lintegral_comp_emb (Homeomorph.addRight _).measurableEmbedding g).symm
  rw [hsplit]
  have hpw : ∀ y : ℝ, ∑' k : ℤ, g (y + (k : ℝ) * (h : ℝ)) ≤ eVariationOn v Set.univ := fun y ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun (s : Finset ℤ) ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    let a : ℤ := s.min' hne
    let b : ℤ := s.max' hne
    let u_pts : ℕ → ℝ := fun i ↦ y + ((a - 1 + (i : ℤ) : ℤ) : ℝ) * (h : ℝ)
    have hu_mono : Monotone u_pts := fun i j hij ↦ by dsimp only [u_pts]; gcongr
    calc ∑ k ∈ s, g (y + (k : ℝ) * (h : ℝ))
        ≤ ∑ k ∈ Finset.Icc a b, g (y + (k : ℝ) * (h : ℝ)) :=
          Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_Icc.mpr ⟨s.min'_le k hk, s.le_max' k hk⟩
      _ = ∑ i ∈ Finset.range (b - a + 1).toNat, edist (v (u_pts (i + 1))) (v (u_pts i)) := by
          refine Finset.sum_bij (fun k _ ↦ (k - a).toNat)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
            (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
            (fun i hi ↦ by
              rw [Finset.mem_range] at hi
              exact ⟨a + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              have hk1 : a - 1 + (((k - a).toNat + 1 : ℕ) : ℤ) = k := by omega
              have hk0 : a - 1 + ((k - a).toNat : ℤ) = k - 1 := by omega
              dsimp only [g, u_pts]; rw [hk1, hk0, Int.cast_sub, Int.cast_one]; congr 2; ring
      _ ≤ eVariationOn v Set.univ := eVariationOn.sum_le hu_mono (fun _ ↦ Set.mem_univ _)
  exact (lintegral_mono hpw).trans_eq
    (by rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm])

end DistributionalTVBridge

/-! ### Section 2: 1D Finite-Speed Cone Transport and Two-Flux Interval Bound -/

section ConeTransport

private lemma tendsto_integral_abs_of_tendsto_eLpNorm {u : ℝ → ℝ → ℝ}
    (hu_loc : ∀ t ≥ 0, LocallyIntegrable (u t) volume) {K : Set ℝ} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (htend : Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|) (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
  have htr : Filter.Tendsto
      (fun t ↦ (eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K)).toReal)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  refine htr.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have hi : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
    ((hu_loc t ht).integrableOn_isCompact hK).sub ((hu_loc t₀ ht₀).integrableOn_isCompact hK)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]

private lemma cone_slice_continuousOn {W : ℝ → ℝ → ℝ}
    (hW_loc : ∀ t ≥ 0, LocallyIntegrable (W t) volume)
    (hW_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ ∫ x in K, |W t x - W t₀ x|) (nhdsWithin t₀ (Set.Ici 0)) (nhds 0))
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    {R_supp : ℝ} (hψ_supp : ∀ t ≥ 0, ∀ x, R_supp < |x| → ψ (t, x) = 0) :
    ContinuousOn (fun t ↦ ∫ x : ℝ, W t x * ψ (t, x)) (Set.Ici 0) := by
  intro t₀ ht₀
  let K : Set ℝ := Metric.closedBall 0 (max R_supp 0)
  have hK_comp : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hψ_out : ∀ t ≥ 0, ∀ x ∉ K, W t x * ψ (t, x) = 0 := fun t ht x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    simp [hψ_supp t ht x (by linarith [le_max_left R_supp 0])]
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨Mψ, hMψ⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).exists_bound_of_continuousOn
      hψ_cont.continuousOn
  let Cψ : ℝ := max Mψ 0 + 1
  have hCψ_pos : 0 < Cψ := by positivity
  have huc := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).uniformContinuousOn_of_continuous
      hψ_cont.continuousOn)
  have hi_0 := (hW_loc t₀ ht₀).integrableOn_isCompact hK_comp
  let I₀ : ℝ := (∫ x in K, |W t₀ x|) + 1
  have hI₀_pos : 0 < I₀ :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := huc (ε / (2 * I₀)) (div_pos hε (by positivity))
  have hmem : {t | ∫ x in K, |W t x - W t₀ x| < ε / (2 * Cψ)} ∈ nhdsWithin t₀ (Set.Ici 0) :=
    (hW_cont K hK_comp t₀ ht₀).eventually (Iio_mem_nhds (div_pos hε (by positivity)))
  obtain ⟨δ_W, hδ_W_pos, hδ_W⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨min δ_W (min δ_ψ 1), lt_min hδ_W_pos (lt_min hδ_ψ_pos zero_lt_one), fun t ht hdist ↦ ?_⟩
  have ht_W : ∫ x in K, |W t x - W t₀ x| < ε / (2 * Cψ) :=
    hδ_W ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)), ht⟩
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := by
      simpa [Real.dist_eq] using hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp h1).2]
  have ht_ψ : dist t t₀ < δ_ψ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  rw [Real.dist_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hψ_out t ht),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hψ_out t₀ ht₀)]
  have hi_t := (hW_loc t ht).integrableOn_isCompact hK_comp
  have hi_prod : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ + 1), IntegrableOn (W s) K volume →
      IntegrableOn (fun x ↦ W s x * ψ (s, x)) K volume := fun s hs hi ↦
    Integrable.mono (hi.norm.const_mul Cψ) (hi.aestronglyMeasurable.mul
      ((hψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hCψ_pos.le (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMψ (s, x) ⟨hs, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0]))
          (norm_nonneg _))
  have hi_tp := hi_prod t ⟨ht, ht_le⟩ hi_t
  have hi_0p := hi_prod t₀ ⟨ht₀, by linarith⟩ hi_0
  rw [← integral_sub hi_tp hi_0p, ← Real.norm_eq_abs]
  have hi_diff : IntegrableOn (fun x ↦ |W t x - W t₀ x|) K volume := (hi_t.sub hi_0).abs
  have hbound : ∫ x in K, ‖W t x * ψ (t, x) - W t₀ x * ψ (t₀, x)‖ ≤
      Cψ * (∫ x in K, |W t x - W t₀ x|) + (ε / (2 * I₀)) * ∫ x in K, |W t₀ x| := by
    calc ∫ x in K, ‖W t x * ψ (t, x) - W t₀ x * ψ (t₀, x)‖
        ≤ ∫ x in K, (Cψ * |W t x - W t₀ x| + (ε / (2 * I₀)) * |W t₀ x|) := by
          refine setIntegral_mono_on (hi_tp.sub hi_0p).norm
            ((hi_diff.const_mul Cψ).add (hi_0.abs.const_mul (ε / (2 * I₀))))
            measurableSet_closedBall fun x hx ↦ ?_
          have hψt : |ψ (t, x)| ≤ Cψ :=
            (hMψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0])
          have hψd : |ψ (t, x) - ψ (t₀, x)| ≤ ε / (2 * I₀) := by
            have hd := hδ_ψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩ (t₀, x) ⟨⟨ht₀, by linarith⟩, hx⟩
              (by rw [Prod.dist_eq, dist_self]; exact max_lt ht_ψ hδ_ψ_pos)
            rw [Real.dist_eq] at hd; exact hd.le
          rw [show W t x * ψ (t, x) - W t₀ x * ψ (t₀, x) =
              (W t x - W t₀ x) * ψ (t, x) + W t₀ x * (ψ (t, x) - ψ (t₀, x)) by ring,
            Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hψt (abs_nonneg _))
            (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hψd (abs_nonneg _)))
      _ = Cψ * (∫ x in K, |W t x - W t₀ x|) + (ε / (2 * I₀)) * ∫ x in K, |W t₀ x| := by
          rw [integral_add (hi_diff.const_mul Cψ) (hi_0.abs.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : Cψ * (∫ x in K, |W t x - W t₀ x|) < ε / 2 :=
    (mul_lt_mul_of_pos_left ht_W hCψ_pos).trans_eq (by field_simp)
  have h2 : (ε / (2 * I₀)) * ∫ x in K, |W t₀ x| < ε / 2 :=
    (mul_lt_mul_of_pos_left (by dsimp only [I₀]; linarith : ∫ x in K, |W t₀ x| < I₀)
      (div_pos hε (by positivity))).trans_eq (by field_simp)
  exact (norm_integral_le_integral_norm _).trans_lt (by linarith)

private lemma ramp_kernel_avg_approx {α G : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α)
    (hα_d_nn : ∀ s, 0 ≤ deriv α s) (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Set.Ioo (0 : ℝ) 1) (hG_cont : ContinuousOn G (Set.Ici 0))
    {a c₀ h η : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hosc : ∀ t ∈ Set.Icc a (a + h), |G t - c₀| ≤ η) :
    Integrable (fun t ↦ (h⁻¹ * deriv α ((t - a) / h)) * G t) volume ∧
      |(∫ t : ℝ, (h⁻¹ * deriv α ((t - a) / h)) * G t) - c₀| ≤ η := by
  have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  let g : ℝ → ℝ := fun t ↦ h⁻¹ * deriv α ((t - a) / h)
  have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ mul_nonneg (inv_nonneg.mpr hh.le) (hα_d_nn _)
  have hg_cont : Continuous g := continuous_const.mul ((hα1_cd.continuous_deriv le_rfl).comp
    ((continuous_id.sub continuous_const).div_const h))
  have hg_out_oc : ∀ t ∉ Set.Ioc a (a + h), g t = 0 := fun t ht ↦
    mul_eq_zero_of_right _ (eq_zero_of_notMem_tsupport fun hm ↦ ht (by
      have hoo := hα_ts hm; rw [Set.mem_Ioo, lt_div_iff₀ hh, div_lt_iff₀ hh] at hoo
      exact ⟨by linarith, by linarith⟩))
  have hg_out : ∀ t ∉ Set.Icc a (a + h), g t = 0 := fun t ht ↦
    hg_out_oc t fun hm ↦ ht (Set.Ioc_subset_Icc_self hm)
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦
      Classical.byContradiction fun hnt ↦ Function.mem_support.mp ht (hg_out t hnt))
  have hg_one : ∫ t : ℝ, g t = 1 := by
    have hcomp : ∀ t : ℝ, HasDerivAt (fun s ↦ α ((s - a) / h)) (g t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ (s - a) / h) (1 / h) t :=
        ((hasDerivAt_id t).sub_const a).div_const h
      simpa only [g, Function.comp_def, one_div, mul_comm] using
        (hα1_cd.differentiable one_ne_zero ((t - a) / h)).hasDerivAt.comp t h1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_out_oc,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp t)
        (Continuous.intervalIntegrable (by fun_prop) a (a + h)),
      show (a + h - a) / h = 1 by field_simp; ring, show (a - a) / h = 0 by simp,
      hα1 1 le_rfl, hα0 0 le_rfl, sub_zero]
  have hgG_int : Integrable (fun t ↦ g t * G t) volume := by
    have hio : IntegrableOn (fun t ↦ g t * G t) (Set.Icc a (a + h)) volume :=
      (hg_cont.continuousOn.mul (hG_cont.mono fun t ht ↦
        Set.mem_Ici.mpr (by linarith [ht.1]))).integrableOn_compact isCompact_Icc
    rw [← integrable_indicator_iff measurableSet_Icc] at hio
    exact hio.congr (Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Icc a (a + h) <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht, hg_out])
  refine ⟨hgG_int, ?_⟩
  have hrew : (∫ t : ℝ, g t * G t) - c₀ = ∫ t : ℝ, g t * (G t - c₀) := by
    calc (∫ t : ℝ, g t * G t) - c₀
        = (∫ t : ℝ, g t * G t) - (∫ t : ℝ, g t) * c₀ := by rw [hg_one, one_mul]
      _ = (∫ t : ℝ, g t * G t) - ∫ t : ℝ, g t * c₀ := by rw [integral_mul_const]
      _ = ∫ t : ℝ, g t * (G t - c₀) := by
          rw [← integral_sub hgG_int (hg_int.mul_const _)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)
  rw [hrew, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hgG_int.sub (hg_int.mul_const _) |>.congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)).norm
      (hg_int.mul_const η) fun t ↦ ?_).trans_eq (by rw [integral_mul_const, hg_one, one_mul]))
  dsimp only
  by_cases ht : t ∈ Set.Icc a (a + h)
  · rw [norm_mul, Real.norm_of_nonneg (hg_nn t), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hosc t ht) (hg_nn t)
  · simp [hg_out t ht]

private lemma cone_1d_transport_bound {W₀ : ℝ → ℝ} {W Q : ℝ → ℝ → ℝ}
    {B_W L T err : ℝ} (hBW : 0 ≤ B_W) (hL : 0 ≤ L) (hT : 0 < T)
    (hW_nn : ∀ t ≥ 0, ∀ x, 0 ≤ W t x) (hW₀_loc : LocallyIntegrable W₀ volume)
    (hW_loc : ∀ t ≥ 0, LocallyIntegrable (W t) volume) (hW_zero : W 0 =ᵐ[volume] W₀)
    (hW_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ ∫ x in K, |W t x - W t₀ x|) (nhdsWithin t₀ (Set.Ici 0)) (nhds 0))
    (hW_m : AEStronglyMeasurable (Function.uncurry W)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hQ_m : AEStronglyMeasurable (Function.uncurry Q)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hW_bd : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), W p.1 p.2 ≤ B_W)
    (hQ_bd : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |Q p.1 p.2| ≤ L * W p.1 p.2)
    (hineq : ∀ φ : ℝ × ℝ → ℝ,
      IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ →
      tsupport φ ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.univ →
      (∀ t x, φ (t, x) ≤ (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦ 1) t) →
      0 ≤ (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (W p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Q p.1 p.2 * deriv (fun x ↦ φ (p.1, x)) p.2)) + err)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, W T x ≤ (∫ x in Set.Icc (a - L * T) (b + L * T), W₀ x) + err := by
  let c : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hLT : 0 ≤ L * T := mul_nonneg hL hT.le
  have hsub_δ : ∀ δ : ℝ, 0 < δ → ∫ x in Set.Icc a b, W T x ≤
      (∫ x in Set.Icc (a - L * T - 2 * δ) (b + L * T + 2 * δ), W₀ x) + err := by
    intro δ hδ_pos
    obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
    have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
    have hα_mono : Monotone α :=
      monotone_of_deriv_nonneg (hα1_cd.differentiable one_ne_zero) hα_d_nn
    let β : ℝ → ℝ := fun r ↦ 1 - α r
    have hβ_cd : ContDiff ℝ ∞ β := contDiff_const.sub hα_cd
    have hβ1_cd : ContDiff ℝ 1 β := hβ_cd.of_le (by simp)
    let R_p : ℝ := R + δ
    let rε : ℝ → ℝ := fun x ↦ √((x - c) ^ 2 + δ ^ 2)
    have hrε_pos : ∀ x, 0 < (x - c) ^ 2 + δ ^ 2 := fun _ ↦ by positivity
    have hrε_cd : ContDiff ℝ ∞ rε :=
      (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt fun x ↦ (hrε_pos x).ne'
    have hrε_deriv : ∀ x, HasDerivAt rε ((x - c) / √((x - c) ^ 2 + δ ^ 2)) x ∧
        |deriv rε x| ≤ 1 := fun x ↦ by
      have hsq : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2 + δ ^ 2) (2 * (x - c)) x := by
        simpa using (((hasDerivAt_id x).sub_const c).pow 2).add_const (δ ^ 2)
      have hd : HasDerivAt rε ((x - c) / √((x - c) ^ 2 + δ ^ 2)) x := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_sqrt (hrε_pos x).ne').comp x hsq).congr_deriv (by
            have hrt : √((x - c) ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hrε_pos x)).ne'
            field_simp)
      refine ⟨hd, ?_⟩
      rw [hd.deriv, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hrε_pos x)),
        div_le_one (Real.sqrt_pos.mpr (hrε_pos x))]
      exact (Real.sqrt_sq_eq_abs (x - c)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
    let ψ : ℝ × ℝ → ℝ := fun p ↦ β ((rε p.2 - (R_p + L * (T - p.1))) / δ)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      hβ_cd.comp (((hrε_cd.comp contDiff_snd).sub
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst)))).div_const δ)
    have hψ1_cd : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
    have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ by
      dsimp only [ψ, β]; linarith [(hα_01 ((rε p.2 - (R_p + L * (T - p.1))) / δ)).2]
    have hψ_le1 : ∀ p, ψ p ≤ 1 := fun p ↦ by
      dsimp only [ψ, β]; linarith [(hα_01 ((rε p.2 - (R_p + L * (T - p.1))) / δ)).1]
    let R_supp : ℝ := |c| + (R_p + L * T + δ)
    have hψ_supp : ∀ t ≥ 0, ∀ x, R_supp < |x| → ψ (t, x) = 0 := fun t ht x hx ↦ by
      have hnx : R_p + L * T + δ < |x - c| := by
        have htr := abs_add_le (x - c) c; rw [sub_add_cancel] at htr
        dsimp only [R_supp] at hx; linarith
      have hr : R_p + L * (T - t) + δ ≤ rε x := by
        have h1 : |x - c| ≤ rε x := (Real.sqrt_sq_eq_abs (x - c)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
        linarith [mul_le_mul_of_nonneg_left (by linarith : T - t ≤ T) hL]
      dsimp only [ψ, β]; rw [hα1 _ ((one_le_div hδ_pos).mpr (by linarith)), sub_self]
    let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    have hW_nn_ae : ∀ᵐ p ∂volume.restrict D, 0 ≤ W p.1 p.2 :=
      (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun p hp ↦
        hW_nn p.1 hp.1.le p.2
    have hcone_nonpos : ∀ᵐ p ∂volume.restrict D,
        W p.1 p.2 * deriv (fun t ↦ ψ (t, p.2)) p.1 +
          Q p.1 p.2 * deriv (fun x ↦ ψ (p.1, x)) p.2 ≤ 0 := by
      filter_upwards [hQ_bd, hW_nn_ae] with p hQb hWn
      let s : ℝ := (rε p.2 - (R_p + L * (T - p.1))) / δ
      have hβd : deriv β s = -deriv α s :=
        ((hα1_cd.differentiable one_ne_zero s).hasDerivAt.const_sub 1).deriv
      have hdt : deriv (fun t ↦ ψ (t, p.2)) p.1 = deriv β s * (L / δ) := by
        have h1 : HasDerivAt (fun t ↦ (rε p.2 - (R_p + L * (T - t))) / δ) (L / δ) p.1 :=
          (((((hasDerivAt_id p.1).const_sub T).const_mul L).const_add R_p).const_sub
            (rε p.2) |>.div_const δ).congr_deriv (by ring)
        exact ((hβ1_cd.differentiable one_ne_zero s).hasDerivAt.comp p.1 h1).deriv
      have hdx : deriv (fun x ↦ ψ (p.1, x)) p.2 = deriv β s * (deriv rε p.2 / δ) := by
        have h1 : HasDerivAt (fun x ↦ (rε x - (R_p + L * (T - p.1))) / δ)
            (deriv rε p.2 / δ) p.2 :=
          (((hrε_deriv p.2).1.deriv ▸ (hrε_deriv p.2).1).sub_const _).div_const δ
        exact ((hβ1_cd.differentiable one_ne_zero s).hasDerivAt.comp p.2 h1).deriv
      rw [hdt, hdx, hβd, show W p.1 p.2 * (-deriv α s * (L / δ)) +
          Q p.1 p.2 * (-deriv α s * (deriv rε p.2 / δ)) =
          -(deriv α s / δ) * (L * W p.1 p.2 + Q p.1 p.2 * deriv rε p.2) by ring]
      have hprod : |Q p.1 p.2 * deriv rε p.2| ≤ L * W p.1 p.2 := by
        rw [abs_mul]
        exact (mul_le_mul hQb (hrε_deriv p.2).2 (abs_nonneg _)
          (mul_nonneg hL hWn)).trans_eq (mul_one _)
      have hcoeff : 0 ≤ deriv α s / δ := div_nonneg (hα_d_nn s) hδ_pos.le
      nlinarith [(abs_le.mp hprod).1]
    let G : ℝ → ℝ := fun t ↦ ∫ x : ℝ, W t x * ψ (t, x)
    have hG_cont : ContinuousOn G (Set.Ici 0) :=
      cone_slice_continuousOn hW_loc hW_cont hψ_cd.continuous hψ_supp
    have hGT_le_G0 : G T ≤ G 0 + err := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨h₁, hh₁_pos, hh₁⟩ :=
        (Metric.continuousWithinAt_iff.mp (hG_cont 0 le_rfl)) (η / 2) (by positivity)
      obtain ⟨h₂, hh₂_pos, hh₂⟩ :=
        (Metric.continuousWithinAt_iff.mp (hG_cont T hT.le)) (η / 2) (by positivity)
      let h : ℝ := min (T / 4) (min (h₁ / 3) (h₂ / 3))
      have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have hh_T4 : h ≤ T / 4 := min_le_left _ _
      have hh_h₁ : 2 * h < h₁ := by
        linarith [show h ≤ h₁ / 3 from (min_le_right _ _).trans (min_le_left _ _)]
      have hh_h₂ : 2 * h < h₂ := by
        linarith [show h ≤ h₂ / 3 from (min_le_right _ _).trans (min_le_right _ _)]
      let χ : ℝ → ℝ := fun t ↦ α ((t - h) / h) - α ((t - (T - 2 * h)) / h)
      have hχ_cd : ContDiff ℝ ∞ χ :=
        (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const h)).sub
          (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const h))
      have hχ1_cd : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
      have hχ_nn : ∀ t, 0 ≤ χ t := fun t ↦
        sub_nonneg.mpr (hα_mono (div_le_div_of_nonneg_right (by linarith) hh_pos.le))
      have hχ_le1 : ∀ t, χ t ≤ 1 := fun t ↦ by
        dsimp only [χ]; linarith [(hα_01 ((t - h) / h)).2, (hα_01 ((t - (T - 2 * h)) / h)).1]
      have hχ_zero : ∀ t ∉ Set.Icc h (T - h), χ t = 0 := fun t ht ↦ by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt
        · dsimp only [χ]
          rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le),
            hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le), sub_self]
        · dsimp only [χ]
          rw [hα1 _ ((one_le_div hh_pos).mpr (by linarith)),
            hα1 _ ((one_le_div hh_pos).mpr (by linarith)), sub_self]
      have hχ_deriv : ∀ t, deriv χ t =
          h⁻¹ * deriv α ((t - h) / h) - h⁻¹ * deriv α ((t - (T - 2 * h)) / h) := fun t ↦ by
        have hd : ∀ a₀, HasDerivAt (fun s ↦ α ((s - a₀) / h))
            (h⁻¹ * deriv α ((t - a₀) / h)) t := fun a₀ ↦ by
          have h1 : HasDerivAt (fun s ↦ (s - a₀) / h) (1 / h) t :=
            ((hasDerivAt_id t).sub_const a₀).div_const h
          simpa only [Function.comp_def, one_div, mul_comm] using
            (hα1_cd.differentiable one_ne_zero ((t - a₀) / h)).hasDerivAt.comp t h1
        exact ((hd h).sub (hd (T - 2 * h))).deriv
      let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p
      let Kφ : Set (ℝ × ℝ) := Set.Icc h (T - h) ×ˢ Metric.closedBall 0 (max R_supp 0)
      have hKφ_comp : IsCompact Kφ := isCompact_Icc.prod (ProperSpace.isCompact_closedBall _ _)
      have hφ_supp : tsupport φ ⊆ Kφ :=
        closure_minimal (fun p hp ↦ by
          have ht_in : p.1 ∈ Set.Icc h (T - h) := Classical.byContradiction fun hnt ↦
            Function.mem_support.mp hp (by simp [φ, hχ_zero p.1 hnt])
          refine ⟨ht_in, Classical.byContradiction fun hnx ↦ Function.mem_support.mp hp ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnx
          simp [φ, hψ_supp p.1 (by linarith [ht_in.1]) p.2
            (by linarith [le_max_left R_supp 0])]) hKφ_comp.isClosed
      have hφ_T : tsupport φ ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.univ := fun p hp ↦
        ⟨⟨lt_of_lt_of_le hh_pos (hφ_supp hp).1.1,
          lt_of_le_of_lt (hφ_supp hp).1.2 (by linarith)⟩, trivial⟩
      have hφ_test : IsNonnegSmoothCompactTestOn D φ :=
        ⟨⟨(hχ_cd.comp contDiff_fst).mul hψ_cd,
          HasCompactSupport.of_support_subset_isCompact hKφ_comp
            (subset_tsupport φ |>.trans hφ_supp),
          fun p hp ↦ ⟨(hφ_T hp).1.1, trivial⟩⟩,
          fun p ↦ mul_nonneg (hχ_nn p.1) (hψ_nn p)⟩
      have hφ_le_ind : ∀ t x, φ (t, x) ≤ (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦ 1) t :=
        fun t x ↦ by
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
          · rw [Set.indicator_of_mem ht]
            exact (mul_le_of_le_one_right (hχ_nn t) (hψ_le1 (t, x))).trans (hχ_le1 t)
          · rw [Set.indicator_of_notMem ht]
            exact le_of_eq (by simp [φ, hχ_zero t fun hm ↦
              ht ⟨lt_of_lt_of_le hh_pos hm.1, lt_of_le_of_lt hm.2 (by linarith)⟩])
      have hdoub := hineq φ hφ_test hφ_T hφ_le_ind
      have hle_ae : (fun p : ℝ × ℝ ↦
            W p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Q p.1 p.2 * deriv (fun x ↦ φ (p.1, x)) p.2)
          ≤ᵐ[volume.restrict D] fun p ↦ deriv χ p.1 * (W p.1 p.2 * ψ p) := by
        filter_upwards [hcone_nonpos] with p hp
        have hdt : deriv (fun t ↦ φ (t, p.2)) p.1 =
            deriv χ p.1 * ψ p + χ p.1 * deriv (fun t ↦ ψ (t, p.2)) p.1 :=
          (((hχ1_cd.differentiable one_ne_zero p.1).hasDerivAt).mul
            (((hψ1_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
              one_ne_zero p.1).hasDerivAt)).deriv
        have hdx : deriv (fun x ↦ φ (p.1, x)) p.2 =
            χ p.1 * deriv (fun x ↦ ψ (p.1, x)) p.2 :=
          ((((hψ1_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
            one_ne_zero p.2).hasDerivAt).const_mul (χ p.1)).deriv
        rw [hdt, hdx]; nlinarith [hχ_nn p.1]
      have hχd_zero : ∀ t ∉ Set.Icc h (T - h), deriv χ t = 0 := fun t ht ↦
        deriv_eq_zero_of_notMem_tsupport fun hm ↦ ht
          (closure_minimal (fun s hs ↦ Classical.byContradiction fun hns ↦
            Function.mem_support.mp hs (hχ_zero s hns)) isClosed_Icc hm)
      have hχψ_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv χ p.1 * ψ p) :=
        HasCompactSupport.of_support_subset_isCompact hKφ_comp fun p hp ↦ by
          have ht : p.1 ∈ Set.Icc h (T - h) := Classical.byContradiction fun hnt ↦
            Function.mem_support.mp hp (by simp [hχd_zero _ hnt])
          refine ⟨ht, Classical.byContradiction fun hnx ↦ Function.mem_support.mp hp ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnx
          change deriv χ p.1 * ψ (p.1, p.2) = 0
          rw [hψ_supp p.1 (by linarith [ht.1]) p.2 (by linarith [le_max_left R_supp 0]), mul_zero]
      have hdom_rhs : IntegrableOn (fun p : ℝ × ℝ ↦ deriv χ p.1 * (W p.1 p.2 * ψ p)) D volume := by
        refine ((((hχ1_cd.continuous_deriv le_rfl).comp continuous_fst).mul hψ_cd.continuous
          ).integrable_of_hasCompactSupport hχψ_cs |>.integrableOn.norm.const_mul B_W).mono
          (((hχ1_cd.continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul
            (hW_m.mul hψ_cd.continuous.aestronglyMeasurable)) ?_
        filter_upwards [hW_bd, hW_nn_ae] with p hp hWn
        dsimp only [Pi.mul_apply, Function.uncurry]
        rw [show deriv χ p.1 * (W p.1 p.2 * ψ p) = W p.1 p.2 * (deriv χ p.1 * ψ p) by ring,
          norm_mul, Real.norm_of_nonneg hWn,
          Real.norm_of_nonneg (mul_nonneg hBW (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      have hdom_lhs : IntegrableOn (fun p : ℝ × ℝ ↦
          W p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Q p.1 p.2 * deriv (fun x ↦ φ (p.1, x)) p.2) D volume := by
        have hd_t := (integrable_deriv_t_smoothCompactTest hφ_test.isSmoothCompactTestOn
          ).integrableOn (s := D)
        have hd_x := (integrable_deriv_x_smoothCompactTest hφ_test.isSmoothCompactTestOn
          ).integrableOn (s := D)
        refine (Integrable.mono (hd_t.norm.const_mul B_W) (hW_m.mul hd_t.aestronglyMeasurable)
          ?_).add (Integrable.mono (hd_x.norm.const_mul (L * B_W))
            (hQ_m.mul hd_x.aestronglyMeasurable) ?_)
        · filter_upwards [hW_bd, hW_nn_ae] with p hp hWn
          change ‖W p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1‖ ≤
            ‖B_W * ‖deriv (fun t ↦ φ (t, p.2)) p.1‖‖
          rw [norm_mul, Real.norm_of_nonneg hWn,
            Real.norm_of_nonneg (mul_nonneg hBW (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        · filter_upwards [hQ_bd, hW_bd] with p hQb hWb
          change ‖Q p.1 p.2 * deriv (fun x ↦ φ (p.1, x)) p.2‖ ≤
            ‖(L * B_W) * ‖deriv (fun x ↦ φ (p.1, x)) p.2‖‖
          rw [norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg hL hBW) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            (hQb.trans (mul_le_mul_of_nonneg_left hWb hL)) (norm_nonneg _)
      have hstep : 0 ≤ (∫ t : ℝ, deriv χ t * G t) + err := by
        have hfub : ∫ p in D, deriv χ p.1 * (W p.1 p.2 * ψ p) = ∫ t : ℝ, deriv χ t * G t := by
          have hmp : (volume : Measure (ℝ × ℝ)).restrict D =
              (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
            rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
          rw [hmp, integral_prod _ (hmp ▸ hdom_rhs),
            integral_congr_ae (Filter.Eventually.of_forall fun t ↦
              integral_const_mul (deriv χ t) _)]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            simp [hχd_zero t fun hm ↦ ht (lt_of_lt_of_le hh_pos hm.1)]
        linarith [integral_mono_ae hdom_lhs hdom_rhs hle_ae]
      obtain ⟨hi₁, hb₁⟩ := ramp_kernel_avg_approx hα_cd hα_d_nn hα0 hα1 hα_ts hG_cont
        (c₀ := G 0) hh_pos.le hh_pos fun t ht ↦
          (hh₁ (Set.mem_Ici.mpr (by linarith [ht.1])) (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.2])).le
      obtain ⟨hi₂, hb₂⟩ := ramp_kernel_avg_approx hα_cd hα_d_nn hα0 hα1 hα_ts hG_cont
        (a := T - 2 * h) (c₀ := G T) (by linarith) hh_pos fun t ht ↦
          (hh₂ (Set.mem_Ici.mpr (by linarith [ht.1]))
            (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
                linarith [ht.1])).le
      have hsplit : ∫ t : ℝ, deriv χ t * G t =
          (∫ t : ℝ, (h⁻¹ * deriv α ((t - h) / h)) * G t) -
            ∫ t : ℝ, (h⁻¹ * deriv α ((t - (T - 2 * h)) / h)) * G t := by
        rw [show (fun t ↦ deriv χ t * G t) = fun t ↦
          (h⁻¹ * deriv α ((t - h) / h)) * G t - (h⁻¹ * deriv α ((t - (T - 2 * h)) / h)) * G t from
          funext fun t ↦ by rw [hχ_deriv t]; ring, integral_sub hi₁ hi₂]
      linarith [(abs_le.mp hb₁).2, (abs_le.mp hb₂).1]
    have hIcc_le_GT : ∫ x in Set.Icc a b, W T x ≤ G T := by
      have hψT_one : ∀ x ∈ Set.Icc a b, ψ (T, x) = 1 := fun x hx ↦ by
        have hxc : |x - c| ≤ R := abs_le.mpr ⟨by dsimp only [c, R]; linarith [hx.1],
          by dsimp only [c, R]; linarith [hx.2]⟩
        have hr_le : rε x ≤ R_p := by
          have hsq : (x - c) ^ 2 + δ ^ 2 ≤ (|x - c| + δ) ^ 2 := by
            nlinarith [abs_nonneg (x - c), sq_abs (x - c), hδ_pos]
          have h1 : √((x - c) ^ 2 + δ ^ 2) ≤ |x - c| + δ :=
            (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          dsimp only [rε, R_p]; linarith
        dsimp only [ψ, β]
        rw [sub_self, mul_zero, add_zero,
          hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le), sub_zero]
      have hGT_int : Integrable (fun x : ℝ ↦ W T x * ψ (T, x)) volume := by
        let K := Metric.closedBall (0 : ℝ) (max R_supp 0)
        refine (((hW_loc T hT.le).integrableOn_isCompact
          (ProperSpace.isCompact_closedBall 0 (max R_supp 0))).integrable_indicator
          measurableSet_closedBall).mono (((hW_loc T hT.le).aestronglyMeasurable).mul
          (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx,
            Real.norm_of_nonneg (mul_nonneg (hW_nn T hT.le x) (hψ_nn (T, x))),
            Real.norm_of_nonneg (hW_nn T hT.le x)]
          exact mul_le_of_le_one_right (hW_nn T hT.le x) (hψ_le1 (T, x))
        · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
          simp [hψ_supp T hT.le x (by linarith [le_max_left R_supp 0])]
      calc ∫ x in Set.Icc a b, W T x
          = ∫ x in Set.Icc a b, W T x * ψ (T, x) :=
            setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by rw [hψT_one x hx, mul_one]
        _ ≤ G T := setIntegral_le_integral hGT_int
            (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hW_nn T hT.le x) (hψ_nn (T, x)))
    have hG0_le_Icc : G 0 ≤ ∫ x in Set.Icc (a - L * T - 2 * δ) (b + L * T + 2 * δ), W₀ x := by
      let Sδ := Set.Icc (a - L * T - 2 * δ) (b + L * T + 2 * δ)
      have hψ0_out : ∀ x ∉ Sδ, W 0 x * ψ (0, x) = 0 := fun x hx ↦ by
        simp only [Sδ, Set.mem_Icc, not_and_or, not_le] at hx
        have hgt : R + L * T + 2 * δ < |x - c| := by
          rcases hx with h1 | h2
          · have hneg : x - c < 0 := by dsimp only [c]; linarith
            rw [abs_of_neg hneg]; dsimp only [c, R]; linarith
          · have hpos : 0 < x - c := by dsimp only [c]; linarith
            rw [abs_of_pos hpos]; dsimp only [c, R]; linarith
        have hr : |x - c| ≤ rε x := (Real.sqrt_sq_eq_abs (x - c)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
        have hge1 : 1 ≤ (rε x - (R_p + L * (T - 0))) / δ := by
          rw [sub_zero, one_le_div hδ_pos]; dsimp only [R_p] at *; linarith
        dsimp only [ψ, β]; rw [hα1 _ hge1, sub_self, mul_zero]
      have hi_0 : IntegrableOn (W 0) Sδ volume :=
        (hW_loc 0 le_rfl).integrableOn_isCompact isCompact_Icc
      have hi_lhs : IntegrableOn (fun x ↦ W 0 x * ψ (0, x)) Sδ volume :=
        Integrable.mono hi_0 (hi_0.aestronglyMeasurable.mul
          (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hW_nn 0 le_rfl x) (hψ_nn (0, x))),
              Real.norm_of_nonneg (hW_nn 0 le_rfl x)]
            exact mul_le_of_le_one_right (hW_nn 0 le_rfl x) (hψ_le1 (0, x)))
      dsimp only [G]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ0_out]
      exact (integral_mono hi_lhs hi_0 fun x ↦
        mul_le_of_le_one_right (hW_nn 0 le_rfl x) (hψ_le1 _)).trans_eq
        (integral_congr_ae (ae_restrict_of_ae hW_zero))
    linarith
  let δn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let Sn : ℕ → Set ℝ := fun n ↦ Set.Icc (a - L * T - 2 * δn n) (b + L * T + 2 * δn n)
  let S : Set ℝ := Set.Icc (a - L * T) (b + L * T)
  let S₀ : Set ℝ := Set.Icc (a - L * T - 2) (b + L * T + 2)
  have hSn_sub : ∀ n, Sn n ⊆ S₀ := fun n x hx ↦ by
    have h1 : δn n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hi_S₀ : IntegrableOn W₀ S₀ volume := hW₀_loc.integrableOn_isCompact isCompact_Icc
  have hi_S₀_abs : IntegrableOn (fun x ↦ |W₀ x|) S₀ volume := hi_S₀.abs
  have h2lim : Filter.Tendsto (fun n ↦ 2 * δn n) Filter.atTop (nhds 0) := by
    simpa [δn, one_div] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_δ : Filter.Tendsto (fun n ↦ ∫ x in Sn n, W₀ x) Filter.atTop
      (nhds (∫ x in S, W₀ x)) := by
    have h1 : (fun n ↦ ∫ x in Sn n, W₀ x) = fun n ↦ ∫ x, Set.indicator (Sn n) W₀ x :=
      funext fun _ ↦ (integral_indicator measurableSet_Icc).symm
    rw [h1, ← integral_indicator measurableSet_Icc]
    refine tendsto_integral_of_dominated_convergence (Set.indicator S₀ fun x ↦ |W₀ x|)
      (fun n ↦ (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hi_S₀.aestronglyMeasurable.mono_set (hSn_sub n)))
      (hi_S₀_abs.integrable_indicator measurableSet_Icc)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ Sn n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hSn_sub n hx), Real.norm_eq_abs]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
    · by_cases hx : x ∈ S
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hxn : x ∈ Sn n := ⟨by linarith [hx.1, show 0 < δn n by positivity],
          by linarith [hx.2, show 0 < δn n by positivity]⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxn]
      · simp only [S, Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hlt | hgt
        · refine tendsto_const_nhds.congr'
            ((h2lim.eventually (Iio_mem_nhds (by linarith : 0 < a - L * T - x))).mono fun n hn ↦ ?_)
          dsimp only
          rw [Set.indicator_of_notMem (fun hm : x ∈ S ↦ by linarith [hm.1]),
            Set.indicator_of_notMem (fun hm : x ∈ Sn n ↦ by linarith [hm.1])]
        · refine tendsto_const_nhds.congr'
            ((h2lim.eventually (Iio_mem_nhds (by linarith : 0 < x - (b + L * T)))).mono
              fun n hn ↦ ?_)
          dsimp only
          rw [Set.indicator_of_notMem (fun hm : x ∈ S ↦ by linarith [hm.2]),
            Set.indicator_of_notMem (fun hm : x ∈ Sn n ↦ by linarith [hm.2])]
  exact ge_of_tendsto (htend_δ.add (tendsto_const_nhds (x := err)))
    (Filter.Eventually.of_forall fun n ↦ hsub_δ (δn n) (by positivity))

/-- **Two-flux finite-speed cone $L^1$ bound in 1D**: given bounded 1D Kružkov entropy solutions
$u$ (for flux $f$) and $v$ (for flux $g$) with $|u|, |v| \le B$ a.e., where $f$ is $L$-Lipschitz
and $f - g$ is $\varepsilon$-Lipschitz on $[-B, B]$, and either $\varepsilon = 0$ or
$\mathrm{TV}_{\mathbb{R}}(v(s, \cdot)) \le V$ for all $s \in (0, T)$, one has
$\int_a^b |u(T, x) - v(T, x)|\,dx \le \int_{a - L T}^{b + L T} |u_0(x) - v_0(x)|\,dx +
\varepsilon V T$ for all $a \le b$ and $T \ge 0$. -/
theorem kruzkov1D_twoFlux_cone_l1_bound {f g : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) (hv : IsKruzkovEntropySolution1D g v₀ v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v q.1 q.2| ≤ B)
    {L ε : ℝ≥0} (hf_lip : LipschitzOnWith L f (Set.Icc (-B) B))
    (hdiff_lip : LipschitzOnWith ε (fun s ↦ f s - g s) (Set.Icc (-B) B))
    {V : ℝ} (hV : 0 ≤ V) {T : ℝ} (hT : 0 ≤ T)
    (htv : (ε : ℝ) = 0 ∨ ∀ s ∈ Set.Ioo (0 : ℝ) T,
      TauCeti.totalVariationOn volume ⊤ (v s) ≤ ENNReal.ofReal V)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, |u T x - v T x| ≤
      (∫ x in Set.Icc (a - (L : ℝ) * T) (b + (L : ℝ) * T), |u₀ x - v₀ x|) +
        (ε : ℝ) * V * T := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp only [mul_zero, sub_zero, add_zero]
    refine (integral_congr_ae ?_).le
    filter_upwards [ae_restrict_of_ae hu.ae_eq_zero, ae_restrict_of_ae hv.ae_eq_zero] with x h1 h2
    rw [h1, h2]
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let fc : ℝ → ℝ := fun s ↦ f (max (-B) (min s B))
  have hfc_lip : LipschitzWith L fc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hm : ∀ z, max (-B) (min z B) ∈ Set.Icc (-B) B := fun z ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have h2 : LipschitzWith 1 (fun z ↦ max (-B) (min z B)) :=
      (LipschitzWith.id.min_const B).const_max (-B)
    exact (hf_lip.dist_le_mul _ (hm x) _ (hm y)).trans
      (by simpa using mul_le_mul_of_nonneg_left (h2.dist_le_mul x y) (NNReal.coe_nonneg L))
  have hkf_cont : Continuous (fun p : ℝ × ℝ ↦ kruzkovFlux fc p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ kruzkovFlux fc p.1 p.2) =
        fun p ↦ 2 * fc (max p.1 p.2) - fc p.1 - fc p.2 := funext fun p ↦ by
      rw [kruzkovFlux_apply]; rcases le_total p.1 p.2 with hle | hlt
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hle).elim, max_eq_right hle]; ring
      · rcases eq_or_lt_of_le hlt with h0 | hgt
        · simp [h0]; ring
        · rw [ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr hgt hc).elim, max_eq_left hlt]; ring
    rw [heq]; have := hfc_lip.continuous; fun_prop
  have hu_m := hu.memLp_top.aestronglyMeasurable
  have hv_m := hv.memLp_top.aestronglyMeasurable
  have hQ_m : AEStronglyMeasurable (Function.uncurry fun t x ↦ kruzkovFlux f (u t x) (v t x))
      (volume.restrict D) := by
    refine (hkf_cont.comp_aestronglyMeasurable (hu_m.prodMk hv_m)).congr ?_
    filter_upwards [hub, hvb] with p hp hq
    have hcl : ∀ {z : ℝ}, |z| ≤ B → max (-B) (min z B) = z := fun hz ↦ by
      rw [min_eq_left (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
    simp only [Function.uncurry, kruzkovFlux_apply, fc, hcl hp, hcl hq]
  have hu0_loc : LocallyIntegrable u₀ volume :=
    (hu.locallyIntegrable le_rfl).congr hu.ae_eq_zero
  have hv0_loc : LocallyIntegrable v₀ volume :=
    (hv.locallyIntegrable le_rfl).congr hv.ae_eq_zero
  refine cone_1d_transport_bound (W₀ := fun x ↦ |u₀ x - v₀ x|)
    (W := fun t x ↦ |u t x - v t x|) (Q := fun t x ↦ kruzkovFlux f (u t x) (v t x))
    (B_W := 2 * B) (L := (L : ℝ)) (T := T)
    (err := (ε : ℝ) * V * T) (by positivity) (NNReal.coe_nonneg L) hT_pos
    (fun _ _ _ ↦ abs_nonneg _)
    (locallyIntegrable_abs_1d (hu0_loc.sub hv0_loc))
    (fun t ht ↦ locallyIntegrable_abs_1d ((hu.locallyIntegrable ht).sub (hv.locallyIntegrable ht)))
    ((hu.ae_eq_zero.sub hv.ae_eq_zero).fun_comp abs)
    (fun K hK t₀ ht₀ ↦ ?_)
    (continuous_abs.comp_aestronglyMeasurable (hu_m.sub hv_m)) hQ_m
    ((hub.and hvb).mono fun p ⟨hp, hq⟩ ↦ (abs_sub _ _).trans (by linarith))
    ((hub.and hvb).mono fun p ⟨hp, hq⟩ ↦ by
      simpa [kruzkovFlux_self, abs_sub_comm] using
        abs_kruzkovFlux_sub_le_of_lipschitzOnWith hB hf_lip hp hq hp)
    (fun φ hφ hφ_T hφ_le ↦ ?_) hab
  · have htu := tendsto_integral_abs_of_tendsto_eLpNorm
      (fun t ht ↦ hu.locallyIntegrable ht) hK ht₀ (hu.tendsto_l1 hK ht₀)
    have htv' := tendsto_integral_abs_of_tendsto_eLpNorm
      (fun t ht ↦ hv.locallyIntegrable ht) hK ht₀ (hv.tendsto_l1 hK ht₀)
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
      (by simpa using htu.add htv')
    have hiu : IntegrableOn (fun x ↦ |u t x - u t₀ x|) K volume :=
      (((hu.locallyIntegrable ht).integrableOn_isCompact hK).sub
        ((hu.locallyIntegrable ht₀).integrableOn_isCompact hK)).abs
    have hiv : IntegrableOn (fun x ↦ |v t x - v t₀ x|) K volume :=
      (((hv.locallyIntegrable ht).integrableOn_isCompact hK).sub
        ((hv.locallyIntegrable ht₀).integrableOn_isCompact hK)).abs
    have hiw : IntegrableOn (fun x ↦ |(|u t x - v t x| - |u t₀ x - v t₀ x|)|) K volume :=
      ((((hu.locallyIntegrable ht).integrableOn_isCompact hK).sub
        ((hv.locallyIntegrable ht).integrableOn_isCompact hK)).abs.sub
        (((hu.locallyIntegrable ht₀).integrableOn_isCompact hK).sub
        ((hv.locallyIntegrable ht₀).integrableOn_isCompact hK)).abs).abs
    rw [← integral_add hiu hiv]
    refine setIntegral_mono hiw (hiu.add hiv) fun x ↦ ?_
    dsimp only [Pi.add_apply]
    exact (abs_abs_sub_abs_le_abs_sub (u t x - v t x) (u t₀ x - v t₀ x)).trans
      ((show (u t x - v t x) - (u t₀ x - v t₀ x) =
        (u t x - u t₀ x) - (v t x - v t₀ x) by ring) ▸ abs_sub _ _)
  · let Φ₀ : ℝ → ℝ := (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦ 1)
    have hΦ₀_int : IntegrableOn Φ₀ (Set.Ioi (0 : ℝ)) volume :=
      ((integrableOn_const (s := Set.Ioo (0 : ℝ) T) (C := (1 : ℝ))
        measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo).integrableOn
    have hΦ₀_val : ∫ t in Set.Ioi (0 : ℝ), Φ₀ t = T := by
      dsimp only [Φ₀]
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT_pos.le]
    have htv_d : (ε : ℝ) = 0 ∨ (∀ s ∈ Set.Ioo (0 : ℝ) T, LocallyIntegrable (v s) volume) ∧
        ∀ s ∈ Set.Ioo (0 : ℝ) T,
          distributionalTV (fun y ↦ euclid1Equiv (v s y)) ≤ ENNReal.ofReal V :=
      htv.imp id fun hbd ↦ ⟨fun s hs ↦ hv.locallyIntegrable hs.1.le, fun s hs ↦ by
        rw [distributionalTV_euclid1_eq_totalVariationOn (hv.locallyIntegrable hs.1.le)]
        exact hbd s hs⟩
    have hd := kruzkov1D_twoFlux_doubling_ineq hB hu.satisfiesKruzkovEntropy1DOn
      hv.satisfiesKruzkovEntropy1DOn hub hvb hf_lip hdiff_lip hT_pos hV htv_d hφ hφ_T
      (measurable_const.indicator measurableSet_Ioo)
      (Set.indicator_nonneg fun _ _ ↦ zero_le_one) hΦ₀_int hφ_le
    exact hΦ₀_val ▸ hd

end ConeTransport

/-! ### Section 3: Invariant-Region and $L^\infty$ Maximum Principle -/

section InvariantRegions

private lemma ae_abs_le_toReal_eLpNorm_1d {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ⊤ μ) : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ⊤ μ).toReal := by
  have hfin : eLpNormEssSup g μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs, eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by rw [ofReal_norm]; exact hx)

private lemma integral_deriv_smoothCompactTest_eq_zero {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun t ↦ φ (t, p.2)) p.1 = 0) ∧
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hK := hφ.hasCompactSupport.isCompact
  constructor
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [deriv_fst_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]; simp,
      Measure.volume_eq_prod, integral_prod_symm _
        (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_t_smoothCompactTest hφ)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst)
        fun t ht ↦ ⟨(t, x), subset_tsupport φ ht, rfl⟩)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [deriv_snd_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]; simp,
      Measure.volume_eq_prod, integral_prod _
        (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_x_smoothCompactTest hφ)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)

private lemma ae_eq_zero_of_Icc_integral_nonpos {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_loc : LocallyIntegrable g volume)
    (h0 : ∀ k : ℕ, ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), g x ≤ 0) :
    ∀ᵐ x ∂volume, g x = 0 := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) → g x = 0 := fun k ↦ by
    have heq : ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), g x = 0 :=
      le_antisymm (h0 k) (integral_nonneg fun x ↦ hg_nn x)
    exact (ae_restrict_iff' measurableSet_Icc).mp ((integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) (hg_loc.integrableOn_isCompact isCompact_Icc)).mp heq)
  filter_upwards [ae_all_iff.mpr hk] with x hx
  exact hx ⌈|x|⌉₊ ⟨by linarith [neg_abs_le x, Nat.le_ceil |x|],
    by linarith [le_abs_self x, Nat.le_ceil |x|]⟩

/-- **Invariant-region maximum principle for locally Lipschitz 1D fluxes**: if $u_0(x) \in [m, M]$
a.e. ($m \le M$), then $u(t, x) \in [m, M]$ a.e. for every $t \ge 0$. -/
theorem kruzkov1D_ae_mem_Icc_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    {m M : ℝ} (hmM : m ≤ M) (hu₀_mem : ∀ᵐ x ∂volume, u₀ x ∈ Set.Icc m M)
    {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ x ∂volume, u t x ∈ Set.Icc m M := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · filter_upwards [hu.ae_eq_zero, hu₀_mem] with x hx hm using hx ▸ hm
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let B : ℝ := max (eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal (max |m| |M|)
  have hB : 0 ≤ B := (abs_nonneg m).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hmB : |m| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : |M| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hub : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ B :=
    (ae_abs_le_toReal_eLpNorm_1d hu.memLp_top).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  obtain ⟨L, hf_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf B
  let w : ℝ → ℝ := fun s ↦ |s - M| + |s - m| - (M - m)
  let q : ℝ → ℝ := fun s ↦ kruzkovFlux f M s + kruzkovFlux f m s - (f M - f m)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ by
    have h := abs_sub_le M s m
    rw [abs_of_nonneg (sub_nonneg.mpr hmM), abs_sub_comm M s] at h; dsimp only [w]; linarith
  have hw_lip : ∀ a b, |w a - w b| ≤ 2 * |a - b| := fun a b ↦ by
    have h1 := abs_abs_sub_abs_le_abs_sub (a - M) (b - M)
    have h2 := abs_abs_sub_abs_le_abs_sub (a - m) (b - m)
    rw [show (a - M) - (b - M) = a - b by ring] at h1
    rw [show (a - m) - (b - m) = a - b by ring] at h2
    rw [show w a - w b = (|a - M| - |b - M|) + (|a - m| - |b - m|) by dsimp only [w]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hq_bd : ∀ s, |s| ≤ B → |q s| ≤ (L : ℝ) * w s := fun s hs ↦ by
    dsimp only [q, w]; rw [kruzkovFlux_apply, kruzkovFlux_apply]
    rcases le_or_gt M s with hMs | hMs
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hMs).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hmM.trans hMs)).elim,
        abs_of_nonneg (sub_nonneg.mpr hMs), abs_of_nonneg (sub_nonneg.mpr (hmM.trans hMs)),
        show (f s - f M) + (f s - f m) - (f M - f m) = 2 * (f s - f M) by ring,
        show (s - M) + (s - m) - (M - m) = 2 * (s - M) by ring, abs_mul, abs_two]
      have hd := hf_lip.dist_le_mul s (abs_le.mp hs) M (abs_le.mp hMB)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hMs)] at hd; linarith
    · rcases le_or_gt m s with hms | hms
      · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hMs h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hms).elim,
          abs_of_neg (sub_neg.mpr hMs), abs_of_nonneg (sub_nonneg.mpr hms)]
        ring_nf; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hMs h).elim,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hms h).elim,
          abs_of_neg (sub_neg.mpr hMs), abs_of_neg (sub_neg.mpr hms),
          show (f M - f s) + (f m - f s) - (f M - f m) = 2 * (f m - f s) by ring,
          show -(s - M) + -(s - m) - (M - m) = 2 * (m - s) by ring, abs_mul, abs_two]
        have hd := hf_lip.dist_le_mul m (abs_le.mp hmB) s (abs_le.mp hs)
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hms)] at hd; linarith
  have hw_cont : Continuous w := by fun_prop
  have hu_m := hu.memLp_top.aestronglyMeasurable
  have hQ_m : AEStronglyMeasurable (Function.uncurry fun s x ↦ q (u s x)) (volume.restrict D) := by
    let fc : ℝ → ℝ := fun r ↦ f (max (-B) (min r B))
    have hfc_cont : Continuous fc := hf.continuous.comp (by fun_prop)
    have hq_fc : Continuous (fun r ↦ kruzkovFlux fc M r + kruzkovFlux fc m r - (fc M - fc m)) := by
      have hk : ∀ c₀, Continuous (fun r ↦ kruzkovFlux fc c₀ r) := fun c₀ ↦ by
        rw [show (fun r ↦ kruzkovFlux fc c₀ r) =
          fun r ↦ 2 * fc (max c₀ r) - fc c₀ - fc r from funext fun r ↦ by
            rw [kruzkovFlux_apply]; rcases le_total c₀ r with hle | hlt
            · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hle).elim, max_eq_right hle]; ring
            · rcases eq_or_lt_of_le hlt with rfl | hgt
              · simp; ring
              · rw [ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr hgt hc).elim, max_eq_left hlt]; ring]
        fun_prop
      exact ((hk M).add (hk m)).sub continuous_const
    refine (hq_fc.comp_aestronglyMeasurable hu_m).congr ?_
    filter_upwards [hub] with p hp
    have hcl : ∀ {z : ℝ}, |z| ≤ B → max (-B) (min z B) = z := fun hz ↦ by
      rw [min_eq_left (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
    simp only [Function.uncurry, q, kruzkovFlux_apply, fc, hcl hp, hcl hmB, hcl hMB]
  have hw_loc : ∀ {g : ℝ → ℝ}, LocallyIntegrable g volume →
      LocallyIntegrable (fun x ↦ w (g x)) volume := fun hg ↦
    ((locallyIntegrable_abs_1d (hg.sub (locallyIntegrable_const M))).add
      (locallyIntegrable_abs_1d (hg.sub (locallyIntegrable_const m)))).sub
      (locallyIntegrable_const (M - m))
  have hw0_ae : ∀ᵐ x ∂volume, w (u₀ x) = 0 := by
    filter_upwards [hu₀_mem] with x hx
    dsimp only [w]
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg (sub_nonneg.mpr hx.1)]; ring
  have hzero : ∀ᵐ x ∂volume, w (u t x) = 0 := by
    refine ae_eq_zero_of_Icc_integral_nonpos (fun x ↦ hw_nn (u t x))
      (hw_loc (hu.locallyIntegrable ht_pos.le)) fun k ↦ ?_
    have hcone := cone_1d_transport_bound (W₀ := fun x ↦ w (u₀ x)) (W := fun s x ↦ w (u s x))
      (Q := fun s x ↦ q (u s x)) (B_W := 4 * B + |M - m|) (L := (L : ℝ)) (T := t) (err := 0)
      (by positivity) (NNReal.coe_nonneg L) ht_pos (fun _ _ x ↦ hw_nn _)
      (hw_loc ((hu.locallyIntegrable le_rfl).congr hu.ae_eq_zero))
      (fun s hs ↦ hw_loc (hu.locallyIntegrable hs)) (hu.ae_eq_zero.fun_comp w)
      (fun K hK t₀ ht₀ ↦ ?_) (hw_cont.comp_aestronglyMeasurable hu_m) hQ_m
      (hub.mono fun p hp ↦ ?_) (hub.mono fun p hp ↦ hq_bd (u p.1 p.2) hp)
      (fun φ hφ _ _ ↦ ?_) (by linarith : -(k + 1 : ℝ) ≤ (k + 1 : ℝ))
    · refine hcone.trans ?_
      rw [add_zero, integral_congr_ae (ae_restrict_of_ae hw0_ae), integral_zero]
    · have htu := tendsto_integral_abs_of_tendsto_eLpNorm
        (fun s hs ↦ hu.locallyIntegrable hs) hK ht₀ (hu.tendsto_l1 hK ht₀)
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
        (by simpa using htu.const_mul 2)
      have hiu : IntegrableOn (fun x ↦ |u s x - u t₀ x|) K volume :=
        (((hu.locallyIntegrable hs).integrableOn_isCompact hK).sub
          ((hu.locallyIntegrable ht₀).integrableOn_isCompact hK)).abs
      have hiw : IntegrableOn (fun x ↦ |w (u s x) - w (u t₀ x)|) K volume :=
        (((hw_loc (hu.locallyIntegrable hs)).integrableOn_isCompact hK).sub
          ((hw_loc (hu.locallyIntegrable ht₀)).integrableOn_isCompact hK)).abs
      rw [← integral_const_mul]
      exact setIntegral_mono hiw (hiu.const_mul 2) fun x ↦ hw_lip (u s x) (u t₀ x)
    · dsimp only [Function.uncurry, w]
      have h1 : |u p.1 p.2 - M| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
      have h2 : |u p.1 p.2 - m| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
      linarith [neg_abs_le (M - m)]
    · have hφ_sm := hφ.isSmoothCompactTestOn
      have hd_t := (integrable_deriv_t_smoothCompactTest hφ_sm).integrableOn (s := D)
      have hd_x := (integrable_deriv_x_smoothCompactTest hφ_sm).integrableOn (s := D)
      have hi_k : ∀ c₀ : ℝ, |c₀| ≤ B → IntegrableOn (fun p ↦
          |u p.1 p.2 - c₀| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux f c₀ (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
        fun c₀ hc₀ ↦ by
          have hk_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ kruzkovFlux f c₀ (u p.1 p.2))
              (volume.restrict D) := by
            let fc : ℝ → ℝ := fun r ↦ f (max (-B) (min r B))
            have hk_c : Continuous (fun r ↦ kruzkovFlux fc c₀ r) := by
              rw [show (fun r ↦ kruzkovFlux fc c₀ r) =
                fun r ↦ 2 * fc (max c₀ r) - fc c₀ - fc r from funext fun r ↦ by
                  rw [kruzkovFlux_apply]; rcases le_total c₀ r with hle | hlt
                  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hle).elim, max_eq_right hle]; ring
                  · rcases eq_or_lt_of_le hlt with rfl | hgt
                    · simp; ring
                    · rw [ite_eq_right_iff.mpr fun hc ↦ (not_le.mpr hgt hc).elim,
                        max_eq_left hlt]; ring]
              have := hf.continuous; fun_prop
            refine (hk_c.comp_aestronglyMeasurable hu_m).congr (hub.mono fun p hp ↦ ?_)
            have hcl : ∀ {z : ℝ}, |z| ≤ B → max (-B) (min z B) = z := fun hz ↦ by
              rw [min_eq_left (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
            simp only [Function.uncurry, kruzkovFlux_apply, fc, hcl hp, hcl hc₀]
          refine (Integrable.mono (hd_t.norm.const_mul (2 * B))
            ((continuous_abs.comp_aestronglyMeasurable (hu_m.sub aestronglyMeasurable_const)).mul
              hd_t.aestronglyMeasurable) (hub.mono fun p hp ↦ ?_)).add
            (Integrable.mono (hd_x.norm.const_mul ((L : ℝ) * (2 * B)))
              (hk_m.mul hd_x.aestronglyMeasurable) (hub.mono fun p hp ↦ ?_))
          · change ‖|u p.1 p.2 - c₀| * deriv (fun s ↦ φ (s, p.2)) p.1‖ ≤
              ‖(2 * B) * ‖deriv (fun s ↦ φ (s, p.2)) p.1‖‖
            rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _),
              Real.norm_of_nonneg (by positivity : 0 ≤ (2 * B) * ‖deriv (fun s ↦ φ (s, p.2)) p.1‖)]
            exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (norm_nonneg _)
          · change ‖kruzkovFlux f c₀ (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2‖ ≤
              ‖((L : ℝ) * (2 * B)) * ‖deriv (fun x ↦ φ (p.1, x)) p.2‖‖
            have hkb : |kruzkovFlux f c₀ (u p.1 p.2)| ≤ (L : ℝ) * (2 * B) := by
              have h0 := abs_kruzkovFlux_sub_le_of_lipschitzOnWith hB hf_lip hc₀ hp hc₀
              rw [kruzkovFlux_self, sub_zero] at h0
              exact h0.trans (mul_le_mul_of_nonneg_left
                ((abs_sub _ _).trans (by linarith)) (NNReal.coe_nonneg L))
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
              (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L) (by positivity)) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right hkb (norm_nonneg _)
      have hiM := hi_k M hMB
      have him := hi_k m hmB
      have hic : IntegrableOn (fun p ↦ (M - m) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          (f M - f m) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
        (hd_t.const_mul (M - m)).add (hd_x.const_mul (f M - f m))
      obtain ⟨h0t, h0x⟩ := integral_deriv_smoothCompactTest_eq_zero hφ_sm
      have hic_val : ∫ p in D, ((M - m) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          (f M - f m) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0 := by
        rw [integral_add (hd_t.const_mul _) (hd_x.const_mul _),
          integral_const_mul, integral_const_mul, h0t, h0x]; simp
      have heq_int : ∫ p in D, (w (u p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) =
          (∫ p in D, (|u p.1 p.2 - M| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux f M (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
          (∫ p in D, (|u p.1 p.2 - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux f m (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) -
          ∫ p in D, ((M - m) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            (f M - f m) * deriv (fun x ↦ φ (p.1, x)) p.2) := by
        have hiMm : IntegrableOn (fun p ↦
            (|u p.1 p.2 - M| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f M (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) +
            (|u p.1 p.2 - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f m (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) D volume :=
          hiM.add him
        have hcongr : ∫ p in D, (w (u p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
              q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) =
            ∫ p in D, (((|u p.1 p.2 - M| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f M (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) +
            (|u p.1 p.2 - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f m (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) -
            ((M - m) * deriv (fun s ↦ φ (s, p.2)) p.1 +
              (f M - f m) * deriv (fun x ↦ φ (p.1, x)) p.2)) :=
          setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
            fun p _ ↦ by dsimp only [w, q]; ring
        rw [hcongr, integral_sub hiMm hic, integral_add hiM him]
      rw [add_zero, heq_int, hic_val, sub_zero]
      exact add_nonneg (hu.satisfiesKruzkovEntropy1DOn.entropy_ineq M hφ)
        (hu.satisfiesKruzkovEntropy1DOn.entropy_ineq m hφ)
  filter_upwards [hzero] with x hx
  dsimp only [w] at hx
  refine ⟨Classical.byContradiction fun hnm ↦ ?_, Classical.byContradiction fun hnM ↦ ?_⟩
  · rw [not_le] at hnm
    rw [abs_of_neg (by linarith), abs_of_neg (sub_neg.mpr hnm)] at hx; linarith
  · rw [not_le] at hnM
    rw [abs_of_pos (sub_pos.mpr hnM), abs_of_pos (by linarith)] at hx; linarith

/-- **$L^\infty$ maximum principle for locally Lipschitz 1D fluxes**:
$|u(t, x)| \le \|u_0\|_{L^\infty}$ a.e. for every $t \ge 0$. -/
theorem kruzkov1D_ae_abs_le_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ x ∂volume, |u t x| ≤ (eLpNorm u₀ ∞ volume).toReal := by
  let C₀ := (eLpNorm u₀ ∞ volume).toReal
  have hm := kruzkov1D_ae_mem_Icc_locLip hf hu (neg_le_self ENNReal.toReal_nonneg : -C₀ ≤ C₀)
    ((ae_abs_le_toReal_eLpNorm_1d hu₀).mono fun _ hx ↦ abs_le.mp hx) ht
  exact hm.mono fun _ hx ↦ abs_le.mpr hx

end InvariantRegions

end MeasureTheory
