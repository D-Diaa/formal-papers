module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinGagliardo

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Fractional Stein Epigraph Sobolev Extension

This module proves the fractional $H^{m + \sigma}$ ($\sigma \in (0, 1)$) Stein epigraph extension
theorem `steinEpigraphExt_fractional_jet` by decomposing any bounded-support real Sobolev jet on
$\mathrm{epi}(\varphi)$ at each dyadic scale $t_k = 2^{-k}$ as $u = (u - u_{t_k}) + u_{t_k}$ using
the cone-shifted mollifiers from `SteinMollify`, applying `steinEpigraphExt_integer_jet` to
$u - u_{t_k}$ and `steinEpigraphExt_smooth_deriv_jet` at order $m + 1$ to $u_{t_k}$, and summing
over pairwise disjoint dyadic annuli inside $\mathrm{epi}(\varphi) \times \mathrm{epi}(\varphi)$.

## Main declarations

* `MeasureTheory.steinEpigraphExt_fractional_jet`: fractional $H^{m + \sigma}$ Stein extension
  theorem on Lipschitz epigraphs whenever $m + 2 \le N$.
-/

public section

noncomputable section

namespace MeasureTheory

section SteinFractionalEpigraph

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

private lemma finrank_euclid3_fep : Module.finrank ℝ Euclid3 = 3 :=
  finrank_euclideanSpace_fin

/-- Conversion between `∫⁻ ‖f‖ₑ ^ 2` and `ENNReal.ofReal (lpNorm f 2 μ ^ 2)` for `MemLp f 2 μ`. -/
private lemma lintegral_enorm_sq_eq_ofReal_lpNorm_sq {μ : Measure Euclid3} {f : Euclid3 → ℝ}
    (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (lpNorm f 2 μ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have heq : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, h2, ← ENNReal.rpow_mul]
    norm_num
  rw [← heq, ENNReal.rpow_two, ← toReal_eLpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

/-- Squaring a finite-sum $L^2$ norm bound into an `∫⁻` bound via Cauchy-Schwarz. -/
private lemma lintegral_enorm_sq_le_of_lpNorm_le_sum {ι : Type*} [Fintype ι]
    {μ ν : Measure Euclid3} {f : Euclid3 → ℝ} {g : ι → Euclid3 → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 ν)
    (hle : lpNorm f 2 μ ≤ C * ∑ i : ι, lpNorm (g i) 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ)) *
        ∑ i : ι, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) ∂ν := by
  have hsq : lpNorm f 2 μ ^ 2 ≤
      C ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2 := by
    have hcs : (∑ i : ι, lpNorm (g i) 2 ν) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
        (f := fun i ↦ lpNorm (g i) 2 ν)
    calc lpNorm f 2 μ ^ 2 ≤ (C * ∑ i : ι, lpNorm (g i) 2 ν) ^ 2 :=
          pow_le_pow_left₀ lpNorm_nonneg hle 2
      _ = C ^ 2 * (∑ i : ι, lpNorm (g i) 2 ν) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = C ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2 := by ring
  rw [lintegral_enorm_sq_eq_ofReal_lpNorm_sq hf]
  calc ENNReal.ofReal (lpNorm f 2 μ ^ 2)
      ≤ ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ)) *
          ∑ i : ι, ENNReal.ofReal (lpNorm (g i) 2 ν ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
    _ = ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ)) *
          ∑ i : ι, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) ∂ν := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ (lintegral_enorm_sq_eq_ofReal_lpNorm_sq (hg i)).symm

/-- Peeling one unit multi-index from any multi-index of order $m + 1$. -/
private lemma exists_peel_multiIndicesEq (m : ℕ) (δ : multiIndicesEq 3 (m + 1)) :
    ∃ (j : Fin 3) (γ : multiIndicesEq 3 m), δ.1 = γ.1 + unitMultiIndex j := by
  have hsum : ∑ i : Fin 3, δ.1 i = m + 1 := mem_multiIndicesEq.mp δ.2
  have hex : ∃ j : Fin 3, 0 < δ.1 j := by
    by_contra h
    push Not at h
    have hz : ∑ i : Fin 3, δ.1 i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
    omega
  obtain ⟨j, hj⟩ := hex
  let γ0 : Fin 3 → ℕ := fun i ↦ if i = j then δ.1 j - 1 else δ.1 i
  have hδ_eq : δ.1 = γ0 + unitMultiIndex j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp only [γ0, Pi.add_apply, ↓reduceIte, unitMultiIndex_self]; omega
    · simp only [γ0, Pi.add_apply, hi, ↓reduceIte, unitMultiIndex_of_ne hi, add_zero]
  have hγ_abs : multiIndexAbs γ0 = m := by
    have h1 := multiIndexAbs_add γ0 (unitMultiIndex j)
    rw [← hδ_eq, multiIndexAbs_unitMultiIndex] at h1
    have h2 : multiIndexAbs δ.1 = m + 1 := mem_multiIndicesEq.mp δ.2
    omega
  exact ⟨j, ⟨γ0, mem_multiIndicesEq.mpr hγ_abs⟩, hδ_eq⟩

/-- Uniform supremum bound for any continuous compactly supported real function on $\mathbb{R}^3$.
-/
private lemma exists_sup_bound_of_continuous_cs {f : Euclid3 → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Euclid3, |f z| ≤ K := by
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport f
  · have hle : |f z| ≤ C := by simpa [Real.norm_eq_abs] using hC z hz
    exact hle.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _

/-- Change of variables turning a cone-ball difference integral over $\mathrm{epi}(\varphi)$ into
an annular slice of `gagliardoSqIntegral` on $\mathrm{epi}(\varphi) \times \mathrm{epi}(\varphi)$.
-/
private lemma cone_ball_diff_le_annulus_gagliardo {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M σ t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) (hσ0 : 0 < σ)
    {g : Euclid3 → ℝ} (hg : AEMeasurable g (volume.restrict (epigraph3 φ))) :
    ENNReal.ofReal (t ^ (-(3 + 2 * σ))) *
      ∫⁻ v in {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t},
        ∫⁻ x in epigraph3 φ,
          ‖(epigraph3 φ).indicator g (x + v) - (epigraph3 φ).indicator g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
        ∫⁻ q in {q : Euclid3 × Euclid3 |
          (M + 2) * t ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ (M + 4) * t},
            ‖gagliardoDiffQuotient 3 σ 2 g q‖ₑ ^ (2 : ℝ)
              ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ))) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  let D := epigraph3 φ
  have hD_meas : MeasurableSet D := (isOpen_epigraph3 hφc).measurableSet
  let B := {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t}
  let E := {q : Euclid3 × Euclid3 | (M + 2) * t ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ (M + 4) * t}
  have hB_meas : MeasurableSet B :=
    (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet.inter
      (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const).measurableSet
  have h32 : 0 < 3 + 2 * σ := by linarith
  have hM4 : 0 < M + 4 := by linarith
  have hskew : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1, p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (measurable_fst.add measurable_snd)
      (Eventually.of_forall fun x ↦ (measurePreserving_add_left volume x).map_eq)
  let e : (Euclid3 × Euclid3) ≃ᵐ (Euclid3 × Euclid3) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun q ↦ (q.1, q.2 - q.1)
      left_inv := fun ⟨x, v⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hswap_meas : AEMeasurable (fun p : Euclid3 × Euclid3 ↦
      (D ×ˢ B).indicator (fun p : Euclid3 × Euclid3 ↦
        ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
          (‖D.indicator g (p.1 + p.2) - D.indicator g p.1‖ₑ ^ (2 : ℝ) /
            ‖p.2‖ₑ ^ (3 + 2 * σ))) p) (volume.prod volume) := by
    have hg_ind : AEMeasurable (D.indicator g) volume :=
      (aemeasurable_indicator_iff hD_meas).mpr hg
    have h1 := hg_ind.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure Euclid3)) (ν := (volume : Measure Euclid3)))
    have h2 := (hg_ind.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure Euclid3)) (ν := (volume : Measure Euclid3))))
      |>.comp_quasiMeasurePreserving hskew.quasiMeasurePreserving
    have hden : Measurable fun p : Euclid3 × Euclid3 ↦ ‖p.2‖ₑ ^ (3 + 2 * σ) :=
      measurable_snd.eNorm.pow_const _
    have hbase : AEMeasurable (fun p : Euclid3 × Euclid3 ↦
        ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
          (‖D.indicator g (p.1 + p.2) - D.indicator g p.1‖ₑ ^ (2 : ℝ) /
            ‖p.2‖ₑ ^ (3 + 2 * σ))) (volume.prod volume) :=
      aemeasurable_const.mul (((h2.sub h1).eNorm.pow_const _).div hden.aemeasurable)
    exact hbase.indicator (hD_meas.prod hB_meas)
  have hstep1 : ENNReal.ofReal (t ^ (-(3 + 2 * σ))) *
      ∫⁻ v in B, ∫⁻ x in D, ‖D.indicator g (x + v) - D.indicator g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
        ∫⁻ p : Euclid3 × Euclid3,
          (D ×ˢ B).indicator (fun p ↦
            ‖D.indicator g (p.1 + p.2) - D.indicator g p.1‖ₑ ^ (2 : ℝ) /
              ‖p.2‖ₑ ^ (3 + 2 * σ)) p ∂(volume.prod volume) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hLHS : ∫⁻ v in B, ENNReal.ofReal (t ^ (-(3 + 2 * σ))) *
          ∫⁻ x in D, ‖D.indicator g (x + v) - D.indicator g x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ v : Euclid3, ∫⁻ x : Euclid3,
          (D ×ˢ B).indicator (fun p : Euclid3 × Euclid3 ↦
            ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
              (‖D.indicator g (p.1 + p.2) - D.indicator g p.1‖ₑ ^ (2 : ℝ) /
                ‖p.2‖ₑ ^ (3 + 2 * σ))) (x, v) := by
      rw [← lintegral_indicator hB_meas]
      refine lintegral_mono fun v ↦ ?_
      by_cases hv : v ∈ B
      · simp only [indicator_of_mem hv]
        rw [← lintegral_indicator hD_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ D
        · have hxv_mem : (x, v) ∈ D ×ˢ B := ⟨hx, hv⟩
          rw [indicator_of_mem hx
            (f := fun x ↦ ‖D.indicator g (x + v) - D.indicator g x‖ₑ ^ (2 : ℝ)),
            indicator_of_mem hxv_mem]
          have hann := norm_mem_annulus_of_norm_shift_sub_le hM ht hv
          have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hann.1
          have hwt : ENNReal.ofReal (t ^ (-(3 + 2 * σ))) ≤
              ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) / ‖v‖ₑ ^ (3 + 2 * σ) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hv_pos,
              ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hv_pos _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_neg ht.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos ht _)
              (Real.rpow_pos_of_pos hv_pos _), one_mul, ← Real.mul_rpow hM4.le ht.le]
            exact Real.rpow_le_rpow hv_pos.le hann.2 h32.le
          calc ENNReal.ofReal (t ^ (-(3 + 2 * σ))) *
                ‖D.indicator g (x + v) - D.indicator g x‖ₑ ^ (2 : ℝ)
              ≤ (ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) / ‖v‖ₑ ^ (3 + 2 * σ)) *
                  ‖D.indicator g (x + v) - D.indicator g x‖ₑ ^ (2 : ℝ) := mul_le_mul_left hwt _
            _ = ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
                  (‖D.indicator g (x + v) - D.indicator g x‖ₑ ^ (2 : ℝ) /
                    ‖v‖ₑ ^ (3 + 2 * σ)) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        · simp [hx]
      · simp [hv]
    refine hLHS.trans_eq ?_
    rw [← lintegral_lintegral_swap hswap_meas, ← lintegral_prod _ hswap_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ D ×ˢ B <;> simp [hp]
  refine hstep1.trans (mul_le_mul_right ?_ _)
  have hRHS_eq : ∫⁻ q in E, ‖gagliardoDiffQuotient 3 σ 2 g q‖ₑ ^ (2 : ℝ)
      ∂((volume.restrict D).prod (volume.restrict D)) =
      ∫⁻ q : Euclid3 × Euclid3,
        ((D ×ˢ D) ∩ E).indicator (fun q ↦
          ‖D.indicator g q.2 - D.indicator g q.1‖ₑ ^ (2 : ℝ) /
            ‖q.2 - q.1‖ₑ ^ (3 + 2 * σ)) q ∂(volume.prod volume) := by
    rw [Measure.prod_restrict, Measure.restrict_restrict hE_meas,
      ← lintegral_indicator (hE_meas.inter (hD_meas.prod hD_meas))]
    refine lintegral_congr fun ⟨q1, q2⟩ ↦ ?_
    by_cases hq : (q1, q2) ∈ (D ×ˢ D) ∩ E
    · have hq' : (q1, q2) ∈ E ∩ D ×ˢ D := ⟨hq.2, hq.1⟩
      simp only [indicator_of_mem hq, indicator_of_mem hq', indicator_of_mem hq.1.1,
        indicator_of_mem hq.1.2, enorm_gagliardoDiffQuotient_rpow_two, eNorm_sub_rev]
    · have hq' : (q1, q2) ∉ E ∩ D ×ˢ D := fun h ↦ hq ⟨h.2, h.1⟩
      simp [hq, hq']
  conv_rhs => rw [hRHS_eq, ← hskew.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_mono fun ⟨x, v⟩ ↦ ?_
  by_cases hp : (x, v) ∈ D ×ˢ B
  · have hx : x ∈ D := hp.1
    have hv : v ∈ B := hp.2
    have hxv : x + v ∈ D := shifted_add_mem_epigraph3 hM hφ ht hx hv
    have hann : (M + 2) * t ≤ ‖v‖ ∧ ‖v‖ ≤ (M + 4) * t :=
      norm_mem_annulus_of_norm_shift_sub_le hM ht hv
    have hmem : (x, x + v) ∈ (D ×ˢ D) ∩ E := by
      refine ⟨⟨hx, hxv⟩, ?_⟩
      simpa [E, add_sub_cancel_left] using hann
    simp [indicator_of_mem hp, indicator_of_mem hmem, add_sub_cancel_left]
  · simp [indicator_of_notMem hp]

/-- Pointwise $L^2$ error bound for the cone-shifted mollifier of a multi-index derivative
in terms of cone-ball difference integrals. -/
private lemma steinEpigraphExt_mollify_diff_sq_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t K₀ : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t)
    (_hK₀_nn : 0 ≤ K₀) (hK₀ : ∀ z : Euclid3, |steinMollifier3D z| ≤ K₀)
    {u g : Euclid3 → ℝ} {α : Fin 3 → ℕ}
    (hu_lp : MemLp u 2 (volume.restrict (epigraph3 φ)))
    (hg_wd : HasMultiIndexWeakDeriv (epigraph3 φ) α u g)
    (hg_lp : MemLp g 2 (volume.restrict (epigraph3 φ))) :
    ∫⁻ x in epigraph3 φ,
        ‖(g - multiIndexPartialDeriv α (steinShiftedMollify φ M t u)) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K₀ * t⁻¹ ^ 3) *
        ∫⁻ v in {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t},
          ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator g (x + v) - (epigraph3 φ).indicator g x‖ₑ ^ (2 : ℝ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hD_meas : MeasurableSet (epigraph3 φ) := (isOpen_epigraph3 hφc).measurableSet
  have heq_sub : ∫⁻ x in epigraph3 φ,
        ‖(g - multiIndexPartialDeriv α (steinShiftedMollify φ M t u)) x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t g x - g x‖ₑ ^ (2 : ℝ) := by
    refine setLIntegral_congr_fun hD_meas fun x hx ↦ ?_
    rw [Pi.sub_apply, multiIndexPartialDeriv_steinShiftedMollify_on_epigraph3 hM hφ ht
      hg_wd hu_lp hx, eNorm_sub_rev]
  rw [heq_sub]
  refine (lintegral_enorm_steinShiftedMollify_sub_sq_le hM hφ ht hg_lp).trans ?_
  have hB_meas : MeasurableSet {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t} :=
    (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_indicator hB_meas]
  refine lintegral_mono fun v ↦ ?_
  by_cases hv : v ∈ {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t}
  · simp only [indicator_of_mem hv]
    refine mul_le_mul_left ?_ _
    rw [steinScaledKernel_apply, Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_pos (by positivity : 0 < t⁻¹ ^ 3)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc t⁻¹ ^ 3 * |steinMollifier3D (-(t⁻¹ • (steinShiftVec M t - v)))|
        ≤ t⁻¹ ^ 3 * K₀ := mul_le_mul_of_nonneg_left (hK₀ _) (by positivity)
      _ = K₀ * t⁻¹ ^ 3 := mul_comm _ _
  · rw [steinScaledKernel_eq_zero_of_norm_gt ht (not_le.mp hv), eNorm_zero, zero_mul]
    exact bot_le

/-- Order-$(m+1)$ derivative $L^2$ bound for the cone-shifted mollifier in terms of order-$m$
cone-ball difference integrals. -/
private lemma steinEpigraphExt_mollify_grad_sq_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {M t K₁ L₁ : ℝ} (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t)
    (_hK₁_nn : 0 ≤ K₁)
    (hK₁_bd : ∀ j : Fin 3, ∀ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ K₁)
    (hL₁_nn : 0 ≤ L₁)
    (hL₁_bd : ∀ j : Fin 3, ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ L₁)
    {m : ℕ} {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (hjet : HasRealSobolevJetOn (epigraph3 φ) m u U) (δ : multiIndicesEq 3 (m + 1)) :
    ∫⁻ x in epigraph3 φ,
        ‖multiIndexPartialDeriv δ.1 (steinShiftedMollify φ M t u) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * ∑ γ : multiIndicesEq 3 m,
        ∫⁻ v in {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t},
          ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
              (epigraph3 φ).indicator
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hD_open : IsOpen (epigraph3 φ) := isOpen_epigraph3 hφc
  have hD_meas : MeasurableSet (epigraph3 φ) := hD_open.measurableSet
  obtain ⟨hjet_all, _⟩ := hasRealSobolevJetOn_iff.mp hjet
  have hu_lp : MemLp u 2 (volume.restrict (epigraph3 φ)) := hjet.memLp
  let w₁ : Euclid3 → ℝ := steinShiftedMollify φ M t u
  have hw₁_cd : ContDiff ℝ ∞ w₁ := contDiff_steinShiftedMollify hM hφ ht hu_lp
  obtain ⟨i₀, γ₀, hδ_eq⟩ := exists_peel_multiIndicesEq m δ
  let γ₀' : multiIndicesLe 3 m :=
    ⟨γ₀.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ₀.2).le⟩
  have hderiv_eq : ∀ x ∈ epigraph3 φ,
      multiIndexPartialDeriv δ.1 w₁ x =
        partialDerivReal i₀ (steinShiftedMollify φ M t (U γ₀')) x := by
    intro x hx
    rw [hδ_eq, add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex i₀) γ₀.1
      hw₁_cd.contDiffOn (mem_univ x), multiIndexPartialDeriv_unitMultiIndex,
      partialDerivReal_apply, partialDerivReal_apply]
    have hev : multiIndexPartialDeriv γ₀.1 w₁ =ᶠ[𝓝 x] steinShiftedMollify φ M t (U γ₀') :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨epigraph3 φ, hD_open.mem_nhds hx,
        fun y hy ↦ multiIndexPartialDeriv_steinShiftedMollify_on_epigraph3 hM hφ ht
          (hjet_all γ₀').1 hu_lp hy⟩
    rw [hev.fderiv_eq]
  rw [setLIntegral_congr_fun hD_meas fun x hx ↦ by rw [hderiv_eq x hx]]
  refine (lintegral_enorm_partialDerivReal_steinShiftedMollify_sq_le hM hφ ht
    (hjet_all γ₀').2 i₀).trans ?_
  let B := {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t}
  have hker_le : ∫⁻ v : Euclid3, ‖steinScaledPartialDeriv i₀ t (steinShiftVec M t - v)‖ₑ *
      ∫⁻ x in epigraph3 φ,
        ‖(epigraph3 φ).indicator (U γ₀') (x + v) -
          (epigraph3 φ).indicator (U γ₀') x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K₁ * t⁻¹ ^ 3) * ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
        ‖(epigraph3 φ).indicator (U γ₀') (x + v) -
          (epigraph3 φ).indicator (U γ₀') x‖ₑ ^ (2 : ℝ) := by
    have hB_meas : MeasurableSet B :=
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB_meas]
    refine lintegral_mono fun v ↦ ?_
    by_cases hv : v ∈ B
    · simp only [indicator_of_mem hv]
      refine mul_le_mul_left ?_ _
      rw [steinScaledPartialDeriv_apply, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (by positivity : 0 < t⁻¹ ^ 3)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc t⁻¹ ^ 3 * |partialDerivReal i₀ steinMollifier3D (-(t⁻¹ • (steinShiftVec M t - v)))|
          ≤ t⁻¹ ^ 3 * K₁ := mul_le_mul_of_nonneg_left (hK₁_bd i₀ _) (by positivity)
        _ = K₁ * t⁻¹ ^ 3 := mul_comm _ _
    · rw [steinScaledPartialDeriv_eq_zero_of_norm_gt i₀ ht (not_le.mp hv), eNorm_zero, zero_mul]
      exact bot_le
  have hsingle : ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
        ‖(epigraph3 φ).indicator (U γ₀') (x + v) -
          (epigraph3 φ).indicator (U γ₀') x‖ₑ ^ (2 : ℝ) ≤
      ∑ γ : multiIndicesEq 3 m, ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
        ‖(epigraph3 φ).indicator
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
          (epigraph3 φ).indicator
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ) :=
    Finset.single_le_sum
      (f := fun γ : multiIndicesEq 3 m ↦ ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
        ‖(epigraph3 φ).indicator
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
          (epigraph3 φ).indicator
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ))
      (fun _ _ ↦ bot_le) (Finset.mem_univ γ₀)
  calc ENNReal.ofReal (t⁻¹ ^ 2 * ∫ z : Euclid3, |partialDerivReal i₀ steinMollifier3D z|) *
        ∫⁻ v : Euclid3, ‖steinScaledPartialDeriv i₀ t (steinShiftVec M t - v)‖ₑ *
          ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator (U γ₀') (x + v) -
              (epigraph3 φ).indicator (U γ₀') x‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal (t⁻¹ ^ 2 * L₁) *
          (ENNReal.ofReal (K₁ * t⁻¹ ^ 3) * ∑ γ : multiIndicesEq 3 m,
            ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
                (epigraph3 φ).indicator
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL₁_bd i₀)
          (sq_nonneg _))) (hker_le.trans (mul_le_mul_right hsingle _))
    _ = ENNReal.ofReal (L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * ∑ γ : multiIndicesEq 3 m,
          ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
              (epigraph3 φ).indicator
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- $K$-functional splitting bound for a single shift vector $h$ in the dyadic shell
$t/2 < \|h\| \le t$. -/
private lemma lintegral_shift_add_split_le {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {g w f : Euclid3 → ℝ} (hsplit : g =ᵐ[volume] w + f) (hw : MemLp w 2 volume)
    (hf : ContDiff ℝ 1 f) {h : Euclid3} (hlow : t / 2 < ‖h‖) (hhi : ‖h‖ ≤ t) :
    (∫⁻ x : Euclid3, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ) ≤
      (8 * (∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ)) +
        2 * ENNReal.ofReal (t ^ 2) *
          ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ)) /
        ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ)) := by
  have h32 : 0 < 3 + 2 * σ := by linarith
  have hnum : ∫⁻ x : Euclid3, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) ≤
      8 * (∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ)) +
        2 * ENNReal.ofReal (t ^ 2) *
          ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) := by
    have hcongr : ∫⁻ x : Euclid3, ‖g (x + h) - g x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x : Euclid3, ‖(w (x + h) - w x) + (f (x + h) - f x)‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae ?_
      have hsh := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hsplit
      filter_upwards [hsplit, hsh] with x hx hxh
      simp only [Pi.add_apply] at hx hxh
      rw [hx, hxh]
      congr 2; ring
    rw [hcongr]
    have hmW : AEMeasurable (fun x : Euclid3 ↦ ‖w (x + h) - w x‖ₑ ^ (2 : ℝ)) volume :=
      (((hw.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume h).quasiMeasurePreserving).sub
          hw.aestronglyMeasurable.aemeasurable).eNorm.pow_const _)
    have hW_bd : ∫⁻ x : Euclid3, ‖w (x + h) - w x‖ₑ ^ (2 : ℝ) ≤
        4 * ∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ) := by
      have hm1 : AEMeasurable (fun x : Euclid3 ↦ ‖w (x + h)‖ₑ ^ (2 : ℝ)) volume :=
        (hw.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume h).quasiMeasurePreserving).eNorm.pow_const _
      calc ∫⁻ x : Euclid3, ‖w (x + h) - w x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x : Euclid3, 2 * (‖w (x + h)‖ₑ ^ (2 : ℝ) + ‖w x‖ₑ ^ (2 : ℝ)) :=
            lintegral_mono fun x ↦
              (ENNReal.rpow_le_rpow eNorm_sub_le (by norm_num)).trans
                (ennreal_add_rpow_two_le _ _)
        _ = 2 * ((∫⁻ x : Euclid3, ‖w (x + h)‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ)) := by
            rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num), lintegral_add_left' hm1]
        _ = 4 * ∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ) := by
            rw [lintegral_add_right_eq_self (fun x ↦ ‖w x‖ₑ ^ (2 : ℝ)) h]; ring
    have hF1_bd : ∫⁻ x : Euclid3, ‖f (x + h) - f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (t ^ 2) *
          ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) := by
      have hnorm_h : ‖h‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (t ^ 2) := by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hhi 2)
      have hgrad : ∫⁻ x : Euclid3, ‖fderiv ℝ f x‖ₑ ^ (2 : ℝ) ≤
          ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) := by
        have hm : ∀ j : Fin 3, Measurable fun x : Euclid3 ↦
            ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) := fun j ↦
          (((hf.continuous_fderiv one_ne_zero).clm_apply
            continuous_const).eNorm.measurable.pow_const _)
        calc ∫⁻ x : Euclid3, ‖fderiv ℝ f x‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ x : Euclid3, ∑ j : Fin 3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) :=
              lintegral_mono fun x ↦ enorm_fderiv_sq_le_sum_partialDerivReal f x
          _ = ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) :=
              lintegral_finsetSum _ fun j _ ↦ hm j
      exact (hf.lintegral_enorm_comp_add_sub_rpow_le one_le_two h).trans
        (mul_le_mul' hnorm_h hgrad)
    calc ∫⁻ x : Euclid3, ‖(w (x + h) - w x) + (f (x + h) - f x)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x : Euclid3, 2 * (‖w (x + h) - w x‖ₑ ^ (2 : ℝ) +
            ‖f (x + h) - f x‖ₑ ^ (2 : ℝ)) :=
          lintegral_mono fun x ↦
            (ENNReal.rpow_le_rpow (eNorm_add_le _ _) (by norm_num)).trans
              (ennreal_add_rpow_two_le _ _)
      _ = 2 * (∫⁻ x : Euclid3, ‖w (x + h) - w x‖ₑ ^ (2 : ℝ)) +
            2 * (∫⁻ x : Euclid3, ‖f (x + h) - f x‖ₑ ^ (2 : ℝ)) := by
          rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num), lintegral_add_left' hmW, mul_add]
      _ ≤ 2 * (4 * ∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ)) +
            2 * (ENNReal.ofReal (t ^ 2) *
              ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ)) :=
          add_le_add (mul_le_mul_right hW_bd 2) (mul_le_mul_right hF1_bd 2)
      _ = 8 * (∫⁻ x : Euclid3, ‖w x‖ₑ ^ (2 : ℝ)) +
            2 * ENNReal.ofReal (t ^ 2) *
              ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j f x‖ₑ ^ (2 : ℝ) := by ring
  have hden : ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ)) ≤ ‖h‖ₑ ^ (3 + 2 * σ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (lt_trans (by positivity) hlow)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hlow.le h32.le)
  exact ENNReal.div_le_div hnum hden

/-- Sum of squared $L^2(\mathbb{R}^3)$ norms of first partials of the smooth extension `F₁ α''`
bounded by cone-ball difference integrals of order-$m$ derivatives. -/
private lemma steinEpigraphExt_smooth_grad_sum_sq_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {M t C₂ K₁ L₁ : ℝ} (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t)
    (hC₂_nn : 0 ≤ C₂) (hK₁_nn : 0 ≤ K₁)
    (hK₁_bd : ∀ j : Fin 3, ∀ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ K₁)
    (hL₁_nn : 0 ≤ L₁)
    (hL₁_bd : ∀ j : Fin 3, ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ L₁)
    {m : ℕ} {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (hjet : HasRealSobolevJetOn (epigraph3 φ) m u U)
    (hw₁_cd : ContDiff ℝ ∞ (steinShiftedMollify φ M t u))
    (hw₁_cs : HasCompactSupport (steinShiftedMollify φ M t u))
    {F₁ : multiIndicesLe 3 (m + 1) → Euclid3 → ℝ}
    (hF₁_lp : ∀ α, MemLp (F₁ α) 2 volume)
    (hF₁_pd : ∀ (α : multiIndicesLe 3 (m + 1)) (hα : multiIndexAbs α.1 < m + 1) (j : Fin 3),
      partialDerivReal j (F₁ α) =
        F₁ ⟨α.1 + unitMultiIndex j, mem_multiIndicesLe.mpr
          (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega)⟩)
    (hF₁_bd : ∀ (k : ℕ) (_ : k ≤ m + 1) (α : multiIndicesLe 3 (m + 1)), multiIndexAbs α.1 = k →
      lpNorm (F₁ α) 2 volume ≤ C₂ * ∑ γ : multiIndicesEq 3 k,
        lpNorm (multiIndexPartialDeriv γ.1 (steinShiftedMollify φ M t u)) 2
          (volume.restrict (epigraph3 φ)))
    (α : multiIndicesEq 3 m) :
    let α'' : multiIndicesLe 3 (m + 1) :=
      ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesEq.mp α.2).le.trans (Nat.le_succ m))⟩
    let cardM1 : ℝ := (Fintype.card (multiIndicesEq 3 (m + 1)) : ℝ)
    ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) *
        ∑ γ : multiIndicesEq 3 m,
          ∫⁻ v in {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t},
            ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
                (epigraph3 φ).indicator
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^
                  (2 : ℝ) := by
  intro α'' cardM1
  let B := {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t}
  let I_diff : ℝ≥0∞ := ∑ γ : multiIndicesEq 3 m,
    ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
      ‖(epigraph3 φ).indicator
          (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
        (epigraph3 φ).indicator
          (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ)
  have hα''_lt : multiIndexAbs α''.1 < m + 1 := by
    rw [show multiIndexAbs α''.1 = m from mem_multiIndicesEq.mp α.2]; exact Nat.lt_succ_self m
  have hj_bd : ∀ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * I_diff := by
    intro j
    let αj : multiIndicesLe 3 (m + 1) := ⟨α''.1 + unitMultiIndex j, mem_multiIndicesLe.mpr
      (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega)⟩
    rw [hF₁_pd α'' hα''_lt j]
    have h1 := lintegral_enorm_sq_le_of_lpNorm_le_sum hC₂_nn (hF₁_lp αj)
      (fun δ : multiIndicesEq 3 (m + 1) ↦
        ((contDiff_multiIndexPartialDeriv δ.1 hw₁_cd).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_multiIndexPartialDeriv δ.1 hw₁_cs)).restrict (epigraph3 φ))
      (hF₁_bd (m + 1) le_rfl αj
        (by
          dsimp only [αj, α'']
          rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]
          have hαeq := mem_multiIndicesEq.mp α.2
          omega))
    refine h1.trans ?_
    calc ENNReal.ofReal (C₂ ^ 2 * cardM1) * ∑ δ : multiIndicesEq 3 (m + 1),
            ∫⁻ x in epigraph3 φ,
              ‖multiIndexPartialDeriv δ.1 (steinShiftedMollify φ M t u) x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (C₂ ^ 2 * cardM1) * ∑ _δ : multiIndicesEq 3 (m + 1),
            (ENNReal.ofReal (L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * I_diff) :=
          mul_le_mul_right (Finset.sum_le_sum fun δ _ ↦
            steinEpigraphExt_mollify_grad_sq_le hM hφ ht hK₁_nn hK₁_bd hL₁_nn hL₁_bd hjet δ) _
      _ = ENNReal.ofReal ((C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * I_diff := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
            show ((Fintype.card (multiIndicesEq 3 (m + 1)) : ℕ) : ℝ≥0∞) =
              ENNReal.ofReal cardM1 by simp [cardM1],
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  calc ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ)
      ≤ ∑ _j : Fin 3,
          (ENNReal.ofReal ((C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * I_diff) :=
        Finset.sum_le_sum fun j _ ↦ hj_bd j
    _ = ENNReal.ofReal (3 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) *
          I_diff := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring

/-- Single dyadic-shell estimate bounding the shift Gagliardo integral on `{t/2 < ‖h‖ ≤ t}`
by the epigraph Gagliardo integral on `{(M+2)t ≤ ‖y - x‖ ≤ (M+4)t}`. -/
private lemma steinEpigraphExt_dyadic_shell_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {M σ t C₁ C₂ K₀ K₁ L₁ : ℝ} (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖)
    (hσ0 : 0 < σ) (ht : 0 < t)
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hK₀_nn : 0 ≤ K₀) (hK₀ : ∀ z : Euclid3, |steinMollifier3D z| ≤ K₀)
    (hK₁_nn : 0 ≤ K₁)
    (hK₁_bd : ∀ j : Fin 3, ∀ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ K₁)
    (hL₁_nn : 0 ≤ L₁)
    (hL₁_bd : ∀ j : Fin 3, ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ L₁)
    {m N : ℕ}
    (hint : ∀ (v : Euclid3 → ℝ) (V : multiIndicesLe 3 m → Euclid3 → ℝ),
      HasRealSobolevJetOn (epigraph3 φ) m v V →
      (∃ R : ℝ, ∀ᵐ x ∂volume.restrict (epigraph3 φ), R < ‖x‖ → v x = 0) →
      ∃ V_ext : multiIndicesLe 3 m → Euclid3 → ℝ,
        HasRealSobolevJetOn univ m (steinEpigraphExt φ M N v) V_ext ∧
        (∀ α : multiIndicesLe 3 m, V_ext α =ᵐ[volume.restrict (epigraph3 φ)] V α) ∧
        ∀ (k : ℕ) (hk : k ≤ m) (α : multiIndicesLe 3 m), multiIndexAbs α.1 = k →
          lpNorm (V_ext α) 2 volume ≤
            C₁ * ∑ γ : multiIndicesEq 3 k,
              lpNorm (V ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans hk)⟩) 2
                (volume.restrict (epigraph3 φ)))
    (hsmooth : ∀ v : Euclid3 → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∃ F : multiIndicesLe 3 (m + 1) → Euclid3 → ℝ,
        (∀ α, HasMultiIndexWeakDeriv univ α.1 (steinEpigraphExt φ M N v) (F α)) ∧
        (∀ α, MemLp (F α) 2 volume) ∧
        (∀ α, EqOn (F α) (multiIndexPartialDeriv α.1 v) (epigraph3 φ)) ∧
        (F ⟨0, by simp⟩ = steinEpigraphExt φ M N v) ∧
        (∀ α : multiIndicesLe 3 (m + 1), multiIndexAbs α.1 < m + 1 → ContDiff ℝ 1 (F α)) ∧
        (∀ (α : multiIndicesLe 3 (m + 1)) (hα : multiIndexAbs α.1 < m + 1) (j : Fin 3),
          partialDerivReal j (F α) =
            F ⟨α.1 + unitMultiIndex j, mem_multiIndicesLe.mpr
              (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega)⟩) ∧
        (∀ (k : ℕ) (_ : k ≤ m + 1) (α : multiIndicesLe 3 (m + 1)), multiIndexAbs α.1 = k →
          lpNorm (F α) 2 volume ≤ C₂ * ∑ γ : multiIndicesEq 3 k,
            lpNorm (multiIndexPartialDeriv γ.1 v) 2 (volume.restrict (epigraph3 φ))))
    {u : Euclid3 → ℝ} {U U_ext : multiIndicesLe 3 m → Euclid3 → ℝ}
    (hjet : HasRealSobolevJetOn (epigraph3 φ) m u U)
    {R : ℝ} (hR : ∀ᵐ x ∂volume.restrict (epigraph3 φ), R < ‖x‖ → u x = 0)
    (hU_ext_jet : HasRealSobolevJetOn univ m (steinEpigraphExt φ M N u) U_ext)
    (α : multiIndicesEq 3 m) :
    let α' : multiIndicesLe 3 m :=
      ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩
    let V₁_real : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
    let cardM : ℝ := (Fintype.card (multiIndicesEq 3 m) : ℝ)
    let cardM1 : ℝ := (Fintype.card (multiIndicesEq 3 (m + 1)) : ℝ)
    ∫⁻ h in {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t},
        (∫⁻ x : Euclid3, ‖U_ext α' (x + h) - U_ext α' x‖ₑ ^ (2 : ℝ)) /
          ‖h‖ₑ ^ (3 + 2 * σ) ≤
      ENNReal.ofReal
        ((8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
          6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
          (M + 4) ^ (3 + 2 * σ)) *
      ∑ γ : multiIndicesEq 3 m,
        ∫⁻ q in {q : Euclid3 × Euclid3 | (M + 2) * t ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ (M + 4) * t},
          ‖gagliardoDiffQuotient 3 σ 2
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ))) := by
  intro α' V₁_real cardM cardM1
  have hV₁_eq : volume (ball (0 : Euclid3) 1) = ENNReal.ofReal V₁_real :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hV₁_nn : 0 ≤ V₁_real := ENNReal.toReal_nonneg
  obtain ⟨hjet_all, _⟩ := hasRealSobolevJetOn_iff.mp hjet
  obtain ⟨hU_ext_all, _⟩ := hasRealSobolevJetOn_iff.mp hU_ext_jet
  have hu_lp : MemLp u 2 (volume.restrict (epigraph3 φ)) := hjet.memLp
  let w₁ : Euclid3 → ℝ := steinShiftedMollify φ M t u
  let w₀ : Euclid3 → ℝ := u - w₁
  have hw₁_cd : ContDiff ℝ ∞ w₁ := contDiff_steinShiftedMollify hM hφ ht hu_lp
  have hw₁_cs : HasCompactSupport w₁ := hasCompactSupport_steinShiftedMollify hM hφ ht hR
  have hw₁_lp : MemLp w₁ 2 (volume.restrict (epigraph3 φ)) :=
    (memLp_and_lpNorm_steinShiftedMollify_le hM hφ ht hu_lp).1
  have hw₀_lp : MemLp w₀ 2 (volume.restrict (epigraph3 φ)) := hu_lp.sub hw₁_lp
  have hw₁_jet : HasRealSobolevJetOn (epigraph3 φ) m w₁ (fun β ↦ multiIndexPartialDeriv β.1 w₁) :=
    hasRealSobolevJetOn_of_contDiff_hasCompactSupport m hw₁_cd hw₁_cs
  have hw₀_jet : HasRealSobolevJetOn (epigraph3 φ) m w₀
      (fun β ↦ U β - multiIndexPartialDeriv β.1 w₁) := hjet.sub hw₁_jet
  have hw₀_supp : ∃ R₀ : ℝ, ∀ᵐ x ∂volume.restrict (epigraph3 φ), R₀ < ‖x‖ → w₀ x = 0 := by
    obtain ⟨R₁, hR₁⟩ := hw₁_cs.isBounded.subset_closedBall (0 : Euclid3)
    refine ⟨max R R₁, hR.mono fun x hx hgt ↦ ?_⟩
    have h1 : u x = 0 := hx ((le_max_left R R₁).trans_lt hgt)
    have h2 : w₁ x = 0 := by
      by_contra hne
      have hmem : x ∈ closedBall (0 : Euclid3) R₁ := hR₁ (subset_tsupport w₁ hne)
      rw [mem_closedBall, dist_zero_right] at hmem
      linarith [le_max_right R R₁]
    simp [w₀, h1, h2]
  obtain ⟨W₀, hW₀_jet, _, hW₀_bd⟩ := hint w₀ _ hw₀_jet hw₀_supp
  obtain ⟨hW₀_all, _⟩ := hasRealSobolevJetOn_iff.mp hW₀_jet
  have hW₀α_lp : MemLp (W₀ α') 2 volume := by
    simpa [Measure.restrict_univ] using (hW₀_all α').2
  obtain ⟨F₁, hF₁_wd, hF₁_lp, _, _, hF₁_c1, hF₁_pd, hF₁_bd⟩ := hsmooth w₁ hw₁_cd hw₁_cs
  let α'' : multiIndicesLe 3 (m + 1) :=
    ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesEq.mp α.2).le.trans (Nat.le_succ m))⟩
  have hα''_lt : multiIndexAbs α''.1 < m + 1 := by
    rw [show multiIndexAbs α''.1 = m from mem_multiIndicesEq.mp α.2]; exact Nat.lt_succ_self m
  have hsplit_ae : U_ext α' =ᵐ[volume] W₀ α' + F₁ α'' := by
    have hu_eq : u = w₀ + w₁ := by ext x; simp [w₀]
    have hEadd : steinEpigraphExt φ M N u =ᵐ[volume.restrict univ]
        steinEpigraphExt φ M N w₀ + steinEpigraphExt φ M N w₁ := by
      rw [Measure.restrict_univ, hu_eq]
      exact steinEpigraphExt_add_ae hM hφ N hw₀_lp hw₁_lp
    have hwd_sum := (hW₀_all α').1.add (hF₁_wd α'')
    have h1 := (hU_ext_all α').1.ae_eq isOpen_univ (hwd_sum.congr_ae hEadd.symm EventuallyEq.rfl)
    rwa [Measure.restrict_univ] at h1
  let B := {v : Euclid3 | ‖steinShiftVec M t - v‖ ≤ t}
  let I_diff : ℝ≥0∞ := ∑ γ : multiIndicesEq 3 m,
    ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
      ‖(epigraph3 φ).indicator
          (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
        (epigraph3 φ).indicator
          (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^ (2 : ℝ)
  have hW₀_sq : ∫⁻ x : Euclid3, ‖W₀ α' x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C₁ ^ 2 * cardM * K₀ * t⁻¹ ^ 3) * I_diff := by
    have h1 : ∫⁻ x : Euclid3, ‖W₀ α' x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C₁ ^ 2 * cardM) * ∑ γ : multiIndicesEq 3 m,
          ∫⁻ x in epigraph3 φ,
            ‖(U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ -
              multiIndexPartialDeriv γ.1 w₁) x‖ₑ ^ (2 : ℝ) :=
      lintegral_enorm_sq_le_of_lpNorm_le_sum hC₁_nn hW₀α_lp
        (fun γ : multiIndicesEq 3 m ↦ ((hasRealSobolevJetOn_iff.mp hw₀_jet).1
          ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩).2)
        (hW₀_bd m le_rfl α' (mem_multiIndicesEq.mp α.2))
    refine h1.trans ?_
    conv_rhs =>
      rw [show C₁ ^ 2 * cardM * K₀ * t⁻¹ ^ 3 = (C₁ ^ 2 * cardM) * (K₀ * t⁻¹ ^ 3) by ring,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine mul_le_mul_right ?_ _
    dsimp only [I_diff]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    let γ' : multiIndicesLe 3 m :=
      ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩
    exact steinEpigraphExt_mollify_diff_sq_le hM hφ ht hK₀_nn hK₀ hu_lp (hjet_all γ').1
      (hjet_all γ').2
  have hF₁_sq : ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3) * I_diff :=
    steinEpigraphExt_smooth_grad_sum_sq_le hM hφ ht hC₂_nn hK₁_nn hK₁_bd hL₁_nn hL₁_bd hjet
      hw₁_cd hw₁_cs hF₁_lp hF₁_pd hF₁_bd α
  have hvol_Ak : volume {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t} ≤
      ENNReal.ofReal (t ^ 3 * V₁_real) := by
    have hsub : {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t} ⊆ closedBall (0 : Euclid3) t :=
      fun h hh ↦ by rw [mem_closedBall, dist_zero_right]; exact hh.2
    calc volume {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t}
        ≤ volume (closedBall (0 : Euclid3) t) := measure_mono hsub
      _ = ENNReal.ofReal (t ^ 3) * ENNReal.ofReal V₁_real := by
          rw [Measure.addHaar_closedBall volume (0 : Euclid3) ht.le, finrank_euclid3_fep, hV₁_eq]
      _ = ENNReal.ofReal (t ^ 3 * V₁_real) := (ENNReal.ofReal_mul (by positivity)).symm
  have hnum_tot : 8 * (∫⁻ x : Euclid3, ‖W₀ α' x‖ₑ ^ (2 : ℝ)) +
      2 * ENNReal.ofReal (t ^ 2) *
        ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((8 * (C₁ ^ 2 * cardM) * K₀ +
        6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) * t⁻¹ ^ 3) * I_diff := by
    have h1 : 8 * (∫⁻ x : Euclid3, ‖W₀ α' x‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (8 * (C₁ ^ 2 * cardM) * K₀ * t⁻¹ ^ 3) * I_diff := by
      refine (mul_le_mul_right hW₀_sq 8).trans_eq ?_
      rw [← mul_assoc, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 2; ring
    have h2 : 2 * ENNReal.ofReal (t ^ 2) *
        ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 3) * I_diff := by
      refine (mul_le_mul_right hF₁_sq _).trans_eq ?_
      rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hcancel : t ^ 2 * t⁻¹ ^ 2 = 1 := by field_simp [ht.ne']
      calc 2 * t ^ 2 * (3 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 2 * t⁻¹ ^ 3)
          = 6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * (t ^ 2 * t⁻¹ ^ 2) * t⁻¹ ^ 3 := by ring
        _ = 6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 3 := by rw [hcancel, mul_one]
    calc _ ≤ ENNReal.ofReal (8 * (C₁ ^ 2 * cardM) * K₀ * t⁻¹ ^ 3) * I_diff +
            ENNReal.ofReal (6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁ * t⁻¹ ^ 3) * I_diff :=
          add_le_add h1 h2
      _ = ENNReal.ofReal ((8 * (C₁ ^ 2 * cardM) * K₀ +
            6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) * t⁻¹ ^ 3) * I_diff := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hcoeff_simp :
      ENNReal.ofReal (t ^ 3 * V₁_real) / ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ)) *
        ENNReal.ofReal ((8 * (C₁ ^ 2 * cardM) * K₀ +
          6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) * t⁻¹ ^ 3) =
      ENNReal.ofReal (8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
        6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
        ENNReal.ofReal (t ^ (-(3 + 2 * σ))) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : (t / 2) ^ (3 + 2 * σ) = t ^ (3 + 2 * σ) / (2 : ℝ) ^ (3 + 2 * σ) :=
      Real.div_rpow ht.le (by norm_num) _
    rw [h1, Real.rpow_neg ht.le]
    field_simp [ht.ne', (Real.rpow_pos_of_pos ht (3 + 2 * σ)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 + 2 * σ)).ne']
  have hA_meas : MeasurableSet {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  calc ∫⁻ h in {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t},
          (∫⁻ x : Euclid3, ‖U_ext α' (x + h) - U_ext α' x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ)
      ≤ ∫⁻ _h in {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t},
          (8 * (∫⁻ x : Euclid3, ‖W₀ α' x‖ₑ ^ (2 : ℝ)) +
            2 * ENNReal.ofReal (t ^ 2) *
              ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ)) /
            ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ)) :=
        setLIntegral_mono_ae' hA_meas (Eventually.of_forall fun h hh ↦
          lintegral_shift_add_split_le hσ0 ht hsplit_ae hW₀α_lp (hF₁_c1 α'' hα''_lt) hh.1 hh.2)
    _ = ((8 * (∫⁻ x : Euclid3, ‖W₀ α' x‖ₑ ^ (2 : ℝ)) +
          2 * ENNReal.ofReal (t ^ 2) *
            ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j (F₁ α'') x‖ₑ ^ (2 : ℝ)) /
          ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ))) *
          volume {h : Euclid3 | t / 2 < ‖h‖ ∧ ‖h‖ ≤ t} := by rw [setLIntegral_const]
    _ ≤ (ENNReal.ofReal ((8 * (C₁ ^ 2 * cardM) * K₀ +
            6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) * t⁻¹ ^ 3) * I_diff /
          ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ))) * ENNReal.ofReal (t ^ 3 * V₁_real) :=
        mul_le_mul' (ENNReal.div_le_div_right hnum_tot _) hvol_Ak
    _ = (ENNReal.ofReal (t ^ 3 * V₁_real) / ENNReal.ofReal ((t / 2) ^ (3 + 2 * σ)) *
          ENNReal.ofReal ((8 * (C₁ ^ 2 * cardM) * K₀ +
            6 * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) * t⁻¹ ^ 3)) * I_diff := by
        simp only [ENNReal.div_eq_inv_mul]; ring
    _ = ENNReal.ofReal (8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
          6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
          (ENNReal.ofReal (t ^ (-(3 + 2 * σ))) * I_diff) := by rw [hcoeff_simp, mul_assoc]
    _ = ENNReal.ofReal (8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
          6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
          ∑ γ : multiIndicesEq 3 m, (ENNReal.ofReal (t ^ (-(3 + 2 * σ))) *
            ∫⁻ v in B, ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) (x + v) -
                (epigraph3 φ).indicator
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) x‖ₑ ^
                  (2 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
          6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
          ∑ γ : multiIndicesEq 3 m, (ENNReal.ofReal ((M + 4) ^ (3 + 2 * σ)) *
            ∫⁻ q in {q : Euclid3 × Euclid3 |
                (M + 2) * t ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ (M + 4) * t},
              ‖gagliardoDiffQuotient 3 σ 2
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
              ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ)))) :=
        mul_le_mul_right (Finset.sum_le_sum fun γ _ ↦ cone_ball_diff_le_annulus_gagliardo hM hφ ht
          hσ0 (hjet_all ⟨γ.1, mem_multiIndicesLe.mpr
            (mem_multiIndicesEq.mp γ.2).le⟩).2.aestronglyMeasurable.aemeasurable) _
    _ = ENNReal.ofReal
          ((8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
            6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
            (M + 4) ^ (3 + 2 * σ)) *
        ∑ γ : multiIndicesEq 3 m,
          ∫⁻ q in {q : Euclid3 × Euclid3 |
              (M + 2) * t ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ (M + 4) * t},
            ‖gagliardoDiffQuotient 3 σ 2
              (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
            ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ))) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Main fractional Stein epigraph Sobolev extension theorem at order $m + \sigma$ with
$\sigma \in (0, 1)$ whenever $m + 2 \le N$. -/
theorem steinEpigraphExt_fractional_jet {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M σ : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (m N : ℕ) (hmN : m + 2 ≤ N)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C ≥ 0, ∀ (u : Euclid3 → ℝ) (U : multiIndicesLe 3 m → Euclid3 → ℝ),
      HasRealSobolevJetOn (epigraph3 φ) m u U →
      (∃ R : ℝ, ∀ᵐ x ∂volume.restrict (epigraph3 φ), R < ‖x‖ → u x = 0) →
      ∃ U_ext : multiIndicesLe 3 m → Euclid3 → ℝ,
        HasRealSobolevJetOn univ m (steinEpigraphExt φ M N u) U_ext ∧
        (∀ α : multiIndicesLe 3 m, U_ext α =ᵐ[volume.restrict (epigraph3 φ)] U α) ∧
        (∀ (k : ℕ) (hk : k ≤ m) (α : multiIndicesLe 3 m), multiIndexAbs α.1 = k →
          lpNorm (U_ext α) 2 volume ≤
            C * ∑ γ : multiIndicesEq 3 k,
              lpNorm (U ⟨γ.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesEq.mp γ.2).le.trans hk)⟩) 2
                (volume.restrict (epigraph3 φ))) ∧
        (∀ α : multiIndicesEq 3 m,
          let α' : multiIndicesLe 3 m :=
            ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩
          gagliardoSqIntegral σ univ (U_ext α') ≤
            ENNReal.ofReal C *
              ∑ γ : multiIndicesEq 3 m,
                ((∫⁻ x in epigraph3 φ,
                  ‖U ⟨γ.1, mem_multiIndicesLe.mpr
                    (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ)) +
                 gagliardoSqIntegral σ (epigraph3 φ)
                  (U ⟨γ.1, mem_multiIndicesLe.mpr
                    (mem_multiIndicesEq.mp γ.2).le⟩))) := by
  have _ := hσ1
  obtain ⟨C₁, hC₁_nn, hint⟩ := steinEpigraphExt_integer_jet hM hφ m N (by omega)
  obtain ⟨C₂, hC₂_nn, hsmooth⟩ := steinEpigraphExt_smooth_deriv_jet hM hφ (m + 1) N hmN
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_sup_bound_of_continuous_cs
    contDiff_steinMollifier3D.continuous hasCompactSupport_steinMollifier3D
  have hK1_ex : ∀ j : Fin 3, ∃ K : ℝ, 0 ≤ K ∧
      ∀ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ K := fun j ↦
    exists_sup_bound_of_continuous_cs
      (contDiff_partialDerivReal j contDiff_steinMollifier3D).continuous
      (hasCompactSupport_partialDerivReal j hasCompactSupport_steinMollifier3D)
  let K₁ : ℝ := ∑ j : Fin 3, Classical.choose (hK1_ex j)
  have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun j _ ↦ (Classical.choose_spec (hK1_ex j)).1
  have hK₁_bd : ∀ j : Fin 3, ∀ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ K₁ :=
    fun j z ↦ ((Classical.choose_spec (hK1_ex j)).2 z).trans
      (Finset.single_le_sum (fun i _ ↦ (Classical.choose_spec (hK1_ex i)).1) (Finset.mem_univ j))
  let L₁ : ℝ := ∑ j : Fin 3, ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z|
  have hL₁_nn : 0 ≤ L₁ := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hL₁_bd : ∀ j : Fin 3, ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z| ≤ L₁ :=
    fun j ↦ Finset.single_le_sum
      (f := fun i : Fin 3 ↦ ∫ z : Euclid3, |partialDerivReal i steinMollifier3D z|)
      (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ j)
  let V₁_real : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  have hV₁_eq : volume (ball (0 : Euclid3) 1) = ENNReal.ofReal V₁_real :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hV₁_nn : 0 ≤ V₁_real := ENNReal.toReal_nonneg
  let cardM : ℝ := (Fintype.card (multiIndicesEq 3 m) : ℝ)
  let cardM1 : ℝ := (Fintype.card (multiIndicesEq 3 (m + 1)) : ℝ)
  let C_out_real : ℝ :=
    4 * ((1 : ℝ) ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
      V₁_real * (C₁ ^ 2 * cardM)
  let C_in_real : ℝ :=
    (8 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₁ ^ 2 * cardM) * K₀ +
      6 * (2 : ℝ) ^ (3 + 2 * σ) * V₁_real * (C₂ ^ 2 * cardM1 * cardM1) * L₁ * K₁) *
      (M + 4) ^ (3 + 2 * σ)
  let C_tot : ℝ := max C₁ (max C_out_real C_in_real)
  have hC_tot_nn : 0 ≤ C_tot := hC₁_nn.trans (le_max_left _ _)
  have hM4 : 0 < M + 4 := by linarith
  refine ⟨C_tot, hC_tot_nn, fun u U hjet ⟨R, hR⟩ ↦ ?_⟩
  obtain ⟨hjet_all, _⟩ := hasRealSobolevJetOn_iff.mp hjet
  obtain ⟨U_ext, hU_ext_jet, hU_ext_epi, hU_ext_bd⟩ := hint u U hjet ⟨R, hR⟩
  obtain ⟨hU_ext_all, _⟩ := hasRealSobolevJetOn_iff.mp hU_ext_jet
  refine ⟨U_ext, hU_ext_jet, hU_ext_epi, fun k hk α hαk ↦
    (hU_ext_bd k hk α hαk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg)), fun α ↦ ?_⟩
  intro α'
  have hUα_lp : MemLp (U_ext α') 2 volume := by
    simpa [Measure.restrict_univ] using (hU_ext_all α').2
  rw [gagliardoSqIntegral_univ_eq_shift σ hUα_lp.aestronglyMeasurable.aemeasurable]
  let F : Euclid3 → ℝ≥0∞ := fun h ↦
    (∫⁻ x : Euclid3, ‖U_ext α' (x + h) - U_ext α' x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ)
  have hsplit : ∫⁻ h : Euclid3, F h ≤
      (∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h) +
      (∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h) := by
    have hcov : univ ⊆ {h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
        {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)} ∪ {(0 : Euclid3)} := by
      intro h _
      by_cases h0 : h = 0
      · exact Or.inr (mem_singleton_iff.mpr h0)
      · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
        by_cases h1 : (1 : ℝ) < ‖h‖
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨hpos, not_lt.mp h1⟩)
    calc ∫⁻ h : Euclid3, F h
        = ∫⁻ h in univ, F h := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ h in ({h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
            {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)} ∪ {(0 : Euclid3)}), F h :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ h in ({h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
            {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}), F h) +
          (∫⁻ h in {(0 : Euclid3)}, F h) := lintegral_union_le _ _ _
      _ = ∫⁻ h in ({h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
            {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}), F h := by
          rw [Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure, add_zero]
      _ ≤ (∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h) +
          (∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h) := lintegral_union_le _ _ _
  have houter : ∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h ≤
      ENNReal.ofReal C_out_real * ∑ γ : multiIndicesEq 3 m,
        ∫⁻ x in epigraph3 φ,
          ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ) := by
    have h1 := lintegral_outer_gagliardo_le hσ0 zero_lt_one hUα_lp.aestronglyMeasurable.aemeasurable
    have h2 : ∫⁻ x : Euclid3, ‖U_ext α' x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C₁ ^ 2 * cardM) * ∑ γ : multiIndicesEq 3 m,
          ∫⁻ x in epigraph3 φ,
            ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ) :=
      lintegral_enorm_sq_le_of_lpNorm_le_sum hC₁_nn hUα_lp
        (fun γ ↦ (hjet_all ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩).2)
        (hU_ext_bd m le_rfl α' (mem_multiIndicesEq.mp α.2))
    have h1q : 0 < 1 - (2 : ℝ) ^ (-2 * σ) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    calc ∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h
        ≤ (4 * ENNReal.ofReal ((1 : ℝ) ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) *
            (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) * volume (ball (0 : Euclid3) 1)) *
            (ENNReal.ofReal (C₁ ^ 2 * cardM) * ∑ γ : multiIndicesEq 3 m,
              ∫⁻ x in epigraph3 φ,
                ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ)) :=
          h1.trans (mul_le_mul_right h2 _)
      _ = ENNReal.ofReal C_out_real * ∑ γ : multiIndicesEq 3 m,
            ∫⁻ x in epigraph3 φ,
              ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ) := by
          rw [← mul_assoc]
          congr 1
          rw [hV₁_eq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  let r : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ k)⁻¹
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by positivity
  let A : ℕ → Set Euclid3 := fun k ↦ {h : Euclid3 | r k / 2 < ‖h‖ ∧ ‖h‖ ≤ r k}
  let E : ℕ → Set (Euclid3 × Euclid3) := fun k ↦
    {q : Euclid3 × Euclid3 | (M + 2) * r k ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ (M + 4) * r k}
  have hcov_in : {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)} ⊆ ⋃ k : ℕ, A k := by
    intro h hh
    have hex : ∃ n : ℕ, r n < ‖h‖ := by
      obtain ⟨n, hn⟩ := exists_nat_gt ‖h‖⁻¹
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : ‖h‖⁻¹ < (2 : ℝ) ^ n := hn.trans h1
      calc r n = ((2 : ℝ) ^ n)⁻¹ := rfl
        _ < (‖h‖⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hh.1) h2
        _ = ‖h‖ := inv_inv _
    classical
    let idx := Nat.find hex
    have hspec : r idx < ‖h‖ := Nat.find_spec hex
    have hne : idx ≠ 0 := by
      intro h0
      have : 1 < ‖h‖ := by simpa [h0, r] using hspec
      linarith [hh.2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hmin : ¬ r k < ‖h‖ := Nat.find_min hex (show k < idx by omega)
    rw [hk] at hspec
    have hhalf : r (k + 1) = r k / 2 := by dsimp only [r]; rw [pow_succ]; field_simp
    rw [hhalf] at hspec
    exact mem_iUnion.mpr ⟨k, hspec, not_lt.mp hmin⟩
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet.inter
      (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const).measurableSet
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    intro q hqk hql
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hr_le : r l ≤ r (k + 1) := inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ l from hlt))
      have hhalf : r (k + 1) = r k / 2 := by dsimp only [r]; rw [pow_succ]; field_simp
      have hlt_end : (M + 4) * r l < (M + 2) * r k := by
        calc (M + 4) * r l ≤ (M + 4) * r (k + 1) := mul_le_mul_of_nonneg_left hr_le hM4.le
          _ = ((M + 4) / 2) * r k := by rw [hhalf]; ring
          _ < (M + 2) * r k := mul_lt_mul_of_pos_right (by linarith) (hr_pos k)
      linarith [hqk.1, hql.2]
    · have hr_le : r k ≤ r (l + 1) := inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show l + 1 ≤ k from hgt))
      have hhalf : r (l + 1) = r l / 2 := by dsimp only [r]; rw [pow_succ]; field_simp
      have hlt_end : (M + 4) * r k < (M + 2) * r l := by
        calc (M + 4) * r k ≤ (M + 4) * r (l + 1) := mul_le_mul_of_nonneg_left hr_le hM4.le
          _ = ((M + 4) / 2) * r l := by rw [hhalf]; ring
          _ < (M + 2) * r l := mul_lt_mul_of_pos_right (by linarith) (hr_pos l)
      linarith [hql.1, hqk.2]
  have hinner : ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h ≤
      ENNReal.ofReal C_in_real * ∑ γ : multiIndicesEq 3 m,
        gagliardoSqIntegral σ (epigraph3 φ)
          (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) := by
    calc ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h
        ≤ ∫⁻ h in ⋃ k : ℕ, A k, F h := lintegral_mono_set hcov_in
      _ ≤ ∑' k : ℕ, ∫⁻ h in A k, F h := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal C_in_real * ∑ γ : multiIndicesEq 3 m,
            ∫⁻ q in E k,
              ‖gagliardoDiffQuotient 3 σ 2
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
              ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ)))) :=
          tsum_le_tsum fun k ↦ steinEpigraphExt_dyadic_shell_le hM hφ hσ0 (hr_pos k) hC₁_nn hC₂_nn
            hK₀_nn hK₀ hK₁_nn hK₁_bd hL₁_nn hL₁_bd hint hsmooth hjet hR hU_ext_jet α
      _ = ENNReal.ofReal C_in_real * ∑ γ : multiIndicesEq 3 m,
            ∑' k : ℕ, ∫⁻ q in E k,
              ‖gagliardoDiffQuotient 3 σ 2
                (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
              ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ))) := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          have hswap : ∀ s : Finset (multiIndicesEq 3 m),
              (∑' k : ℕ, ∑ γ ∈ s, ∫⁻ q in E k,
                ‖gagliardoDiffQuotient 3 σ 2
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
                ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ)))) =
              ∑ γ ∈ s, ∑' k : ℕ, ∫⁻ q in E k,
                ‖gagliardoDiffQuotient 3 σ 2
                  (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) q‖ₑ ^ (2 : ℝ)
                ∂((volume.restrict (epigraph3 φ)).prod (volume.restrict (epigraph3 φ))) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => simp only [Finset.sum_cons, tsum_add, ih]
          exact hswap Finset.univ
      _ ≤ ENNReal.ofReal C_in_real * ∑ γ : multiIndicesEq 3 m,
            gagliardoSqIntegral σ (epigraph3 φ)
              (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun γ _ ↦ ?_) _
          rw [← lintegral_iUnion hE_meas hE_disj, gagliardoSqIntegral_apply]
          exact setLIntegral_le_lintegral _ _
  have hle_out : ENNReal.ofReal C_out_real ≤ ENNReal.ofReal C_tot :=
    ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
  have hle_in : ENNReal.ofReal C_in_real ≤ ENNReal.ofReal C_tot :=
    ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
  calc ∫⁻ h : Euclid3, F h
      ≤ ENNReal.ofReal C_out_real * ∑ γ : multiIndicesEq 3 m,
          (∫⁻ x in epigraph3 φ,
            ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal C_in_real * ∑ γ : multiIndicesEq 3 m,
          gagliardoSqIntegral σ (epigraph3 φ)
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) :=
        hsplit.trans (add_le_add houter hinner)
    _ ≤ ENNReal.ofReal C_tot * ∑ γ : multiIndicesEq 3 m,
          (∫⁻ x in epigraph3 φ,
            ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal C_tot * ∑ γ : multiIndicesEq 3 m,
          gagliardoSqIntegral σ (epigraph3 φ)
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩) :=
        add_le_add (mul_le_mul_left hle_out _) (mul_le_mul_left hle_in _)
    _ = ENNReal.ofReal C_tot * ∑ γ : multiIndicesEq 3 m,
          ((∫⁻ x in epigraph3 φ,
            ‖U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩ x‖ₑ ^ (2 : ℝ)) +
           gagliardoSqIntegral σ (epigraph3 φ)
            (U ⟨γ.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp γ.2).le⟩)) := by
        rw [← mul_add, Finset.sum_add_distrib]

end SteinFractionalEpigraph

end MeasureTheory
