module

public import PaperLib.Analysis.Spectral.Reflectionless.ResidueExpansion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Edge Blow-Up Profiles and Weak Homogeneity of Gap Spectra

Uniform $L^1(0, 1)$ rescaled square-root blow-up profiles of reflectionless densities at spectral
gap edges, together with weak homogeneity and positive Lebesgue measure of gap spectra under the
summable square-root Craig condition.

## Main declarations

- `Reflectionless.tendsto_sup_edge_l1_left`, `Reflectionless.tendsto_sup_edge_l1_right`:
  uniform $r \downarrow 0$ rescaled $L^1(0, 1)$ square-root blow-up profiles at `gapEndpointL`
  and `gapEndpointR`, both with explicit uniform error `err r → 0` and as an `sSup` limit over
  all reflectionless measures on `gapSpectrum`.
- `Reflectionless.limsup_gapSpectrum_density_ge_half`, `Reflectionless.volume_gapSpectrum_pos`:
  weak homogeneity (`limsup_{r ↓ 0} |Σ ∩ (x - r, x + r)| / (2r) ≥ 1 / 2`) at every `x ∈ Σ` and
  positivity of `volume Σ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators

namespace Reflectionless

/-! ### 1. Uniform Rescaled $L^1(0, 1)$ Edge Blow-Up Profiles -/

section EdgeL1Profile

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

private lemma abs_sqrt_max_add_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) :
    |Real.sqrt (max (x + y) 0) - Real.sqrt x| ≤ Real.sqrt |y| := by
  rcases le_or_gt (x + y) 0 with hxy | hxy
  · have hxy' : x ≤ |y| := le_trans (by linarith) (neg_le_abs y)
    rw [max_eq_right hxy, Real.sqrt_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hxy'
  · rw [max_eq_left hxy.le]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (abs_nonneg y)]
    have hprod : (Real.sqrt (x + y) - Real.sqrt x) * (Real.sqrt (x + y) + Real.sqrt x) = y := by
      calc (Real.sqrt (x + y) - Real.sqrt x) * (Real.sqrt (x + y) + Real.sqrt x)
          = Real.sqrt (x + y) ^ 2 - Real.sqrt x ^ 2 := by ring
        _ = (x + y) - x := by rw [Real.sq_sqrt hxy.le, Real.sq_sqrt hx]
        _ = y := by ring
    have hsum_ge : |Real.sqrt (x + y) - Real.sqrt x| ≤ Real.sqrt (x + y) + Real.sqrt x := by
      rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg (x + y), Real.sqrt_nonneg x]
    calc (Real.sqrt (x + y) - Real.sqrt x) ^ 2
        = |Real.sqrt (x + y) - Real.sqrt x| * |Real.sqrt (x + y) - Real.sqrt x| := by
            rw [← sq_abs, sq]
      _ ≤ |Real.sqrt (x + y) - Real.sqrt x| * (Real.sqrt (x + y) + Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |y| := by
            rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (x + y)) (Real.sqrt_nonneg x)),
              ← abs_mul, hprod]

private lemma sqrt_tsum_le_tsum_sqrt {f : ℤ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hsqrt_sum : Summable fun j ↦ Real.sqrt (f j)) :
    Summable f ∧ Real.sqrt (∑' j : ℤ, f j) ≤ ∑' j : ℤ, Real.sqrt (f j) := by
  have hle : ∀ j, Real.sqrt (f j) ≤ ∑' l : ℤ, Real.sqrt (f l) :=
    fun j ↦ hsqrt_sum.le_tsum j fun l _ ↦ Real.sqrt_nonneg _
  have hbd : ∀ j, f j ≤ (∑' l : ℤ, Real.sqrt (f l)) * Real.sqrt (f j) := fun j ↦ by
    calc f j = Real.sqrt (f j) * Real.sqrt (f j) := (Real.mul_self_sqrt (hf_nn j)).symm
      _ ≤ (∑' l : ℤ, Real.sqrt (f l)) * Real.sqrt (f j) :=
          mul_le_mul_of_nonneg_right (hle j) (Real.sqrt_nonneg _)
  have hf_sum : Summable f := (hsqrt_sum.mul_left _).of_nonneg_of_le hf_nn hbd
  refine ⟨hf_sum, Real.sqrt_le_iff.mpr ⟨tsum_nonneg fun j ↦ Real.sqrt_nonneg _, ?_⟩⟩
  exact (hf_sum.tsum_le_tsum hbd (hsqrt_sum.mul_left _)).trans_eq (by rw [tsum_mul_left, sq])

private lemma integrableOn_inv_sqrt_abs_sub_Ioo (p c d : ℝ) :
    IntegrableOn (fun E : ℝ ↦ (Real.sqrt |E - p|)⁻¹) (Ioo c d) volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun E ↦ ?_)
    (lt_of_le_of_lt (lintegral_inv_sqrt_abs_sub_le p (Ioo c d)) ?_)
  · rw [Real.eNorm_eq_ofReal (by positivity)]
  · rw [Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

private lemma setIntegral_inv_sqrt_abs_sub_Ioo_le (p : ℝ) {c d : ℝ} (hcd : c ≤ d) :
    ∫ E in Ioo c d, (Real.sqrt |E - p|)⁻¹ ≤ 2 * Real.sqrt 2 * Real.sqrt (d - c) := by
  have hint := integrableOn_inv_sqrt_abs_sub_Ioo p c d
  have hlin := lintegral_inv_sqrt_abs_sub_le p (Ioo c d)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    Real.volume_Ioo, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hcd) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity)] at hlin
  have h0 : 0 ≤ ∫ E in Ioo c d, (Real.sqrt |E - p|)⁻¹ := setIntegral_nonneg measurableSet_Ioo
    fun _ _ ↦ by positivity
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.sqrt_nonneg _))] at hle

private def edgeKernel (c d : ℝ → ℝ) (p r : ℝ) : ℝ :=
  (Real.sqrt r)⁻¹ * ∫ E in Ioo (c r) (d r), (Real.sqrt |E - p|)⁻¹

private lemma edgeKernel_bounds {c d : ℝ → ℝ} (p : ℝ) {r : ℝ} (hr : 0 < r)
    (hlen : d r - c r = r) :
    0 ≤ edgeKernel c d p r ∧ edgeKernel c d p r ≤ 2 * Real.sqrt 2 := by
  dsimp [edgeKernel]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg fun _ ↦ by positivity), ?_⟩
  have hle := setIntegral_inv_sqrt_abs_sub_Ioo_le p (c := c r) (d := d r) (by linarith)
  rw [hlen] at hle
  calc (Real.sqrt r)⁻¹ * ∫ E in Ioo (c r) (d r), (Real.sqrt |E - p|)⁻¹
      ≤ (Real.sqrt r)⁻¹ * (2 * Real.sqrt 2 * Real.sqrt r) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt 2 := by
        rw [mul_left_comm, inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne', mul_one]

private lemma tendsto_edgeKernel_zero {c d : ℝ → ℝ} {e p : ℝ} (hne : e ≠ p)
    (hlen : ∀ {r : ℝ}, 0 < r → d r - c r = r)
    (hdist_e : ∀ {r E : ℝ}, E ∈ Ioo (c r) (d r) → |e - E| < r) :
    Tendsto (edgeKernel c d p) (𝓝[>] 0) (𝓝 0) := by
  have hd : 0 < |e - p| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmaj : Tendsto (fun r : ℝ ↦ Real.sqrt (2 * r / |e - p|)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ 2 * r / |e - p|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.const_mul (2 : ℝ)).div_const |e - p|).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at h1
  refine squeeze_zero'
    (eventually_mem_nhdsWithin.mono fun r hr ↦ (edgeKernel_bounds p hr (hlen hr)).1) ?_ hmaj
  filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with r ⟨hr, hr_lt⟩
  dsimp [edgeKernel]
  have hpt : ∀ E ∈ Ioo (c r) (d r), (Real.sqrt |E - p|)⁻¹ ≤ Real.sqrt (2 / |e - p|) :=
    fun E hE ↦ by
      have htri : |e - p| ≤ |e - E| + |E - p| := by
        simpa [sub_add_sub_cancel] using abs_add_le (e - E) (E - p)
      have hdist : |e - p| / 2 ≤ |E - p| := by linarith [hdist_e hE]
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt ((inv_anti₀ (half_pos hd) hdist).trans_eq (inv_div _ _))
  have hint_le : ∫ E in Ioo (c r) (d r), (Real.sqrt |E - p|)⁻¹ ≤ r * Real.sqrt (2 / |e - p|) := by
    calc ∫ E in Ioo (c r) (d r), (Real.sqrt |E - p|)⁻¹
        ≤ ∫ _ in Ioo (c r) (d r), Real.sqrt (2 / |e - p|) :=
          setIntegral_mono_on (integrableOn_inv_sqrt_abs_sub_Ioo p (c r) (d r))
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo hpt
      _ = r * Real.sqrt (2 / |e - p|) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, hlen hr,
            ENNReal.toReal_ofReal hr.le, smul_eq_mul]
  calc (Real.sqrt r)⁻¹ * ∫ E in Ioo (c r) (d r), (Real.sqrt |E - p|)⁻¹
      ≤ (Real.sqrt r)⁻¹ * (r * Real.sqrt (2 / |e - p|)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.sqrt (2 * r / |e - p|) := by
        have h1 : (Real.sqrt r)⁻¹ * r = Real.sqrt r := by
          calc (Real.sqrt r)⁻¹ * r = (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by
                rw [Real.mul_self_sqrt hr.le]
            _ = Real.sqrt r := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hr).ne' _
        rw [← mul_assoc, h1, ← Real.sqrt_mul hr.le]; congr 1; ring

private lemma ae_summable_and_integrable_tsum_nonneg {ν : Measure ℝ} {F : ℤ → ℝ → ℝ}
    (hnn : ∀ j x, 0 ≤ F j x) (hF_int : ∀ j, Integrable (F j) ν)
    (hsum_int : Summable fun j : ℤ ↦ ∫ x : ℝ, F j x ∂ν) :
    (∀ᵐ x : ℝ ∂ν, Summable fun j : ℤ ↦ F j x) ∧
      Integrable (fun x : ℝ ↦ ∑' j : ℤ, F j x) ν := by
  have hlint_eq : ∀ j : ℤ, ∫⁻ x : ℝ, ENNReal.ofReal (F j x) ∂ν =
      ENNReal.ofReal (∫ x : ℝ, F j x ∂ν) := fun j ↦
    (ofReal_integral_eq_lintegral_ofReal (hF_int j) (.of_forall (hnn j))).symm
  have hlint_sum : ∫⁻ x : ℝ, ∑' j : ℤ, ENNReal.ofReal (F j x) ∂ν < ⊤ := by
    rw [lintegral_tsum fun j ↦ (hF_int j).aemeasurable.ennreal_ofReal]
    simp_rw [hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg (hnn j)) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x : ℝ ∂ν, ∑' j : ℤ, ENNReal.ofReal (F j x) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun j ↦ (hF_int j).aemeasurable.ennreal_ofReal) hlint_sum.ne
  have hae_sum : ∀ᵐ x : ℝ ∂ν, Summable fun j : ℤ ↦ F j x :=
    hae_fin.mono fun x hx ↦
      (ENNReal.summable_toReal hx.ne).congr fun j ↦ ENNReal.toReal_ofReal (hnn j x)
  refine ⟨hae_sum, AEMeasurable.aestronglyMeasurable
    (AEMeasurable.tsum fun j ↦ (hF_int j).aemeasurable), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ tsum_nonneg fun j ↦ hnn j x)]
  refine (lintegral_mono_ae ?_).trans_lt hlint_sum
  filter_upwards [hae_sum] with x hx
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hnn j x) hx]

private lemma gap_config_helpers (hcfg : IsGapConfig b₀ a₀ K a b) :
    (∀ k ∈ K, b₀ ≤ a k ∧ a k < b k ∧ b k ≤ a₀) ∧
      (K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k)) :=
  ⟨fun k hk ↦ ⟨(hcfg.2.2.1 k hk).1.le, (hcfg.2.2.1 k hk).2.1, (hcfg.2.2.1 k hk).2.2.le⟩,
   fun j hj l hl hjl ↦ by
     rw [Function.onFun, Set.disjoint_left]; intro x hxj hxl
     rcases hcfg.2.2.2 j hj l hl hjl with h | h <;> linarith [hxj.1, hxj.2, hxl.1, hxl.2]⟩

private lemma nonempty_isReflectionlessOn (hcfg : IsGapConfig b₀ a₀ K a b) :
    {μ : Measure ℝ | IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)}.Nonempty := by
  obtain ⟨hgap, hdisj⟩ := gap_config_helpers hcfg
  obtain ⟨μ, ⟨_, _, _, hμ, _⟩, _⟩ := exists_reflectionless_of_dirichletData hcfg.1 hgap hdisj
    (ξ := a) (fun k hk ↦ ⟨le_rfl, (hgap k hk).2.1.le⟩)
  exact ⟨μ, hμ⟩

private lemma single_pole_term_le {β e_pole E A : ℝ} (hβ_nn : 0 ≤ β) (hβ_le : β ≤ A)
    (hne : E ≠ e_pole) :
    |β ^ 2 / (E - e_pole)| ≤ (A * (Real.sqrt |E - e_pole|)⁻¹) ^ 2 := by
  have hp : 0 < |E - e_pole| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [abs_div, abs_of_nonneg (sq_nonneg _)]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ_nn hβ_le 2) hp.le).trans_eq ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hp.le, div_eq_mul_inv]

private lemma density_sub_profile_le_tsum_maj {k : ℤ} {w βk d : ℝ} (hw_nn : 0 ≤ w)
    (hβ_nn : 0 ≤ βk) (hd_pos : 0 < d) {totTerm remTerm maj : ℤ → ℝ} (htot_sum : Summable totTerm)
    (hsq_eq : (Real.pi * w) ^ 2 = max (∑' j : ℤ, totTerm j) 0)
    (htot_split : ∀ j, totTerm j = (if j = k then βk ^ 2 / d else 0) + remTerm j)
    (hmaj_nn : ∀ j, 0 ≤ maj j) (hmaj_sum : Summable maj)
    (hrem_le : ∀ j, |remTerm j| ≤ (Real.pi * maj j) ^ 2) :
    |w - βk / (Real.pi * Real.sqrt d)| ≤ ∑' j : ℤ, maj j := by
  let leadTerm : ℤ → ℝ := fun j ↦ if j = k then βk ^ 2 / d else 0
  have hlead_sum : Summable leadTerm := summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
    simp [leadTerm, show j ≠ k by simpa using hj]
  have hrem_sum : Summable remTerm :=
    (htot_sum.sub hlead_sum).congr fun j ↦ by rw [htot_split j, add_sub_cancel_left]
  have htsum_split : (∑' j : ℤ, totTerm j) = βk ^ 2 / d + ∑' j : ℤ, remTerm j := by
    rw [tsum_congr htot_split, hlead_sum.tsum_add hrem_sum,
      tsum_eq_single k (fun j hj ↦ by simp [leadTerm, hj])]
    simp [leadTerm]
  have hpi_w : Real.pi * w = Real.sqrt (max (βk ^ 2 / d + ∑' j : ℤ, remTerm j) 0) := by
    rw [← Real.sqrt_sq (mul_nonneg Real.pi_pos.le hw_nn), hsq_eq, htsum_split]
  have hdiff_pi : Real.pi * |w - βk / (Real.pi * Real.sqrt d)| ≤
      Real.sqrt |∑' j : ℤ, remTerm j| := by
    have hlhs : Real.pi * |w - βk / (Real.pi * Real.sqrt d)| =
        |Real.pi * w - Real.sqrt (βk ^ 2 / d)| := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hβ_nn]
      have heq_in : Real.pi * (w - βk / (Real.pi * Real.sqrt d)) =
          Real.pi * w - βk / Real.sqrt d := by
        rw [mul_sub]; congr 1; field_simp [Real.pi_ne_zero]
      rw [← heq_in, abs_mul, abs_of_pos Real.pi_pos]
    rw [hlhs, hpi_w]
    exact abs_sqrt_max_add_sub_sqrt_le (div_nonneg (sq_nonneg _) hd_pos.le)
  have hsqrt_dom_sum : Summable fun j ↦ Real.sqrt ((Real.pi * maj j) ^ 2) :=
    (hmaj_sum.mul_left Real.pi).congr fun j ↦
      (Real.sqrt_sq (mul_nonneg Real.pi_pos.le (hmaj_nn j))).symm
  obtain ⟨hdom_sum, hsqrt_dom_le⟩ := sqrt_tsum_le_tsum_sqrt (fun _ ↦ sq_nonneg _) hsqrt_dom_sum
  have hnorm_sum : Summable fun j ↦ |remTerm j| :=
    hdom_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hrem_le
  have habs_tsum : |∑' j : ℤ, remTerm j| ≤ ∑' j : ℤ, (Real.pi * maj j) ^ 2 :=
    (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hrem_le hdom_sum)
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  calc Real.pi * |w - βk / (Real.pi * Real.sqrt d)|
      ≤ Real.sqrt |∑' j : ℤ, remTerm j| := hdiff_pi
    _ ≤ Real.sqrt (∑' j : ℤ, (Real.pi * maj j) ^ 2) := Real.sqrt_le_sqrt habs_tsum
    _ ≤ ∑' j : ℤ, Real.sqrt ((Real.pi * maj j) ^ 2) := hsqrt_dom_le
    _ = Real.pi * ∑' j : ℤ, maj j := by
        rw [← tsum_mul_left]
        exact tsum_congr fun j ↦ Real.sqrt_sq (mul_nonneg Real.pi_pos.le (hmaj_nn j))

private lemma edge_l1_error_tendsto_and_bound [DecidablePred (· ∈ gapIndexSet K)]
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    {c d : ℝ → ℝ} {e : ℝ} (hlen : ∀ {r : ℝ}, 0 < r → d r - c r = r)
    (hdist_e : ∀ {r E : ℝ}, E ∈ Ioo (c r) (d r) → |e - E| < r)
    {dropL dropR : ℤ → Bool}
    (hneL : ∀ j ∈ gapIndexSet K, dropL j = false → e ≠ gapEndpointL b₀ a₀ a j)
    (hneR : ∀ j ∈ gapIndexSet K, dropR j = false → e ≠ gapEndpointR b₀ a₀ b j) :
    let c₀ : ℝ := Real.sqrt 2 / (Real.pi * (a₀ - b₀))
    let wt : ℤ → ℝ := fun j ↦
      if j ∈ gapIndexSet K then
        Real.sqrt (gapLength b₀ a₀ a b j) * craigFactor b₀ a₀ K a b j else 0
    let majE : ℤ → ℝ → ℝ := fun j E ↦
      c₀ * wt j * ((if dropL j then 0 else (Real.sqrt |E - gapEndpointL b₀ a₀ a j|)⁻¹) +
        (if dropR j then 0 else (Real.sqrt |E - gapEndpointR b₀ a₀ b j|)⁻¹))
    ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ {r : ℝ}, 0 < r → ∀ {fE : ℝ → ℝ}, Measurable fE →
        (∀ᵐ E : ℝ ∂(volume.restrict (Ioo (c r) (d r))),
          Summable (fun j : ℤ ↦ majE j E) → |fE E| ≤ ∑' j : ℤ, majE j E) →
        (Real.sqrt r)⁻¹ * ∫ E in Ioo (c r) (d r), |fE E| ≤ err r := by
  intro c₀ wt majE
  have hc₀_nn : 0 ≤ c₀ := div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg Real.pi_pos.le (sub_pos.mpr hcfg.1).le)
  have hwt_nn : ∀ j, 0 ≤ wt j := fun j ↦ by
    dsimp [wt]; split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le
    · exact le_rfl
  have hwt_sum : Summable wt := summable_sqrt_gapLength_mul_craigFactor hcraig
  let errTerm : ℝ → ℤ → ℝ := fun r j ↦ c₀ * wt j *
    ((if dropL j then 0 else edgeKernel c d (gapEndpointL b₀ a₀ a j) r) +
      (if dropR j then 0 else edgeKernel c d (gapEndpointR b₀ a₀ b j) r))
  let err : ℝ → ℝ := fun r ↦ if 0 < r then ∑' j : ℤ, errTerm r j else 0
  have herr_bds : ∀ {r : ℝ}, 0 < r → ∀ j,
      0 ≤ errTerm r j ∧ errTerm r j ≤ c₀ * wt j * (4 * Real.sqrt 2) := fun {r} hr j ↦ by
    have hL : 0 ≤ (if dropL j then 0 else edgeKernel c d (gapEndpointL b₀ a₀ a j) r) ∧
        (if dropL j then 0 else edgeKernel c d (gapEndpointL b₀ a₀ a j) r) ≤ 2 * Real.sqrt 2 := by
      split_ifs
      · exact ⟨le_rfl, by positivity⟩
      · exact edgeKernel_bounds _ hr (hlen hr)
    have hR : 0 ≤ (if dropR j then 0 else edgeKernel c d (gapEndpointR b₀ a₀ b j) r) ∧
        (if dropR j then 0 else edgeKernel c d (gapEndpointR b₀ a₀ b j) r) ≤ 2 * Real.sqrt 2 := by
      split_ifs
      · exact ⟨le_rfl, by positivity⟩
      · exact edgeKernel_bounds _ hr (hlen hr)
    exact ⟨mul_nonneg (mul_nonneg hc₀_nn (hwt_nn j)) (add_nonneg hL.1 hR.1),
      mul_le_mul_of_nonneg_left (by linarith [hL.2, hR.2]) (mul_nonneg hc₀_nn (hwt_nn j))⟩
  have herr_sum : ∀ {r : ℝ}, 0 < r → Summable (errTerm r) := fun {r} hr ↦
    ((hwt_sum.mul_left c₀).mul_right (4 * Real.sqrt 2)).of_nonneg_of_le
      (fun j ↦ (herr_bds hr j).1) (fun j ↦ (herr_bds hr j).2)
  have herr_lim : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have htsum_lim :
        Tendsto (fun r : ℝ ↦ ∑' j : ℤ, errTerm r j) (𝓝[>] 0) (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        ((hwt_sum.mul_left c₀).mul_right (4 * Real.sqrt 2)) (fun j ↦ ?_) ?_
      · by_cases hjK : j ∈ gapIndexSet K
        · have hL_lim : Tendsto (fun r : ℝ ↦
              if dropL j then (0 : ℝ) else edgeKernel c d (gapEndpointL b₀ a₀ a j) r)
              (𝓝[>] 0) (𝓝 0) := by
            cases h : dropL j
            · simpa using tendsto_edgeKernel_zero (hneL j hjK h) hlen hdist_e
            · simp
          have hR_lim : Tendsto (fun r : ℝ ↦
              if dropR j then (0 : ℝ) else edgeKernel c d (gapEndpointR b₀ a₀ b j) r)
              (𝓝[>] 0) (𝓝 0) := by
            cases h : dropR j
            · simpa using tendsto_edgeKernel_zero (hneR j hjK h) hlen hdist_e
            · simp
          simpa [errTerm] using (hL_lim.add hR_lim).const_mul (c₀ * wt j)
        · simp [errTerm, wt, hjK]
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) j
        rw [Real.norm_eq_abs, abs_of_nonneg (herr_bds hr j).1]
        exact (herr_bds hr j).2
    rw [tsum_zero] at htsum_lim
    exact htsum_lim.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      simp only [err, hr, ↓reduceIte])
  refine ⟨err, herr_lim, fun {r} hr {fE} hfE_meas hae_imp ↦ ?_⟩
  have hmaj_nn : ∀ j E, 0 ≤ majE j E := fun j E ↦ by
    dsimp [majE]
    have hL : 0 ≤ (if dropL j then 0 else (Real.sqrt |E - gapEndpointL b₀ a₀ a j|)⁻¹) := by
      split_ifs <;> positivity
    have hR : 0 ≤ (if dropR j then 0 else (Real.sqrt |E - gapEndpointR b₀ a₀ b j|)⁻¹) := by
      split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg hc₀_nn (hwt_nn j)) (add_nonneg hL hR)
  have h1_int : ∀ (b_drop : Bool) (p : ℝ), IntegrableOn
      (fun E ↦ if b_drop then (0 : ℝ) else (Real.sqrt |E - p|)⁻¹) (Ioo (c r) (d r)) volume :=
    fun b_drop p ↦ by cases b_drop <;> simp [integrableOn_inv_sqrt_abs_sub_Ioo]
  have hmaj_int : ∀ j, IntegrableOn (majE j) (Ioo (c r) (d r)) volume := fun j ↦
    ((h1_int (dropL j) _).add (h1_int (dropR j) _)).const_mul _
  have hmaj_int_eq : ∀ j, (Real.sqrt r)⁻¹ * ∫ E in Ioo (c r) (d r), majE j E = errTerm r j :=
    fun j ↦ by
      dsimp [majE, errTerm, edgeKernel]
      rw [integral_const_mul, integral_add (h1_int (dropL j) _) (h1_int (dropR j) _)]
      cases dropL j <;> cases dropR j <;> simp <;> ring
  have hsum_int_raw : Summable fun j : ℤ ↦ ∫ E in Ioo (c r) (d r), majE j E :=
    ((herr_sum hr).mul_left (Real.sqrt r)).congr fun j ↦ by
      rw [← hmaj_int_eq j, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_mul]
  have hsum_int_norm : Summable fun j : ℤ ↦ ∫ E in Ioo (c r) (d r), ‖majE j E‖ :=
    hsum_int_raw.congr fun j ↦ setIntegral_congr_fun measurableSet_Ioo fun E _ ↦
      (Real.norm_of_nonneg (hmaj_nn j E)).symm
  obtain ⟨hae_fin, hmaj_tsum_int⟩ :=
    ae_summable_and_integrable_tsum_nonneg hmaj_nn hmaj_int hsum_int_raw
  have hae_pt : ∀ᵐ E : ℝ ∂(volume.restrict (Ioo (c r) (d r))), |fE E| ≤ ∑' j : ℤ, majE j E :=
    hae_imp.and hae_fin |>.mono fun E ⟨h1, h2⟩ ↦ h1 h2
  have hfE_int : IntegrableOn (fun E ↦ |fE E|) (Ioo (c r) (d r)) volume :=
    hmaj_tsum_int.mono' (continuous_abs.measurable.comp hfE_meas).aestronglyMeasurable
      (hae_pt.mono fun E hE ↦ by rwa [Real.norm_eq_abs, abs_abs])
  simp only [err, hr, ↓reduceIte]
  have hint_le : ∫ E in Ioo (c r) (d r), |fE E| ≤ ∑' j : ℤ, ∫ E in Ioo (c r) (d r), majE j E :=
    (integral_mono_ae hfE_int hmaj_tsum_int hae_pt).trans_eq
      (integral_tsum_of_summable_integral_norm hmaj_int hsum_int_norm).symm
  calc (Real.sqrt r)⁻¹ * ∫ E in Ioo (c r) (d r), |fE E|
      ≤ (Real.sqrt r)⁻¹ * ∑' j : ℤ, ∫ E in Ioo (c r) (d r), majE j E :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ∑' j : ℤ, errTerm r j := by rw [← tsum_mul_left]; exact tsum_congr hmaj_int_eq

private lemma tendsto_sSup_of_uniform_bound (hcfg : IsGapConfig b₀ a₀ K a b)
    {F : ℝ → Measure ℝ → ℝ} (hF_nn : ∀ {r : ℝ}, 0 < r → ∀ μ, 0 ≤ F r μ)
    {err : ℝ → ℝ} (herr_lim : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ {r : ℝ}, 0 < r → ∀ {μ : Measure ℝ},
      IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b) → F r μ ≤ err r) :
    Tendsto (fun r : ℝ ↦
      sSup (F r '' {μ : Measure ℝ | IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)}))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨μ₀, hμ₀⟩ := nonempty_isReflectionlessOn hcfg
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_)
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_) herr_lim
  · refine le_csSup_of_le ?_ ⟨μ₀, hμ₀, rfl⟩ (hF_nn hr μ₀)
    exact ⟨err r, by rintro _ ⟨μ, hμ, rfl⟩; exact hbound hr hμ⟩
  · refine csSup_le ⟨_, μ₀, hμ₀, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩; exact hbound hr hμ

private lemma rescaled_edge_integral_left (w : ℝ → ℝ) (e β : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioo (0 : ℝ) 1, |Real.sqrt r * w (e - r * s) - β / (Real.pi * Real.sqrt s)| =
      (Real.sqrt r)⁻¹ * ∫ E in Ioo (e - r) e, |w E - β / (Real.pi * Real.sqrt (e - E))| := by
  let fE : ℝ → ℝ := fun E ↦ |w E - β / (Real.pi * Real.sqrt (e - E))|
  have h1 : ∫ s in Ioo (0 : ℝ) 1, |Real.sqrt r * w (e - r * s) - β / (Real.pi * Real.sqrt s)| =
      ∫ s in (0 : ℝ)..1, Real.sqrt r * fE (e - r * s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, _⟩ ↦ ?_
    dsimp [fE]; rw [show e - (e - r * s) = r * s by ring, Real.sqrt_mul hr.le]
    have heq_in : Real.sqrt r * (w (e - r * s) - β / (Real.pi * (Real.sqrt r * Real.sqrt s))) =
        Real.sqrt r * w (e - r * s) - β / (Real.pi * Real.sqrt s) := by
      rw [mul_sub]; congr 1
      field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hs0).ne', Real.pi_ne_zero]
    rw [← heq_in, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hr)]
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_mul fE hr.ne' e]
  simp only [mul_one, mul_zero, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← mul_assoc]
  congr 1
  calc Real.sqrt r * r⁻¹ = Real.sqrt r * (Real.sqrt r * Real.sqrt r)⁻¹ := by
        rw [Real.mul_self_sqrt hr.le]
    _ = (Real.sqrt r)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']

private lemma rescaled_edge_integral_right (w : ℝ → ℝ) (e β : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioo (0 : ℝ) 1, |Real.sqrt r * w (e + r * s) - β / (Real.pi * Real.sqrt s)| =
      (Real.sqrt r)⁻¹ * ∫ E in Ioo e (e + r), |w E - β / (Real.pi * Real.sqrt (E - e))| := by
  let fE : ℝ → ℝ := fun E ↦ |w E - β / (Real.pi * Real.sqrt (E - e))|
  have h1 : ∫ s in Ioo (0 : ℝ) 1, |Real.sqrt r * w (e + r * s) - β / (Real.pi * Real.sqrt s)| =
      ∫ s in (0 : ℝ)..1, Real.sqrt r * fE (e + r * s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, _⟩ ↦ ?_
    dsimp [fE]; rw [show e + r * s - e = r * s by ring, Real.sqrt_mul hr.le]
    have heq_in : Real.sqrt r * (w (e + r * s) - β / (Real.pi * (Real.sqrt r * Real.sqrt s))) =
        Real.sqrt r * w (e + r * s) - β / (Real.pi * Real.sqrt s) := by
      rw [mul_sub]; congr 1
      field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hs0).ne', Real.pi_ne_zero]
    rw [← heq_in, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hr)]
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul fE hr.ne' e]
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← mul_assoc]
  congr 1
  calc Real.sqrt r * r⁻¹ = Real.sqrt r * (Real.sqrt r * Real.sqrt r)⁻¹ := by
        rw [Real.mul_self_sqrt hr.le]
    _ = (Real.sqrt r)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']

/-- **Uniform Rescaled $L^1(0, 1)$ Blow-Up Profile at Left Gap Endpoints**: under `IsGapConfig` and
`SummableSqrtCraig`, for every `k ∈ gapIndexSet K`, there exists a `μ`-independent error function
`err : ℝ → ℝ` with `err r → 0` as `r ↓ 0` bounding the rescaled $L^1(0, 1)$ deviation of
`reflectionlessDensity μ (a_k' - r s)` from `β_{k,-}(μ) / (π √s)` uniformly over all reflectionless
measures `μ`, and consequently the supremum over `{μ | IsReflectionlessOn μ (gapSpectrum ...)}`
converges to `0` as `r ↓ 0`. -/
theorem tendsto_sup_edge_l1_left (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ gapIndexSet K) :
    (∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ {r : ℝ}, 0 < r → ∀ {μ : Measure ℝ},
        IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b) →
          ∫ s in Ioo (0 : ℝ) 1,
            |Real.sqrt r * reflectionlessDensity μ (gapEndpointL b₀ a₀ a k - r * s) -
              endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k /
                (Real.pi * Real.sqrt s)| ≤ err r) ∧
    Tendsto (fun r : ℝ ↦
      sSup ((fun μ : Measure ℝ ↦ ∫ s in Ioo (0 : ℝ) 1,
        |Real.sqrt r * reflectionlessDensity μ (gapEndpointL b₀ a₀ a k - r * s) -
          endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k /
            (Real.pi * Real.sqrt s)|) ''
        {μ : Measure ℝ | IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)}))
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let e := gapEndpointL b₀ a₀ a k
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  obtain ⟨err, herr_lim, herr_bd⟩ := edge_l1_error_tendsto_and_bound hcfg hcraig
    (c := fun r ↦ e - r) (d := fun _ ↦ e) (e := e)
    (fun _ ↦ by ring) (fun ⟨h1, h2⟩ ↦ by rw [abs_of_pos (by linarith)]; linarith)
    (dropL := fun j ↦ decide (j = k)) (dropR := fun _ ↦ false)
    (fun j hjK hjk ↦ (gapEndpoints_pairwise_distinct hcfg hk hjK).2
      (Ne.symm (of_decide_eq_false hjk)) |>.1)
    (fun j hjK _ ↦ (gapEndpoints_pairwise_distinct hcfg hk hjK).1)
  have hbound : ∀ {r : ℝ}, 0 < r → ∀ {μ : Measure ℝ},
      IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b) →
        ∫ s in Ioo (0 : ℝ) 1,
          |Real.sqrt r * reflectionlessDensity μ (e - r * s) -
            endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k /
              (Real.pi * Real.sqrt s)| ≤ err r := fun {r} hr {μ} hμ ↦ by
    let _ : IsProbabilityMeasure μ := hμ.1
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    rw [rescaled_edge_integral_left _ e (βL k) hr]
    have hcnt : ((gapEndpointL b₀ a₀ a '' gapIndexSet K) ∪
        (gapEndpointR b₀ a₀ b '' gapIndexSet K)).Countable :=
      ((Set.to_countable _).image _).union ((Set.to_countable _).image _)
    refine herr_bd hr ((measurable_reflectionlessDensity μ).sub (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (sq_reflectionlessDensity_ae_eq hcfg hcraig hμ).2,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcnt.measure_zero volume))]
      with E ⟨_, hE2⟩ ⟨hsum_S, hsq_eq, _⟩ hE_ep hsum_majE
    refine density_sub_profile_le_tsum_maj (k := k) (reflectionlessDensity_nonneg μ E)
      (endpointBetaL_nonneg hξ hk) (sub_pos.mpr hE2) hsum_S (by rwa [mul_pow])
      (remTerm := fun j ↦ if j ∈ gapIndexSet K then
        (if j = k then 0 else βL j ^ 2 / (gapEndpointL b₀ a₀ a j - E)) +
          βR j ^ 2 / (E - gapEndpointR b₀ a₀ b j) else 0)
      (fun j ↦ by
        dsimp [βL, βR, ξ, e]
        by_cases hjk : j = k
        · subst hjk; simp [hk]
        · by_cases hjK : j ∈ gapIndexSet K <;> simp [hjk, hjK])
      (fun j ↦ by
        dsimp
        refine mul_nonneg (mul_nonneg (by positivity) ?_)
          (add_nonneg (by split_ifs <;> positivity) (by positivity))
        split_ifs
        · exact mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le
        · exact le_rfl)
      hsum_majE (fun j ↦ ?_)
    by_cases hjK : j ∈ gapIndexSet K
    · simp only [hjK, ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true]
      let A : ℝ := (Real.sqrt 2 / (a₀ - b₀)) *
        (Real.sqrt (gapLength b₀ a₀ a b j) * craigFactor b₀ a₀ K a b j)
      have hA_nn : 0 ≤ A := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hγ0.le)
        (mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le)
      have hpi_A : Real.pi * (Real.sqrt 2 / (Real.pi * (a₀ - b₀)) *
          (Real.sqrt (gapLength b₀ a₀ a b j) * craigFactor b₀ a₀ K a b j)) = A := by
        dsimp [A]; field_simp [Real.pi_ne_zero, hγ0.ne']
      have hR_bd := single_pole_term_le (endpointBetaR_nonneg hξ hjK)
        (by simpa [A, mul_assoc] using endpointBetaR_le hcfg hcraig hξ hjK)
        (fun h ↦ hE_ep (Or.inr ⟨j, hjK, h.symm⟩))
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, zero_add]; subst hjk; rw [← mul_assoc, hpi_A]; exact hR_bd
      · simp only [hjk, ↓reduceIte]
        have hL_bd : |βL j ^ 2 / (gapEndpointL b₀ a₀ a j - E)| ≤
            (A * (Real.sqrt |E - gapEndpointL b₀ a₀ a j|)⁻¹) ^ 2 := by
          rw [show gapEndpointL b₀ a₀ a j - E = -(E - gapEndpointL b₀ a₀ a j) by ring, div_neg,
            abs_neg]
          exact single_pole_term_le (endpointBetaL_nonneg hξ hjK)
            (by simpa [A, mul_assoc] using endpointBetaL_le hcfg hcraig hξ hjK)
            (fun h ↦ hE_ep (Or.inl ⟨j, hjK, h.symm⟩))
        rw [← mul_assoc, hpi_A, mul_add]
        nlinarith [abs_add_le (βL j ^ 2 / (gapEndpointL b₀ a₀ a j - E))
          (βR j ^ 2 / (E - gapEndpointR b₀ a₀ b j)), hL_bd, hR_bd,
          mul_nonneg hA_nn (inv_nonneg.mpr (Real.sqrt_nonneg |E - gapEndpointL b₀ a₀ a j|)),
          mul_nonneg hA_nn (inv_nonneg.mpr (Real.sqrt_nonneg |E - gapEndpointR b₀ a₀ b j|))]
    · simp [hjK]
  exact ⟨⟨err, herr_lim, hbound⟩, tendsto_sSup_of_uniform_bound hcfg
    (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) herr_lim hbound⟩

/-- **Uniform Rescaled $L^1(0, 1)$ Blow-Up Profile at Right Gap Endpoints**: under `IsGapConfig`
and `SummableSqrtCraig`, for every `k ∈ gapIndexSet K`, there exists a `μ`-independent error
function `err : ℝ → ℝ` with `err r → 0` as `r ↓ 0` bounding the rescaled $L^1(0, 1)$ deviation of
`reflectionlessDensity μ (b_k' + r s)` from `β_{k,+}(μ) / (π √s)` uniformly over all reflectionless
measures `μ`, and consequently the supremum over `{μ | IsReflectionlessOn μ (gapSpectrum ...)}`
converges to `0` as `r ↓ 0`. -/
theorem tendsto_sup_edge_l1_right (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ gapIndexSet K) :
    (∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ {r : ℝ}, 0 < r → ∀ {μ : Measure ℝ},
        IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b) →
          ∫ s in Ioo (0 : ℝ) 1,
            |Real.sqrt r * reflectionlessDensity μ (gapEndpointR b₀ a₀ b k + r * s) -
              endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k /
                (Real.pi * Real.sqrt s)| ≤ err r) ∧
    Tendsto (fun r : ℝ ↦
      sSup ((fun μ : Measure ℝ ↦ ∫ s in Ioo (0 : ℝ) 1,
        |Real.sqrt r * reflectionlessDensity μ (gapEndpointR b₀ a₀ b k + r * s) -
          endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k /
            (Real.pi * Real.sqrt s)|) ''
        {μ : Measure ℝ | IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)}))
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let e := gapEndpointR b₀ a₀ b k
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  obtain ⟨err, herr_lim, herr_bd⟩ := edge_l1_error_tendsto_and_bound hcfg hcraig
    (c := fun _ ↦ e) (d := fun r ↦ e + r) (e := e)
    (fun _ ↦ by ring) (fun ⟨h1, h2⟩ ↦ by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    (dropL := fun _ ↦ false) (dropR := fun j ↦ decide (j = k))
    (fun j hjK _ ↦ (gapEndpoints_pairwise_distinct hcfg hjK hk).1.symm)
    (fun j hjK hjk ↦ (gapEndpoints_pairwise_distinct hcfg hk hjK).2
      (Ne.symm (of_decide_eq_false hjk)) |>.2)
  have hbound : ∀ {r : ℝ}, 0 < r → ∀ {μ : Measure ℝ},
      IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b) →
        ∫ s in Ioo (0 : ℝ) 1,
          |Real.sqrt r * reflectionlessDensity μ (e + r * s) -
            endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k /
              (Real.pi * Real.sqrt s)| ≤ err r := fun {r} hr {μ} hμ ↦ by
    let _ : IsProbabilityMeasure μ := hμ.1
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    rw [rescaled_edge_integral_right _ e (βR k) hr]
    have hcnt : ((gapEndpointL b₀ a₀ a '' gapIndexSet K) ∪
        (gapEndpointR b₀ a₀ b '' gapIndexSet K)).Countable :=
      ((Set.to_countable _).image _).union ((Set.to_countable _).image _)
    refine herr_bd hr ((measurable_reflectionlessDensity μ).sub (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (sq_reflectionlessDensity_ae_eq hcfg hcraig hμ).2,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcnt.measure_zero volume))]
      with E ⟨hE1, _⟩ ⟨hsum_S, hsq_eq, _⟩ hE_ep hsum_majE
    refine density_sub_profile_le_tsum_maj (k := k) (reflectionlessDensity_nonneg μ E)
      (endpointBetaR_nonneg hξ hk) (sub_pos.mpr hE1) hsum_S (by rwa [mul_pow])
      (remTerm := fun j ↦ if j ∈ gapIndexSet K then
        βL j ^ 2 / (gapEndpointL b₀ a₀ a j - E) +
          (if j = k then 0 else βR j ^ 2 / (E - gapEndpointR b₀ a₀ b j)) else 0)
      (fun j ↦ by
        dsimp [βL, βR, ξ, e]
        by_cases hjk : j = k
        · subst hjk; simp [hk, add_comm]
        · by_cases hjK : j ∈ gapIndexSet K <;> simp [hjk, hjK])
      (fun j ↦ by
        dsimp
        refine mul_nonneg (mul_nonneg (by positivity) ?_)
          (add_nonneg (by positivity) (by split_ifs <;> positivity))
        split_ifs
        · exact mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le
        · exact le_rfl)
      hsum_majE (fun j ↦ ?_)
    by_cases hjK : j ∈ gapIndexSet K
    · simp only [hjK, ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true]
      let A : ℝ := (Real.sqrt 2 / (a₀ - b₀)) *
        (Real.sqrt (gapLength b₀ a₀ a b j) * craigFactor b₀ a₀ K a b j)
      have hA_nn : 0 ≤ A := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hγ0.le)
        (mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le)
      have hpi_A : Real.pi * (Real.sqrt 2 / (Real.pi * (a₀ - b₀)) *
          (Real.sqrt (gapLength b₀ a₀ a b j) * craigFactor b₀ a₀ K a b j)) = A := by
        dsimp [A]; field_simp [Real.pi_ne_zero, hγ0.ne']
      have hL_bd : |βL j ^ 2 / (gapEndpointL b₀ a₀ a j - E)| ≤
          (A * (Real.sqrt |E - gapEndpointL b₀ a₀ a j|)⁻¹) ^ 2 := by
        rw [show gapEndpointL b₀ a₀ a j - E = -(E - gapEndpointL b₀ a₀ a j) by ring, div_neg,
          abs_neg]
        exact single_pole_term_le (endpointBetaL_nonneg hξ hjK)
          (by simpa [A, mul_assoc] using endpointBetaL_le hcfg hcraig hξ hjK)
          (fun h ↦ hE_ep (Or.inl ⟨j, hjK, h.symm⟩))
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, add_zero]; subst hjk; rw [← mul_assoc, hpi_A]; exact hL_bd
      · simp only [hjk, ↓reduceIte]
        have hR_bd := single_pole_term_le (endpointBetaR_nonneg hξ hjK)
          (by simpa [A, mul_assoc] using endpointBetaR_le hcfg hcraig hξ hjK)
          (fun h ↦ hE_ep (Or.inr ⟨j, hjK, h.symm⟩))
        rw [← mul_assoc, hpi_A, mul_add]
        nlinarith [abs_add_le (βL j ^ 2 / (gapEndpointL b₀ a₀ a j - E))
          (βR j ^ 2 / (E - gapEndpointR b₀ a₀ b j)), hL_bd, hR_bd,
          mul_nonneg hA_nn (inv_nonneg.mpr (Real.sqrt_nonneg |E - gapEndpointL b₀ a₀ a j|)),
          mul_nonneg hA_nn (inv_nonneg.mpr (Real.sqrt_nonneg |E - gapEndpointR b₀ a₀ b j|))]
    · simp [hjK]
  exact ⟨⟨err, herr_lim, hbound⟩, tendsto_sSup_of_uniform_bound hcfg
    (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) herr_lim hbound⟩

end EdgeL1Profile

/-! ### 2. Weak Homogeneity and Positive Lebesgue Measure of the Gap Spectrum -/

section WeakHomogeneity

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

private lemma integral_two_mul_sub_div_sq_add_sq {x a₀ y : ℝ} (hy : 0 < y) :
    ∫ t in x..a₀, 2 * (t - x) / ((t - x) ^ 2 + y ^ 2) =
      Real.log ((a₀ - x) ^ 2 + y ^ 2) - Real.log (y ^ 2) := by
  have hcont : Continuous fun t : ℝ ↦ 2 * (t - x) / ((t - x) ^ 2 + y ^ 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 2 * (t - x)).div (by fun_prop)
      fun t ↦ (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne'
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Real.log ((t - x) ^ 2 + y ^ 2))
    (fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2 + y ^ 2) (2 * (t - x)) t := by
        simpa using (((hasDerivAt_id t).sub_const x).pow 2).add_const (y ^ 2)
      simpa [div_eq_inv_mul, mul_comm] using hd.log (by positivity))
    (hcont.intervalIntegrable x a₀)
  rwa [sub_self, zero_pow two_ne_zero, zero_add] at heq

private lemma norm_sq_expHerglotz_extremal (hcfg : IsGapConfig b₀ a₀ K a b)
    {x : ℝ} (hx : x ∈ gapSpectrum b₀ a₀ K a b) {y : ℝ} (hy : 0 < y) :
    let ξx : ℤ → ℝ := fun j ↦ if b j ≤ x then a j else b j
    ‖expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξx) ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 =
      (y ^ 2)⁻¹ * Real.exp (-∫ t in gapSpectrum b₀ a₀ K a b, |t - x| / ((t - x) ^ 2 + y ^ 2)) := by
  intro ξx
  obtain ⟨hgap, hdisj⟩ := gap_config_helpers hcfg
  let φ := reflectionlessPhase b₀ a₀ K a b ξx
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hza_norm : ‖z - (a₀ : ℂ)‖ ^ 2 = (a₀ - x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
  have hre_int : (∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹).re =
      ∫ t in Icc b₀ a₀, (φ t / Real.pi) * ((t - x) / ((t - x) ^ 2 + y ^ 2)) := by
    have hmeas_φ : Measurable φ := by
      classical
      have hopen : ∀ r : ℤ → ℝ, MeasurableSet {t : ℝ | ∃ k ∈ K, t ∈ Ioo (a k) (r k)} := fun r ↦ by
        rw [show {t : ℝ | ∃ k ∈ K, t ∈ Ioo (a k) (r k)} = ⋃ k ∈ K, Ioo (a k) (r k) by
          ext t; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]]
        exact (isOpen_biUnion fun _ _ ↦ isOpen_Ioo).measurableSet
      exact Measurable.ite measurableSet_Iio measurable_const <|
        Measurable.ite (measurableSet_Ioi (a := a₀)) measurable_const <|
          Measurable.ite (hopen b) (Measurable.ite (hopen ξx) measurable_const measurable_const)
            measurable_const
    have hφ_bdd : ∀ t, φ t ∈ Icc 0 Real.pi := fun t ↦ by
      dsimp only [φ, reflectionlessPhase_def]
      split_ifs <;> constructor <;> linarith [Real.pi_pos]
    have hint_C : IntegrableOn
        (fun t : ℝ ↦ ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹) (Icc b₀ a₀) volume := by
      have hfin_Icc : IsFiniteMeasure (volume.restrict (Icc b₀ a₀)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.mono' (integrable_const y⁻¹)
        (((Complex.continuous_ofReal.measurable.comp hmeas_φ).div_const _).mul
          (Complex.continuous_ofReal.measurable.sub measurable_const).inv).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hφ_bdd t).1, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_inv]
      have h1 : φ t / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (hφ_bdd t).2
      have h2 : ‖(t : ℂ) - z‖⁻¹ ≤ y⁻¹ := inv_anti₀ hy <| by
        have him : y = |-(((t : ℂ) - z).im)| := by simp [z, abs_of_pos hy]
        rw [him, abs_neg]; exact Complex.abs_im_le_norm _
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_C]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp only [Complex.reCLM_apply]
    have hinv_re : (((t : ℂ) - z)⁻¹).re = (t - x) / ((t - x) ^ 2 + y ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_apply]; simp [z]; ring
    have hc : ((φ t : ℂ) / (Real.pi : ℂ)) = ((φ t / Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinv_re]
  have hae_id : (fun t : ℝ ↦ 2 * ((φ t / Real.pi) * ((t - x) / ((t - x) ^ 2 + y ^ 2)))) =ᵐ[
      volume.restrict (Ioo b₀ a₀)]
      fun t : ℝ ↦ ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2) -
        (gapSpectrum b₀ a₀ K a b).indicator (fun s ↦ |s - x| / ((s - x) ^ 2 + y ^ 2)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Icc b₀ a₀ := ⟨ht.1.le, ht.2.le⟩
    have hnot_lt : ¬ t < b₀ := not_lt.mpr ht.1.le
    have hnot_gt : ¬ a₀ < t := not_lt.mpr ht.2.le
    by_cases htS : t ∈ gapSpectrum b₀ a₀ K a b
    · have hnogap : ¬ ∃ j ∈ K, t ∈ Ioo (a j) (b j) := fun ⟨j, hjK, hj⟩ ↦
        htS.2 (mem_iUnion₂.mpr ⟨j, hjK, hj⟩)
      have hφt : φ t = Real.pi / 2 := by
        simp only [φ, reflectionlessPhase_def, hnot_lt, hnot_gt, hnogap, ↓reduceIte]
      rw [hφt, Set.indicator_of_mem htS]; field_simp [Real.pi_ne_zero]; ring
    · have hmem_gap : ∃ j ∈ K, t ∈ Ioo (a j) (b j) := by
        by_contra hno
        refine htS ⟨htIcc, fun h ↦ ?_⟩
        rcases mem_iUnion₂.mp h with ⟨j, hjK, htj⟩
        exact hno ⟨j, hjK, htj⟩
      rcases hmem_gap with ⟨j, hjK, htj⟩
      have hx_not_j : x ∉ Ioo (a j) (b j) := fun hxj ↦ hx.2 (mem_iUnion₂.mpr ⟨j, hjK, hxj⟩)
      have hside : b j ≤ x ∨ x ≤ a j := by by_contra! h; exact hx_not_j ⟨h.2, h.1⟩
      rw [Set.indicator_of_notMem htS, sub_zero]
      rcases hside with hbx | hxa
      · have hnot_ξ : ¬ ∃ l ∈ K, t ∈ Ioo (a l) (ξx l) := by
          rintro ⟨l, hlK, htl⟩
          have hjl : l = j := by
            by_contra hne
            have htl_b : t ∈ Ioo (a l) (b l) := ⟨htl.1, htl.2.trans_le (by
              dsimp [ξx]; split_ifs <;> [exact (hgap l hlK).2.1.le; exact le_rfl])⟩
            exact Set.disjoint_left.mp (hdisj hlK hjK hne) htl_b htj
          subst hjl; simp only [ξx, hbx, ↓reduceIte] at htl
          exact lt_irrefl _ (htl.1.trans htl.2)
        have hgap_ex : ∃ l ∈ K, t ∈ Ioo (a l) (b l) := ⟨j, hjK, htj⟩
        have hφt : φ t = 0 := by
          simp only [φ, reflectionlessPhase_def, hnot_lt, hnot_gt, hgap_ex, hnot_ξ, ↓reduceIte]
        rw [hφt, abs_of_neg (sub_neg.mpr (htj.2.trans_le hbx))]; ring
      · have hnot_le : ¬ b j ≤ x := not_le.mpr ((hxa.trans_lt htj.1).trans htj.2)
        have hex_ξ : ∃ l ∈ K, t ∈ Ioo (a l) (ξx l) := ⟨j, hjK, by simpa [ξx, hnot_le] using htj⟩
        have hgap_ex : ∃ l ∈ K, t ∈ Ioo (a l) (b l) := ⟨j, hjK, htj⟩
        have hφt : φ t = Real.pi := by
          simp only [φ, reflectionlessPhase_def, hnot_lt, hnot_gt, hgap_ex, hex_ξ, ↓reduceIte]
        rw [hφt, abs_of_pos (sub_pos.mpr (hxa.trans_lt htj.1))]; field_simp [Real.pi_ne_zero]; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2))
      (Ioo b₀ a₀) volume :=
    ((Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne').continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hSm := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hint2 : IntegrableOn (gapSpectrum b₀ a₀ K a b |>.indicator
      fun s ↦ |s - x| / ((s - x) ^ 2 + y ^ 2)) (Ioo b₀ a₀) volume :=
    ((((Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne').continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).indicator hSm)
  have htwo_re : 2 * (∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹).re =
      (Real.log ((a₀ - x) ^ 2 + y ^ 2) - Real.log (y ^ 2)) -
        ∫ t in gapSpectrum b₀ a₀ K a b, |t - x| / ((t - x) ^ 2 + y ^ 2) := by
    rw [hre_int, MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul,
      integral_congr_ae hae_id, integral_sub hint1 hint2]
    congr 1
    · have hsplit_int : ∫ t in Ioo b₀ a₀, ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2) =
          ∫ t in b₀..a₀, ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2) := by
        rw [intervalIntegral.integral_of_le hcfg.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcont_g : Continuous fun t : ℝ ↦ ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2) :=
        Continuous.div (by fun_prop) (by fun_prop) fun t ↦
          (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne'
      rw [hsplit_int, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable b₀ x) (hcont_g.intervalIntegrable x a₀)]
      have hleft0 : ∫ t in b₀..x, ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2) = 0 := by
        rw [intervalIntegral.integral_of_le hx.1.1]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; ring
      have hright_eq : ∫ t in x..a₀, ((t - x) + |t - x|) / ((t - x) ^ 2 + y ^ 2) =
          ∫ t in x..a₀, 2 * (t - x) / ((t - x) ^ 2 + y ^ 2) := by
        rw [intervalIntegral.integral_of_le hx.1.2, intervalIntegral.integral_of_le hx.1.2]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]; ring
      rw [hleft0, zero_add, hright_eq, integral_two_mul_sub_div_sq_add_sq hy]
    · rw [← MeasureTheory.integral_Icc_eq_integral_Ioo, MeasureTheory.integral_indicator hSm,
        Measure.restrict_restrict hSm, inter_eq_left.mpr (gapSpectrum_subset_Icc b₀ a₀ K a b)]
  rw [expHerglotz_def, norm_mul, norm_neg, norm_inv, Complex.norm_exp, mul_pow, inv_pow, hza_norm,
    ← Real.exp_nat_mul, Nat.cast_ofNat, htwo_re, Real.exp_sub, Real.exp_sub,
    Real.exp_log (by positivity), Real.exp_log (sq_pos_of_pos hy), div_eq_mul_inv, Real.exp_neg]
  have hpos1 : ((a₀ - x) ^ 2 + y ^ 2) ≠ 0 := (by positivity : 0 < (a₀ - x) ^ 2 + y ^ 2).ne'
  have hpos2 : y ^ 2 ≠ 0 := (sq_pos_of_pos hy).ne'
  field_simp [hpos1, hpos2]

private lemma extremal_kernel_integral_ge (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {x : ℝ} (hx : x ∈ gapSpectrum b₀ a₀ K a b) :
    ∃ B > 0, ∀ {y : ℝ}, 0 < y →
      Real.log y⁻¹ - Real.log B ≤
        ∫ E in gapSpectrum b₀ a₀ K a b, |E - x| / ((E - x) ^ 2 + y ^ 2) := by
  classical
  let specSet := gapSpectrum b₀ a₀ K a b
  obtain ⟨hgap, hdisj⟩ := gap_config_helpers hcfg
  let ξx : ℤ → ℝ := fun j ↦ if b j ≤ x then a j else b j
  have hξx : ∀ j ∈ K, ξx j ∈ Icc (a j) (b j) := fun j hj ↦ by
    dsimp [ξx]; split_ifs <;>
      [exact ⟨le_rfl, (hgap j hj).2.1.le⟩; exact ⟨(hgap j hj).2.1.le, le_rfl⟩]
  obtain ⟨μx, ⟨hμx_prob, _, hμx_eq, hμx_refl, _⟩, _⟩ :=
    exists_reflectionless_of_dirichletData hcfg.1 hgap hdisj hξx
  let _ : IsProbabilityMeasure μx := hμx_prob
  let ξμ := fun j ↦ dirichletZero μx (a j) (b j)
  have hξμ : IsDirichletData K a b ξμ :=
    fun j hj ↦ dirichletZero_mem_Icc μx (hcfg.2.2.1 j hj).2.1
  have hB_sum := summable_endpointBeta_sq_add hcfg hcraig hξμ
  let B : ℝ := max 1 (∑' k : ℤ, if k ∈ gapIndexSet K then
    endpointBetaL b₀ a₀ K a b ξμ k ^ 2 + endpointBetaR b₀ a₀ K a b ξμ k ^ 2 else 0)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨B, hB_pos, fun {y} hy ↦ ?_⟩
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hpf := (borelTransform_sq_eq_tsum hcfg hcraig hμx_refl
    (z := z) (fun E _ h ↦ hy.ne' (by simpa [z] using congrArg Complex.im h))).2
  have hnorm_sq_le : ‖borelTransform μx z‖ ^ 2 ≤ B / y := by
    rw [← norm_pow, hpf]
    let βL := endpointBetaL b₀ a₀ K a b ξμ
    let βR := endpointBetaR b₀ a₀ K a b ξμ
    have hterm_le : ∀ k : ℤ,
        ‖if k ∈ gapIndexSet K then
            (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
              (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
          else 0‖ ≤
          (if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0) / y := fun k ↦ by
      split_ifs with hk
      · have hy_le : ∀ e : ℝ, y ≤ ‖z - (e : ℂ)‖ := fun e ↦ by
          have him : y = |(z - (e : ℂ)).im| := by simp [z, abs_of_pos hy]
          rw [him]; exact Complex.abs_im_le_norm _
        have htri := norm_sub_le ((βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)))
          ((βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ)))
        simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
        exact (htri.trans (add_le_add
          (div_le_div_of_nonneg_left (sq_nonneg _) hy (hy_le _))
          (div_le_div_of_nonneg_left (sq_nonneg _) hy (hy_le _)))).trans_eq
          (add_div _ _ _).symm
      · simp
    have hsum_div := hB_sum.div_const y
    have h1 := (norm_tsum_le_tsum_norm (hsum_div.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_le)).trans
      ((hsum_div.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum
        hterm_le hsum_div)
    rw [tsum_div_const] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hy.le)
  have hexact : ‖borelTransform μx z‖ ^ 2 =
      (y ^ 2)⁻¹ * Real.exp (-∫ E in specSet, |E - x| / ((E - x) ^ 2 + y ^ 2)) := by
    rw [hμx_eq z (by simp [z, hy])]; exact norm_sq_expHerglotz_extremal hcfg hx hy
  rw [hexact] at hnorm_sq_le
  have hexp_le : Real.exp (-∫ E in specSet, |E - x| / ((E - x) ^ 2 + y ^ 2)) ≤ B * y := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq_le (sq_nonneg y)
    rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hy).ne', one_mul,
      show y ^ 2 * (B / y) = B * y by field_simp [hy.ne']] at hmul
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul hB_pos.ne' hy.ne'] at hlog
  rw [Real.log_inv]; linarith

private lemma mid_shell_inv_integral_le {specSet : Set ℝ} (hSm : MeasurableSet specSet)
    {x y R d : ℝ} (hy : 0 < y) (hyR : y < R)
    (hM_le : ∀ r ∈ Ioc 0 R, (volume (specSet ∩ Ioo (x - r) (x + r))).toReal ≤ 2 * d * r) :
    ∫ E in specSet ∩ {E : ℝ | y < |E - x| ∧ |E - x| ≤ R},
      |E - x| / ((E - x) ^ 2 + y ^ 2) ≤ 2 * d + 2 * d * Real.log (R / y) := by
  have hR_pos : 0 < R := hy.trans hyR
  have hm_abs : Measurable fun E : ℝ ↦ |E - x| := by fun_prop
  let S_mid := specSet ∩ {E : ℝ | y < |E - x| ∧ |E - x| ≤ R}
  have hS_mid_m : MeasurableSet S_mid :=
    hSm.inter ((measurableSet_lt measurable_const hm_abs).inter
      (measurableSet_le hm_abs measurable_const))
  have hS_mid_sub_Icc : S_mid ⊆ specSet ∩ Icc (x - R) (x + R) := fun E ⟨hES, _, hER⟩ ↦ by
    have hER' : |E - x| ≤ R := hER
    exact ⟨hES, by rw [abs_le] at hER'; exact ⟨by linarith, by linarith⟩⟩
  have hS_mid_fin : volume S_mid < ⊤ :=
    lt_of_le_of_lt (measure_mono (hS_mid_sub_Icc.trans inter_subset_right))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  let νE := volume.restrict S_mid
  let νt := volume.restrict (Ioo y R)
  have hfin_νE : IsFiniteMeasure νE := ⟨by simp [νE, hS_mid_fin]⟩
  have hfin_νt : IsFiniteMeasure νt := ⟨by simp [νt, Real.volume_Ioo, ENNReal.ofReal_lt_top]⟩
  have hinv_int : IntegrableOn (fun E : ℝ ↦ |E - x|⁻¹) S_mid volume := by
    refine Integrable.mono' (integrable_const y⁻¹) hm_abs.inv.aestronglyMeasurable
      (ae_restrict_of_forall_mem hS_mid_m fun E hE ↦ ?_)
    have hpos : 0 < |E - x| := hy.trans hE.2.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]; exact inv_anti₀ hy hE.2.1.le
  have hker_int : IntegrableOn (fun E : ℝ ↦ |E - x| / ((E - x) ^ 2 + y ^ 2)) S_mid volume :=
    ((Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne').continuousOn.integrableOn_Icc).mono_set
      (hS_mid_sub_Icc.trans inter_subset_right)
  have hker_le_inv : ∫ E in S_mid, |E - x| / ((E - x) ^ 2 + y ^ 2) ≤ ∫ E in S_mid, |E - x|⁻¹ := by
    refine setIntegral_mono_on hker_int hinv_int hS_mid_m fun E hE ↦ ?_
    have hpos : 0 < |E - x| := hy.trans hE.2.1
    rw [div_le_iff₀ (by positivity), ← sq_abs (E - x)]
    have hmul : |E - x|⁻¹ * |E - x| ^ 2 = |E - x| := by field_simp [hpos.ne']
    nlinarith [mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg y)]
  have hftc : ∀ E ∈ S_mid, |E - x|⁻¹ = R⁻¹ + ∫ t in Ioo |E - x| R, (t ^ 2)⁻¹ := fun E hE ↦ by
    have hpos : 0 < |E - x| := hy.trans hE.2.1
    have hcont_t : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (uIcc |E - x| R) :=
      (continuous_pow 2).continuousOn.inv₀ fun t ht ↦ by
        rw [uIcc_of_le hE.2.2] at ht; exact (sq_pos_of_pos (hpos.trans_le ht.1)).ne'
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -t⁻¹) (fun t ht ↦ by
        rw [uIcc_of_le hE.2.2] at ht
        convert (hasDerivAt_inv (hpos.trans_le ht.1).ne').neg using 1; ring)
      (intervalIntegrable_iff.mpr (hcont_t.integrableOn_Icc.mono_set uIoc_subset_uIcc))
    rw [intervalIntegral.integral_of_le hE.2.2,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hint_eq
    linarith
  let g : ℝ × ℝ → ℝ := fun p ↦ if |p.1 - x| < p.2 then (p.2 ^ 2)⁻¹ else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt (hm_abs.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const
  have hg_int : Integrable g (νE.prod νt) := by
    refine Integrable.mono' (integrable_const ((y ^ 2)⁻¹)) hg_meas.aestronglyMeasurable ?_
    have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(νE.prod νt), p ∈ S_mid ×ˢ Ioo y R := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (hS_mid_m.prod measurableSet_Ioo)
    filter_upwards [hprod_mem] with p ⟨_, hpt⟩
    rw [Real.norm_eq_abs]; dsimp [g]; split_ifs with hlt
    · rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg p.2))]
      exact inv_anti₀ (sq_pos_of_pos hy) (pow_le_pow_left₀ hy.le hpt.1.le 2)
    · simp [hy.le]
  have hslice_E : ∀ E ∈ S_mid, ∫ t in Ioo y R, g (E, t) = ∫ t in Ioo |E - x| R, (t ^ 2)⁻¹ :=
    fun E hE ↦ by
      have hsub_t : Ioo |E - x| R ⊆ Ioo y R := fun t ht ↦ ⟨hE.2.1.trans ht.1, ht.2⟩
      have heq_ind : ∀ t ∈ Ioo y R,
          g (E, t) = (Ioo |E - x| R).indicator (fun s ↦ (s ^ 2)⁻¹) t := fun t ht ↦ by
        dsimp [g]; split_ifs with hlt
        · rw [Set.indicator_of_mem (⟨hlt, ht.2⟩ : t ∈ Ioo |E - x| R)]
        · rw [Set.indicator_of_notMem (fun (hm : t ∈ Ioo |E - x| R) ↦ hlt hm.1)]
      rw [setIntegral_congr_fun measurableSet_Ioo heq_ind,
        MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub_t]
  have hslice_t : ∀ t ∈ Ioo y R, ∫ E in S_mid, g (E, t) =
      (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal * (t ^ 2)⁻¹ := fun t _ ↦ by
    have hm_lt : MeasurableSet {E : ℝ | |E - x| < t} := measurableSet_lt hm_abs measurable_const
    have heq_ind : ∀ E ∈ S_mid,
        g (E, t) = ({E : ℝ | |E - x| < t}).indicator (fun _ ↦ (t ^ 2)⁻¹) E := fun E _ ↦ by
      dsimp [g]; split_ifs with hlt
      · rw [Set.indicator_of_mem (hlt : E ∈ {E : ℝ | |E - x| < t})]
      · rw [Set.indicator_of_notMem (hlt : E ∉ {E : ℝ | |E - x| < t})]
    rw [setIntegral_congr_fun hS_mid_m heq_ind, MeasureTheory.integral_indicator hm_lt,
      Measure.restrict_restrict hm_lt, setIntegral_const, Measure.real_def, smul_eq_mul, inter_comm]
  have hfub : ∫ E in S_mid, (∫ t in Ioo |E - x| R, (t ^ 2)⁻¹) =
      ∫ t in Ioo y R, (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal * (t ^ 2)⁻¹ :=
    (setIntegral_congr_fun hS_mid_m fun E hE ↦ (hslice_E E hE).symm).trans <|
      (integral_integral_swap hg_int).trans (setIntegral_congr_fun measurableSet_Ioo hslice_t)
  have hvol_mid : (volume S_mid).toReal * R⁻¹ ≤ 2 * d := by
    have hIcc_eq : volume (specSet ∩ Icc (x - R) (x + R)) =
        volume (specSet ∩ Ioo (x - R) (x + R)) := by
      have hdiff_sub : (specSet ∩ Icc (x - R) (x + R)) \
          (specSet ∩ Ioo (x - R) (x + R)) ⊆ {x - R, x + R} := fun E ⟨⟨_, hIcc⟩, hnot⟩ ↦ by
        simp only [mem_insert_iff, mem_singleton_iff]; by_contra! hne
        exact hnot ⟨‹_›, lt_of_le_of_ne hIcc.1 hne.1.symm, lt_of_le_of_ne hIcc.2 hne.2⟩
      exact (measure_eq_measure_of_null_sdiff
        (inter_subset_inter_right _ Ioo_subset_Icc_self)
        (measure_mono_null hdiff_sub
          ((Set.Finite.insert _ (Set.finite_singleton _)).measure_zero volume))).symm
    have hle_2dR : (volume S_mid).toReal ≤ 2 * d * R := by
      have hm := ENNReal.toReal_mono
        (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
        (measure_mono hS_mid_sub_Icc)
      rw [hIcc_eq] at hm; exact hm.trans (hM_le R ⟨hR_pos, le_rfl⟩)
    exact (mul_le_mul_of_nonneg_right hle_2dR (by positivity)).trans_eq
      (mul_inv_cancel_right₀ hR_pos.ne' _)
  have hint_t_le :
      ∫ t in Ioo y R, (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal * (t ^ 2)⁻¹ ≤
        2 * d * Real.log (R / y) := by
    have hpt_t : ∀ t ∈ Ioo y R,
        (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal * (t ^ 2)⁻¹ ≤ 2 * d * t⁻¹ :=
      fun t ht ↦ by
        have ht_pos : 0 < t := hy.trans ht.1
        have hsub_Ioo : S_mid ∩ {E : ℝ | |E - x| < t} ⊆ specSet ∩ Ioo (x - t) (x + t) :=
          fun E ⟨⟨hES, _⟩, hlt⟩ ↦ by
            have hlt' : |E - x| < t := hlt
            exact ⟨hES, by rw [abs_lt] at hlt'; exact ⟨by linarith, by linarith⟩⟩
        have hvol_t : (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal ≤ 2 * d * t :=
          (ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)))
            (measure_mono hsub_Ioo)).trans (hM_le t ⟨ht_pos, ht.2.le⟩)
        exact (mul_le_mul_of_nonneg_right hvol_t (by positivity)).trans_eq
          (by field_simp [ht_pos.ne'])
    have hint_lhs : IntegrableOn
        (fun t : ℝ ↦ (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal * (t ^ 2)⁻¹)
        (Ioo y R) volume :=
      hg_int.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioo hslice_t)
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ 2 * d * t⁻¹) (Ioo y R) volume :=
      (((continuousOn_inv₀.mono fun t (ht : t ∈ Icc y R) ↦
        (hy.trans_le ht.1).ne').const_mul (2 * d)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    calc ∫ t in Ioo y R, (volume (S_mid ∩ {E : ℝ | |E - x| < t})).toReal * (t ^ 2)⁻¹
        ≤ ∫ t in Ioo y R, 2 * d * t⁻¹ :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpt_t
      _ = 2 * d * ∫ t in y..R, t⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hyR.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
      _ = 2 * d * Real.log (R / y) := by rw [integral_inv_of_pos hy hR_pos]
  have hdecomp : ∫ E in S_mid, |E - x|⁻¹ =
      (volume S_mid).toReal * R⁻¹ + ∫ E in S_mid, (∫ t in Ioo |E - x| R, (t ^ 2)⁻¹) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ R⁻¹) S_mid volume := integrable_const R⁻¹
    have hrem_int : IntegrableOn (fun E : ℝ ↦ ∫ t in Ioo |E - x| R, (t ^ 2)⁻¹) S_mid volume :=
      (hinv_int.sub hconst_int).congr_fun (fun E hE ↦ by dsimp; linarith [hftc E hE]) hS_mid_m
    rw [setIntegral_congr_fun hS_mid_m hftc, integral_add hconst_int hrem_int,
      setIntegral_const, Measure.real_def, smul_eq_mul]
  linarith [hker_le_inv, hdecomp, hfub, hvol_mid, hint_t_le]

private lemma kernel_integral_le_of_ball_density_bound (hcfg : IsGapConfig b₀ a₀ K a b)
    {x y R d : ℝ} (hy : 0 < y) (hyR : y < R)
    (hM_le : ∀ r ∈ Ioc 0 R,
      (volume (gapSpectrum b₀ a₀ K a b ∩ Ioo (x - r) (x + r))).toReal ≤ 2 * d * r) :
    ∫ E in gapSpectrum b₀ a₀ K a b, |E - x| / ((E - x) ^ 2 + y ^ 2) ≤
      (1 + 2 * d + (a₀ - b₀) / R + 2 * d * Real.log R) + 2 * d * Real.log y⁻¹ := by
  let specSet := gapSpectrum b₀ a₀ K a b
  have hSm : MeasurableSet specSet := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hR_pos : 0 < R := hy.trans hyR
  have hm_abs : Measurable fun E : ℝ ↦ |E - x| := by fun_prop
  let S_lo := specSet ∩ {E : ℝ | |E - x| ≤ y}
  let S_mid := specSet ∩ {E : ℝ | y < |E - x| ∧ |E - x| ≤ R}
  let S_hi := specSet ∩ {E : ℝ | R < |E - x|}
  have hS_lo_m : MeasurableSet S_lo := hSm.inter (measurableSet_le hm_abs measurable_const)
  have hS_mid_m : MeasurableSet S_mid :=
    hSm.inter ((measurableSet_lt measurable_const hm_abs).inter
      (measurableSet_le hm_abs measurable_const))
  have hS_hi_m : MeasurableSet S_hi := hSm.inter (measurableSet_lt measurable_const hm_abs)
  let ker : ℝ → ℝ := fun E ↦ |E - x| / ((E - x) ^ 2 + y ^ 2)
  have hker_int : IntegrableOn ker specSet volume :=
    ((Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne').continuousOn.integrableOn_Icc).mono_set
      (gapSpectrum_subset_Icc b₀ a₀ K a b)
  have hunion12 : Disjoint S_lo S_mid := Set.disjoint_left.mpr fun E h1 h2 ↦
    not_lt_of_ge h1.2 h2.2.1
  have hunion12_3 : Disjoint (S_lo ∪ S_mid) S_hi := Set.disjoint_left.mpr fun E h12 h3 ↦ by
    have h3' : R < |E - x| := h3.2
    rcases h12 with h1 | h2
    · have h1' : |E - x| ≤ y := h1.2; linarith
    · exact not_lt_of_ge h2.2.2 h3'
  have hspec_eq : specSet = (S_lo ∪ S_mid) ∪ S_hi := by
    ext E; simp only [S_lo, S_mid, S_hi, mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hE ↦ ?_, fun h ↦ ?_⟩
    · by_cases h1 : |E - x| ≤ y
      · exact Or.inl (Or.inl ⟨hE, h1⟩)
      · by_cases h2 : |E - x| ≤ R
        · exact Or.inl (Or.inr ⟨hE, lt_of_not_ge h1, h2⟩)
        · exact Or.inr ⟨hE, lt_of_not_ge h2⟩
    · rcases h with (h1 | h2) | h3 <;> [exact h1.1; exact h2.1; exact h3.1]
  have hlo_le : ∫ E in S_lo, ker E ≤ 1 := by
    have hsub : S_lo ⊆ Icc (x - y) (x + y) := fun E ⟨_, hEy⟩ ↦ by
      have hEy' : |E - x| ≤ y := hEy
      rw [abs_le] at hEy'; exact ⟨by linarith, by linarith⟩
    have hfin : IsFiniteMeasure (volume.restrict S_lo) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono hsub)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
    calc ∫ E in S_lo, ker E
        ≤ ∫ _ in S_lo, (2 * y)⁻¹ := by
          refine setIntegral_mono_on (hker_int.mono_set inter_subset_left)
            (integrable_const (2 * y)⁻¹) hS_lo_m fun E _ ↦ ?_
          dsimp [ker]
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (|E - x| - y), sq_abs (E - x)]
      _ = (volume S_lo).toReal * (2 * y)⁻¹ := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ (2 * y) * (2 * y)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hvol : volume S_lo ≤ volume (Icc (x - y) (x + y)) := measure_mono hsub
          rw [Real.volume_Icc, show x + y - (x - y) = 2 * y by ring] at hvol
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hhi_le : ∫ E in S_hi, ker E ≤ (a₀ - b₀) / R := by
    have hsub : S_hi ⊆ Icc b₀ a₀ :=
      inter_subset_left.trans (gapSpectrum_subset_Icc b₀ a₀ K a b)
    have hfin : IsFiniteMeasure (volume.restrict S_hi) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono hsub)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
    calc ∫ E in S_hi, ker E
        ≤ ∫ _ in S_hi, R⁻¹ := by
          refine setIntegral_mono_on (hker_int.mono_set inter_subset_left)
            (integrable_const R⁻¹) hS_hi_m fun E hE ↦ ?_
          dsimp [ker]; have hpos : 0 < |E - x| := hR_pos.trans hE.2
          have h1 : |E - x| / ((E - x) ^ 2 + y ^ 2) ≤ |E - x|⁻¹ := by
            rw [div_le_iff₀ (by positivity), ← sq_abs (E - x)]
            have hmul : |E - x|⁻¹ * |E - x| ^ 2 = |E - x| := by field_simp [hpos.ne']
            nlinarith [mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg y)]
          exact h1.trans (inv_anti₀ hR_pos hE.2.le)
      _ = (volume S_hi).toReal * R⁻¹ := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ (a₀ - b₀) * R⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hvol : volume S_hi ≤ volume (Icc b₀ a₀) := measure_mono hsub
          rw [Real.volume_Icc] at hvol
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
            (ENNReal.toReal_ofReal (sub_nonneg.mpr hcfg.1.le))
      _ = (a₀ - b₀) / R := div_eq_mul_inv _ _
  have hmid_le := mid_shell_inv_integral_le hSm hy hyR hM_le
  have htotal_split : ∫ E in specSet, ker E =
      (∫ E in S_lo, ker E) + (∫ E in S_mid, ker E) + (∫ E in S_hi, ker E) := by
    conv_lhs => rw [hspec_eq]
    rw [setIntegral_union hunion12_3 hS_hi_m
      (hker_int.mono_set (by rw [hspec_eq]; exact subset_union_left))
      (hker_int.mono_set inter_subset_left),
      setIntegral_union hunion12 hS_mid_m
        (hker_int.mono_set inter_subset_left) (hker_int.mono_set inter_subset_left)]
  have hlog_div : Real.log (R / y) = Real.log R + Real.log y⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul hR_pos.ne' (inv_pos.mpr hy).ne']
  rw [htotal_split]; rw [hlog_div] at hmid_le
  linarith

/-- **Weak Homogeneity of Gap Spectra under Summable Square-Root Craig Interactions**: for every
point `x ∈ gapSpectrum b₀ a₀ K a b`, the upper symmetric Lebesgue density of `gapSpectrum` at `x`
is at least `1 / 2`, expressed both in elementary `∀ d < 1 / 2, ∀ r₀ > 0, ∃ r ∈ (0, r₀)` form and
as an `EReal` `Filter.limsup` inequality. -/
theorem limsup_gapSpectrum_density_ge_half (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {x : ℝ} (hx : x ∈ gapSpectrum b₀ a₀ K a b) :
    (∀ d < (1 / 2 : ℝ), ∀ r₀ > 0, ∃ r ∈ Ioo 0 r₀,
      d < (volume (gapSpectrum b₀ a₀ K a b ∩ Ioo (x - r) (x + r))).toReal / (2 * r)) ∧
    (((1 / 2 : ℝ) : EReal) ≤ Filter.limsup
      (fun r : ℝ ↦ (((volume (gapSpectrum b₀ a₀ K a b ∩ Ioo (x - r) (x + r))).toReal /
        (2 * r) : ℝ) : EReal)) (𝓝[>] 0)) := by
  let specSet := gapSpectrum b₀ a₀ K a b
  have helem : ∀ d < (1 / 2 : ℝ), ∀ r₀ > 0, ∃ r ∈ Ioo 0 r₀,
      d < (volume (specSet ∩ Ioo (x - r) (x + r))).toReal / (2 * r) := by
    intro d hd r₀ hr₀
    by_cases hd0 : d < 0
    · exact ⟨r₀ / 2, ⟨half_pos hr₀, half_lt_self hr₀⟩,
        hd0.trans_le (div_nonneg ENNReal.toReal_nonneg (by positivity))⟩
    · push Not at hd0
      by_contra! hno
      let R : ℝ := min (r₀ / 2) (1 / 2)
      have hR_pos : 0 < R := lt_min (half_pos hr₀) (by norm_num)
      have hR_lt_r0 : R < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
      have hM_le : ∀ r ∈ Ioc 0 R,
          (volume (specSet ∩ Ioo (x - r) (x + r))).toReal ≤ 2 * d * r := fun r ⟨hr1, hr2⟩ ↦ by
        have h := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp (hno r ⟨hr1, hr2.trans_lt hR_lt_r0⟩)
        linarith
      obtain ⟨B, hB_pos, hlower⟩ := extremal_kernel_integral_ge hcfg hcraig hx
      let C_tail : ℝ := 1 + 2 * d + (a₀ - b₀) / R + 2 * d * Real.log R
      have hgap_d : 0 < 1 - 2 * d := by linarith
      let K_const : ℝ := |C_tail + Real.log B| + 1
      let M_exp : ℝ := K_const / (1 - 2 * d)
      let y₀ : ℝ := min (R / 2) (Real.exp (-M_exp - 1))
      have hy₀_pos : 0 < y₀ := lt_min (half_pos hR_pos) (Real.exp_pos _)
      have hy₀_lt_R : y₀ < R := (min_le_left _ _).trans_lt (half_lt_self hR_pos)
      have hlog_y₀ : M_exp + 1 ≤ Real.log y₀⁻¹ := by
        rw [Real.log_inv]
        have h := Real.log_le_log hy₀_pos (min_le_right _ _)
        rw [Real.log_exp] at h; linarith
      have hineq := (hlower hy₀_pos).trans
        (kernel_integral_le_of_ball_density_bound hcfg hy₀_pos hy₀_lt_R hM_le)
      have h2 : (1 - 2 * d) * (M_exp + 1) ≤ K_const :=
        (mul_le_mul_of_nonneg_left hlog_y₀ hgap_d.le).trans <|
          (by dsimp [C_tail] at hineq ⊢; linarith :
            (1 - 2 * d) * Real.log y₀⁻¹ ≤ C_tail + Real.log B).trans
            (by dsimp [K_const]; linarith [le_abs_self (C_tail + Real.log B)])
      have h3 : (1 - 2 * d) * M_exp = K_const := mul_div_cancel₀ K_const hgap_d.ne'
      linarith
  refine ⟨helem, ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨M, hSM, hM_half⟩ : ∃ M : ℝ,
      Filter.limsup
        (fun r : ℝ ↦ (((volume (specSet ∩ Ioo (x - r) (x + r))).toReal / (2 * r) : ℝ) : EReal))
        (𝓝[>] 0) < (M : EReal) ∧ M < 1 / 2 := by
    generalize hS_eq :
      Filter.limsup
        (fun r : ℝ ↦ (((volume (specSet ∩ Ioo (x - r) (x + r))).toReal / (2 * r) : ℝ) : EReal))
        (𝓝[>] 0) = S at hlt ⊢
    cases S with
    | bot => exact ⟨0, EReal.bot_lt_coe 0, by norm_num⟩
    | coe s =>
      have hs : s < 1 / 2 := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(s + 1 / 2) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    | top => exact absurd hlt (not_lt_of_ge le_top)
  have hev := Filter.eventually_lt_of_limsup_lt hSM
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  obtain ⟨r, ⟨hr_pos, _⟩, hr_gt⟩ := helem M hM_half r₀ hr₀_pos
  have hdist : dist r 0 < r₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
  exact not_lt_of_gt hr_gt (EReal.coe_lt_coe_iff.mp (hr₀ hdist hr_pos))

/-- **Positive Lebesgue Measure of Gap Spectra under Summable Square-Root Craig Interactions**:
every gap configuration satisfying `SummableSqrtCraig` has
`0 < volume (gapSpectrum b₀ a₀ K a b)`. -/
theorem volume_gapSpectrum_pos (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) :
    0 < volume (gapSpectrum b₀ a₀ K a b) := by
  have hb₀ : b₀ ∈ gapSpectrum b₀ a₀ K a b := by
    simpa using gapEndpointR_mem_gapSpectrum hcfg (Set.mem_insert 0 K)
  obtain ⟨r, ⟨hr_pos, _⟩, hr_gt⟩ :=
    (limsup_gapSpectrum_density_ge_half hcfg hcraig hb₀).1 (1 / 4) (by norm_num) 1 one_pos
  have htoReal_pos : 0 < (volume (gapSpectrum b₀ a₀ K a b ∩ Ioo (b₀ - r) (b₀ + r))).toReal :=
    (div_pos_iff_of_pos_right (by positivity : 0 < 2 * r)).mp (lt_trans (by norm_num) hr_gt)
  have hvol_pos : 0 < volume (gapSpectrum b₀ a₀ K a b ∩ Ioo (b₀ - r) (b₀ + r)) := by
    by_contra! h0
    rw [nonpos_iff_eq_zero.mp h0, ENNReal.toReal_zero] at htoReal_pos
    exact lt_irrefl 0 htoReal_pos
  exact hvol_pos.trans_le (measure_mono inter_subset_left)

end WeakHomogeneity

end Reflectionless
