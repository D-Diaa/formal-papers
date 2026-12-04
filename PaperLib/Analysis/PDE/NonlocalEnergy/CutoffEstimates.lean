module

public import PaperLib.Analysis.PDE.NonlocalEnergy.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Zero-Extension and Lipschitz Cutoff Estimates for Nonlocal Energies

This module establishes boundary zero-extension and bounded Lipschitz cutoff product estimates
for translation-invariant nonlocal quadratic energies `nonlocalEnergy Ω j m` on bounded open
Euclidean domains `Ω ⊆ EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `PaperLib.NonlocalEnergy.zeroExtensionConst`, `PaperLib.NonlocalEnergy.zeroExtensionConst_def`,
  `PaperLib.NonlocalEnergy.zeroExtensionConst_pos`: deterministic boundary-distance constant for
  the whole-space zero-extension estimate.
- `PaperLib.NonlocalEnergy.nonlocalEnergy_extendByZero_le_const`,
  `PaperLib.NonlocalEnergy.nonlocalEnergy_extendByZero_le`: whole-space zero-extension bounds for
  functions supported a.e. inside an open subset `Ω'` with `closure Ω' ⊆ Ω`.
- `PaperLib.NonlocalEnergy.nonlocalEnergy_smul_le`,
  `PaperLib.NonlocalEnergy.nonlocalEnergy_smul_le_of_lipschitzOnWith`: bounded Lipschitz cutoff
  product estimates `nonlocalEnergy Ω j (fun x ↦ φ x • m x)`.
-/

public section

noncomputable section

namespace PaperLib.NonlocalEnergy

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Zero Extension Estimate -/

section ZeroExtension

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- Deterministic positive constant depending only on `Ω'` and `Ω` in the zero-extension
estimate: `2 * (1 + d⁻¹ ^ 2)` where `d = inf_{x ∈ Ω'} dist(x, Ωᶜ)` when `Ω'` and `Ωᶜ` are
nonempty, and `1` otherwise. -/
def zeroExtensionConst (Ω' Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  let _ := Classical.propDecidable
  if Ω'.Nonempty ∧ Ωᶜ.Nonempty then
    2 * (1 + (sInf ((fun x ↦ Metric.infDist x Ωᶜ) '' Ω'))⁻¹ ^ 2)
  else 1

/-- Definitional unfolding of `zeroExtensionConst`. -/
theorem zeroExtensionConst_def (Ω' Ω : Set (EuclideanSpace ℝ (Fin n))) :
    zeroExtensionConst Ω' Ω =
      let _ := Classical.propDecidable
      if Ω'.Nonempty ∧ Ωᶜ.Nonempty then
        2 * (1 + (sInf ((fun x ↦ Metric.infDist x Ωᶜ) '' Ω'))⁻¹ ^ 2)
      else 1 := by
  rfl

/-- Strict positivity of `zeroExtensionConst Ω' Ω` for all subsets `Ω', Ω`. -/
theorem zeroExtensionConst_pos (Ω' Ω : Set (EuclideanSpace ℝ (Fin n))) :
    0 < zeroExtensionConst Ω' Ω := by
  rw [zeroExtensionConst_def]
  dsimp only
  split_ifs
  · positivity
  · exact zero_lt_one

private lemma one_le_one_add_inv_sq_mul_min_one_sq {r d : ℝ} (hd : 0 < d) (hdr : d ≤ r) :
    1 ≤ (1 + d⁻¹ ^ 2) * min 1 (r ^ 2) := by
  have hd0 : 0 ≤ d⁻¹ ^ 2 := by positivity
  rcases le_or_gt r 1 with hr1 | hr1
  · have hr2 : r ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hr2]
    have h1 : 1 ≤ d⁻¹ ^ 2 * r ^ 2 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [inv_mul_eq_div, le_div_iff₀ hd]; linarith)
    nlinarith
  · have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr1.le
    rw [min_eq_left hr2, mul_one]
    linarith

/-- Explicit-constant whole-space zero-extension estimate for functions supported in `Ω'`,
where `closure Ω' ⊆ Ω` and `Ω` is bounded and open. -/
theorem nonlocalEnergy_extendByZero_le_const
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ'_open : IsOpen Ω') (hsub : closure Ω' ⊆ Ω)
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hj_symm : IsSymmetricKernel j)
    {m : EuclideanSpace ℝ (Fin n) → F} (hm_meas : AEStronglyMeasurable m volume)
    (hm_supp : ∀ᵐ x ∂volume, x ∉ Ω' → m x = 0) :
    nonlocalEnergy Set.univ j m ≤
      nonlocalEnergy Ω j m +
        ENNReal.ofReal (zeroExtensionConst Ω' Ω) * levyIntegral j *
          ∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2) := by
  by_cases hne : Ω'.Nonempty ∧ Ωᶜ.Nonempty
  · obtain ⟨hΩ'_ne, hΩc_ne⟩ := hne
    let d : ℝ := sInf ((fun x ↦ Metric.infDist x Ωᶜ) '' Ω')
    have hC_eq : zeroExtensionConst Ω' Ω = 2 * (1 + d⁻¹ ^ 2) := by
      rw [zeroExtensionConst_def]
      dsimp only
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hΩ'_ne, hΩc_ne⟩)
    have hd_pos : 0 < d := by
      have hcomp : IsCompact (closure Ω') :=
        isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ_bdd.subset hsub⟩
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn
        (closure_nonempty_iff.mpr hΩ'_ne) (Metric.continuous_infDist_pt Ωᶜ).continuousOn
      have hx₀_pos : 0 < Metric.infDist x₀ Ωᶜ :=
        (hΩ_open.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp
          (notMem_compl_iff.mpr (hsub hx₀_mem))
      refine hx₀_pos.trans_le (le_csInf (hΩ'_ne.image _) ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact hx₀_min (subset_closure hx)
    have hd_le : ∀ x ∈ Ω', ∀ y ∈ Ωᶜ, d ≤ ‖x - y‖ := by
      intro x hx y hy
      rw [← dist_eq_norm]
      have hbdd : BddBelow ((fun z ↦ Metric.infDist z Ωᶜ) '' Ω') :=
        ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Metric.infDist_nonneg⟩
      exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans (Metric.infDist_le_dist_of_mem hy)
    let m' : EuclideanSpace ℝ (Fin n) → F := Ω'.indicator (hm_meas.mk m)
    have hm'_sm : StronglyMeasurable m' :=
      hm_meas.stronglyMeasurable_mk.indicator hΩ'_open.measurableSet
    have hm'_norm_sq : Measurable (fun x ↦ ENNReal.ofReal (‖m' x‖ ^ 2)) :=
      ((continuous_norm.comp_stronglyMeasurable hm'_sm).measurable.pow_const 2).ennreal_ofReal
    have hm_eq_m' : m =ᵐ[volume] m' := by
      filter_upwards [hm_meas.ae_eq_mk, hm_supp] with x hx_mk hx_supp
      by_cases hx : x ∈ Ω'
      · simp [m', hx, hx_mk]
      · simp [m', hx, hx_supp hx]
    have hE_univ : nonlocalEnergy Set.univ j m = nonlocalEnergy Set.univ j m' :=
      nonlocalEnergy_congr_ae (by simpa using hm_eq_m')
    have hE_Ω : nonlocalEnergy Ω j m = nonlocalEnergy Ω j m' :=
      nonlocalEnergy_congr_ae (ae_restrict_of_ae hm_eq_m')
    have hL_Ω : (∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2)) =
        ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hm_eq_m'] with x hx
      rw [hx]
    rw [hE_univ, hE_Ω, hL_Ω, hC_eq]
    obtain ⟨j₁, hj₁m, hj₁symm, hj₁le, hj₁eq⟩ :=
      exists_measurable_symmetric_minorant_kernel hj_symm
    have hE_univ_j₁ : nonlocalEnergy Set.univ j m' = nonlocalEnergy Set.univ j₁ m' := by
      rw [nonlocalEnergy_def, nonlocalEnergy_def, Measure.restrict_univ]
      refine lintegral_congr fun x ↦ ?_
      have hwm : Measurable (fun y ↦ ENNReal.ofReal (‖m' x - m' y‖ ^ 2)) :=
        ((continuous_norm.comp_stronglyMeasurable
          (stronglyMeasurable_const.sub hm'_sm)).measurable.pow_const 2).ennreal_ofReal
      simpa using hj₁eq x Set.univ _ MeasurableSet.univ hwm (fun _ ↦ ENNReal.ofReal_ne_top)
    have hE_Ω_j₁ : nonlocalEnergy Ω j₁ m' ≤ nonlocalEnergy Ω j m' :=
      nonlocalEnergy_mono_kernel Ω hj₁le m'
    have hL_j₁ : levyIntegral j₁ ≤ levyIntegral j := levyIntegral_mono hj₁le
    rw [hE_univ_j₁]
    have hm'_out : ∀ x ∉ Ω', m' x = 0 := fun x hx ↦ indicator_of_notMem hx _
    have hm'_compl : ∀ x ∈ Ωᶜ, m' x = 0 := fun x hx ↦
      hm'_out x fun hx' ↦ hx (hsub (subset_closure hx'))
    have hkernel_bound : ∀ x ∈ Ω', ∀ y ∈ Ωᶜ,
        j₁ (x - y) ≤ ENNReal.ofReal (1 + d⁻¹ ^ 2) *
          (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) := by
      intro x hx y hy
      have h1 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal (1 + d⁻¹ ^ 2) * min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (one_le_one_add_inv_sq_mul_min_one_sq hd_pos (hd_le x hx y hy))
      calc
        j₁ (x - y) = 1 * j₁ (x - y) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal (1 + d⁻¹ ^ 2) * min 1 (ENNReal.ofReal (‖x - y‖ ^ 2))) * j₁ (x - y) :=
            mul_le_mul_left h1 _
        _ = ENNReal.ofReal (1 + d⁻¹ ^ 2) * (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) := by
            ring
    have h_inner_compl : ∀ x ∈ Ω',
        ∫⁻ y in Ωᶜ, j₁ (x - y) ∂volume ≤ ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ := by
      intro x hx
      calc
        ∫⁻ y in Ωᶜ, j₁ (x - y) ∂volume
            ≤ ∫⁻ y in Ωᶜ, ENNReal.ofReal (1 + d⁻¹ ^ 2) *
                (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) ∂volume :=
              setLIntegral_mono' hΩ_open.isClosed_compl.measurableSet fun y hy ↦
                hkernel_bound x hx y hy
        _ ≤ ∫⁻ y, ENNReal.ofReal (1 + d⁻¹ ^ 2) *
              (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) ∂volume :=
              lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal (1 + d⁻¹ ^ 2) *
              ∫⁻ y, min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ := by
              rw [levyIntegral_def]
              congr 1
              exact (volume.measurePreserving_sub_left x).lintegral_comp_emb
                (MeasurableEquiv.subLeft x).measurableEmbedding
                (fun z ↦ min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j₁ z)
    have hΩ_Ωc :
        (∫⁻ x in Ω, ∫⁻ y in Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) ≤
          ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ *
            ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) ∂volume := by
      have hsplit1 :
          (∫⁻ x in Ω, ∫⁻ y in Ωᶜ,
              j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) =
            ∫⁻ x in Ω', (∫⁻ y in Ωᶜ, j₁ (x - y) ∂volume) * ENNReal.ofReal (‖m' x‖ ^ 2) ∂volume := by
        have hsub' : Ω' ⊆ Ω := subset_closure.trans hsub
        rw [← lintegral_indicator hΩ_open.measurableSet,
          ← lintegral_indicator hΩ'_open.measurableSet]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Ω'
        · simp only [indicator_of_mem (hsub' hx), indicator_of_mem hx]
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet fun y hy ↦ ?_
          simp [hm'_compl y hy]
        · simp only [indicator_of_notMem hx]
          by_cases hxΩ : x ∈ Ω
          · simp only [indicator_of_mem hxΩ]
            have h0 : ∀ y ∈ Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) = 0 := by
              intro y hy
              simp [hm'_out x hx, hm'_compl y hy]
            exact (setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet h0).trans
              (by simp)
          · simp [hxΩ]
      rw [hsplit1]
      calc
        ∫⁻ x in Ω', (∫⁻ y in Ωᶜ, j₁ (x - y) ∂volume) * ENNReal.ofReal (‖m' x‖ ^ 2) ∂volume
            ≤ ∫⁻ x in Ω', (ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁) *
                ENNReal.ofReal (‖m' x‖ ^ 2) ∂volume :=
              setLIntegral_mono' hΩ'_open.measurableSet fun x hx ↦
                mul_le_mul_left (h_inner_compl x hx) _
        _ = (ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁) *
              ∫⁻ x in Ω', ENNReal.ofReal (‖m' x‖ ^ 2) ∂volume :=
              lintegral_const_mul _ hm'_norm_sq
        _ ≤ ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ *
              ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) ∂volume :=
              mul_le_mul_right (lintegral_mono_set (subset_closure.trans hsub)) _
    have hΩc_Ω :
        (∫⁻ x in Ωᶜ, ∫⁻ y in Ω, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) ≤
          ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ *
            ∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume := by
      let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖m' y‖ ^ 2)
      have hwm : Measurable w := hm'_norm_sq
      have hw_top : ∀ y, w y ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
      have hstep1 :
          (∫⁻ x in Ωᶜ, ∫⁻ y in Ω, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) =
            ∫⁻ x in Ωᶜ, ∫⁻ y in Ω', j₁ (x - y) * w y ∂volume ∂volume := by
        refine setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet fun x hx ↦ ?_
        rw [← lintegral_indicator hΩ_open.measurableSet,
          ← lintegral_indicator hΩ'_open.measurableSet]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ω'
        · simp [w, hy, hsub (subset_closure hy), hm'_compl x hx]
        · by_cases hyΩ : y ∈ Ω
          · simp [hy, hyΩ, hm'_compl x hx, hm'_out y hy]
          · simp [hy, hyΩ]
      rw [hstep1]
      have hswap :
          (∫⁻ x in Ωᶜ, ∫⁻ y in Ω', j₁ (x - y) * w y ∂volume ∂volume) =
            ∫⁻ y in Ω', (∫⁻ x in Ωᶜ, j₁ (x - y) ∂volume) * w y ∂volume := by
        have hprod : Measurable (Function.uncurry fun x y ↦ j₁ (x - y) * w y) :=
          (hj₁m.comp (measurable_fst.sub measurable_snd)).mul (hwm.comp measurable_snd)
        rw [lintegral_lintegral_swap hprod.aemeasurable]
        refine setLIntegral_congr_fun hΩ'_open.measurableSet fun y _ ↦ ?_
        exact lintegral_mul_const' _ _ (hw_top y)
      rw [hswap]
      have h_inner_y : ∀ y ∈ Ω',
          ∫⁻ x in Ωᶜ, j₁ (x - y) ∂volume ≤ ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ := by
        intro y hy
        calc
          ∫⁻ x in Ωᶜ, j₁ (x - y) ∂volume
              = ∫⁻ x in Ωᶜ, j₁ (y - x) ∂volume := by
                refine setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet fun x _ ↦ ?_
                rw [← hj₁symm.neg (x - y), neg_sub]
          _ ≤ ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ := h_inner_compl y hy
      calc
        ∫⁻ y in Ω', (∫⁻ x in Ωᶜ, j₁ (x - y) ∂volume) * w y ∂volume
            ≤ ∫⁻ y in Ω', (ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁) * w y ∂volume :=
              setLIntegral_mono' hΩ'_open.measurableSet fun y hy ↦
                mul_le_mul_left (h_inner_y y hy) _
        _ = (ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁) * ∫⁻ y in Ω', w y ∂volume :=
              lintegral_const_mul _ hwm
        _ ≤ ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ * ∫⁻ y in Ω, w y ∂volume :=
              mul_le_mul_right (lintegral_mono_set (subset_closure.trans hsub)) _
    have hΩc_Ωc :
        (∫⁻ x in Ωᶜ, ∫⁻ y in Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) =
          0 := by
      have h0 : ∀ x ∈ Ωᶜ,
          (∫⁻ y in Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume) = 0 := by
        intro x hx
        have h0' : ∀ y ∈ Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) = 0 := by
          intro y hy
          simp [hm'_compl x hx, hm'_compl y hy]
        exact (setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet h0').trans (by simp)
      exact (setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet h0).trans (by simp)
    have hF_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        j₁ (p.1 - p.2) * ENNReal.ofReal (‖m' p.1 - m' p.2‖ ^ 2)) :=
      (hj₁m.comp (measurable_fst.sub measurable_snd)).mul
        ((continuous_norm.comp_stronglyMeasurable
          ((hm'_sm.comp_measurable measurable_fst).sub
            (hm'_sm.comp_measurable measurable_snd))).measurable.pow_const 2).ennreal_ofReal
    have h_expand : nonlocalEnergy Set.univ j₁ m' =
        nonlocalEnergy Ω j₁ m' +
          (∫⁻ x in Ω, ∫⁻ y in Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) +
          (∫⁻ x in Ωᶜ, ∫⁻ y in Ω,
            j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) := by
      rw [nonlocalEnergy_def, Measure.restrict_univ, ← lintegral_add_compl _ hΩ_open.measurableSet]
      have h1 :
          (∫⁻ x in Ω, ∫⁻ y, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) =
            nonlocalEnergy Ω j₁ m' +
              ∫⁻ x in Ω, ∫⁻ y in Ωᶜ,
                j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume := by
        rw [nonlocalEnergy_def, ← lintegral_add_left' hF_meas.lintegral_prod_right'.aemeasurable]
        refine setLIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
        exact (lintegral_add_compl _ hΩ_open.measurableSet).symm
      have h2 :
          (∫⁻ x in Ωᶜ, ∫⁻ y, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) =
            ∫⁻ x in Ωᶜ, ∫⁻ y in Ω,
              j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume := by
        rw [← add_zero (∫⁻ x in Ωᶜ, ∫⁻ y in Ω, _), ← hΩc_Ωc,
          ← lintegral_add_left' hF_meas.lintegral_prod_right'.aemeasurable]
        refine setLIntegral_congr_fun hΩ_open.isClosed_compl.measurableSet fun x _ ↦ ?_
        exact (lintegral_add_compl _ hΩ_open.measurableSet).symm
      rw [h1, h2]
    rw [h_expand]
    have hsum :
        ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ * (∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) +
          ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ *
            (∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2)) =
          ENNReal.ofReal (2 * (1 + d⁻¹ ^ 2)) * levyIntegral j₁ *
            ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) := by
      have h2 : ENNReal.ofReal (2 * (1 + d⁻¹ ^ 2)) = 2 * ENNReal.ofReal (1 + d⁻¹ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
      rw [h2]
      ring
    calc
      nonlocalEnergy Ω j₁ m' +
          (∫⁻ x in Ω, ∫⁻ y in Ωᶜ, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume) +
          (∫⁻ x in Ωᶜ, ∫⁻ y in Ω, j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ∂volume ∂volume)
          ≤ nonlocalEnergy Ω j₁ m' +
              (ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ *
                (∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) +
               ENNReal.ofReal (1 + d⁻¹ ^ 2) * levyIntegral j₁ *
                (∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2))) := by
            rw [add_assoc]
            exact add_le_add le_rfl (add_le_add hΩ_Ωc hΩc_Ω)
      _ = nonlocalEnergy Ω j₁ m' +
            ENNReal.ofReal (2 * (1 + d⁻¹ ^ 2)) * levyIntegral j₁ *
              ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) := by
            rw [hsum]
      _ ≤ nonlocalEnergy Ω j m' +
            ENNReal.ofReal (2 * (1 + d⁻¹ ^ 2)) * levyIntegral j *
              ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) := by
            gcongr
  · rw [not_and_or] at hne
    rcases hne with hΩ' | hΩc
    · rw [not_nonempty_iff_eq_empty] at hΩ'
      have hm0 : m =ᵐ[volume] 0 := by
        filter_upwards [hm_supp] with x hx
        exact hx (by simp [hΩ'])
      have hE0 : nonlocalEnergy Set.univ j m = 0 :=
        (nonlocalEnergy_congr_ae (by simpa using hm0)).trans (nonlocalEnergy_zero Set.univ j)
      rw [hE0]
      exact zero_le
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hΩc
      rw [hΩc]
      exact le_self_add

/-- Whole-space zero-extension estimate for functions supported in `Ω'`, where `closure Ω' ⊆ Ω`
and `Ω` is bounded and open. -/
theorem nonlocalEnergy_extendByZero_le
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ'_open : IsOpen Ω') (hsub : closure Ω' ⊆ Ω)
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hj_symm : IsSymmetricKernel j)
    {m : EuclideanSpace ℝ (Fin n) → F}
    (hm_meas : AEStronglyMeasurable m volume)
    (hm_supp : ∀ᵐ x ∂volume, x ∉ Ω' → m x = 0) :
    ∃ C : ℝ, 0 < C ∧
      nonlocalEnergy Set.univ j m ≤
        nonlocalEnergy Ω j m +
          ENNReal.ofReal C * levyIntegral j * ∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2) :=
  ⟨zeroExtensionConst Ω' Ω, zeroExtensionConst_pos Ω' Ω,
    nonlocalEnergy_extendByZero_le_const hΩ_bdd hΩ_open hΩ'_open hsub hj_symm hm_meas hm_supp⟩

end ZeroExtension

/-! ### Lipschitz Cutoff Product Bound -/

section LipschitzProduct

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma measurable_indicator_of_lipschitzOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Kφ : ℝ}
    (hKφ0 : 0 ≤ Kφ) (hKφ : ∀ x ∈ Ω, ∀ y ∈ Ω, |φ x - φ y| ≤ Kφ * ‖x - y‖) :
    Measurable (Ω.indicator φ) := by
  have hcont : ContinuousOn φ Ω := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (Kφ + 1), div_pos hε (by positivity), fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist
    rw [Real.dist_eq]
    calc
      |φ y - φ x| ≤ Kφ * ‖y - x‖ := hKφ y hy x hx
      _ ≤ Kφ * (ε / (Kφ + 1)) := mul_le_mul_of_nonneg_left hdist.le hKφ0
      _ = (Kφ / (Kφ + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hinter : MeasurableSet (Ω ∩ φ ⁻¹' s) :=
    (hcont.isOpen_inter_preimage hΩ_open hs).measurableSet
  by_cases h0 : (0 : ℝ) ∈ s
  · have heq : (Ω.indicator φ) ⁻¹' s = (Ω ∩ φ ⁻¹' s) ∪ Ωᶜ := by
      ext x
      by_cases hx : x ∈ Ω <;> simp [hx, h0]
    rw [heq]
    exact hinter.union hΩ_open.isClosed_compl.measurableSet
  · have heq : (Ω.indicator φ) ⁻¹' s = Ω ∩ φ ⁻¹' s := by
      ext x
      by_cases hx : x ∈ Ω <;> simp [hx, h0]
    rw [heq]
    exact hinter

private lemma norm_sq_le_one_add_diam_sq_mul_min {r D : ℝ} (hr0 : 0 ≤ r) (hrD : r ≤ D) :
    r ^ 2 ≤ (1 + D ^ 2) * min 1 (r ^ 2) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hr2 : r ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hr2]
    nlinarith [sq_nonneg r, sq_nonneg D]
  · have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr1.le
    rw [min_eq_left hr2, mul_one]
    have hrD2 : r ^ 2 ≤ D ^ 2 := sq_le_sq' (by linarith) hrD
    linarith

/-- Nonlocal energy bound for the product `φ • m` of an `AEStronglyMeasurable` function `m`
with a bounded Lipschitz cutoff `φ` on a bounded open set `Ω`. -/
theorem nonlocalEnergy_smul_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj_symm : IsSymmetricKernel j)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Kφ : ℝ}
    (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ x ∈ Ω, |φ x| ≤ Mφ)
    (hKφ0 : 0 ≤ Kφ) (hKφ : ∀ x ∈ Ω, ∀ y ∈ Ω, |φ x - φ y| ≤ Kφ * ‖x - y‖)
    {m : EuclideanSpace ℝ (Fin n) → F}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω)) :
    nonlocalEnergy Ω j (fun x ↦ φ x • m x) ≤
      ENNReal.ofReal (2 * (1 + Metric.diam Ω ^ 2)) * (1 + levyIntegral j) *
        ENNReal.ofReal ((Mφ + Kφ) ^ 2) *
        ((∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2)) + nonlocalEnergy Ω j m) := by
  let m' : EuclideanSpace ℝ (Fin n) → F := Ω.indicator (hm_meas.mk m)
  have hm'_sm : StronglyMeasurable m' :=
    hm_meas.stronglyMeasurable_mk.indicator hΩ_open.measurableSet
  have hm'_norm_sq : Measurable (fun x ↦ ENNReal.ofReal (‖m' x‖ ^ 2)) :=
    ((continuous_norm.comp_stronglyMeasurable hm'_sm).measurable.pow_const 2).ennreal_ofReal
  have hm_eq_m' : m =ᵐ[volume.restrict Ω] m' := by
    filter_upwards [hm_meas.ae_eq_mk, ae_restrict_mem hΩ_open.measurableSet] with x hx hxΩ
    simp [m', hxΩ, hx]
  have hsmul_eq : (fun x ↦ φ x • m x) =ᵐ[volume.restrict Ω] (fun x ↦ φ x • m' x) := by
    filter_upwards [hm_eq_m'] with x hx
    rw [hx]
  have hL_eq : (∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2)) =
      ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hm_eq_m'] with x hx
    rw [hx]
  rw [nonlocalEnergy_congr_ae hsmul_eq, nonlocalEnergy_congr_ae hm_eq_m', hL_eq]
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ := Ω.indicator φ
  have hφ'_meas : Measurable φ' := measurable_indicator_of_lipschitzOn hΩ_open hKφ0 hKφ
  have hφ'_sm : StronglyMeasurable φ' := hφ'_meas.stronglyMeasurable
  have hsmul_φ' : nonlocalEnergy Ω j (fun x ↦ φ x • m' x) =
      nonlocalEnergy Ω j (fun x ↦ φ' x • m' x) := by
    rw [nonlocalEnergy_def, nonlocalEnergy_def]
    refine setLIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    refine setLIntegral_congr_fun hΩ_open.measurableSet fun y hy ↦ ?_
    simp [φ', hx, hy]
  rw [hsmul_φ']
  obtain ⟨j₁, hj₁m, _, hj₁le, hj₁eq⟩ :=
    exists_measurable_symmetric_minorant_kernel hj_symm
  have hE_j₁ : nonlocalEnergy Ω j (fun x ↦ φ' x • m' x) =
      nonlocalEnergy Ω j₁ (fun x ↦ φ' x • m' x) := by
    rw [nonlocalEnergy_def, nonlocalEnergy_def]
    refine setLIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    have hwm : Measurable (fun y ↦ ENNReal.ofReal (‖φ' x • m' x - φ' y • m' y‖ ^ 2)) :=
      ((continuous_norm.comp_stronglyMeasurable
        (stronglyMeasurable_const.sub (hφ'_sm.smul hm'_sm))).measurable.pow_const 2).ennreal_ofReal
    exact hj₁eq x Ω _ hΩ_open.measurableSet hwm (fun _ ↦ ENNReal.ofReal_ne_top)
  rw [hE_j₁]
  let D : ℝ := Metric.diam Ω
  let C₀ : ℝ := 2 * (1 + D ^ 2) * (Mφ + Kφ) ^ 2
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hpt : ∀ x ∈ Ω, ∀ y ∈ Ω,
      j₁ (x - y) * ENNReal.ofReal (‖φ' x • m' x - φ' y • m' y‖ ^ 2) ≤
        ENNReal.ofReal C₀ * (j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) +
          (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) * ENNReal.ofReal (‖m' y‖ ^ 2)) := by
    intro x hx y hy
    have hφx : |φ' x| ≤ Mφ := by simpa [φ', hx] using hMφ x hx
    have hφxy : |φ' x - φ' y| ≤ Kφ * ‖x - y‖ := by simpa [φ', hx, hy] using hKφ x hx y hy
    have hnorm : ‖φ' x • m' x - φ' y • m' y‖ ≤ Mφ * ‖m' x - m' y‖ + Kφ * ‖x - y‖ * ‖m' y‖ := by
      calc
        ‖φ' x • m' x - φ' y • m' y‖
            = ‖φ' x • (m' x - m' y) + (φ' x - φ' y) • m' y‖ := by
              congr 1
              rw [smul_sub, sub_smul]
              abel
        _ ≤ ‖φ' x • (m' x - m' y)‖ + ‖(φ' x - φ' y) • m' y‖ := norm_add_le _ _
        _ = |φ' x| * ‖m' x - m' y‖ + |φ' x - φ' y| * ‖m' y‖ := by
              simp [norm_smul, Real.norm_eq_abs]
        _ ≤ Mφ * ‖m' x - m' y‖ + (Kφ * ‖x - y‖) * ‖m' y‖ := by
              gcongr
        _ = Mφ * ‖m' x - m' y‖ + Kφ * ‖x - y‖ * ‖m' y‖ := by ring
    have hsq : ‖φ' x • m' x - φ' y • m' y‖ ^ 2 ≤
        2 * Mφ ^ 2 * ‖m' x - m' y‖ ^ 2 + 2 * Kφ ^ 2 * ‖x - y‖ ^ 2 * ‖m' y‖ ^ 2 := by
      have h1 : ‖φ' x • m' x - φ' y • m' y‖ ^ 2 ≤
          (Mφ * ‖m' x - m' y‖ + Kφ * ‖x - y‖ * ‖m' y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : (Mφ * ‖m' x - m' y‖ + Kφ * ‖x - y‖ * ‖m' y‖) ^ 2 ≤
          2 * ((Mφ * ‖m' x - m' y‖) ^ 2 + (Kφ * ‖x - y‖ * ‖m' y‖) ^ 2) :=
        add_sq_le
      nlinarith
    have hdist : ‖x - y‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΩ_bdd hx hy
    have hxy_min : ‖x - y‖ ^ 2 ≤ (1 + D ^ 2) * min 1 (‖x - y‖ ^ 2) :=
      norm_sq_le_one_add_diam_sq_mul_min (norm_nonneg _) hdist
    have hM_le : 2 * Mφ ^ 2 ≤ C₀ := by
      have h1 : Mφ ^ 2 ≤ (Mφ + Kφ) ^ 2 := by nlinarith
      have h2 : (Mφ + Kφ) ^ 2 ≤ (1 + D ^ 2) * (Mφ + Kφ) ^ 2 := by nlinarith [sq_nonneg D]
      dsimp only [C₀]
      linarith
    have hK_le : 2 * Kφ ^ 2 * (1 + D ^ 2) ≤ C₀ := by
      have h1 : Kφ ^ 2 ≤ (Mφ + Kφ) ^ 2 := by nlinarith
      dsimp only [C₀]
      nlinarith [sq_nonneg D]
    have hreal : ‖φ' x • m' x - φ' y • m' y‖ ^ 2 ≤
        C₀ * (‖m' x - m' y‖ ^ 2 + min 1 (‖x - y‖ ^ 2) * ‖m' y‖ ^ 2) := by
      calc
        ‖φ' x • m' x - φ' y • m' y‖ ^ 2
            ≤ 2 * Mφ ^ 2 * ‖m' x - m' y‖ ^ 2 + (2 * Kφ ^ 2) * ‖x - y‖ ^ 2 * ‖m' y‖ ^ 2 := hsq
        _ ≤ C₀ * ‖m' x - m' y‖ ^ 2 +
              (2 * Kφ ^ 2) * ((1 + D ^ 2) * min 1 (‖x - y‖ ^ 2)) * ‖m' y‖ ^ 2 := by
            gcongr
        _ = C₀ * ‖m' x - m' y‖ ^ 2 +
              (2 * Kφ ^ 2 * (1 + D ^ 2)) * (min 1 (‖x - y‖ ^ 2) * ‖m' y‖ ^ 2) := by ring
        _ ≤ C₀ * ‖m' x - m' y‖ ^ 2 + C₀ * (min 1 (‖x - y‖ ^ 2) * ‖m' y‖ ^ 2) := by
            gcongr
        _ = C₀ * (‖m' x - m' y‖ ^ 2 + min 1 (‖x - y‖ ^ 2) * ‖m' y‖ ^ 2) := by ring
    have henn : ENNReal.ofReal (‖φ' x • m' x - φ' y • m' y‖ ^ 2) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal (‖m' x - m' y‖ ^ 2) +
          min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * ENNReal.ofReal (‖m' y‖ ^ 2)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
        ← ENNReal.ofReal_mul (le_min zero_le_one (sq_nonneg _)),
        ← ENNReal.ofReal_add (sq_nonneg _)
          (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (sq_nonneg _)),
        ← ENNReal.ofReal_mul hC₀_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    calc
      j₁ (x - y) * ENNReal.ofReal (‖φ' x • m' x - φ' y • m' y‖ ^ 2)
          ≤ j₁ (x - y) * (ENNReal.ofReal C₀ * (ENNReal.ofReal (‖m' x - m' y‖ ^ 2) +
              min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * ENNReal.ofReal (‖m' y‖ ^ 2))) :=
            mul_le_mul_right henn _
      _ = ENNReal.ofReal C₀ * (j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) +
            (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) * ENNReal.ofReal (‖m' y‖ ^ 2)) := by
          ring
  have h1_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      j₁ (p.1 - p.2) * ENNReal.ofReal (‖m' p.1 - m' p.2‖ ^ 2)) :=
    (hj₁m.comp (measurable_fst.sub measurable_snd)).mul
      ((continuous_norm.comp_stronglyMeasurable
        ((hm'_sm.comp_measurable measurable_fst).sub
          (hm'_sm.comp_measurable measurable_snd))).measurable.pow_const 2).ennreal_ofReal
  have h2_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (min 1 (ENNReal.ofReal (‖p.1 - p.2‖ ^ 2)) * j₁ (p.1 - p.2)) *
        ENNReal.ofReal (‖m' p.2‖ ^ 2)) :=
    ((measurable_const.min
      ((measurable_fst.sub measurable_snd).norm.pow_const 2).ennreal_ofReal).mul
      (hj₁m.comp (measurable_fst.sub measurable_snd))).mul
      (hm'_norm_sq.comp measurable_snd)
  have hswap :
      (∫⁻ x in Ω, ∫⁻ y in Ω,
          (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
            ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume ∂volume) ≤
        levyIntegral j₁ * ∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume := by
    have hprod : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
          ENNReal.ofReal (‖m' y‖ ^ 2)) := h2_meas
    rw [lintegral_lintegral_swap hprod.aemeasurable]
    have h_in : ∀ y ∈ Ω,
        (∫⁻ x in Ω, (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
            ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume) ≤
          levyIntegral j₁ * ENNReal.ofReal (‖m' y‖ ^ 2) := by
      intro y _
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_left ?_ _
      calc
        ∫⁻ x in Ω, min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y) ∂volume
            ≤ ∫⁻ x, min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y) ∂volume :=
              lintegral_mono' Measure.restrict_le_self le_rfl
        _ = levyIntegral j₁ := by
              rw [levyIntegral_def]
              exact (measurePreserving_sub_right volume y).lintegral_comp_emb
                (MeasurableEquiv.subRight y).measurableEmbedding
                (fun z ↦ min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j₁ z)
    calc
      ∫⁻ y in Ω, ∫⁻ x in Ω,
          (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
            ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ y in Ω, levyIntegral j₁ * ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume :=
            setLIntegral_mono' hΩ_open.measurableSet h_in
      _ = levyIntegral j₁ * ∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume :=
            lintegral_const_mul _ hm'_norm_sq
  have hE_le : nonlocalEnergy Ω j₁ m' ≤ nonlocalEnergy Ω j m' :=
    nonlocalEnergy_mono_kernel Ω hj₁le m'
  have hL_le : levyIntegral j₁ ≤ levyIntegral j := levyIntegral_mono hj₁le
  have hC₀_eq : ENNReal.ofReal C₀ =
      ENNReal.ofReal (2 * (1 + D ^ 2)) * ENNReal.ofReal ((Mφ + Kφ) ^ 2) :=
    ENNReal.ofReal_mul (by positivity)
  calc
    nonlocalEnergy Ω j₁ (fun x ↦ φ' x • m' x)
        ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal C₀ *
            (j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) +
             (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
               ENNReal.ofReal (‖m' y‖ ^ 2)) ∂volume ∂volume := by
          rw [nonlocalEnergy_def]
          refine setLIntegral_mono' hΩ_open.measurableSet fun x hx ↦ ?_
          exact setLIntegral_mono' hΩ_open.measurableSet fun y hy ↦ hpt x hx y hy
    _ = ENNReal.ofReal C₀ * ∫⁻ x in Ω, ∫⁻ y in Ω,
          (j₁ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) +
           (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
             ENNReal.ofReal (‖m' y‖ ^ 2)) ∂volume ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C₀ * (nonlocalEnergy Ω j₁ m' +
          ∫⁻ x in Ω, ∫⁻ y in Ω,
            (min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) * j₁ (x - y)) *
              ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume ∂volume) := by
          congr 1
          rw [nonlocalEnergy_def, ← lintegral_add_left' h1_meas.lintegral_prod_right'.aemeasurable]
          refine setLIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
          exact lintegral_add_left'
            (h1_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable _
    _ ≤ ENNReal.ofReal C₀ * (nonlocalEnergy Ω j₁ m' +
          levyIntegral j₁ * ∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume) := by
          gcongr
    _ ≤ ENNReal.ofReal C₀ * (nonlocalEnergy Ω j m' +
          levyIntegral j * ∫⁻ y in Ω, ENNReal.ofReal (‖m' y‖ ^ 2) ∂volume) := by
          gcongr
    _ ≤ ENNReal.ofReal C₀ * ((1 + levyIntegral j) *
          ((∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) + nonlocalEnergy Ω j m')) := by
          refine mul_le_mul_right ?_ _
          calc
            nonlocalEnergy Ω j m' + levyIntegral j * ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)
                ≤ (1 * nonlocalEnergy Ω j m' + 1 * ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) +
                    (levyIntegral j * (∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) +
                     levyIntegral j * nonlocalEnergy Ω j m') := by
                  simp only [one_mul]
                  exact add_le_add le_self_add le_self_add
            _ = (1 + levyIntegral j) *
                  ((∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) + nonlocalEnergy Ω j m') := by
                  ring
    _ = ENNReal.ofReal (2 * (1 + Metric.diam Ω ^ 2)) * (1 + levyIntegral j) *
          ENNReal.ofReal ((Mφ + Kφ) ^ 2) *
          ((∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) + nonlocalEnergy Ω j m') := by
          rw [hC₀_eq]
          ring

/-- Variant of `nonlocalEnergy_smul_le` taking a `LipschitzOnWith Kφ φ Ω` hypothesis. -/
theorem nonlocalEnergy_smul_le_of_lipschitzOnWith
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj_symm : IsSymmetricKernel j)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ : ℝ} {Kφ : ℝ≥0}
    (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ x ∈ Ω, |φ x| ≤ Mφ) (hKφ : LipschitzOnWith Kφ φ Ω)
    {m : EuclideanSpace ℝ (Fin n) → F}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω)) :
    nonlocalEnergy Ω j (fun x ↦ φ x • m x) ≤
      ENNReal.ofReal (2 * (1 + Metric.diam Ω ^ 2)) * (1 + levyIntegral j) *
        ENNReal.ofReal ((Mφ + (Kφ : ℝ)) ^ 2) *
        ((∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2)) + nonlocalEnergy Ω j m) :=
  nonlocalEnergy_smul_le hΩ_bdd hΩ_open hj_symm hMφ0 hMφ Kφ.coe_nonneg
    (fun x hx y hy ↦ by simpa [Real.dist_eq, dist_eq_norm] using hKφ.dist_le_mul x hx y hy)
    hm_meas

end LipschitzProduct

end PaperLib.NonlocalEnergy
