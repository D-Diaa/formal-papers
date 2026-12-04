module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.Sobolev.C11Extension.HalfSpace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticPDE.DirichletFlattening
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

/-!
# Global Bounded $W^{2,2}$ Extension on Bounded $C^{1,1}$ Domains

Every bounded $C^{1,1}$ domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) admits a bounded
extension operator $W^{2,2}(\Omega) \to W^{2,2}(\mathbb{R}^n)$ constructed from a finite
$C^{1,1}$ boundary-flattening chart cover, a smooth partition of unity, and the dimension-free
half-space Hestenes extension `SobolevExtension.exists_wkp2_halfSpace_extension_norm_le`.

## Main declarations

* `SobolevExtension.exists_wkp2_indicator_norm_le`: norm-preserving zero extension of a $W^{2,2}$
  function vanishing outside a closed set.
* `TauCeti.PDE.IsC11Domain.exists_wkp2_extension_norm_le`: global bounded $W^{2,2}$ extension
  from any bounded $C^{1,1}$ domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) to `ℝⁿ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace SobolevExtension

private lemma norm_lp_indicator_le {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E} {U V : Opens E}
    (f : Lp F 2 (μ.restrict U)) (g : Lp F 2 (μ.restrict V))
    (hg : (g : E → F) =ᵐ[μ.restrict V] (U : Set E).indicator (f : E → F)) :
    ‖g‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg]
  have hle : eLpNorm ((U : Set E).indicator (f : E → F)) 2 (μ.restrict V) ≤
      eLpNorm (f : E → F) 2 (μ.restrict U) := by
    calc eLpNorm ((U : Set E).indicator (f : E → F)) 2 (μ.restrict V)
        ≤ eLpNorm ((U : Set E).indicator (f : E → F)) 2 μ :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (f : E → F) 2 (μ.restrict U) :=
          eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle

/-- Extend a $W^{2,2}(\Omega)$ function vanishing almost everywhere outside a closed set $K$ by zero
to any open set $V$ with $V \cap K \subseteq \Omega$, without increasing the $W^{2,2}$ norm. -/
theorem exists_wkp2_indicator_norm_le {n : ℕ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hKV : (V : Set (EuclideanSpace ℝ (Fin n))) ∩ K ⊆ Omega)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2)
    (hu : ∀ᵐ x ∂(volume : Measure _).restrict Omega, x ∉ K → Wkp.value 2 u x = 0) :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V 2 2,
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict V]
        (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value 2 u) ∧
      ‖w‖ ≤ ‖u‖ := by
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed hK hKV 2 u hu
  have hu0 : ∀ᵐ x ∂(volume : Measure _).restrict Omega,
      x ∉ K → Wkp.value 1 (Wkp.lowerOrder 1 u) x = 0 := by
    simpa only [Wkp.value_succ] using hu
  have hw0 : (Wkp.value 1 (Wkp.lowerOrder 1 w) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict V] (Omega : Set _).indicator (Wkp.value 1 (Wkp.lowerOrder 1 u)) := by
    simpa only [Wkp.value_succ] using hw
  have hgrad := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKV 0 hu0 hw0
  have hhess := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKV 1 hu hw
  have h0 : ‖W1p.value (Wkp.lowerOrder 1 w)‖ ≤ ‖W1p.value (Wkp.lowerOrder 1 u)‖ := by
    rw [← Wkp.value_one (Wkp.lowerOrder 1 w), ← Wkp.value_one (Wkp.lowerOrder 1 u)]
    exact norm_lp_indicator_le (Wkp.value 1 (Wkp.lowerOrder 1 u))
      (Wkp.value 1 (Wkp.lowerOrder 1 w)) hw0
  have h1 : ‖W1p.gradient (Wkp.lowerOrder 1 w)‖ ≤ ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ := by
    rw [← Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 w),
      ← Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 u)]
    exact norm_lp_indicator_le _ _ hgrad
  have h2 : ‖Wkp.iteratedGradient 1 w‖ ≤ ‖Wkp.iteratedGradient 1 u‖ :=
    norm_lp_indicator_le _ _ hhess
  have hlo : ‖Wkp.lowerOrder 1 w‖ ≤ ‖Wkp.lowerOrder 1 u‖ := by
    have hs1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (Wkp.lowerOrder 1 w)
    have hs2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (Wkp.lowerOrder 1 u)
    rw [Wkp.lowerOrder_zero (Wkp.lowerOrder 1 w), Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 w)]
      at hs1
    rw [Wkp.lowerOrder_zero (Wkp.lowerOrder 1 u), Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 u)]
      at hs2
    have hsq1 : ‖W1p.value (Wkp.lowerOrder 1 w)‖ ^ 2 ≤
        ‖W1p.value (Wkp.lowerOrder 1 u)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hsq2 : ‖W1p.gradient (Wkp.lowerOrder 1 w)‖ ^ 2 ≤
        ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [hs1, hs2, hsq1, hsq2])
  have htot : ‖w‖ ≤ ‖u‖ := by
    have hs1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 w
    have hs2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u
    have hsq1 : ‖Wkp.lowerOrder 1 w‖ ^ 2 ≤ ‖Wkp.lowerOrder 1 u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlo 2
    have hsq2 : ‖Wkp.iteratedGradient 1 w‖ ^ 2 ≤ ‖Wkp.iteratedGradient 1 u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [hs1, hs2, hsq1, hsq2])
  exact ⟨w, hw, htot⟩

private lemma exists_wkp2_chart_piece_extension {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn (Omega : Set _))
    {x₀ : EuclideanSpace ℝ (Fin n)} (ch : DirichletW2p.C11Chart hn Omega x₀)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ ch.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
          (fun x ↦ ψ x * Wkp.value 2 u x) ∧
        ‖w‖ ≤ C * ‖u‖ := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport ψ
  have hK_cpt : IsCompact K := hψ_cpt.isCompact
  let K' : Set (EuclideanSpace ℝ (Fin n)) := ch.Φ '' K
  have hK'_cpt : IsCompact K' :=
    hK_cpt.image_of_continuousOn (ch.contDiffOn_Φ.continuousOn.mono hψ_supp)
  have hK'_V : K' ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ch.mapsTo_Φ (hψ_supp hx)
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_supp⟩ :=
    hK'_cpt.exists_contDiff_cutoff ch.V.isOpen hK'_V
  obtain ⟨C_half, hC_half, hhalf_ext⟩ := exists_wkp2_halfSpace_extension_norm_le hn
  let Mψ : Wkp volume Omega 2 2 →L[ℝ] Wkp volume Omega 2 2 :=
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) 2 hψ_cd.contDiffOn
  let Nη : Wkp volume ch.V 2 2 →L[ℝ] Wkp volume ch.V 2 2 :=
    Wkp.contDiffOnSMulL uniqueDiffOn_univ ch.isBounded_V.isCompact_closure (subset_univ _) 2
      hη_cd.contDiffOn
  let C_pull : ℝ := (max 1 ch.L + (n : ℝ) ^ 2 * (ch.L ^ 2 + ch.K)) *
    ch.c⁻¹ ^ ((1 : ℝ≥0∞) / 2).toReal
  have hC_pull_nn : 0 ≤ C_pull := by
    have hL : 0 ≤ max 1 ch.L := zero_le_one.trans (le_max_left _ _)
    have hc : 0 < ch.c := ch.c_pos
    positivity
  let C_tot : ℝ := max 1 (C_pull * ‖Nη‖ * C_half * C_pull * ‖Mψ‖)
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_tot, hC_tot_pos, fun u ↦ ?_⟩
  let u1 : Wkp volume Omega 2 2 := Mψ u
  have hu1_val : (Wkp.value 2 u1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ ψ x * Wkp.value 2 u x :=
    Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) 2
      hψ_cd.contDiffOn u
  let u2 : Wkp volume ch.domainSlice 2 2 := Wkp.restrictL inf_le_left 2 u1
  have hu2_val : (Wkp.value 2 u2 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.domainSlice]
      fun x ↦ ψ x * Wkp.value 2 u x := by
    have hsub : (ch.domainSlice : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega := inf_le_left
    filter_upwards [Wkp.value_restrictL_ae (inf_le_left : ch.domainSlice ≤ Omega) 2 u1,
      ae_restrict_of_ae_restrict_of_subset hsub hu1_val] with x h1 h2
    exact h1.trans h2
  have hΨ_cd : ContDiffOn ℝ 1 ch.Ψ ch.flatSlice := ch.contDiffOn_Ψ.mono inf_le_right
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  have hΨ_L : ∀ y ∈ (ch.flatSlice : Set _), ‖fderiv ℝ ch.Ψ y‖ ≤ ch.L :=
    fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2
  have hΨ_det : ∀ y ∈ (ch.flatSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Ψ y).det| :=
    fun y hy ↦ ch.le_abs_det_Ψ y hy.2
  have hΨ_K : LipschitzOnWith ch.K (fderiv ℝ ch.Ψ) ch.flatSlice :=
    ch.lipschitz_fderiv_Ψ.mono inf_le_right
  obtain ⟨u3, -, hu3_val, -, -, hu3_norm⟩ :=
    DirichletW2p.exists_wkp2_comp_c11 (mu := volume) (by norm_num) (by norm_num)
      hΨ_cd hΨ_inj ch.mapsTo_Ψ_slice ch.L_pos.le hΨ_L ch.c_pos hΨ_det hΨ_K u2
  have hu3_norm' : ‖u3‖ ≤ C_pull * ‖u2‖ := by
    simpa [C_pull, finrank_euclideanSpace_fin] using hu3_norm
  have hmap_Ψ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      (hΨ_cd.differentiableOn one_ne_zero) hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos hΨ_det
  have hae_Ψ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) := fun hP ↦
    ae_comp_of_map_absolutelyContinuous
      ((hΨ_cd.differentiableOn one_ne_zero).continuousOn.aemeasurable
        ch.flatSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmap_Ψ) hP
  have hu3_val' : (Wkp.value 2 u3 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ ψ (ch.Ψ y) * Wkp.value 2 u (ch.Ψ y) :=
    hu3_val.trans (hae_Ψ hu2_val)
  have hu3_zero : ∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _),
      y ∉ K' → Wkp.value 2 u3 y = 0 := by
    filter_upwards [hu3_val', ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hy hyf hyK'
    rw [hy]
    have hnotK : ch.Ψ y ∉ K := fun h ↦ hyK' ⟨ch.Ψ y, h, ch.phi_psi hyf.2⟩
    rw [image_eq_zero_of_notMem_tsupport hnotK, zero_mul]
  have hK'_inter : (DirichletW2p.upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ∩ K' ⊆
      ch.flatSlice := fun y hy ↦ ⟨hy.1, hK'_V hy.2⟩
  obtain ⟨u4, hu4_val, hu4_norm⟩ :=
    exists_wkp2_indicator_norm_le hK'_cpt.isClosed hK'_inter u3 hu3_zero
  have hu4_zero : ∀ᵐ y ∂volume.restrict (DirichletW2p.upperHalfSpace hn : Set _),
      y ∉ K' → Wkp.value 2 u4 y = 0 :=
    Wkp.value_ae_eq_zero_of_value_ae_eq_indicator hu3_zero hu4_val
  obtain ⟨u5, hu5_res, hu5_norm⟩ := hhalf_ext hK'_cpt u4 hu4_zero
  let u6 : Wkp volume ch.V 2 2 := Nη (Wkp.restrictL le_top 2 u5)
  have hu6_val : (Wkp.value 2 u6 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.V]
      fun y ↦ η y * Wkp.value 2 (Wkp.restrictL (le_top : ch.V ≤ ⊤) 2 u5) y :=
    Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ ch.isBounded_V.isCompact_closure (subset_univ _)
      2 hη_cd.contDiffOn (Wkp.restrictL le_top 2 u5)
  have hΦ_cd : ContDiffOn ℝ 1 ch.Φ ch.U := ch.contDiffOn_Φ
  have hΦ_inj : InjOn ch.Φ ch.U := ch.injOn_Φ
  have hΦ_L : ∀ x ∈ (ch.U : Set _), ‖fderiv ℝ ch.Φ x‖ ≤ ch.L := ch.norm_fderiv_Φ_le
  have hΦ_det : ∀ x ∈ (ch.U : Set _), ch.c ≤ |(fderiv ℝ ch.Φ x).det| := ch.le_abs_det_Φ
  have hΦ_K : LipschitzOnWith ch.K (fderiv ℝ ch.Φ) ch.U := ch.lipschitz_fderiv_Φ
  obtain ⟨u7, -, hu7_val, -, -, hu7_norm⟩ :=
    DirichletW2p.exists_wkp2_comp_c11 (mu := volume) (by norm_num) (by norm_num)
      hΦ_cd hΦ_inj ch.mapsTo_Φ ch.L_pos.le hΦ_L ch.c_pos hΦ_det hΦ_K u6
  have hu7_norm' : ‖u7‖ ≤ C_pull * ‖u6‖ := by
    simpa [C_pull, finrank_euclideanSpace_fin] using hu7_norm
  have hmap_Φ : (volume.restrict (ch.U : Set _)).map ch.Φ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.V : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.U.isOpen
      (hΦ_cd.differentiableOn one_ne_zero) hΦ_inj ch.mapsTo_Φ ch.c_pos hΦ_det
  have hae_Φ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ y ∂volume.restrict ch.V, P y) → ∀ᵐ x ∂volume.restrict ch.U, P (ch.Φ x) := fun hP ↦
    ae_comp_of_map_absolutelyContinuous
      ((hΦ_cd.differentiableOn one_ne_zero).continuousOn.aemeasurable ch.U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmap_Φ) hP
  have hu7_val' : (Wkp.value 2 u7 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.U]
      fun x ↦ η (ch.Φ x) * Wkp.value 2 u5 (ch.Φ x) := by
    filter_upwards [hu7_val, hae_Φ hu6_val,
      hae_Φ (Wkp.value_restrictL_ae (le_top : ch.V ≤ ⊤) 2 u5)] with x h1 h2 h3
    rw [h1, h2, h3]
  let L_supp : Set (EuclideanSpace ℝ (Fin n)) := ch.Ψ '' tsupport η
  have hL_cpt : IsCompact L_supp :=
    hη_cpt.isCompact.image_of_continuousOn (ch.contDiffOn_Ψ.continuousOn.mono hη_supp)
  have hL_U : ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ L_supp ⊆ ch.U := by
    rintro x ⟨_, y, hy, rfl⟩
    exact ch.mapsTo_Ψ (hη_supp hy)
  have hu7_zero : ∀ᵐ x ∂volume.restrict (ch.U : Set _), x ∉ L_supp → Wkp.value 2 u7 x = 0 := by
    filter_upwards [hu7_val', ae_restrict_mem ch.U.isOpen.measurableSet] with x hx hxU hxL
    rw [hx]
    have hnot : ch.Φ x ∉ tsupport η := fun h ↦ hxL ⟨ch.Φ x, h, ch.psi_phi hxU⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  obtain ⟨w, hw_val, hw_norm⟩ :=
    exists_wkp2_indicator_norm_le hL_cpt.isClosed hL_U u7 hu7_zero
  refine ⟨w, ?_, ?_⟩
  · have hmono_Ω : ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ae (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    have hmono_sl_U : ae (volume.restrict (ch.domainSlice : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ae (volume.restrict (ch.U : Set _)) :=
      ae_mono (Measure.restrict_mono inf_le_right le_rfl)
    have hmap_Φ_sl : (volume.restrict (ch.domainSlice : Set _)).map ch.Φ ≤
        (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.flatSlice : Set _) :=
      map_restrict_le_smul_restrict_of_differentiableOn volume ch.domainSlice.isOpen
        ((hΦ_cd.mono inf_le_right).differentiableOn one_ne_zero)
        (hΦ_inj.mono inf_le_right) ch.mapsTo_Φ_slice ch.c_pos
        fun x hx ↦ hΦ_det x hx.2
    have hae_Φ_sl : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
        (∀ᵐ y ∂volume.restrict ch.flatSlice, P y) →
          ∀ᵐ x ∂volume.restrict ch.domainSlice, P (ch.Φ x) := fun hP ↦
      ae_comp_of_map_absolutelyContinuous
        (((hΦ_cd.mono inf_le_right).differentiableOn one_ne_zero).continuousOn.aemeasurable
          ch.domainSlice.isOpen.measurableSet)
        (Measure.absolutelyContinuous_of_le_smul hmap_Φ_sl) hP
    have hu5_H := Wkp.value_restrictL_ae (le_top : DirichletW2p.upperHalfSpace hn ≤ ⊤) 2 u5
    rw [hu5_res] at hu5_H
    have hsub_flat : (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (DirichletW2p.upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) :=
      inf_le_left
    have hu5_flat : (Wkp.value 2 u5 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
        (ch.flatSlice : Set _).indicator (Wkp.value 2 u3) :=
      Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset hsub_flat hu5_H.symm)
        (ae_restrict_of_ae_restrict_of_subset hsub_flat hu4_val)
    have hw_sl : ∀ᵐ x ∂volume.restrict (Omega : Set _),
        x ∈ (ch.U : Set _) → Wkp.value 2 u7 x = ψ x * Wkp.value 2 u x := by
      have hsub_sl : ∀ᵐ x ∂volume.restrict (ch.domainSlice : Set _),
          Wkp.value 2 u7 x = ψ x * Wkp.value 2 u x := by
        filter_upwards [hu7_val'.filter_mono hmono_sl_U,
          hae_Φ_sl (hu5_flat.trans (ae_restrict_mem ch.flatSlice.isOpen.measurableSet |>.mono
            fun y hy ↦ indicator_of_mem hy _)),
          hae_Φ_sl hu3_val', ae_restrict_mem ch.domainSlice.isOpen.measurableSet]
          with x h1 h2 h3 hx_sl
        rw [h1, h2, h3, ch.psi_phi hx_sl.2]
        by_cases hxK : x ∈ K
        · have hxK' : ch.Φ x ∈ K' := ⟨x, hxK, rfl⟩
          rw [interior_subset (hη_one hxK'), one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hxK, zero_mul, mul_zero]
      have h_iff := (ae_restrict_iff' ch.domainSlice.isOpen.measurableSet).1 hsub_sl
      filter_upwards [ae_restrict_of_ae h_iff, ae_restrict_mem Omega.isOpen.measurableSet]
        with x hx hxΩ hxU
      exact hx ⟨hxΩ, hxU⟩
    filter_upwards [hw_val.filter_mono hmono_Ω, hw_sl] with x h1 h2
    rw [h1]
    by_cases hxU : x ∈ (ch.U : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hxU, h2 hxU]
    · have hxK : x ∉ K := fun h ↦ hxU (hψ_supp h)
      rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  · have h_u1 : ‖u1‖ ≤ ‖Mψ‖ * ‖u‖ := Mψ.le_opNorm u
    have h_u2 : ‖u2‖ ≤ ‖u1‖ := Wkp.norm_restrictL_le inf_le_left 2 u1
    have h_u5 : ‖u5‖ ≤ C_half * ‖u3‖ :=
      hu5_norm.trans (mul_le_mul_of_nonneg_left hu4_norm hC_half.le)
    have h_u6 : ‖u6‖ ≤ ‖Nη‖ * ‖u5‖ :=
      (Nη.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Wkp.norm_restrictL_le le_top 2 u5)
        (norm_nonneg Nη))
    have h_w : ‖w‖ ≤ C_pull * ‖Nη‖ * C_half * C_pull * ‖Mψ‖ * ‖u‖ := by
      calc ‖w‖ ≤ ‖u7‖ := hw_norm
        _ ≤ C_pull * ‖u6‖ := hu7_norm'
        _ ≤ C_pull * (‖Nη‖ * ‖u5‖) := mul_le_mul_of_nonneg_left h_u6 hC_pull_nn
        _ ≤ C_pull * (‖Nη‖ * (C_half * ‖u3‖)) := by gcongr
        _ ≤ C_pull * (‖Nη‖ * (C_half * (C_pull * ‖u2‖))) := by gcongr
        _ ≤ C_pull * (‖Nη‖ * (C_half * (C_pull * (‖Mψ‖ * ‖u‖)))) := by
            gcongr; exact h_u2.trans h_u1
        _ = C_pull * ‖Nη‖ * C_half * C_pull * ‖Mψ‖ * ‖u‖ := by ring
    exact h_w.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))

end SobolevExtension

namespace TauCeti.PDE

open SobolevExtension

/-- **Global bounded $W^{2,2}$ extension on bounded $C^{1,1}$ domains.**
For every bounded $C^{1,1}$ domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$), there exists
$C > 0$ such that every $u \in W^{2,2}(\Omega)$ admits an extension $w \in W^{2,2}(\mathbb{R}^n)$
with $w|_\Omega = u$ and
$\lVert w \rVert_{W^{2,2}(\mathbb{R}^n)} \le C \lVert u \rVert_{W^{2,2}(\Omega)}$. -/
theorem IsC11Domain.exists_wkp2_extension_norm_le {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
        Wkp.restrictL le_top 2 w = u ∧ ‖w‖ ≤ C * ‖u‖ := by
  classical
  have hfr_cpt : IsCompact (frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let ch : frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) →
      Σ x₀ : frontier (Omega : Set (EuclideanSpace ℝ (Fin n))),
        DirichletW2p.C11Chart hn Omega x₀.1 :=
    fun x ↦ ⟨x, (DirichletW2p.exists_c11Chart hn hΩ x.2).some⟩
  have hfr_cov : frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ x : frontier (Omega : Set (EuclideanSpace ℝ (Fin n))), ((ch x).2.U : Set _) :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, (ch ⟨x, hx⟩).2.mem_U⟩
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦ ((ch x).2.U : Set _))
    (fun x ↦ (ch x).2.U.isOpen) hfr_cov
  let eFin : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
  let N : ℕ := Fintype.card ↥t
  let charts : Fin N → Σ x₀ : frontier (Omega : Set _), DirichletW2p.C11Chart hn Omega x₀.1 :=
    fun i ↦ ch (eFin i).1
  have hcov_fr : frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ i : Fin N, ((charts i).2.U : Set _) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_iUnion.2 ⟨eFin.symm ⟨y, hy⟩, ?_⟩
    have heq : charts (eFin.symm ⟨y, hy⟩) = ch y := by
      simp [charts, eFin.apply_symm_apply ⟨y, hy⟩]
    rwa [heq]
  let Ucov : Option (Fin N) → Set (EuclideanSpace ℝ (Fin n)) := fun a ↦
    match a with
    | none => (Omega : Set _)
    | some i => ((charts i).2.U : Set _)
  have hUo : ∀ a, IsOpen (Ucov a) := by
    rintro (_ | i)
    · exact Omega.isOpen
    · exact (charts i).2.U.isOpen
  have hUb : ∀ a, Bornology.IsBounded (Ucov a) := by
    rintro (_ | i)
    · exact hΩ.isBounded
    · exact (charts i).2.isBounded_U
  have hUc : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ a, Ucov a := fun x hx ↦ by
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · exact mem_iUnion.2 ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [frontier, Omega.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov_fr hxfr)
      exact mem_iUnion.2 ⟨some i, hi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_closure Ucov hUo hUc
  let ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ := ρ none
  let ψ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ ρ (some i)
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := (ρ none).contMDiff.contDiff
  have hψ₀_cpt : HasCompactSupport ψ₀ :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb none).subset (hρ none))
  have hψ_cd : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦ (ρ (some i)).contMDiff.contDiff
  have hψ_cpt : ∀ i, HasCompactSupport (ψ i) := fun i ↦
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb (some i)).subset (hρ (some i)))
  let M₀ : Wkp volume Omega 2 2 →L[ℝ] Wkp volume Omega 2 2 :=
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) 2 hψ₀_cd.contDiffOn
  have hpiece : ∀ i : Fin N, ∃ C_i : ℝ, 0 < C_i ∧
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
            (fun x ↦ ψ i x * Wkp.value 2 u x) ∧
          ‖w‖ ≤ C_i * ‖u‖ := fun i ↦
    exists_wkp2_chart_piece_extension hΩ (charts i).2 (hψ_cd i) (hψ_cpt i) (hρ (some i))
  choose C_i hC_i_pos hpiece_ext using hpiece
  let C : ℝ := max 1 (‖M₀‖ + ∑ i : Fin N, C_i i)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u ↦ ?_⟩
  let u₀ : Wkp volume Omega 2 2 := M₀ u
  have hu₀_val : (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ ψ₀ x * Wkp.value 2 u x :=
    Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) 2
      hψ₀_cd.contDiffOn u
  have hu₀_zero : ∀ᵐ x ∂(volume : Measure _).restrict Omega,
      x ∉ tsupport ψ₀ → Wkp.value 2 u₀ x = 0 := by
    filter_upwards [hu₀_val] with x hx hnot
    rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  obtain ⟨w₀, hw₀_val, hw₀_norm⟩ :=
    exists_wkp2_indicator_norm_le (isClosed_tsupport ψ₀)
      (fun x hx ↦ hρ none hx.2) u₀ hu₀_zero
  choose w_i hw_i_val hw_i_norm using fun i ↦ hpiece_ext i u
  let w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2 := w₀ + ∑ i : Fin N, w_i i
  refine ⟨w, ?_, ?_⟩
  · refine Wkp.ext 2 (Lp.ext ?_)
    have hmono : ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ae (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    have hsum_val : (Wkp.value 2 (∑ i : Fin N, w_i i) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Omega] fun x ↦ ∑ i : Fin N, Wkp.value 2 (w_i i) x :=
      (Wkp.value_finsetSum_ae 2 Finset.univ w_i).filter_mono hmono
    have hadd_val : (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ Wkp.value 2 w₀ x + Wkp.value 2 (∑ i : Fin N, w_i i) x := by
      have h1 : (Wkp.value 2 (w₀ + ∑ i : Fin N, w_i i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
          fun x ↦ Wkp.value 2 w₀ x + Wkp.value 2 (∑ i : Fin N, w_i i) x := by
        rw [Wkp.value_add]
        exact Lp.coeFn_add (Wkp.value 2 w₀) (Wkp.value 2 (∑ i : Fin N, w_i i))
      exact h1.filter_mono hmono
    filter_upwards [Wkp.value_restrictL_ae (le_top : Omega ≤ ⊤) 2 w, hadd_val, hsum_val,
      hw₀_val.filter_mono hmono, hu₀_val, ae_all_iff.2 hw_i_val,
      ae_restrict_mem Omega.isOpen.measurableSet]
      with x hres hadd hsum hw₀ hu₀ hwi hxΩ
    rw [hres, hadd, hsum, hw₀, indicator_of_mem hxΩ, hu₀]
    have hsum_eq : ∑ i : Fin N, Wkp.value 2 (w_i i) x =
        (∑ i : Fin N, ψ i x) * Wkp.value 2 u x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ hwi i
    rw [hsum_eq, ← add_mul]
    have hpart := ρ.sum_eq_one (subset_closure hxΩ)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option] at hpart
    change (ψ₀ x + ∑ i : Fin N, ψ i x) * Wkp.value 2 u x = Wkp.value 2 u x
    rw [hpart, one_mul]
  · calc ‖w‖ ≤ ‖w₀‖ + ‖∑ i : Fin N, w_i i‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + ∑ i : Fin N, ‖w_i i‖ := add_le_add hw₀_norm (norm_sum_le _ _)
      _ ≤ ‖M₀‖ * ‖u‖ + ∑ i : Fin N, C_i i * ‖u‖ :=
          add_le_add (M₀.le_opNorm u) (Finset.sum_le_sum fun i _ ↦ hw_i_norm i)
      _ = (‖M₀‖ + ∑ i : Fin N, C_i i) * ‖u‖ := by
          rw [← Finset.sum_mul, add_mul]
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)

end TauCeti.PDE
