module

public import PaperLib.Analysis.PDE.KruzkovC1Bridge.PointwiseConvergence

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Strong $L^1_{\mathrm{loc}}$ Time-Trace Continuity for $C^1$ Convex Flux Variational Solutions

Establishes the 1D finite-speed Kato cone contraction (`kruzkov1D_cone_contraction_of_ae_bound`),
forward time-shift invariance (`isKruzkovEntropySolution1D_timeShift`), and strong
$C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ time-trace continuity
(`TauCeti.PDE.tendsto_l1_deriv_hopfLaxEvo`) for the piecewise spatial derivative of the
Hamilton–Jacobi Hopf–Lax evolution `hopfLaxEvo (fenchelConj1D F) U₀`.

## Main declarations

* `TauCeti.PDE.tendsto_l1_deriv_hopfLaxEvo`: strong $L^1_{\mathrm{loc}}(\mathbb{R})$ continuity
  of $t \mapsto \partial_x \mathrm{hopfLaxEvo}(F^*, U_0, t, \cdot)$ at every $t_0 \ge 0$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

/-! ### Strong $L^1_{\mathrm{loc}}(\mathbb{R})$ Time-Trace Continuity -/

section TraceContinuity

private lemma kruzkov1D_cone_contraction_of_ae_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D F u₀ u) (hv : IsKruzkovEntropySolution1D F v₀ v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v p.1 p.2| ≤ B)
    {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    ∫ x in Ioo (-R) R, |u T x - v T x| ≤
      ∫ x in Ioo (-(R + sSup ((fun s : ℝ ↦ |deriv F s|) '' Icc (-B) B) * T))
          (R + sSup ((fun s : ℝ ↦ |deriv F s|) '' Icc (-B) B) * T),
        |u₀ x - v₀ x| := by
  let F1 : ℝ → EuclideanSpace ℝ (Fin 1) := euclid1Equiv ∘ F
  let u0_1 : EuclideanSpace ℝ (Fin 1) → ℝ := u₀ ∘ euclid1Equiv.symm
  let v0_1 : EuclideanSpace ℝ (Fin 1) → ℝ := v₀ ∘ euclid1Equiv.symm
  let u_1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ u t (euclid1Equiv.symm x)
  let v_1 : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ v t (euclid1Equiv.symm x)
  have hF1 : ContDiff ℝ 1 F1 := euclid1Equiv.contDiff.comp hF
  have hu_1 : IsKruzkovEntropySolution F1 u0_1 u_1 :=
    isKruzkovEntropySolution1D_iff_euclid1.mp hu
  have hv_1 : IsKruzkovEntropySolution F1 v0_1 v_1 :=
    isKruzkovEntropySolution1D_iff_euclid1.mp hv
  let es : ℝ × EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ × ℝ :=
    (Homeomorph.refl ℝ).prodCongr euclid1Equiv.symm.toHomeomorph
  have hmp_es : MeasurePreserving es volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.symm.measurePreserving
  have hD_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hD_pre : es ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext ⟨t, x⟩; simp [es]
  have hmp_res : MeasurePreserving es
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    have h0 := hmp_es.restrict_preimage hD_open.measurableSet
    rwa [hD_pre] at h0
  have hub_1 : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u_1 p.1 p.2| ≤ B :=
    hmp_res.quasiMeasurePreserving.ae hub
  have hvb_1 : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v_1 p.1 p.2| ≤ B :=
    hmp_res.quasiMeasurePreserving.ae hvb
  have hV_eq : sSup ((fun s : ℝ ↦ ‖deriv F1 s‖) '' Icc (-B) B) =
      sSup ((fun s : ℝ ↦ |deriv F s|) '' Icc (-B) B) := by
    congr 1
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      have hd : HasDerivAt F1 (euclid1Equiv (deriv F s)) s :=
        euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          s (hF.differentiable one_ne_zero s).hasDerivAt
      rw [hd.deriv, euclid1Equiv.norm_map, Real.norm_eq_abs]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      have hd : HasDerivAt F1 (euclid1Equiv (deriv F s)) s :=
        euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          s (hF.differentiable one_ne_zero s).hasDerivAt
      rw [hd.deriv, euclid1Equiv.norm_map, Real.norm_eq_abs]
  have hc1 := kruzkov_cone_contraction_of_ae_bound hF1 hu_1 hv_1 hB hub_1 hvb_1 0 hR hT
  have hc2 := kruzkov_cone_contraction_of_ae_bound hF1 hv_1 hu_1 hB hvb_1 hub_1 0 hR hT
  rw [hV_eq] at hc1 hc2
  let V : ℝ := sSup ((fun s : ℝ ↦ |deriv F s|) '' Icc (-B) B)
  have hball_pre : ∀ r : ℝ,
      euclid1Equiv ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r = Ioo (-r) r := by
    intro r
    ext x
    simp [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  have hint_conv : ∀ (r : ℝ) (g : ℝ → ℝ),
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r,
        g (euclid1Equiv.symm x) = ∫ x in Ioo (-r) r, g x := by
    intro r g
    have h1 := euclid1Equiv.measurePreserving.setIntegral_preimage_emb
      euclid1Equiv.toHomeomorph.measurableEmbedding
      (fun x ↦ g (euclid1Equiv.symm x))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)
    rw [hball_pre r] at h1
    refine h1.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_)
    simp
  have h1_pos : ∫ x in Ioo (-R) R, max (u T x - v T x) 0 ≤
      ∫ x in Ioo (-(R + V * T)) (R + V * T), max (u₀ x - v₀ x) 0 := by
    change ∫ x in Metric.ball 0 R, (fun x ↦ max (u T x - v T x) 0) (euclid1Equiv.symm x) ≤
      ∫ x in Metric.ball 0 (R + V * T),
        (fun x ↦ max (u₀ x - v₀ x) 0) (euclid1Equiv.symm x) at hc1
    rw [hint_conv R (fun x ↦ max (u T x - v T x) 0),
      hint_conv (R + V * T) (fun x ↦ max (u₀ x - v₀ x) 0)] at hc1
    exact hc1
  have h2_pos : ∫ x in Ioo (-R) R, max (v T x - u T x) 0 ≤
      ∫ x in Ioo (-(R + V * T)) (R + V * T), max (v₀ x - u₀ x) 0 := by
    change ∫ x in Metric.ball 0 R, (fun x ↦ max (v T x - u T x) 0) (euclid1Equiv.symm x) ≤
      ∫ x in Metric.ball 0 (R + V * T),
        (fun x ↦ max (v₀ x - u₀ x) 0) (euclid1Equiv.symm x) at hc2
    rw [hint_conv R (fun x ↦ max (v T x - u T x) 0),
      hint_conv (R + V * T) (fun x ↦ max (v₀ x - u₀ x) 0)] at hc2
    exact hc2
  have hi_uT : IntegrableOn (u T) (Ioo (-R) R) volume :=
    ((hu.locallyIntegrable hT).integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_vT : IntegrableOn (v T) (Ioo (-R) R) volume :=
    ((hv.locallyIntegrable hT).integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_u0 : IntegrableOn u₀ (Ioo (-(R + V * T)) (R + V * T)) volume :=
    ((hu.locallyIntegrable le_rfl).congr hu.ae_eq_zero |>.integrableOn_isCompact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_v0 : IntegrableOn v₀ (Ioo (-(R + V * T)) (R + V * T)) volume :=
    ((hv.locallyIntegrable le_rfl).congr hv.ae_eq_zero |>.integrableOn_isCompact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_m1 : IntegrableOn (fun x ↦ max (u T x - v T x) 0) (Ioo (-R) R) volume :=
    Integrable.sup (hi_uT.sub hi_vT)
      (integrableOn_const (C := (0 : ℝ)) (by simp))
  have hi_m2 : IntegrableOn (fun x ↦ max (v T x - u T x) 0) (Ioo (-R) R) volume :=
    Integrable.sup (hi_vT.sub hi_uT)
      (integrableOn_const (C := (0 : ℝ)) (by simp))
  have hi_01 : IntegrableOn (fun x ↦ max (u₀ x - v₀ x) 0)
      (Ioo (-(R + V * T)) (R + V * T)) volume :=
    Integrable.sup (hi_u0.sub hi_v0)
      (integrableOn_const (C := (0 : ℝ)) (by simp))
  have hi_02 : IntegrableOn (fun x ↦ max (v₀ x - u₀ x) 0)
      (Ioo (-(R + V * T)) (R + V * T)) volume :=
    Integrable.sup (hi_v0.sub hi_u0)
      (integrableOn_const (C := (0 : ℝ)) (by simp))
  have habs_eq : ∀ a b : ℝ, |a - b| = max (a - b) 0 + max (b - a) 0 := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h), add_zero]
  simp_rw [habs_eq]
  rw [integral_add hi_m1 hi_m2, integral_add hi_01 hi_02]
  exact add_le_add h1_pos h2_pos

private lemma isKruzkovEntropySolution1D_timeShift {F : ℝ → ℝ} (_hF : ContDiff ℝ 1 F)
    {u₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D F u₀ v)
    {h : ℝ} (hh : 0 ≤ h) :
    IsKruzkovEntropySolution1D F (v h) (fun t x ↦ v (t + h) x) := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ v (t + h) x
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.addRight h).prodCongr (Homeomorph.refl ℝ)
  have hmp_e : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume h).prod (MeasurePreserving.id volume)
  have hD_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hDh_open : IsOpen (Ioi (-h) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hD_pre : e ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) = Ioi (-h) ×ˢ (univ : Set ℝ) := by
    ext ⟨t, x⟩
    change (t + h, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ↔ (t, x) ∈ Ioi (-h) ×ˢ (univ : Set ℝ)
    simp only [mem_prod, mem_Ioi, mem_univ, and_true]
    constructor <;> intro ht <;> linarith
  have hsub_D : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ioi (-h) ×ˢ (univ : Set ℝ) := fun p hp ↦ by
    have hp1 : 0 < p.1 := hp.1
    exact ⟨by change -h < p.1; linarith, trivial⟩
  have hmp_res : MeasurePreserving e
      (volume.restrict (Ioi (-h) ×ˢ univ)) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    have h0 := hmp_e.restrict_preimage hD_open.measurableSet
    rwa [hD_pre] at h0
  have hmem_top : MemLp (Function.uncurry w) ∞ (volume.restrict (Ioi 0 ×ˢ univ)) := by
    have hcomp : MemLp (Function.uncurry v ∘ e) ∞ (volume.restrict (Ioi (-h) ×ˢ univ)) :=
      hv.memLp_top.comp_measurePreserving hmp_res
    have heq : Function.uncurry v ∘ e = Function.uncurry w := rfl
    rw [heq] at hcomp
    exact hcomp.mono_measure (Measure.restrict_mono hsub_D le_rfl)
  refine ⟨hmem_top, fun t ht ↦ hv.locallyIntegrable (add_nonneg ht hh),
    Eventually.of_forall fun x ↦ by dsimp only [w]; rw [zero_add],
    fun K hK t₀ ht₀ ↦ ?_, ?_, ?_, fun k φ hφ ↦ ?_⟩
  · have hc_add : ContinuousAt (fun t : ℝ ↦ t + h) t₀ := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ t + h) (𝓝[Ici 0] t₀) (𝓝[Ici 0] (t₀ + h)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc_add.continuousWithinAt.tendsto
        (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦ add_nonneg ht hh)
    exact (hv.tendsto_l1 hK (add_nonneg ht₀ hh)).comp htend
  · have hloc := locallyIntegrableOn_comp_homeomorph e hmp_e hDh_open hD_open
      (fun p hp ↦ ⟨by have hp1 : -h < p.1 := hp.1; change 0 < p.1 + h; linarith, trivial⟩)
      hv.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn
    have heq : Function.uncurry v ∘ e = Function.uncurry w := rfl
    rw [heq] at hloc
    exact hloc.mono_set hsub_D
  · have hloc := locallyIntegrableOn_comp_homeomorph e hmp_e hDh_open hD_open
      (fun p hp ↦ ⟨by have hp1 : -h < p.1 := hp.1; change 0 < p.1 + h; linarith, trivial⟩)
      hv.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux
    have heq : (F ∘ Function.uncurry v) ∘ e = F ∘ Function.uncurry w := rfl
    rw [heq] at hloc
    exact hloc.mono_set hsub_D
  · let eInv : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.subRight h).prodCongr (Homeomorph.refl ℝ)
    let ψ : ℝ × ℝ → ℝ := φ ∘ eInv
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      hφ.isSmoothCompactTestOn.contDiff.comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    have hψ_cs : HasCompactSupport ψ :=
      hφ.isSmoothCompactTestOn.hasCompactSupport.comp_homeomorph eInv
    have hψ_ts : tsupport ψ ⊆ Ioi (0 : ℝ) ×ˢ univ := by
      have hsub : tsupport ψ ⊆ eInv ⁻¹' tsupport φ :=
        closure_minimal
          (by dsimp only [ψ]; rw [Function.support_comp_eq_preimage]
              exact preimage_mono subset_closure)
          (hφ.isSmoothCompactTestOn.hasCompactSupport.isClosed.preimage eInv.continuous)
      intro p hp
      have hmem := hφ.isSmoothCompactTestOn.tsupport_subset (hsub hp)
      have hlt : 0 < p.1 - h := hmem.1
      exact ⟨by change 0 < p.1; linarith, trivial⟩
    have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hφ.nonneg (eInv p)
    have hψ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) ψ :=
      ⟨⟨hψ_cd, hψ_cs, hψ_ts⟩, hψ_nn⟩
    have hent := hv.satisfiesKruzkovEntropy1DOn.entropy_ineq k hψ
    have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
    have hdt_eq : ∀ p : ℝ × ℝ, deriv (fun s ↦ ψ (s, p.2)) p.1 =
        deriv (fun s ↦ φ (s, p.2)) (p.1 - h) := fun p ↦ by
      have heq : (fun s ↦ ψ (s, p.2)) = (fun s ↦ φ (s, p.2)) ∘ (fun s ↦ s - h) :=
        funext fun s ↦ rfl
      rw [heq]
      exact deriv_comp_sub_const (fun s ↦ φ (s, p.2)) h p.1
    have hdx_eq : ∀ p : ℝ × ℝ, deriv (fun z ↦ ψ (p.1, z)) p.2 =
        deriv (fun z ↦ φ (p.1 - h, z)) p.2 := fun p ↦ rfl
    have hvanish_Ioc : ∀ p ∈ Ioc (0 : ℝ) h ×ˢ (univ : Set ℝ),
        |v p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          kruzkovFlux F k (v p.1 p.2) * deriv (fun z ↦ ψ (p.1, z)) p.2 = 0 := by
      intro p hp
      have hnp : (p.1 - h, p.2) ∉ tsupport φ := fun hm ↦ by
        have hmem := hφ.isSmoothCompactTestOn.tsupport_subset hm
        have hlt : 0 < p.1 - h := hmem.1
        linarith [hp.1.2]
      have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnp
      have hdt0 : deriv (fun s ↦ ψ (s, p.2)) p.1 = 0 := by
        rw [hdt_eq p, deriv_fst_eq_fderiv hφ1 (p.1 - h, p.2), hfd0]; simp
      have hdx0 : deriv (fun z ↦ ψ (p.1, z)) p.2 = 0 := by
        rw [hdx_eq p, deriv_snd_eq_fderiv hφ1 (p.1 - h, p.2), hfd0]; simp
      simp [hdt0, hdx0]
    have hind_eq : (fun p : ℝ × ℝ ↦
        |v p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          kruzkovFlux F k (v p.1 p.2) * deriv (fun z ↦ ψ (p.1, z)) p.2) =ᵐ[
        volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
        (Ioi h ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦
          |v p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
            kruzkovFlux F k (v p.1 p.2) * deriv (fun z ↦ ψ (p.1, z)) p.2) := by
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with p hp
      by_cases hph : p ∈ Ioi h ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem hph]
      · rw [indicator_of_notMem hph]
        exact hvanish_Ioc p ⟨⟨hp.1, not_lt.mp fun hgt ↦ hph ⟨hgt, trivial⟩⟩, trivial⟩
    have hIoi_h_eq : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|v p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          kruzkovFlux F k (v p.1 p.2) * deriv (fun z ↦ ψ (p.1, z)) p.2) =
        ∫ p in Ioi h ×ˢ univ,
          (|v p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
            kruzkovFlux F k (v p.1 p.2) * deriv (fun z ↦ ψ (p.1, z)) p.2) := by
      have hsub1 : Ioi h ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp ↦ by
        have hp1 : h < p.1 := hp.1
        exact ⟨hh.trans_lt hp1, trivial⟩
      rw [integral_congr_ae hind_eq,
        setIntegral_indicator (isOpen_Ioi.prod isOpen_univ).measurableSet,
        inter_eq_self_of_subset_right hsub1]
    have hpre_h : e ⁻¹' (Ioi h ×ˢ (univ : Set ℝ)) = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨t, x⟩
      change (t + h, x) ∈ Ioi h ×ˢ (univ : Set ℝ) ↔ (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
      simp only [mem_prod, mem_Ioi, mem_univ, and_true]
      constructor <;> intro ht <;> linarith
    have hcov := hmp_e.setIntegral_preimage_emb e.measurableEmbedding
      (fun p ↦ |v p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        kruzkovFlux F k (v p.1 p.2) * deriv (fun z ↦ ψ (p.1, z)) p.2)
      (Ioi h ×ˢ (univ : Set ℝ))
    rw [hpre_h] at hcov
    have hcongr_w : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|v (e p).1 (e p).2 - k| * deriv (fun s ↦ ψ (s, (e p).2)) (e p).1 +
          kruzkovFlux F k (v (e p).1 (e p).2) * deriv (fun z ↦ ψ ((e p).1, z)) (e p).2) =
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|w p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux F k (w p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2) := by
      refine setIntegral_congr_fun hD_open.measurableSet fun p _ ↦ ?_
      change |v (p.1 + h) p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) (p.1 + h) +
          kruzkovFlux F k (v (p.1 + h) p.2) * deriv (fun z ↦ ψ (p.1 + h, z)) p.2 =
        |v (p.1 + h) p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux F k (v (p.1 + h) p.2) * deriv (fun z ↦ φ (p.1, z)) p.2
      rw [hdt_eq (p.1 + h, p.2), hdx_eq (p.1 + h, p.2)]
      simp only [add_sub_cancel_right]
    dsimp only [Function.uncurry] at hent ⊢
    linarith [hent, hIoi_h_eq, hcov, hcongr_w]

private lemma integrableOn_abs_sub_Ioo {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (a b : ℝ) :
    IntegrableOn (fun x ↦ |f x - g x|) (Ioo a b) volume := by
  have h : IntegrableOn (fun x ↦ ‖f x - g x‖) (Icc a b) volume :=
    ((hf.sub hg).integrableOn_isCompact (isCompact_Icc (a := a) (b := b))).norm
  exact h.mono_set Ioo_subset_Icc_self

private lemma laxOleinikCanonicalSol_l1_step {F u₀ v₀ : ℝ → ℝ}
    (hFm_cd : ContDiff ℝ 2 F) (hFm_sc : StrictConvexOn ℝ univ F)
    {M : ℝ} (hM : 0 ≤ M) (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    (hv₀_cont : Continuous v₀) (hv₀_bd : ∀ x : ℝ, |v₀ x| ≤ M)
    {R V T_max A K₁ R₀ γR : ℝ} (hR_pos : 0 < R) (hV_pos : 0 < V)
    (hK₁ : 0 ≤ K₁) (hR₀_pos : 0 < R₀) (hγR_pos : 0 < γR)
    (hA_eq : A = R + V * (T_max + 1) + 1)
    (hm_speed : sSup ((fun s : ℝ ↦ |deriv F s|) '' Icc (-M) M) ≤ V)
    (hu₀_v₀_int : ∫ x in Ioo (-A) A, |u₀ x - v₀ x| < γR / 8)
    (hvm_step : ∀ {h : ℝ}, 0 < h → ∀ x : ℝ,
      |laxOleinikCanonicalSol F M v₀ h x - v₀ x| ≤ K₁ * R₀ * h)
    {s h : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T_max) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∫ x in Ioo (-R) R,
        |laxOleinikCanonicalSol F M u₀ (s + h) x - laxOleinikCanonicalSol F M u₀ s x| ≤
      γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * h := by
  let um := laxOleinikCanonicalSol F M u₀
  let vm := laxOleinikCanonicalSol F M v₀
  change ∫ x in Ioo (-R) R, |um (s + h) x - um s x| ≤
    γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * h
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · simp only [add_zero, sub_self, abs_zero, integral_zero, mul_zero]
    positivity
  · have hFm_c1 : ContDiff ℝ 1 F := hFm_cd.of_le (by norm_num)
    have hu_sol := isKruzkovEntropySolution1D_laxOleinik hFm_cd hFm_sc hM hu₀_loc hu₀_bd
    have hv_sol := isKruzkovEntropySolution1D_laxOleinik hFm_cd hFm_sc hM
      hv₀_cont.locallyIntegrable (Eventually.of_forall hv₀_bd)
    have hD_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      (isOpen_Ioi.prod isOpen_univ).measurableSet
    have hu_ae_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |um p.1 p.2| ≤ M := by
      filter_upwards [ae_restrict_mem hD_meas] with p hp
      exact abs_laxOleinikCanonicalSol_le hFm_cd hFm_sc hM hu₀_loc hu₀_bd hp.1 p.2
    have hv_ae_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |vm p.1 p.2| ≤ M := by
      filter_upwards [ae_restrict_mem hD_meas] with p hp
      exact abs_laxOleinikCanonicalSol_le hFm_cd hFm_sc hM
        hv₀_cont.locallyIntegrable (Eventually.of_forall hv₀_bd) hp.1 p.2
    let Vm : ℝ := sSup ((fun z : ℝ ↦ |deriv F z|) '' Icc (-M) M)
    have hVm_nn : 0 ≤ Vm :=
      (abs_nonneg (deriv F 0)).trans
        (le_csSup ((isCompact_Icc (a := -M) (b := M)).bddAbove_image
          (hFm_c1.continuous_deriv le_rfl).norm.continuousOn) ⟨0, ⟨by linarith, hM⟩, rfl⟩)
    let R₁ : ℝ := R + V * s
    have hR₁_pos : 0 < R₁ := by positivity
    have hR₁_le : R₁ ≤ R + V * T_max := by dsimp only [R₁]; nlinarith
    have hVm_s : R + Vm * s ≤ R₁ := by dsimp only [R₁]; nlinarith
    have hVm_h : R₁ + Vm * h ≤ A := by
      have h1 : R₁ + Vm * h ≤ R + V * T_max + V * 1 := by dsimp only [R₁]; nlinarith
      linarith
    have hu_shift := isKruzkovEntropySolution1D_timeShift hFm_c1 hu_sol hh_pos.le
    have hv_shift := isKruzkovEntropySolution1D_timeShift hFm_c1 hv_sol hh_pos.le
    have hu_sh_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |um (p.1 + h) p.2| ≤ M := by
      filter_upwards [ae_restrict_mem hD_meas] with p hp
      exact abs_laxOleinikCanonicalSol_le hFm_cd hFm_sc hM hu₀_loc hu₀_bd
        (add_pos hp.1 hh_pos) p.2
    have hv_sh_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |vm (p.1 + h) p.2| ≤ M := by
      filter_upwards [ae_restrict_mem hD_meas] with p hp
      exact abs_laxOleinikCanonicalSol_le hFm_cd hFm_sc hM
        hv₀_cont.locallyIntegrable (Eventually.of_forall hv₀_bd) (add_pos hp.1 hh_pos) p.2
    have hc1 := kruzkov1D_cone_contraction_of_ae_bound hFm_c1 hu_shift hv_shift hM
      hu_sh_bd hv_sh_bd hR_pos hs0
    have hc2 := kruzkov1D_cone_contraction_of_ae_bound hFm_c1 hu_sol hv_sol hM
      hu_ae_bd hv_ae_bd hR₁_pos hh_pos.le
    have hc3 := kruzkov1D_cone_contraction_of_ae_bound hFm_c1 hv_shift hv_sol hM
      hv_sh_bd hv_ae_bd hR_pos hs0
    have hc4 := kruzkov1D_cone_contraction_of_ae_bound hFm_c1 hv_sol hu_sol hM
      hv_ae_bd hu_ae_bd hR_pos hs0
    have hi_umh := integrableOn_abs_sub_Ioo (hu_sol.locallyIntegrable hh_pos.le)
      (hv_sol.locallyIntegrable hh_pos.le) (-R₁) R₁
    have hi_u0v0 := integrableOn_abs_sub_Ioo hu₀_loc hv₀_cont.locallyIntegrable (-A) A
    have hi_vmh := integrableOn_abs_sub_Ioo (hv_sol.locallyIntegrable hh_pos.le)
      hv₀_cont.locallyIntegrable (-R₁) R₁
    have hi_v0u0 := integrableOn_abs_sub_Ioo hv₀_cont.locallyIntegrable hu₀_loc (-A) A
    have hterm1 : ∫ x in Ioo (-R) R, |um (s + h) x - vm (s + h) x| ≤ γR / 8 := by
      have hsub1 : Ioo (-(R + Vm * s)) (R + Vm * s) ⊆ Ioo (-R₁) R₁ :=
        Ioo_subset_Ioo (by linarith) (by linarith)
      have hsub2 : Ioo (-(R₁ + Vm * h)) (R₁ + Vm * h) ⊆ Ioo (-A) A :=
        Ioo_subset_Ioo (by linarith) (by linarith)
      have hm1 := setIntegral_mono_set hi_umh
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub1.eventuallySubset
      have hm2 := setIntegral_mono_set hi_u0v0
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub2.eventuallySubset
      exact (hc1.trans (hm1.trans (hc2.trans hm2))).trans hu₀_v₀_int.le
    have hterm2 : ∫ x in Ioo (-R) R, |vm (s + h) x - vm s x| ≤
        2 * (R + V * T_max) * K₁ * R₀ * h := by
      have hsub1 : Ioo (-(R + Vm * s)) (R + Vm * s) ⊆ Ioo (-R₁) R₁ :=
        Ioo_subset_Ioo (by linarith) (by linarith)
      have hm1 := setIntegral_mono_set hi_vmh
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub1.eventuallySubset
      have hpt_le : ∀ x ∈ Ioo (-R₁) R₁, |vm h x - v₀ x| ≤ K₁ * R₀ * h := fun x _ ↦
        hvm_step hh_pos x
      have hconst_int : ∫ x in Ioo (-R₁) R₁, |vm h x - v₀ x| ≤
          ∫ _ in Ioo (-R₁) R₁, K₁ * R₀ * h :=
        setIntegral_mono_on hi_vmh (integrableOn_const (by simp)) measurableSet_Ioo hpt_le
      have hvol : ∫ _ in Ioo (-R₁) R₁, K₁ * R₀ * h = 2 * R₁ * (K₁ * R₀ * h) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
        ring
      have hmul_le : 2 * R₁ * (K₁ * R₀ * h) ≤ 2 * (R + V * T_max) * K₁ * R₀ * h := by
        have hk : 0 ≤ K₁ * R₀ * h := by positivity
        nlinarith
      exact (hc3.trans (hm1.trans (hconst_int.trans (hvol ▸ hmul_le))))
    have hterm3 : ∫ x in Ioo (-R) R, |vm s x - um s x| ≤ γR / 8 := by
      have hsub1 : Ioo (-(R + Vm * s)) (R + Vm * s) ⊆ Ioo (-A) A :=
        Ioo_subset_Ioo (by linarith) (by linarith)
      have hm1 := setIntegral_mono_set hi_v0u0
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub1.eventuallySubset
      have hsym : ∫ x in Ioo (-A) A, |v₀ x - u₀ x| = ∫ x in Ioo (-A) A, |u₀ x - v₀ x| := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ abs_sub_comm _ _
      exact (hc4.trans (hm1.trans_eq hsym)).trans hu₀_v₀_int.le
    have hi1 := integrableOn_abs_sub_Ioo (hu_sol.locallyIntegrable (add_nonneg hs0 hh_pos.le))
      (hv_sol.locallyIntegrable (add_nonneg hs0 hh_pos.le)) (-R) R
    have hi2 := integrableOn_abs_sub_Ioo (hv_sol.locallyIntegrable (add_nonneg hs0 hh_pos.le))
      (hv_sol.locallyIntegrable hs0) (-R) R
    have hi3 := integrableOn_abs_sub_Ioo (hv_sol.locallyIntegrable hs0)
      (hu_sol.locallyIntegrable hs0) (-R) R
    have hi_lhs := integrableOn_abs_sub_Ioo (hu_sol.locallyIntegrable (add_nonneg hs0 hh_pos.le))
      (hu_sol.locallyIntegrable hs0) (-R) R
    have htri : ∀ x : ℝ, |um (s + h) x - um s x| ≤
        |um (s + h) x - vm (s + h) x| + |vm (s + h) x - vm s x| +
          |vm s x - um s x| := fun x ↦ by
      have h1 := abs_sub_le (um (s + h) x) (vm (s + h) x) (um s x)
      have h2 := abs_sub_le (vm (s + h) x) (vm s x) (um s x)
      linarith
    have hmono := setIntegral_mono_on hi_lhs ((hi1.add hi2).add hi3) measurableSet_Ioo
      (fun x _ ↦ htri x)
    have h123 : ∫ x in Ioo (-R) R,
        (|um (s + h) x - vm (s + h) x| + |vm (s + h) x - vm s x| + |vm s x - um s x|) =
        (∫ x in Ioo (-R) R, |um (s + h) x - vm (s + h) x|) +
          (∫ x in Ioo (-R) R, |vm (s + h) x - vm s x|) +
          (∫ x in Ioo (-R) R, |vm s x - um s x|) := by
      have hi1' : IntegrableOn (fun x ↦ |um (s + h) x - vm (s + h) x|) (Ioo (-R) R) volume := hi1
      have hi2' : IntegrableOn (fun x ↦ |vm (s + h) x - vm s x|) (Ioo (-R) R) volume := hi2
      have hi3' : IntegrableOn (fun x ↦ |vm s x - um s x|) (Ioo (-R) R) volume := hi3
      exact (integral_add (hi1'.add hi2') hi3').trans (congrArg (· + _) (integral_add hi1' hi2'))
    linarith [hmono.trans_eq h123]

/-- Strong $L^1_{\mathrm{loc}}(\mathbb{R})$ time-trace continuity at every `t₀ ≥ 0` for
`t ↦ if t ≤ 0 then u₀ x else deriv (hopfLaxEvo (fenchelConj1D F) U₀ t) x`. -/
theorem tendsto_l1_deriv_hopfLaxEvo {F u₀ : ℝ → ℝ}
    (hF1 : ContDiff ℝ 1 F) (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    {M : ℝ} (hM : 0 ≤ M) (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) {K : Set ℝ} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
    let u : ℝ → ℝ → ℝ := fun t x ↦
      if t ≤ 0 then u₀ x else deriv (hopfLaxEvo (fenchelConj1D F) U₀ t) x
    Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  intro U₀ u
  obtain ⟨η, hη_top, hη_nn, hη_supp, hη_one, hη_even⟩ := exists_even_unit_mollifier
  obtain ⟨RK, hRK_sub⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max RK 0 + 1
  have hR_pos : 0 < R := by positivity
  have hK_sub_Ioo : K ⊆ Ioo (-R) R := fun x hx ↦ by
    have hx' := hRK_sub hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx'
    rw [mem_Ioo, ← abs_lt]
    dsimp only [R]
    linarith [le_max_left RK 0]
  obtain ⟨M_F', hM_F'⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (hF1.continuous_deriv le_rfl).continuousOn
  let V : ℝ := max M_F' 0 + 1
  have hV_pos : 0 < V := by positivity
  obtain ⟨C_unif, hC_unif⟩ := exists_uniform_fenchelConj1D_approxFlux_bound hF1.continuous hFsup
    hη_top.continuous hη_nn hη_supp hη_one (M + 1)
  let R₀ : ℝ := 2 * max C_unif 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let T_max : ℝ := t₀ + 1
  have hT_max_pos : 0 < T_max := by positivity
  let A : ℝ := R + V * (T_max + 1) + 1
  have hA_pos : 0 < A := by positivity
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_le1 : ∀ m, ε m ≤ 1 := fun m ↦ by
    dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let Fm : ℕ → ℝ → ℝ := fun m ↦ approxFlux F η (ε m)
  have hFm_cd : ∀ m, ContDiff ℝ 2 (Fm m) := fun m ↦
    contDiff_two_approxFlux hF1.continuous hη_top hη_supp (hε_pos m)
  have hFm_c1 : ∀ m, ContDiff ℝ 1 (Fm m) := fun m ↦ (hFm_cd m).of_le (by norm_num)
  have hFm_sc : ∀ m, StrictConvexOn ℝ univ (Fm m) := fun m ↦
    strictConvexOn_approxFlux hF1.continuous hFconv hη_top.continuous hη_nn hη_supp (hε_pos m)
  have hFm_Top : ∀ m, Tendsto (deriv (Fm m)) atTop atTop := fun m ↦
    tendsto_deriv_approxFlux_atTop hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hFm_Bot : ∀ m, Tendsto (deriv (Fm m)) atBot atBot := fun m ↦
    tendsto_deriv_approxFlux_atBot hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hFm'_unif : TendstoUniformlyOn (fun ε p ↦ deriv (approxFlux F η ε) p) (deriv F)
      (𝓝[>] 0) (Icc (-M) M) :=
    tendstoUniformlyOn_deriv_approxFlux hF1 (hη_top.of_le (by simp)) hη_nn hη_supp hη_one M
  have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_zero
      (Eventually.of_forall hε_pos)
  have hFm'_ev : ∀ᶠ m in atTop,
      sSup ((fun s : ℝ ↦ |deriv (Fm m) s|) '' Icc (-M) M) ≤ V := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp
      (hFm'_unif.seq_tendstoUniformlyOn ε hε_nhds) 1 zero_lt_one
    filter_upwards [h1] with m hm
    refine csSup_le ⟨|deriv (Fm m) 0|, 0, ⟨by linarith, hM⟩, rfl⟩ ?_
    rintro r ⟨s, hs, rfl⟩
    have hd := hm s hs
    rw [Real.dist_eq] at hd
    have hFs := (Real.norm_eq_abs _ ▸ hM_F' s hs).trans (le_max_left M_F' 0)
    have htri := abs_sub_le (deriv (approxFlux F η (ε m)) s) (deriv F s) 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm] at htri
    dsimp only [Fm, V]
    linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · -- When `M = 0`, `u₀ = 0` a.e. and `u t = 0` a.e. for all `t ≥ 0`
    have hu₀_zero : u₀ =ᵐ[volume] 0 := by
      filter_upwards [hu₀_bd] with x hx
      rw [abs_nonpos_iff] at hx
      exact hx
    have hU₀_zero : U₀ = 0 := by
      ext y
      dsimp only [U₀]
      have hcongr : ∫ s in (0 : ℝ)..y, u₀ s = ∫ s in (0 : ℝ)..y, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hu₀_zero] with s hs _
          exact hs)
      rw [hcongr]
      simp
    have hu_zero : ∀ t ≥ 0, u t =ᵐ[volume] 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simpa [u] using hu₀_zero
      · have hL_bddB : BddBelow (range (fenchelConj1D F)) := ⟨-F 0, forall_mem_range.2 fun w ↦ by
          have h := mul_sub_le_fenchelConj1D hF1.continuous hFsup 0 w
          rw [zero_mul, zero_sub] at h
          exact h⟩
        have hU₀ : LipschitzWith 0 U₀ := by rw [hU₀_zero]; exact LipschitzWith.const 0
        have hUt_lip : LipschitzWith 0 (hopfLaxEvo (fenchelConj1D F) U₀ t) :=
          lipschitzWith_hopfLaxEvo hU₀ hL_bddB ht_pos.le
        refine Eventually.of_forall fun x ↦ ?_
        dsimp only [u]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ht_pos (not_lt.mpr h)]
        have hn := norm_deriv_le_of_lipschitz (x₀ := x) hUt_lip
        simpa using hn
    refine eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦ ?_
    have hsub0 : (fun x ↦ u t x - u t₀ x) =ᵐ[volume.restrict K] 0 := by
      filter_upwards [ae_restrict_of_ae (hu_zero t ht), ae_restrict_of_ae (hu_zero t₀ ht₀)] with
        x h1 h2
      simp [h1, h2]
    rw [eLpNorm_congr_ae hsub0, eLpNorm_zero]
    exact bot_le
  · -- When `0 < M`, smooth cutoff mollification + Kato cone contraction + Fermat at minimizer
    rcases eq_or_ne γ ⊤ with rfl | hγ_top
    · exact Eventually.of_forall fun _ ↦ le_top
    · set γR : ℝ := γ.toReal
      have hγR_pos : 0 < γR := ENNReal.toReal_pos hγ.ne' hγ_top
      let w₀ : ℝ → ℝ := (Icc (-A) A).indicator u₀
      have hw₀_bd : ∀ᵐ x ∂volume, ‖w₀ x‖ ≤ M := by
        filter_upwards [hu₀_bd] with x hx
        rw [Real.norm_eq_abs]
        by_cases hxA : x ∈ Icc (-A) A
        · simp [w₀, indicator_of_mem hxA, hx]
        · simp [w₀, indicator_of_notMem hxA, hM]
      have hw₀_int : Integrable w₀ volume := by
        have haesm : AEStronglyMeasurable w₀ volume :=
          hu₀_loc.aestronglyMeasurable.indicator measurableSet_Icc
        refine Integrable.mono' ((integrableOn_const (C := M)
          (isCompact_Icc (a := -A) (b := A)).measure_lt_top.ne).integrable_indicator
          measurableSet_Icc) haesm ?_
        filter_upwards [hw₀_bd] with x hx
        by_cases hxA : x ∈ Icc (-A) A
        · rwa [indicator_of_mem hxA]
        · simp [w₀, indicator_of_notMem hxA]
      have hw₀_mem1 : MemLp w₀ (ENNReal.ofReal 1) volume := by
        rw [ENNReal.ofReal_one]
        exact (memLp_one_iff_integrable).mpr hw₀_int
      have hmoll_lim := MeasureTheory.tendsto_integral_norm_rpow_intervalMollify_sub
        hη_top.continuous hη_nn hη_supp hη_one (r := 1) le_rfl hw₀_mem1
      have hmoll_ev : ∀ᶠ δ in 𝓝[>] 0, ∫ x : ℝ, |MeasureTheory.intervalMollify η δ w₀ x - w₀ x| <
          γR / 8 := by
        have h1 := Metric.tendsto_nhds.mp hmoll_lim (γR / 8) (by positivity)
        simp only [Real.rpow_one, Real.norm_eq_abs] at h1
        filter_upwards [h1] with δ hδ
        rw [Real.dist_eq, sub_zero] at hδ
        exact (le_abs_self _).trans_lt hδ
      obtain ⟨δ, hδ_mem, hδ_int⟩ := (hmoll_ev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      have hδ_pos : 0 < δ := hδ_int.1
      let v₀ : ℝ → ℝ := MeasureTheory.intervalMollify η δ w₀
      have hv₀_bd : ∀ x : ℝ, |v₀ x| ≤ M := fun x ↦ by
        have hη_int : Integrable η volume :=
          hη_top.continuous.integrable_of_hasCompactSupport
            (MeasureTheory.rescaledBump1D_one η ▸
              MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
        have hηδ_int : Integrable (MeasureTheory.rescaledBump1D η δ) volume :=
          MeasureTheory.integrable_rescaledBump1D hδ_pos hη_int
        have hdom : ∀ᵐ y ∂volume, ‖MeasureTheory.rescaledBump1D η δ y * w₀ (x - y)‖ ≤
            MeasureTheory.rescaledBump1D η δ y * M := by
          have hmp : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume :=
            Measure.measurePreserving_sub_left volume x
          filter_upwards [hmp.quasiMeasurePreserving.ae hw₀_bd] with y hy
          rw [norm_mul, Real.norm_of_nonneg (MeasureTheory.rescaledBump1D_nonneg hδ_pos.le hη_nn y)]
          exact mul_le_mul_of_nonneg_left hy
            (MeasureTheory.rescaledBump1D_nonneg hδ_pos.le hη_nn y)
        dsimp only [v₀]
        rw [MeasureTheory.intervalMollify_apply]
        simp only [smul_eq_mul, ← Real.norm_eq_abs]
        calc ‖∫ y : ℝ, MeasureTheory.rescaledBump1D η δ y * w₀ (x - y)‖
            ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η δ y * M :=
              norm_integral_le_of_norm_le (hηδ_int.mul_const M) hdom
          _ = M := by
              rw [integral_mul_const, MeasureTheory.integral_rescaledBump1D hδ_pos, hη_one, one_mul]
      have hv₀_lip : ∃ K₁ : ℝ≥0, LipschitzWith K₁ v₀ := by
        let φ := deriv (MeasureTheory.rescaledBump1D η δ)
        have hφ_cont : Continuous φ :=
          (MeasureTheory.contDiff_rescaledBump1D δ hη_top).continuous_deriv (by simp)
        have hφ_cs : HasCompactSupport φ :=
          (MeasureTheory.hasCompactSupport_rescaledBump1D hδ_pos hη_supp).deriv
        have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_cs
        let K₁ : ℝ := M * ∫ y : ℝ, |φ y|
        have hK₁ : 0 ≤ K₁ := mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)
        refine ⟨NNReal.mk K₁ hK₁, lipschitzWith_of_nnNorm_deriv_le (fun x ↦ ?_) (fun x ↦ ?_)⟩
        · have hd : HasDerivAt v₀ ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) x) x := by
            rw [show v₀ = MeasureTheory.rescaledBump1D η δ ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀ from
                MeasureTheory.intervalMollify_def η δ w₀]
            exact (MeasureTheory.hasCompactSupport_rescaledBump1D hδ_pos
              hη_supp).hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
              ((MeasureTheory.contDiff_rescaledBump1D δ hη_top).of_le (by simp))
              hw₀_int.locallyIntegrable x
          exact hd.differentiableAt
        · have hd : HasDerivAt v₀ ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) x) x := by
            rw [show v₀ = MeasureTheory.rescaledBump1D η δ ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀ from
                MeasureTheory.intervalMollify_def η δ w₀]
            exact (MeasureTheory.hasCompactSupport_rescaledBump1D hδ_pos
              hη_supp).hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
              ((MeasureTheory.contDiff_rescaledBump1D δ hη_top).of_le (by simp))
              hw₀_int.locallyIntegrable x
          rw [hd.deriv, ← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnNorm]
          have hconv_eq : (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) x =
              ∫ y : ℝ, φ y * w₀ (x - y) := by
            simp [MeasureTheory.convolution_def]
          rw [hconv_eq, Real.norm_eq_abs]
          have hmp : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume :=
            Measure.measurePreserving_sub_left volume x
          have hw₀_shift : ∀ᵐ y ∂volume, |w₀ (x - y)| ≤ M := by
            filter_upwards [hmp.quasiMeasurePreserving.ae hw₀_bd] with y hy
            simpa [Real.norm_eq_abs] using hy
          have hdom_int : Integrable (fun y : ℝ ↦ |φ y| * M) volume :=
            hφ_int.norm.mul_const M
          have h1 : ‖∫ y : ℝ, φ y * w₀ (x - y)‖ ≤ ∫ y : ℝ, |φ y| * M := by
            refine norm_integral_le_of_norm_le hdom_int ?_
            filter_upwards [hw₀_shift] with y hy
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
          rw [integral_mul_const, mul_comm] at h1
          simpa [Real.norm_eq_abs, K₁] using h1
      obtain ⟨K₁nn, hv₀_lip⟩ := hv₀_lip
      let K₁ : ℝ := K₁nn
      have hK₁ : 0 ≤ K₁ := K₁nn.2
      have hu₀_v₀_int : ∫ x in Ioo (-A) A, |u₀ x - v₀ x| < γR / 8 := by
        have hcongr : ∫ x in Ioo (-A) A, |u₀ x - v₀ x| = ∫ x in Ioo (-A) A, |v₀ x - w₀ x| := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          rw [abs_sub_comm]
          congr 2
          exact (indicator_of_mem (Ioo_subset_Icc_self hx) u₀).symm
        rw [hcongr]
        have hle : ∫ x in Ioo (-A) A, |v₀ x - w₀ x| ≤ ∫ x : ℝ, |v₀ x - w₀ x| := by
          refine setIntegral_le_integral ?_ (Eventually.of_forall fun _ ↦ abs_nonneg _)
          have hconv_cont : Continuous v₀ := by
            rw [show v₀ = MeasureTheory.rescaledBump1D η δ ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀ from
                MeasureTheory.intervalMollify_def η δ w₀]
            exact (MeasureTheory.hasCompactSupport_rescaledBump1D hδ_pos
              hη_supp).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
              (MeasureTheory.contDiff_rescaledBump1D δ hη_top).continuous hw₀_int.locallyIntegrable
          have hv₀_supp : HasCompactSupport v₀ := by
            refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-(A + 1)) (A + 1))
              isCompact_Icc fun x hx ↦ ?_
            by_contra hx_mem
            apply hx
            dsimp only [v₀]
            rw [MeasureTheory.intervalMollify_apply]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
            simp only [Pi.zero_apply]
            by_cases hy : δ < |y|
            · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs hδ_pos hη_supp hy, zero_smul]
            · push Not at hy
              have hy_abs := abs_le.mp hy
              have hxy : x - y ∉ Icc (-A) A := fun hmem ↦ hx_mem
                ⟨by linarith [hmem.1, hy_abs.2, hδ_int.2],
                  by linarith [hmem.2, hy_abs.1, hδ_int.2]⟩
              simp [w₀, indicator_of_notMem hxy]
          have hv₀_int : Integrable v₀ volume :=
            hconv_cont.integrable_of_hasCompactSupport hv₀_supp
          exact (hv₀_int.sub hw₀_int).norm
        exact hle.trans_lt hδ_mem
      -- Step 1: For every `h > 0`, `|vm m h x - v₀ x| ≤ K₁ * R₀ * h` for all `x` and `m`
      let V₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, v₀ s
      have hV₀_lip : LipschitzWith ⟨M, hM⟩ V₀ :=
        lipschitzWith_primitive_of_ae_abs_le hM hv₀_lip.continuous.locallyIntegrable
          (Eventually.of_forall hv₀_bd)
      let vm : ℕ → ℝ → ℝ → ℝ := fun m ↦ laxOleinikCanonicalSol (Fm m) M v₀
      have hvm_step : ∀ m : ℕ, ∀ {h : ℝ}, 0 < h → ∀ x : ℝ,
          |vm m h x - v₀ x| ≤ K₁ * R₀ * h := by
        intro m h hh x
        let Lm := fenchelConj1D (Fm m)
        have hLm_eq : Lm = scalarLegendre (Fm m) :=
          fenchelConj1D_eq_scalarLegendre (hFm_c1 m) (hFm_sc m)
            (tendsto_approxFlux_div_abs_atTop hF1.continuous hFsup hη_top.continuous hη_nn
              hη_supp hη_one (hε_pos m))
        have hLm_c1 : ContDiff ℝ 1 Lm := by
          rw [hLm_eq]
          exact contDiff_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m)
        have hLm_bd := (hC_unif (ε m) ⟨hε_pos m, hε_le1 m⟩).2
        have hLm_0 := (hC_unif (ε m) ⟨hε_pos m, hε_le1 m⟩).1
        let ym := laxOleinikMinArg Lm V₀ h x
        have hym_mem : ym ∈ laxOleinikArgmin Lm V₀ h x :=
          laxOleinikMinArg_mem hLm_c1.continuous hV₀_lip hLm_bd hh x
        have hrad := (laxOleinikArgmin_compact_nonempty hLm_c1.continuous hV₀_lip hLm_bd hh x).2.2
          ym hym_mem
        have hym_dist : |x - ym| ≤ R₀ * h := by
          have h2 : Lm 0 + C_unif ≤ R₀ := by dsimp only [R₀]; linarith [le_max_left C_unif 0]
          exact hrad.trans ((mul_le_mul_of_nonneg_left h2 hh.le).trans_eq (mul_comm _ _))
        -- By Fermat's theorem at `ym`, `deriv Lm ((x - ym) / h) = v₀ ym`
        have hmin_on : IsMinOn (fun z : ℝ ↦ V₀ z + h * Lm ((x - z) / h)) univ ym := by
          intro z _
          exact hym_mem.trans_le (laxOleinikValue_le hV₀_lip hLm_bd hh x z)
        have hd_V₀ : HasDerivAt V₀ (v₀ ym) ym :=
          intervalIntegral.integral_hasDerivAt_right
            (hv₀_lip.continuous.intervalIntegrable 0 ym)
            (hv₀_lip.continuous.stronglyMeasurableAtFilter volume (𝓝 ym))
            hv₀_lip.continuous.continuousAt
        have hd_inner : HasDerivAt (fun z : ℝ ↦ (x - z) / h) (-1 / h) ym := by
          have h1 : HasDerivAt (fun z : ℝ ↦ x - z) (-1) ym := by
            simpa using (hasDerivAt_id ym).const_sub x
          simpa [div_eq_mul_inv] using h1.div_const h
        have hd_L : HasDerivAt (fun z : ℝ ↦ h * Lm ((x - z) / h))
            (h * (deriv Lm ((x - ym) / h) * (-1 / h))) ym :=
          ((hLm_c1.differentiable one_ne_zero _).hasDerivAt.comp ym hd_inner).const_mul h
        have hd_sum := hd_V₀.add hd_L
        have hz : v₀ ym + h * (deriv Lm ((x - ym) / h) * (-1 / h)) = 0 :=
          hd_sum.deriv ▸ IsLocalMin.deriv_eq_zero (hmin_on.isLocalMin univ_mem)
        have hfermat : deriv Lm ((x - ym) / h) = v₀ ym := by
          have hhne : h ≠ 0 := hh.ne'
          field_simp at hz
          linarith
        have hvm_eq : vm m h x = v₀ ym := by
          dsimp only [vm]
          rw [laxOleinikCanonicalSol_eq_laxOleinikSol_of_superlinear (hFm_cd m) (hFm_sc m)
            (hFm_Top m) (hFm_Bot m) hM hv₀_lip.continuous.locallyIntegrable
            (Eventually.of_forall hv₀_bd) hh x, ← hLm_eq, laxOleinikSol_apply]
          exact hfermat
        rw [hvm_eq]
        have hlip := hv₀_lip.dist_le_mul ym x
        rw [Real.dist_eq, Real.dist_eq] at hlip
        change |v₀ ym - v₀ x| ≤ K₁ * |ym - x| at hlip
        rw [abs_sub_comm ym x] at hlip
        exact hlip.trans (by nlinarith)
      -- Step 2: Uniform `L^1(Ioo (-R) R)` equicontinuity for `um m`
      let um : ℕ → ℝ → ℝ → ℝ := fun m ↦ laxOleinikCanonicalSol (Fm m) M u₀
      have hum_equi : ∀ᶠ m in atTop, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ T_max →
          0 ≤ t₂ → t₂ ≤ T_max → |t₁ - t₂| ≤ 1 →
          ∫ x in Ioo (-R) R, |um m t₁ x - um m t₂ x| ≤
            γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t₁ - t₂| := by
        filter_upwards [hFm'_ev] with m hm_speed t₁ t₂ ht₁0 ht₁T ht₂0 ht₂T ht_diff
        rcases le_total t₂ t₁ with h21 | h12
        · have heq : t₁ = t₂ + (t₁ - t₂) := by ring
          rw [abs_of_nonneg (sub_nonneg.mpr h21)]
          conv_lhs => arg 2; ext x; rw [heq]
          exact laxOleinikCanonicalSol_l1_step (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd
            hv₀_lip.continuous hv₀_bd hR_pos hV_pos hK₁ hR₀_pos hγR_pos rfl hm_speed
            hu₀_v₀_int (hvm_step m) ht₂0 ht₂T (sub_nonneg.mpr h21)
            (by rw [abs_of_nonneg (sub_nonneg.mpr h21)] at ht_diff; exact ht_diff)
        · have heq : t₂ = t₁ + (t₂ - t₁) := by ring
          rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
          have hsym : ∫ x in Ioo (-R) R, |um m t₁ x - um m t₂ x| =
              ∫ x in Ioo (-R) R, |um m (t₁ + (t₂ - t₁)) x - um m t₁ x| := by
            refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
            rw [← heq, abs_sub_comm]
          rw [hsym]
          exact laxOleinikCanonicalSol_l1_step (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd
            hv₀_lip.continuous hv₀_bd hR_pos hV_pos hK₁ hR₀_pos hγR_pos rfl hm_speed
            hu₀_v₀_int (hvm_step m) ht₁0 ht₁T (sub_nonneg.mpr h12)
            (by rwa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)] at ht_diff)
      -- Step 3: Pass `m → ∞` and deduce continuity at `t₀`
      have hu_aem_slice : ∀ t ≥ 0, AEStronglyMeasurable (u t) volume := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simpa [u] using hu₀_loc.aestronglyMeasurable
        · have hcongr : u t = fun x ↦ deriv (hopfLaxEvo (fenchelConj1D F) U₀ t) x :=
            funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht_pos (not_lt.mpr h)
          rw [hcongr]
          exact (measurable_deriv _).aestronglyMeasurable
      have hu_ae_slice_bd : ∀ t ≥ 0, ∀ᵐ x ∂volume, |u t x| ≤ M := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simpa [u] using hu₀_bd
        · have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
            lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
          have hL_bddB : BddBelow (range (fenchelConj1D F)) :=
            ⟨-F 0, forall_mem_range.2 fun w ↦ by
              have h := mul_sub_le_fenchelConj1D hF1.continuous hFsup 0 w
              rw [zero_mul, zero_sub] at h
              exact h⟩
          have hUt_lip : LipschitzWith ⟨M, hM⟩ (hopfLaxEvo (fenchelConj1D F) U₀ t) :=
            lipschitzWith_hopfLaxEvo hU₀ hL_bddB ht_pos.le
          refine Eventually.of_forall fun x ↦ ?_
          dsimp only [u]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd ht_pos (not_lt.mpr h)]
          have hn := norm_deriv_le_of_lipschitz (x₀ := x) hUt_lip
          rwa [Real.norm_eq_abs] at hn
      have hu_equi : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ T_max → 0 ≤ t₂ → t₂ ≤ T_max → |t₁ - t₂| ≤ 1 →
          ∫ x in Ioo (-R) R, |u t₁ x - u t₂ x| ≤
            γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t₁ - t₂| := by
        intro t₁ t₂ ht₁0 ht₁T ht₂0 ht₂T ht_diff
        have hlim₁ := tendsto_integral_laxOleinikCanonicalSol_approxFlux hF1 hFconv hFsup hη_top
          hη_nn hη_supp hη_one hη_even hM hu₀_loc hu₀_bd (isCompact_Icc (a := -R) (b := R)) ht₁0
        have hlim₂ := tendsto_integral_laxOleinikCanonicalSol_approxFlux hF1 hFconv hFsup hη_top
          hη_nn hη_supp hη_one hη_even hM hu₀_loc hu₀_bd (isCompact_Icc (a := -R) (b := R)) ht₂0
        have hlim_sum : Tendsto (fun m : ℕ ↦
            (∫ x in Icc (-R) R, |um m t₁ x - u t₁ x|) +
              (∫ x in Icc (-R) R, |um m t₂ x - u t₂ x|)) atTop (𝓝 (0 + 0)) :=
          hlim₁.add hlim₂
        rw [add_zero] at hlim_sum
        have hupper_lim : Tendsto (fun m : ℕ ↦
            (∫ x in Icc (-R) R, |um m t₁ x - u t₁ x|) +
              (γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t₁ - t₂|) +
              (∫ x in Icc (-R) R, |um m t₂ x - u t₂ x|))
            atTop (𝓝 (γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t₁ - t₂|)) := by
          have heq : (fun m : ℕ ↦
              (∫ x in Icc (-R) R, |um m t₁ x - u t₁ x|) +
                (γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t₁ - t₂|) +
                (∫ x in Icc (-R) R, |um m t₂ x - u t₂ x|)) =
              fun m : ℕ ↦
                ((∫ x in Icc (-R) R, |um m t₁ x - u t₁ x|) +
                  (∫ x in Icc (-R) R, |um m t₂ x - u t₂ x|)) +
                  (γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t₁ - t₂|) :=
            funext fun m ↦ by ring
          rw [heq]
          simpa using hlim_sum.add tendsto_const_nhds
        refine ge_of_tendsto hupper_lim ?_
        filter_upwards [hum_equi] with m hm
        have hm' := hm t₁ t₂ ht₁0 ht₁T ht₂0 ht₂T ht_diff
        have hi_u12 : IntegrableOn (fun x ↦ |u t₁ x - u t₂ x|) (Ioo (-R) R) volume := by
          refine Integrable.mono' ((integrableOn_const (C := 2 * M)
            (isCompact_Icc.measure_lt_top.ne)).mono_set Ioo_subset_Icc_self)
            (((hu_aem_slice t₁ ht₁0).sub (hu_aem_slice t₂ ht₂0)).norm.mono_measure
              Measure.restrict_le_self) ?_
          filter_upwards [ae_restrict_of_ae (hu_ae_slice_bd t₁ ht₁0),
            ae_restrict_of_ae (hu_ae_slice_bd t₂ ht₂0)] with x h1 h2
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith)
        have hum_ae_slice_bd : ∀ t ≥ 0, ∀ᵐ x ∂volume, |um m t x| ≤ M := fun t ht ↦ by
          rcases eq_or_lt_of_le ht with rfl | ht_pos
          · filter_upwards [hu₀_bd] with x hx
            simpa [um, laxOleinikCanonicalSol_of_nonpos] using hx
          · exact Eventually.of_forall fun x ↦
              abs_laxOleinikCanonicalSol_le (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd ht_pos x
        have hi_d1 : IntegrableOn (fun x ↦ |um m t₁ x - u t₁ x|) (Icc (-R) R) volume := by
          refine Integrable.mono' (integrableOn_const (C := 2 * M) isCompact_Icc.measure_lt_top.ne)
            ((((isKruzkovEntropySolution1D_laxOleinik (hFm_cd m) (hFm_sc m) hM hu₀_loc
              hu₀_bd).locallyIntegrable ht₁0).aestronglyMeasurable.sub
              (hu_aem_slice t₁ ht₁0)).norm.mono_measure Measure.restrict_le_self) ?_
          filter_upwards [ae_restrict_of_ae (hu_ae_slice_bd t₁ ht₁0),
            ae_restrict_of_ae (hum_ae_slice_bd t₁ ht₁0)] with x h1 h2
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith)
        have hi_d2 : IntegrableOn (fun x ↦ |um m t₂ x - u t₂ x|) (Icc (-R) R) volume := by
          refine Integrable.mono' (integrableOn_const (C := 2 * M) isCompact_Icc.measure_lt_top.ne)
            ((((isKruzkovEntropySolution1D_laxOleinik (hFm_cd m) (hFm_sc m) hM hu₀_loc
              hu₀_bd).locallyIntegrable ht₂0).aestronglyMeasurable.sub
              (hu_aem_slice t₂ ht₂0)).norm.mono_measure Measure.restrict_le_self) ?_
          filter_upwards [ae_restrict_of_ae (hu_ae_slice_bd t₂ ht₂0),
            ae_restrict_of_ae (hum_ae_slice_bd t₂ ht₂0)] with x h1 h2
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith)
        have hi_um12 := integrableOn_abs_sub_Ioo
          ((isKruzkovEntropySolution1D_laxOleinik (hFm_cd m) (hFm_sc m) hM
            hu₀_loc hu₀_bd).locallyIntegrable ht₁0)
          ((isKruzkovEntropySolution1D_laxOleinik (hFm_cd m) (hFm_sc m) hM
            hu₀_loc hu₀_bd).locallyIntegrable ht₂0) (-R) R
        have htri : ∀ x : ℝ, |u t₁ x - u t₂ x| ≤
            |um m t₁ x - u t₁ x| + |um m t₁ x - um m t₂ x| + |um m t₂ x - u t₂ x| := fun x ↦ by
          have h1 := abs_sub_le (u t₁ x) (um m t₁ x) (u t₂ x)
          have h2 := abs_sub_le (um m t₁ x) (um m t₂ x) (u t₂ x)
          rw [abs_sub_comm (u t₁ x) (um m t₁ x)] at h1
          linarith
        have hi_d1_Ioo : IntegrableOn (fun x ↦ |um m t₁ x - u t₁ x|) (Ioo (-R) R) volume :=
          hi_d1.mono_set Ioo_subset_Icc_self
        have hi_d2_Ioo : IntegrableOn (fun x ↦ |um m t₂ x - u t₂ x|) (Ioo (-R) R) volume :=
          hi_d2.mono_set Ioo_subset_Icc_self
        have hint_sum : ∫ x in Ioo (-R) R, |u t₁ x - u t₂ x| ≤
            (∫ x in Ioo (-R) R, |um m t₁ x - u t₁ x|) +
              (∫ x in Ioo (-R) R, |um m t₁ x - um m t₂ x|) +
              (∫ x in Ioo (-R) R, |um m t₂ x - u t₂ x|) := by
          have hmono := setIntegral_mono_on hi_u12 ((hi_d1_Ioo.add hi_um12).add hi_d2_Ioo)
            measurableSet_Ioo (fun x _ ↦ htri x)
          have h123 : ∫ x in Ioo (-R) R,
              (|um m t₁ x - u t₁ x| + |um m t₁ x - um m t₂ x| + |um m t₂ x - u t₂ x|) =
              (∫ x in Ioo (-R) R, |um m t₁ x - u t₁ x|) +
                (∫ x in Ioo (-R) R, |um m t₁ x - um m t₂ x|) +
                (∫ x in Ioo (-R) R, |um m t₂ x - u t₂ x|) := by
            have hum' : IntegrableOn (fun x ↦ |um m t₁ x - um m t₂ x|) (Ioo (-R) R) volume :=
              hi_um12
            exact (integral_add (hi_d1_Ioo.add hum') hi_d2_Ioo).trans
              (congrArg (· + _) (integral_add hi_d1_Ioo hum'))
          exact hmono.trans_eq h123
        have hsub1 := setIntegral_mono_set hi_d1 (Eventually.of_forall fun _ ↦ abs_nonneg _)
          Ioo_subset_Icc_self.eventuallySubset
        have hsub2 := setIntegral_mono_set hi_d2 (Eventually.of_forall fun _ ↦ abs_nonneg _)
          Ioo_subset_Icc_self.eventuallySubset
        linarith
      let slopeC : ℝ := 2 * (R + V * T_max) * K₁ * R₀ + 1
      have hslopeC_pos : 0 < slopeC := by positivity
      let δ_t : ℝ := min 1 (γR / (4 * slopeC))
      have hδ_t_pos : 0 < δ_t := lt_min zero_lt_one (by positivity)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ_t, hδ_t_pos, fun t ht_dist ht_mem ↦ ?_⟩
      have ht_nonneg : 0 ≤ t := ht_mem
      have ht_abs : |t - t₀| < δ_t := by rwa [Real.dist_eq] at ht_dist
      have ht_le_1 : |t - t₀| ≤ 1 := (ht_abs.trans_le (min_le_left _ _)).le
      have ht_le_T : t ≤ T_max := by
        have h1 : t - t₀ ≤ 1 := (abs_le.mp ht_le_1).2
        dsimp only [T_max]
        linarith
      have ht₀_le_T : t₀ ≤ T_max := by dsimp only [T_max]; linarith
      have hint_Ioo : ∫ x in Ioo (-R) R, |u t x - u t₀ x| ≤
          γR / 4 + 2 * (R + V * T_max) * K₁ * R₀ * |t - t₀| :=
        hu_equi t t₀ ht_nonneg ht_le_T ht₀ ht₀_le_T ht_le_1
      have hsecond_lt : 2 * (R + V * T_max) * K₁ * R₀ * |t - t₀| < γR / 4 := by
        have h1 : |t - t₀| < γR / (4 * slopeC) := ht_abs.trans_le (min_le_right _ _)
        have h2 : slopeC * |t - t₀| < γR / 4 := by
          rw [lt_div_iff₀ (by positivity)] at h1
          linarith
        have h3 : 2 * (R + V * T_max) * K₁ * R₀ ≤ slopeC := by
          dsimp only [slopeC]; linarith
        nlinarith [abs_nonneg (t - t₀)]
      have hint_lt_half : ∫ x in Ioo (-R) R, |u t x - u t₀ x| < γR / 2 := by linarith
      have hint_lt : ∫ x in Ioo (-R) R, |u t x - u t₀ x| < γR := by linarith
      have hi_K : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume := by
        refine Integrable.mono' (integrableOn_const (C := 2 * M) hK.measure_lt_top.ne)
          (((hu_aem_slice t ht_nonneg).sub (hu_aem_slice t₀ ht₀)).mono_measure
            Measure.restrict_le_self) ?_
        filter_upwards [ae_restrict_of_ae (hu_ae_slice_bd t ht_nonneg),
          ae_restrict_of_ae (hu_ae_slice_bd t₀ ht₀)] with x h1 h2
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith)
      have hi_Ioo : IntegrableOn (fun x ↦ |u t x - u t₀ x|) (Ioo (-R) R) volume := by
        refine Integrable.mono' ((integrableOn_const (C := 2 * M)
          (isCompact_Icc.measure_lt_top.ne)).mono_set Ioo_subset_Icc_self)
          (((hu_aem_slice t ht_nonneg).sub (hu_aem_slice t₀ ht₀)).norm.mono_measure
            Measure.restrict_le_self) ?_
        filter_upwards [ae_restrict_of_ae (hu_ae_slice_bd t ht_nonneg),
          ae_restrict_of_ae (hu_ae_slice_bd t₀ ht₀)] with x h1 h2
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith)
      have hel_eq : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) =
          ENNReal.ofReal (∫ x in K, |u t x - u t₀ x|) := by
        have h1 : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) =
            ∫⁻ x in K, ‖u t x - u t₀ x‖ₑ :=
          eLpNorm_one_eq_lintegral_eNorm hi_K.aestronglyMeasurable
        have h2 : ENNReal.ofReal (∫ x in K, ‖u t x - u t₀ x‖) =
            ∫⁻ x in K, ‖u t x - u t₀ x‖ₑ := ofReal_integral_norm_eq_lintegral_eNorm hi_K
        rw [h1, ← h2]
        simp only [Real.norm_eq_abs]
      have hmono_set : ∫ x in K, |u t x - u t₀ x| ≤ ∫ x in Ioo (-R) R, |u t x - u t₀ x| :=
        setIntegral_mono_set hi_Ioo (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hK_sub_Ioo.eventuallySubset
      rw [hel_eq]
      exact ((ENNReal.ofReal_lt_ofReal_iff hγR_pos).mpr (hmono_set.trans_lt hint_lt)).le.trans_eq
        (ENNReal.ofReal_toReal hγ_top)


end TraceContinuity

end TauCeti.PDE
