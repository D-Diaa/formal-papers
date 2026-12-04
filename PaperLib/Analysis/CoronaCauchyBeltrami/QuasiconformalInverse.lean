module

public import PaperLib.Analysis.CoronaCauchyBeltrami.QuasiconformalLusin

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Analytic Quasiconformality of Inverses (ACL, $W^{1,2}_{\mathrm{loc}}$, and Beltrami Inversion)

This module completes the pure-proof under standard Lean axioms of Ahlfors's inverse
quasiconformality theorem
(`Complex.ahlfors_inverse_quasiconformal_proof`), building on the Wirtinger inverse calculus and
Lusin `(N)` theorem in `PaperLib.Analysis.CoronaCauchyBeltrami.QuasiconformalLusin`:

1. **One-dimensional AC open-set image bound**: for an absolutely continuous real function `ψ` on
   `[c, d]` and any open `W ⊆ (c, d)`, `volume (ψ '' W) ≤ ∫⁻ t in W, ‖deriv ψ t‖ₑ`.
2. **Rotation invariance**: precomposition with `z ↦ I * z` and postcomposition with `w ↦ -I * w`
   preserve analytic `K`-quasiconformality and gradient energy.
3. **Vertical and horizontal separation inequalities**: if `g = f⁻¹` maps a horizontal strip
   `(α, β) × (y, y + h)` across a vertical (or horizontal) slab of width `x₂ - x₁`, then
   `h * (x₂ - x₁) ≤ ∫_{g((α, β) × (y, y + h))} ‖Df‖`.
4. **ACL of the inverse `g`**: combining the separation inequalities, Cauchy–Schwarz, the
   dilatation area-energy bound `∫_{g(U')} ‖Df‖² ≤ K · volume U'`, and Lebesgue differentiation of
   the monotone rectangle-area function proves `IsACLOn Ω' g`.
5. **Inverse `W^{1,2}_{\mathrm{loc}}` and Beltrami bound**: Lusin's condition `(N)` for `f` plus
   change of variables (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`) gives
   `∫_C ‖Dg‖² ≤ K · volume (g '' C) < ∞` on every compact `C ⊆ Ω'`, completing
   `IsQuasiconformalHomeomorphOn K g Ω' Ω`.

## Main declarations

- `Complex.isACLOn_inverse_of_isQuasiconformalHomeomorphOn`
- `Complex.ahlfors_inverse_quasiconformal_proof`
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

/-! ### 1. One-Dimensional AC Open-Set Image Measure Bound -/

section OneDimACImage

private lemma volume_image_Ioo_le_lintegral_deriv {ψ : ℝ → ℝ} {c d u v : ℝ} (hcd : c ≤ d)
    (hψ : AbsolutelyContinuousOnInterval ψ c d) (hu : c ≤ u) (huv : u ≤ v) (hv : v ≤ d) :
    volume (ψ '' Ioo u v) ≤ ∫⁻ t in Ioo u v, ‖deriv ψ t‖ₑ := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have hsub_uv : uIcc u v ⊆ uIcc c d := by
    rw [uIcc_of_le huv, uIcc_of_le hcd]
    exact Icc_subset_Icc hu hv
  have hcont : ContinuousOn ψ (Icc u v) := by
    simpa only [uIcc_of_le huv] using (hψ.mono hsub_uv).continuousOn
  obtain ⟨s₁, hs₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv) hcont
  obtain ⟨s₂, hs₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hcont
  have himg_sub : ψ '' Ioo u v ⊆ Icc (ψ s₁) (ψ s₂) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hmin (Ioo_subset_Icc_self ht), hmax (Ioo_subset_Icc_self ht)⟩
  have hle_val : ψ s₁ ≤ ψ s₂ := hmax hs₁
  have hsub12 : uIcc s₁ s₂ ⊆ uIcc c d := by
    refine (uIcc_subset_uIcc ?_ ?_).trans hsub_uv
    · rwa [uIcc_of_le huv]
    · rwa [uIcc_of_le huv]
  have hftc : ∫ t in s₁..s₂, deriv ψ t = ψ s₂ - ψ s₁ :=
    (hψ.mono hsub12).integral_deriv_eq_sub
  have hint : IntervalIntegrable (deriv ψ) volume s₁ s₂ :=
    (hψ.mono hsub12).intervalIntegrable_deriv
  have hbound : ENNReal.ofReal (ψ s₂ - ψ s₁) ≤ ∫⁻ t in Icc u v, ‖deriv ψ t‖ₑ := by
    rcases le_total s₁ s₂ with h12 | h21
    · have hnorm : ψ s₂ - ψ s₁ ≤ ∫ t in Ioc s₁ s₂, ‖deriv ψ t‖ := by
        calc ψ s₂ - ψ s₁ = ‖ψ s₂ - ψ s₁‖ := (Real.norm_of_nonneg (sub_nonneg.mpr hle_val)).symm
          _ = ‖∫ t in s₁..s₂, deriv ψ t‖ := by rw [hftc]
          _ = ‖∫ t in Ioc s₁ s₂, deriv ψ t‖ := by rw [intervalIntegral.integral_of_le h12]
          _ ≤ ∫ t in Ioc s₁ s₂, ‖deriv ψ t‖ := norm_integral_le_integral_norm _
      calc ENNReal.ofReal (ψ s₂ - ψ s₁)
          ≤ ENNReal.ofReal (∫ t in Ioc s₁ s₂, ‖deriv ψ t‖) := ENNReal.ofReal_le_ofReal hnorm
        _ = ∫⁻ t in Ioc s₁ s₂, ‖deriv ψ t‖ₑ :=
              ofReal_integral_norm_eq_lintegral_eNorm hint.1
        _ ≤ ∫⁻ t in Icc u v, ‖deriv ψ t‖ₑ :=
              lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs₁.1 hs₂.2))
    · have hnorm : ψ s₂ - ψ s₁ ≤ ∫ t in Ioc s₂ s₁, ‖deriv ψ t‖ := by
        calc ψ s₂ - ψ s₁ = ‖ψ s₂ - ψ s₁‖ := (Real.norm_of_nonneg (sub_nonneg.mpr hle_val)).symm
          _ = ‖∫ t in s₁..s₂, deriv ψ t‖ := by rw [hftc]
          _ = ‖-(∫ t in s₂..s₁, deriv ψ t)‖ := by rw [intervalIntegral.integral_symm]
          _ = ‖∫ t in Ioc s₂ s₁, deriv ψ t‖ := by
                rw [norm_neg, intervalIntegral.integral_of_le h21]
          _ ≤ ∫ t in Ioc s₂ s₁, ‖deriv ψ t‖ := norm_integral_le_integral_norm _
      calc ENNReal.ofReal (ψ s₂ - ψ s₁)
          ≤ ENNReal.ofReal (∫ t in Ioc s₂ s₁, ‖deriv ψ t‖) := ENNReal.ofReal_le_ofReal hnorm
        _ = ∫⁻ t in Ioc s₂ s₁, ‖deriv ψ t‖ₑ :=
              ofReal_integral_norm_eq_lintegral_eNorm hint.2
        _ ≤ ∫⁻ t in Icc u v, ‖deriv ψ t‖ₑ :=
              lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs₂.1 hs₁.2))
  calc volume (ψ '' Ioo u v)
      ≤ volume (Icc (ψ s₁) (ψ s₂)) := measure_mono himg_sub
    _ = ENNReal.ofReal (ψ s₂ - ψ s₁) := Real.volume_Icc
    _ ≤ ∫⁻ t in Icc u v, ‖deriv ψ t‖ₑ := hbound
    _ = ∫⁻ t in Ioo u v, ‖deriv ψ t‖ₑ := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma volume_image_isOpen_le_lintegral_deriv {ψ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hψ : AbsolutelyContinuousOnInterval ψ c d) {W : Set ℝ} (hW : IsOpen W)
    (hWsub : W ⊆ Ioo c d) :
    volume (ψ '' W) ≤ ∫⁻ t in W, ‖deriv ψ t‖ₑ := by
  let 𝒞 : Set (Set ℝ) := (fun x ↦ connectedComponentIn W x) '' W
  have hC_props : ∀ C ∈ 𝒞, IsOpen C ∧ C ⊆ W ∧ C = Ioo (sInf C) (sSup C) ∧
      c ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ d := by
    rintro C ⟨x, hxW, rfl⟩
    have hopen : IsOpen (connectedComponentIn W x) := hW.connectedComponentIn
    have hsub : connectedComponentIn W x ⊆ W := connectedComponentIn_subset W x
    have hconn : IsConnected (connectedComponentIn W x) :=
      isConnected_connectedComponentIn_iff.mpr hxW
    have hbb : BddBelow (connectedComponentIn W x) :=
      ⟨c, fun t ht ↦ (hWsub (hsub ht)).1.le⟩
    have hba : BddAbove (connectedComponentIn W x) :=
      ⟨d, fun t ht ↦ (hWsub (hsub ht)).2.le⟩
    have heq : connectedComponentIn W x = Ioo (sInf (connectedComponentIn W x))
        (sSup (connectedComponentIn W x)) := by
      refine Subset.antisymm (fun t ht ↦ ?_) (hconn.Ioo_csInf_csSup_subset hbb hba)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
      have hm : t - ε / 2 ∈ connectedComponentIn W x := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : t - ε / 2 - t = -(ε / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have hp : t + ε / 2 ∈ connectedComponentIn W x := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : t + ε / 2 - t = ε / 2 := by ring
        rw [hsub, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      exact ⟨lt_of_le_of_lt (csInf_le hbb hm) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hba hp)⟩
    have hx_mem : x ∈ Ioo (sInf (connectedComponentIn W x)) (sSup (connectedComponentIn W x)) :=
      heq ▸ mem_connectedComponentIn hxW
    exact ⟨hopen, hsub, heq,
      le_csInf hconn.nonempty fun t ht ↦ (hWsub (hsub ht)).1.le,
      hx_mem.1.trans hx_mem.2,
      csSup_le hconn.nonempty fun t ht ↦ (hWsub (hsub ht)).2.le⟩
  have hdisj : 𝒞.PairwiseDisjoint id := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro y hy₁ hy₂
    exact hne ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)
  have hC_count : 𝒞.Countable := by
    have hrat : ∀ C : 𝒞, ∃ q : ℚ, (q : ℝ) ∈ C.1 := fun C ↦ by
      obtain ⟨_, _, heq, _, hlt, _⟩ := hC_props C.1 C.2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, heq ▸ ⟨hq1, hq2⟩⟩
    choose q hq using hrat
    have hinj : Function.Injective q := fun C₁ C₂ hqeq ↦ by
      by_contra hne
      have hne1 : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
      exact disjoint_left.mp (hdisj C₁.2 C₂.2 hne1) (hq C₁) (hqeq ▸ hq C₂)
    exact hinj.countable
  have hW_eq : ⋃ C ∈ 𝒞, C = W := by
    ext t
    simp only [mem_iUnion, exists_prop]
    refine ⟨?_, fun ht ↦ ⟨connectedComponentIn W t, ⟨t, ht, rfl⟩, mem_connectedComponentIn ht⟩⟩
    rintro ⟨C, hC, htC⟩
    exact (hC_props C hC).2.1 htC
  calc volume (ψ '' W)
      = volume (⋃ C ∈ 𝒞, ψ '' C) := by rw [← image_iUnion₂, hW_eq]
    _ ≤ ∑' C : 𝒞, volume (ψ '' C.1) := measure_biUnion_le volume hC_count (fun C ↦ ψ '' C)
    _ ≤ ∑' C : 𝒞, ∫⁻ t in C.1, ‖deriv ψ t‖ₑ := by
          refine tsum_le_tsum fun C ↦ ?_
          obtain ⟨_, _, heq, hc, hlt, hd⟩ := hC_props C.1 C.2
          rw [heq]
          exact volume_image_Ioo_le_lintegral_deriv hcd hψ hc hlt.le hd
    _ = ∫⁻ t in ⋃ C ∈ 𝒞, C, ‖deriv ψ t‖ₑ :=
          (lintegral_biUnion hC_count (fun C hC ↦ (hC_props C hC).1.measurableSet) hdisj _).symm
    _ = ∫⁻ t in W, ‖deriv ψ t‖ₑ := by rw [hW_eq]

end OneDimACImage

/-! ### 2. Homeomorphism Helpers and Rotation Invariance -/

section HomeomorphAndRotation

private lemma homeomorph_symm_eq_inv {Ω Ω' : Set ℂ} {f g : ℂ → ℂ} (e : Ω ≃ₜ Ω')
    (he : ∀ z : Ω, (e z : ℂ) = f z.1) (hleft : LeftInvOn g f Ω) :
    ∀ w : Ω', (e.symm w : ℂ) = g w.1 := fun w ↦ by
  have hfe : f (e.symm w : ℂ) = w.1 := by
    simpa only [Homeomorph.apply_symm_apply] using (he (e.symm w)).symm
  rw [← hfe, hleft (e.symm w).2]

private lemma continuousOn_of_homeomorph_inv {Ω Ω' : Set ℂ} {f g : ℂ → ℂ} (e : Ω ≃ₜ Ω')
    (he : ∀ z : Ω, (e z : ℂ) = f z.1) (hleft : LeftInvOn g f Ω) :
    ContinuousOn g Ω' := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Ω'.domRestrict g = (Subtype.val : Ω → ℂ) ∘ e.symm := by
    ext w
    exact (homeomorph_symm_eq_inv e he hleft w).symm
  rw [heq]
  exact continuous_subtype_val.comp e.symm.continuous

private lemma isOpen_image_of_homeomorph_inv {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) {f g : ℂ → ℂ}
    (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1) (hleft : LeftInvOn g f Ω)
    {U' : Set ℂ} (hU' : IsOpen U') (hU'Ω' : U' ⊆ Ω') :
    IsOpen (g '' U') := by
  have hsymm := homeomorph_symm_eq_inv e he hleft
  have hpre : IsOpen ((Subtype.val : Ω' → ℂ) ⁻¹' U') := hU'.preimage continuous_subtype_val
  have himg : g '' U' = (Subtype.val : Ω → ℂ) '' (e.symm '' ((Subtype.val : Ω' → ℂ) ⁻¹' U')) := by
    ext z
    constructor
    · rintro ⟨w, hwU', rfl⟩
      exact ⟨e.symm ⟨w, hU'Ω' hwU'⟩, ⟨⟨w, hU'Ω' hwU'⟩, hwU', rfl⟩, hsymm ⟨w, hU'Ω' hwU'⟩⟩
    · rintro ⟨z', ⟨w, hwU', rfl⟩, rfl⟩
      exact ⟨w.1, hwU', (hsymm w).symm⟩
  rw [himg]
  exact hΩ.isOpenMap_subtype_val _ (e.symm.isOpenMap _ hpre)

private lemma mul_I_neg_I (w : ℂ) : I * (-I * w) = w := by
  calc I * (-I * w) = -(I * I) * w := by ring
    _ = w := by simp

private lemma neg_I_mul_I (w : ℂ) : -I * (I * w) = w := by
  calc -I * (I * w) = -(I * I) * w := by ring
    _ = w := by simp

private def mulILinearIsometryEquiv : ℂ ≃ₗᵢ[ℝ] ℂ :=
  { toLinearEquiv :=
      { toFun := fun z ↦ I * z
        invFun := fun z ↦ -I * z
        map_add' := fun z w ↦ mul_add I z w
        map_smul' := fun r z ↦ by
          simp only [RingHom.id_apply, Complex.real_smul]
          ring
        left_inv := neg_I_mul_I
        right_inv := mul_I_neg_I }
    norm_map' := fun z ↦ by simp }

private lemma measurePreserving_mul_I : MeasurePreserving (fun z : ℂ ↦ I * z) volume volume :=
  mulILinearIsometryEquiv.measurePreserving

private lemma measurePreserving_neg_Icc (a b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Icc a b))
      (volume.restrict (Icc (-b) (-a))) := by
  have himg : (fun x : ℝ ↦ -x) '' Icc a b = Icc (-b) (-a) := by
    ext u
    simp only [mem_image, mem_Icc]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨by linarith, by linarith⟩,
      fun hu ↦ ⟨-u, ⟨by linarith, by linarith⟩, neg_neg u⟩⟩
  rw [← himg]
  exact (Measure.measurePreserving_neg volume).restrict_image_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Icc a b)

private lemma norm_fderiv_comp_mul_I (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ (fun w : ℂ ↦ f (I * w)) z‖ = ‖fderiv ℝ f (I * z)‖ := by
  let L₁ : ℂ →L[ℝ] ℂ := mulILinearIsometryEquiv.toContinuousLinearMap
  have hL₁ : ∀ w : ℂ, L₁ w = I * w := fun _ ↦ rfl
  let L₂ : ℂ →L[ℝ] ℂ := mulILinearIsometryEquiv.symm.toContinuousLinearMap
  have hL₂ : ∀ w : ℂ, L₂ w = -I * w := fun _ ↦ rfl
  by_cases hdiff : DifferentiableAt ℝ f (I * z)
  · have hfd : fderiv ℝ (fun w : ℂ ↦ f (I * w)) z = (fderiv ℝ f (I * z)).comp L₁ := by
      have h : HasFDerivAt (f ∘ L₁) ((fderiv ℝ f (I * z)).comp L₁) z := by
        rw [← hL₁ z]
        exact hdiff.hasFDerivAt.comp z L₁.hasFDerivAt
      have hfun : (fun w : ℂ ↦ f (I * w)) = f ∘ L₁ :=
        funext fun w ↦ by rw [Function.comp_apply, hL₁]
      rw [hfun]
      exact h.fderiv
    rw [hfd]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hL₁]
      calc ‖fderiv ℝ f (I * z) (I * v)‖
          ≤ ‖fderiv ℝ f (I * z)‖ * ‖I * v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (I * z)‖ * ‖v‖ := by rw [norm_mul, norm_I, one_mul]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : fderiv ℝ f (I * z) v = ((fderiv ℝ f (I * z)).comp L₁) (-I * v) := by
        rw [ContinuousLinearMap.comp_apply, hL₁, mul_I_neg_I]
      rw [hv]
      calc ‖((fderiv ℝ f (I * z)).comp L₁) (-I * v)‖
          ≤ ‖(fderiv ℝ f (I * z)).comp L₁‖ * ‖-I * v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖(fderiv ℝ f (I * z)).comp L₁‖ * ‖v‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  · have hnd : ¬ DifferentiableAt ℝ (fun w : ℂ ↦ f (I * w)) z := by
      intro hd
      have hz' : L₂ (I * z) = z := neg_I_mul_I z
      have hcomp := (hz' ▸ hd).comp (I * z) L₂.differentiableAt
      have heq : (fun w : ℂ ↦ f (I * w)) ∘ L₂ = f := funext fun w ↦ by
        rw [Function.comp_apply, hL₂, mul_I_neg_I]
      rw [heq] at hcomp
      exact hdiff hcomp
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdiff]

private lemma norm_fderiv_neg_I_mul_comp (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ (fun w : ℂ ↦ -I * f w) z‖ = ‖fderiv ℝ f z‖ := by
  let L₁ : ℂ →L[ℝ] ℂ := mulILinearIsometryEquiv.toContinuousLinearMap
  have hL₁ : ∀ w : ℂ, L₁ w = I * w := fun _ ↦ rfl
  let L₂ : ℂ →L[ℝ] ℂ := mulILinearIsometryEquiv.symm.toContinuousLinearMap
  have hL₂ : ∀ w : ℂ, L₂ w = -I * w := fun _ ↦ rfl
  by_cases hdiff : DifferentiableAt ℝ f z
  · have hfd : fderiv ℝ (fun w : ℂ ↦ -I * f w) z = L₂.comp (fderiv ℝ f z) := by
      have hfun : (fun w : ℂ ↦ -I * f w) = L₂ ∘ f := funext fun w ↦ by rw [Function.comp_apply, hL₂]
      rw [hfun]
      exact (L₂.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    rw [hfd]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hL₂, norm_mul, norm_neg, norm_I, one_mul]
      exact ContinuousLinearMap.le_opNorm _ v
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have h1 : ‖fderiv ℝ f z v‖ = ‖(L₂.comp (fderiv ℝ f z)) v‖ := by
        rw [ContinuousLinearMap.comp_apply, hL₂, norm_mul, norm_neg, norm_I, one_mul]
      rw [h1]
      exact ContinuousLinearMap.le_opNorm (L₂.comp (fderiv ℝ f z)) v
  · have hnd : ¬ DifferentiableAt ℝ (fun w : ℂ ↦ -I * f w) z := by
      intro hd
      have hcomp := L₁.differentiableAt.comp z hd
      have heq : ⇑L₁ ∘ (fun w : ℂ ↦ -I * f w) = f := funext fun w ↦ by
        rw [Function.comp_apply, hL₁, mul_I_neg_I]
      rw [heq] at hcomp
      exact hdiff hcomp
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdiff]

private lemma isACLOn_comp_mul_I {Ω : Set ℂ} {f : ℂ → ℂ} (hf : IsACLOn Ω f) :
    IsACLOn ((fun z : ℂ ↦ I * z) ⁻¹' Ω) (fun z : ℂ ↦ f (I * z)) := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hrect' : closedComplexRect (-b₂) (-a₂) a₁ b₁ ⊆ Ω := by
    intro w hw
    have hmem : -I * w ∈ closedComplexRect a₁ b₁ a₂ b₂ := by
      rw [mem_closedComplexRect_iff] at hw ⊢
      have hre : (-I * w).re = w.im := by simp
      have him : (-I * w).im = -w.re := by simp
      rw [hre, him]
      exact ⟨hw.2, ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩⟩
    simpa only [mem_preimage, mul_I_neg_I] using hrect hmem
  obtain ⟨hx, hy⟩ := hf (-b₂) (-a₂) a₁ b₁ (by linarith) ha₁ hrect'
  refine ⟨?_, ?_⟩
  · filter_upwards [(measurePreserving_neg_Icc a₂ b₂).quasiMeasurePreserving.ae hy] with y hy_ac
    have heq : (fun x : ℝ ↦ f (I * ((x : ℂ) + (y : ℂ) * I))) =
        fun x : ℝ ↦ f (((-y : ℝ) : ℂ) + (x : ℂ) * I) := by
      ext x; congr 1; apply Complex.ext <;> simp
    rwa [heq]
  · filter_upwards [hx] with x hx_ac
    have heq : (fun y : ℝ ↦ f (I * ((x : ℂ) + (y : ℂ) * I))) =
        fun y : ℝ ↦ f (((-1 * y + 0 : ℝ) : ℂ) + (x : ℂ) * I) := by
      ext y; congr 1; apply Complex.ext <;> simp
    rw [heq]
    have hx_ac' : AbsolutelyContinuousOnInterval (fun u : ℝ ↦ f ((u : ℂ) + (x : ℂ) * I))
        (-1 * a₂ + 0) (-1 * b₂ + 0) := by
      simpa only [neg_one_mul, add_zero] using hx_ac.symm
    exact hx_ac'.comp_mul_add

private lemma isQuasiconformalHomeomorphOn_neg_I_mul_comp {K : ℝ} {Ω Ω' : Set ℂ} (hΩ' : IsOpen Ω')
    {f : ℂ → ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    IsQuasiconformalHomeomorphOn K (fun z : ℂ ↦ -I * f z) Ω ((fun w : ℂ ↦ I * w) ⁻¹' Ω') := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  have hf_cont : ContinuousOn f Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Ω.domRestrict f = (Subtype.val : Ω' → ℂ) ∘ e := by
      ext z; exact (he z).symm
    rw [heq]
    exact continuous_subtype_val.comp e.continuous
  have hmaps_f : MapsTo f Ω Ω' := fun z hz ↦ by
    have : f z = (e ⟨z, hz⟩ : ℂ) := (he ⟨z, hz⟩).symm
    rw [this]
    exact (e ⟨z, hz⟩).2
  let e_rot : Ω' ≃ₜ ((fun w : ℂ ↦ I * w) ⁻¹' Ω') :=
    { toFun := fun w ↦ ⟨-I * w.1, by simpa only [mem_preimage, mul_I_neg_I] using w.2⟩
      invFun := fun u ↦ ⟨I * u.1, u.2⟩
      left_inv := fun w ↦ Subtype.ext (mul_I_neg_I w.1)
      right_inv := fun u ↦ Subtype.ext (neg_I_mul_I u.1)
      continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk fun w ↦ by
        simpa only [mem_preimage, Pi.mul_apply, mul_I_neg_I] using w.2
      continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk fun u ↦ u.2 }
  have he' : ∀ z : Ω, ((e.trans e_rot) z : ℂ) = -I * f z.1 := fun z ↦ by
    change -I * (e z : ℂ) = -I * f z.1
    rw [he z]
  have hacl' : IsACLOn Ω (fun z : ℂ ↦ -I * f z) :=
    isACLOn_comp_left_contDiffOn hf.isACLOn hf_cont hmaps_f
      (contDiff_const.mul contDiff_id).contDiffOn hΩ'
  have hloc' : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (fun w : ℂ ↦ -I * f w) z‖ ^ 2) Ω volume :=
    by
    have heq : (fun z : ℂ ↦ ‖fderiv ℝ (fun w : ℂ ↦ -I * f w) z‖ ^ 2) =
        fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2 := funext fun z ↦ by rw [norm_fderiv_neg_I_mul_comp]
    rw [heq]
    exact hf.locallyIntegrableOn
  have hdiff_c : ∀ w : ℂ, HasDerivAt (fun u : ℂ ↦ -I * u) (-I) w := fun w ↦ by
    have h := (hasDerivAt_id' w).const_mul (-I)
    rwa [mul_one] at h
  have hfun : (fun w : ℂ ↦ -I * f w) = (fun u : ℂ ↦ -I * u) ∘ f := rfl
  have hwd : ∀ z : ℂ, DifferentiableAt ℝ f z →
      planarWirtingerDeriv (fun w : ℂ ↦ -I * f w) z = -I * planarWirtingerDeriv f z ∧
      planarWirtingerDerivBar (fun w : ℂ ↦ -I * f w) z = -I * planarWirtingerDerivBar f z := by
    intro z hz
    rw [hfun]
    refine ⟨?_, ?_⟩
    · simpa only [(hdiff_c (f z)).deriv] using
        planarWirtingerDeriv_comp_of_differentiableAt_left (hdiff_c (f z)).differentiableAt hz
    · simpa only [(hdiff_c (f z)).deriv] using
        planarWirtingerDerivBar_comp_of_differentiableAt_left (hdiff_c (f z)).differentiableAt hz
  have hdiff' : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ (fun w : ℂ ↦ -I * f w) z := by
    filter_upwards [hf.ae_differentiableAt] with z hz
    exact ((hdiff_c (f z)).differentiableAt.restrictScalars ℝ).comp z hz
  have hJ' : ∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian (fun w : ℂ ↦ -I * f w) z := by
    filter_upwards [hf.ae_differentiableAt, hf.ae_complexJacobian_pos] with z hz hJz
    obtain ⟨hd1, hd2⟩ := hwd z hz
    rw [complexJacobian_apply, hd1, hd2, norm_mul, norm_mul, norm_neg, norm_I, one_mul, one_mul]
    exact hJz
  have hdil' : ∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖planarWirtingerDerivBar (fun w : ℂ ↦ -I * f w) z‖ ≤
        beltramiEccentricity K * ‖planarWirtingerDeriv (fun w : ℂ ↦ -I * f w) z‖ := by
    filter_upwards [hf.ae_differentiableAt, hf.ae_norm_planarWirtingerDerivBar_le] with z hz hdz
    obtain ⟨hd1, hd2⟩ := hwd z hz
    rw [hd1, hd2, norm_mul, norm_mul, norm_neg, norm_I, one_mul, one_mul]
    exact hdz
  exact ⟨hf.one_le, ⟨e.trans e_rot, he'⟩, hacl', hloc', hdiff', hJ', hdil'⟩

end HomeomorphAndRotation

/-! ### 3. Vertical and Horizontal Separation Inequalities -/

section SeparationInequalities

private lemma ae_vertical_differentiableAt_of_rect {Ω : Set ℂ} {f : ℂ → ℂ}
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    {a₁ b₁ a₂ b₂ : ℝ} (hrect : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω) :
    ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) := by
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' closedComplexRect a₁ b₁ a₂ b₂ =
      Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
    ext ⟨x, y⟩
    simp [mem_closedComplexRect_iff]
    tauto
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict (closedComplexRect a₁ b₁ a₂ b₂)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
    exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding (closedComplexRect a₁ b₁ a₂ b₂)
  have hdiff_R : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂),
      DifferentiableAt ℝ f z := ae_mono (Measure.restrict_mono hrect le_rfl) hdiff
  have hsymm_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * I := fun p ↦ by
    apply Complex.ext <;> simp
  have hprod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))),
      DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hdiff_R] with p hp
    rwa [hsymm_eq p] at hp
  exact Measure.ae_ae_of_ae_prod hprod

private lemma vertical_line_separation {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω)
    {f g : ℂ → ℂ} (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1)
    (hmaps : MapsTo g Ω' Ω) (hleft : LeftInvOn g f Ω) (hright : RightInvOn g f Ω')
    (hacl : IsACLOn Ω f) (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    {a₁ b₁ a₂ b₂ α β y h x₁ x₂ : ℝ}
    (hR' : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω')
    (hαβ : α < β) (ha₁α : a₁ ≤ α) (hβb₁ : β ≤ b₁)
    (hh : 0 < h) (ha₂y : a₂ ≤ y) (hyb₂ : y + h ≤ b₂)
    (hsep : ∀ s ∈ Ioo y (y + h),
      ((g ((α : ℂ) + (s : ℂ) * I)).re < x₁ ∧ x₂ < (g ((β : ℂ) + (s : ℂ) * I)).re) ∨
      ((g ((β : ℂ) + (s : ℂ) * I)).re < x₁ ∧ x₂ < (g ((α : ℂ) + (s : ℂ) * I)).re)) :
    ENNReal.ofReal (h * (x₂ - x₁)) ≤
      ∫⁻ z in g '' openComplexRect α β y (y + h), ‖fderiv ℝ f z‖ₑ := by
  let R' := closedComplexRect a₁ b₁ a₂ b₂
  let E := g '' openComplexRect α β y (y + h)
  have hcont_g : ContinuousOn g Ω' := continuousOn_of_homeomorph_inv e he hleft
  have hopen_sub : openComplexRect α β y (y + h) ⊆ R' := fun w hw ↦ by
    rw [mem_closedComplexRect_iff]
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hE_open : IsOpen E :=
    isOpen_image_of_homeomorph_inv hΩ e he hleft (isOpen_openComplexRect α β y (y + h))
      (hopen_sub.trans hR')
  let Kset := g '' R'
  have hK_compact : IsCompact Kset :=
    (isCompact_closedComplexRect a₁ b₁ a₂ b₂).image_of_continuousOn (hcont_g.mono hR')
  have hK_sub : Kset ⊆ Ω := image_subset_iff.mpr (hR'.trans hmaps)
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_compact.exists_cthickening_subset_open hΩ hK_sub
  let δ : ℝ := δ₀ / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R₀, hR₀_sub⟩ := hK_compact.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_ball : Kset ⊆ closedBall (0 : ℂ) R :=
    hR₀_sub.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have hNR : R < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  let X₀ : ℝ := -(N : ℝ) * δ
  let M : ℕ := 2 * N + 1
  let cell : ℕ → ℕ → Set ℂ := fun p q ↦
    closedComplexRect (X₀ + p * δ) (X₀ + (p + 1) * δ) (X₀ + q * δ) (X₀ + (q + 1) * δ)
  have hcell_sub : ∀ p q, (cell p q ∩ Kset).Nonempty → cell p q ⊆ Ω := by
    rintro p q ⟨z₀, hz₀c, hz₀K⟩ z hzc
    rw [mem_closedComplexRect_iff] at hz₀c hzc
    have hre : |z.re - z₀.re| ≤ δ := abs_sub_le_iff.mpr
      ⟨by linarith [hzc.1.2, hz₀c.1.1], by linarith [hz₀c.1.2, hzc.1.1]⟩
    have him : |z.im - z₀.im| ≤ δ := abs_sub_le_iff.mpr
      ⟨by linarith [hzc.2.2, hz₀c.2.1], by linarith [hz₀c.2.2, hzc.2.1]⟩
    have hdist : dist z z₀ ≤ δ₀ := by
      rw [dist_eq_norm]
      have h1 := Complex.norm_le_abs_re_add_abs_im (z - z₀)
      simp only [sub_re, sub_im] at h1
      have h2δ : 2 * δ ≤ δ₀ := by dsimp only [δ]; linarith
      linarith
    exact hthick (mem_cthickening_of_dist_le z z₀ δ₀ Kset hz₀K hdist)
  let Gset : Set (ℕ × ℕ) := {pq | pq.1 < M ∧ pq.2 < M ∧ cell pq.1 pq.2 ⊆ Ω}
  have hG_fin : Gset.Finite :=
    ((Finset.range M ×ˢ Finset.range M).finite_toSet).subset fun pq h ↦ by
      simp only [Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio]
      exact ⟨h.1, h.2.1⟩
  let G : Finset (ℕ × ℕ) := hG_fin.toFinset
  have hK_cov : ∀ z ∈ Kset, ∃ pq ∈ G, z ∈ cell pq.1 pq.2 := fun z hzK ↦ by
    have hnorm : ‖z‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hK_ball hzK
    have hre_abs : |z.re| < (N : ℝ) * δ :=
      lt_of_le_of_lt ((Complex.abs_re_le_norm z).trans hnorm) hNR
    have him_abs : |z.im| < (N : ℝ) * δ :=
      lt_of_le_of_lt ((Complex.abs_im_le_norm z).trans hnorm) hNR
    have hre_lo : 0 ≤ (z.re - X₀) / δ := div_nonneg (by linarith [(abs_lt.mp hre_abs).1]) hδ_pos.le
    have him_lo : 0 ≤ (z.im - X₀) / δ := div_nonneg (by linarith [(abs_lt.mp him_abs).1]) hδ_pos.le
    have hre_hi : (z.re - X₀) / δ < (2 * N : ℕ) := by
      rw [div_lt_iff₀ hδ_pos]; push_cast; linarith [(abs_lt.mp hre_abs).2]
    have him_hi : (z.im - X₀) / δ < (2 * N : ℕ) := by
      rw [div_lt_iff₀ hδ_pos]; push_cast; linarith [(abs_lt.mp him_abs).2]
    let p := ⌊(z.re - X₀) / δ⌋₊
    let q := ⌊(z.im - X₀) / δ⌋₊
    have hp_lt : p < M := lt_trans (Nat.floor_lt hre_lo |>.mpr hre_hi) (by omega)
    have hq_lt : q < M := lt_trans (Nat.floor_lt him_lo |>.mpr him_hi) (by omega)
    have hz_cell : z ∈ cell p q := by
      rw [mem_closedComplexRect_iff]
      have hp1 := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hre_lo)
      have hp2 := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((z.re - X₀) / δ))
      have hq1 := (le_div_iff₀ hδ_pos).mp (Nat.floor_le him_lo)
      have hq2 := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((z.im - X₀) / δ))
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact ⟨(p, q), hG_fin.mem_toFinset.mpr ⟨hp_lt, hq_lt, hcell_sub p q ⟨z, hz_cell, hzK⟩⟩, hz_cell⟩
  have hgood_cell : ∀ pq ∈ G, ∀ᵐ x : ℝ ∂volume,
      x ∈ Icc (X₀ + pq.1 * δ) (X₀ + (pq.1 + 1) * δ) →
        AbsolutelyContinuousOnInterval (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I))
          (X₀ + pq.2 * δ) (X₀ + (pq.2 + 1) * δ) ∧
        ∀ᵐ t : ℝ ∂volume.restrict (Icc (X₀ + pq.2 * δ) (X₀ + (pq.2 + 1) * δ)),
          DifferentiableAt ℝ f ((x : ℂ) + (t : ℂ) * I) := fun pq hpq ↦ by
    have hsub : cell pq.1 pq.2 ⊆ Ω := (hG_fin.mem_toFinset.mp hpq).2.2
    have hle1 : X₀ + pq.1 * δ ≤ X₀ + (pq.1 + 1) * δ := by linarith
    have hle2 : X₀ + pq.2 * δ ≤ X₀ + (pq.2 + 1) * δ := by linarith
    have hacl_y := (hacl _ _ _ _ hle1 hle2 hsub).2
    have hdiff_y := ae_vertical_differentiableAt_of_rect hdiff hsub
    exact (ae_restrict_iff' measurableSet_Icc).mp (hacl_y.and hdiff_y)
  have hgood_all : ∀ᵐ x : ℝ ∂volume, ∀ pq ∈ G,
      x ∈ Icc (X₀ + pq.1 * δ) (X₀ + (pq.1 + 1) * δ) →
        AbsolutelyContinuousOnInterval (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I))
          (X₀ + pq.2 * δ) (X₀ + (pq.2 + 1) * δ) ∧
        ∀ᵐ t : ℝ ∂volume.restrict (Icc (X₀ + pq.2 * δ) (X₀ + (pq.2 + 1) * δ)),
          DifferentiableAt ℝ f ((x : ℂ) + (t : ℂ) * I) :=
    (Filter.eventually_all_finset G).mpr hgood_cell
  have hslice_ae : ∀ᵐ x : ℝ ∂volume.restrict (Ioo x₁ x₂),
      ENNReal.ofReal h ≤ ∫⁻ t : ℝ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) ((x : ℂ) + (t : ℂ) * I) :=
    by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hgood_all] with x hxgood hxIoo
    let V : Set ℝ := {t : ℝ | (x : ℂ) + (t : ℂ) * I ∈ E}
    have hV_open : IsOpen V :=
      hE_open.preimage (continuous_const.add (continuous_ofReal.mul continuous_const))
    let ψ : ℝ → ℝ := fun t ↦ (f ((x : ℂ) + (t : ℂ) * I)).im
    have hIoo_sub : Ioo y (y + h) ⊆ ψ '' V := by
      intro s hs
      let φ : ℝ → ℝ := fun u ↦ (g ((u : ℂ) + (s : ℂ) * I)).re
      have hφ_cont : ContinuousOn φ (Icc α β) := by
        refine continuous_re.comp_continuousOn (hcont_g.comp
          (continuous_ofReal.add continuous_const).continuousOn fun u hu ↦ hR' ?_)
        rw [mem_closedComplexRect_iff]
        exact ⟨⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩,
          ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩⟩
      have hu_ex : ∃ u ∈ Ioo α β, φ u = x := by
        rcases hsep s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact intermediate_value_Ioo hαβ.le hφ_cont ⟨h1.trans hxIoo.1, hxIoo.2.trans h2⟩
        · exact intermediate_value_Ioo' hαβ.le hφ_cont ⟨h1.trans hxIoo.1, hxIoo.2.trans h2⟩
      obtain ⟨u, hu, hφu⟩ := hu_ex
      let w : ℂ := (u : ℂ) + (s : ℂ) * I
      have hw_open : w ∈ openComplexRect α β y (y + h) :=
        ⟨by simpa [w] using hu, by simpa [w] using hs⟩
      have hw_Ω' : w ∈ Ω' := hR' (hopen_sub hw_open)
      let t : ℝ := (g w).im
      have hxt : (x : ℂ) + (t : ℂ) * I = g w := by
        apply Complex.ext
        · simpa [t, φ, w] using hφu.symm
        · simp [t]
      have htV : t ∈ V := by
        change (x : ℂ) + (t : ℂ) * I ∈ E
        rw [hxt]
        exact ⟨w, hw_open, rfl⟩
      have hψt : ψ t = s := by
        simp only [ψ, hxt, hright hw_Ω', w, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
          I_re, mul_zero, add_zero, zero_add]
      exact ⟨t, htV, hψt⟩
    let FY : Set ℝ := (fun q : ℕ ↦ X₀ + q * δ) '' (Finset.range (M + 1) : Set ℕ)
    have hFY_null : volume (ψ '' FY) = 0 :=
      (((Finset.range (M + 1)).finite_toSet.image _).image ψ).measure_zero volume
    let W : ℕ → Set ℝ := fun q ↦ V ∩ Ioo (X₀ + q * δ) (X₀ + (q + 1) * δ)
    let Qset : Set ℕ := {q | q < M ∧ ∃ p, (p, q) ∈ G ∧ x ∈ Icc (X₀ + p * δ) (X₀ + (p + 1) * δ)}
    have hQ_fin : Qset.Finite := (Finset.range M).finite_toSet.subset fun q hq ↦ by
      simpa only [Finset.coe_range, mem_Iio] using hq.1
    let Qx : Finset ℕ := hQ_fin.toFinset
    have hV_cov : V ⊆ FY ∪ ⋃ q ∈ Qx, W q := by
      intro t htV
      by_cases htFY : t ∈ FY
      · exact Or.inl htFY
      · refine Or.inr ?_
        have hxtK : (x : ℂ) + (t : ℂ) * I ∈ Kset := image_mono hopen_sub htV
        obtain ⟨⟨p, q⟩, hpqG, hmem_cell⟩ := hK_cov _ hxtK
        rw [mem_closedComplexRect_iff] at hmem_cell
        have hx_mem : x ∈ Icc (X₀ + p * δ) (X₀ + (p + 1) * δ) := by simpa using hmem_cell.1
        have ht_mem : t ∈ Icc (X₀ + q * δ) (X₀ + (q + 1) * δ) := by simpa using hmem_cell.2
        have hqM : q < M := (hG_fin.mem_toFinset.mp hpqG).2.1
        have ht_ne1 : t ≠ X₀ + q * δ := fun heq ↦ htFY ⟨q, by
          simp only [Finset.coe_range, mem_Iio]; omega, heq.symm⟩
        have ht_ne2 : t ≠ X₀ + (q + 1) * δ := fun heq ↦ htFY ⟨q + 1, by
          simp only [Finset.coe_range, mem_Iio]; omega, by push_cast; exact heq.symm⟩
        have ht_Ioo : t ∈ Ioo (X₀ + q * δ) (X₀ + (q + 1) * δ) :=
          ⟨lt_of_le_of_ne ht_mem.1 ht_ne1.symm, lt_of_le_of_ne ht_mem.2 ht_ne2⟩
        exact mem_biUnion (hQ_fin.mem_toFinset.mpr ⟨hqM, p, hpqG, hx_mem⟩) ⟨htV, ht_Ioo⟩
    have hW_disj : (Qx : Set ℕ).PairwiseDisjoint W := by
      intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro t ht₁ ht₂
      have h1 := ht₁.2
      have h2 := ht₂.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (q₁ + 1 : ℝ) ≤ q₂ := by exact_mod_cast hlt
        nlinarith [h1.2, h2.1]
      · have hle : (q₂ + 1 : ℝ) ≤ q₁ := by exact_mod_cast hgt
        nlinarith [h2.2, h1.1]
    have hW_bound : ∀ q ∈ Qx,
        volume (ψ '' W q) ≤ ∫⁻ t in W q, ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ₑ := fun q hq ↦ by
      obtain ⟨_, p, hpqG, hx_mem⟩ := hQ_fin.mem_toFinset.mp hq
      obtain ⟨hac_f, hdiff_f⟩ := hxgood (p, q) hpqG hx_mem
      have hac_ψ : AbsolutelyContinuousOnInterval ψ (X₀ + q * δ) (X₀ + (q + 1) * δ) :=
        Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac_f
      have h1 := volume_image_isOpen_le_lintegral_deriv (by linarith) hac_ψ
        (hV_open.inter isOpen_Ioo) inter_subset_right
      refine h1.trans (lintegral_mono_ae ?_)
      have hdiff_W : ∀ᵐ t : ℝ ∂volume.restrict (W q),
          DifferentiableAt ℝ f ((x : ℂ) + (t : ℂ) * I) :=
        ae_mono (Measure.restrict_mono (inter_subset_right.trans Ioo_subset_Icc_self) le_rfl)
          hdiff_f
      filter_upwards [hdiff_W] with t ht
      have hγ : HasDerivAt (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) I t := by
        simpa only [Complex.ofReal_one, one_mul] using
          (((hasDerivAt_id' t).ofReal_comp).mul_const I).const_add (x : ℂ)
      have hψ_der : HasDerivAt ψ ((fderiv ℝ f ((x : ℂ) + (t : ℂ) * I) I).im) t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ht.hasFDerivAt.comp_hasDerivAt t hγ)
      have hle_norm : ‖deriv ψ t‖ ≤ ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ := by
        rw [hψ_der.deriv, Real.norm_eq_abs]
        calc |(fderiv ℝ f ((x : ℂ) + (t : ℂ) * I) I).im|
            ≤ ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I) I‖ := Complex.abs_im_le_norm _
          _ ≤ ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ * ‖I‖ := ContinuousLinearMap.le_opNorm _ I
          _ = ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ := by rw [norm_I, mul_one]
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hle_norm
    have h_ind : ∫⁻ t in V, ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ₑ =
        ∫⁻ t : ℝ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) ((x : ℂ) + (t : ℂ) * I) := by
      rw [← lintegral_indicator hV_open.measurableSet]
      refine lintegral_congr fun t ↦ ?_
      by_cases htV : t ∈ V
      · simp [indicator_of_mem htV, show (x : ℂ) + (t : ℂ) * I ∈ E from htV]
      · simp [indicator_of_notMem htV, show (x : ℂ) + (t : ℂ) * I ∉ E from htV]
    rw [← h_ind]
    calc ENNReal.ofReal h
        = volume (Ioo y (y + h)) := by rw [Real.volume_Ioo]; congr 1; ring
      _ ≤ volume (ψ '' V) := measure_mono hIoo_sub
      _ ≤ volume (ψ '' FY ∪ ⋃ q ∈ Qx, ψ '' W q) := by
            refine measure_mono ?_
            rw [← image_iUnion₂, ← image_union]
            exact image_mono hV_cov
      _ ≤ volume (ψ '' FY) + volume (⋃ q ∈ Qx, ψ '' W q) := measure_union_le _ _
      _ = volume (⋃ q ∈ Qx, ψ '' W q) := by rw [hFY_null, zero_add]
      _ ≤ ∑ q ∈ Qx, volume (ψ '' W q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Qx, ∫⁻ t in W q, ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ₑ :=
            Finset.sum_le_sum hW_bound
      _ = ∫⁻ t in ⋃ q ∈ Qx, W q, ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ₑ :=
            (lintegral_biUnion_finset hW_disj
              (fun q _ ↦ (hV_open.inter isOpen_Ioo).measurableSet) _).symm
      _ ≤ ∫⁻ t in V, ‖fderiv ℝ f ((x : ℂ) + (t : ℂ) * I)‖ₑ :=
            lintegral_mono_set (iUnion₂_subset fun _ _ ↦ inter_subset_left)
  have hF_meas : Measurable (E.indicator (fun z : ℂ ↦ ‖fderiv ℝ f z‖ₑ)) :=
    (measurable_fderiv ℝ f).eNorm.indicator hE_open.measurableSet
  have hsymm_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * I := fun p ↦ by
    apply Complex.ext <;> simp
  calc ENNReal.ofReal (h * (x₂ - x₁))
      = ENNReal.ofReal h * ENNReal.ofReal (x₂ - x₁) := ENNReal.ofReal_mul hh.le
    _ = ∫⁻ _ in Ioo x₁ x₂, ENNReal.ofReal h := by rw [setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ x in Ioo x₁ x₂,
          ∫⁻ t : ℝ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) ((x : ℂ) + (t : ℂ) * I) :=
          lintegral_mono_ae hslice_ae
    _ ≤ ∫⁻ x : ℝ, ∫⁻ t : ℝ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) ((x : ℂ) + (t : ℂ) * I) :=
          setLIntegral_le_lintegral _ _
    _ = ∫⁻ x : ℝ, ∫⁻ t : ℝ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ)
          (Complex.measurableEquivRealProd.symm (x, t)) := by
          simp_rw [hsymm_eq]
    _ = ∫⁻ p : ℝ × ℝ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ)
          (Complex.measurableEquivRealProd.symm p) ∂(volume.prod volume) :=
          (lintegral_prod _ (hF_meas.comp
            Complex.measurableEquivRealProd.symm.measurable).aemeasurable).symm
    _ = ∫⁻ z : ℂ, E.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) z := by
          have hmp := Complex.volume_preserving_equiv_real_prod.symm
          rw [Measure.volume_eq_prod] at hmp
          exact hmp.lintegral_comp hF_meas
    _ = ∫⁻ z in E, ‖fderiv ℝ f z‖ₑ := lintegral_indicator hE_open.measurableSet _

private lemma horizontal_line_separation {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω)
    {f g : ℂ → ℂ} (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1)
    (hmaps : MapsTo g Ω' Ω) (hleft : LeftInvOn g f Ω) (hright : RightInvOn g f Ω')
    (hacl : IsACLOn Ω f) (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    {a₁ b₁ a₂ b₂ α β y h y₁ y₂ : ℝ}
    (hR' : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω')
    (hαβ : α < β) (ha₁α : a₁ ≤ α) (hβb₁ : β ≤ b₁)
    (hh : 0 < h) (ha₂y : a₂ ≤ y) (hyb₂ : y + h ≤ b₂)
    (hsep : ∀ s ∈ Ioo y (y + h),
      ((g ((α : ℂ) + (s : ℂ) * I)).im < y₁ ∧ y₂ < (g ((β : ℂ) + (s : ℂ) * I)).im) ∨
      ((g ((β : ℂ) + (s : ℂ) * I)).im < y₁ ∧ y₂ < (g ((α : ℂ) + (s : ℂ) * I)).im)) :
    ENNReal.ofReal (h * (y₂ - y₁)) ≤
      ∫⁻ z in g '' openComplexRect α β y (y + h), ‖fderiv ℝ f z‖ₑ := by
  let Ω₁ : Set ℂ := (fun z : ℂ ↦ I * z) ⁻¹' Ω
  have hΩ₁ : IsOpen Ω₁ := hΩ.preimage (continuous_const.mul continuous_id)
  let f₁ : ℂ → ℂ := fun z ↦ f (I * z)
  let g₁ : ℂ → ℂ := fun w ↦ -I * g w
  let e_rot : Ω₁ ≃ₜ Ω :=
    { toFun := fun z ↦ ⟨I * z.1, z.2⟩
      invFun := fun z ↦ ⟨-I * z.1, by simpa only [Ω₁, mem_preimage, mul_I_neg_I] using z.2⟩
      left_inv := fun z ↦ Subtype.ext (neg_I_mul_I z.1)
      right_inv := fun z ↦ Subtype.ext (mul_I_neg_I z.1)
      continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk fun z ↦ z.2
      continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk fun z ↦ by
        simpa only [Ω₁, mem_preimage, Pi.mul_apply, mul_I_neg_I] using z.2 }
  have he₁ : ∀ z : Ω₁, ((e_rot.trans e) z : ℂ) = f₁ z.1 := fun z ↦ he (e_rot z)
  have hmaps₁ : MapsTo g₁ Ω' Ω₁ := fun w hw ↦ by
    simpa only [Ω₁, g₁, mem_preimage, mul_I_neg_I] using hmaps hw
  have hleft₁ : LeftInvOn g₁ f₁ Ω₁ := fun z hz ↦ by
    simp only [g₁, f₁, hleft hz, neg_I_mul_I]
  have hright₁ : RightInvOn g₁ f₁ Ω' := fun w hw ↦ by
    simp only [g₁, f₁, mul_I_neg_I, hright hw]
  have hacl₁ : IsACLOn Ω₁ f₁ := isACLOn_comp_mul_I hacl
  have hdiff₁ : ∀ᵐ z : ℂ ∂volume.restrict Ω₁, DifferentiableAt ℝ f₁ z := by
    have hmp : MeasurePreserving (fun z : ℂ ↦ I * z) (volume.restrict Ω₁) (volume.restrict Ω) :=
      measurePreserving_mul_I.restrict_preimage_emb
        mulILinearIsometryEquiv.toHomeomorph.measurableEmbedding Ω
    filter_upwards [hmp.quasiMeasurePreserving.ae hdiff] with z hz
    exact hz.comp z mulILinearIsometryEquiv.toContinuousLinearMap.differentiableAt
  have hsep₁ : ∀ s ∈ Ioo y (y + h),
      ((g₁ ((α : ℂ) + (s : ℂ) * I)).re < y₁ ∧ y₂ < (g₁ ((β : ℂ) + (s : ℂ) * I)).re) ∨
      ((g₁ ((β : ℂ) + (s : ℂ) * I)).re < y₁ ∧ y₂ < (g₁ ((α : ℂ) + (s : ℂ) * I)).re) := by
    intro s hs
    have hre : ∀ u : ℂ, (g₁ u).re = (g u).im := fun u ↦ by simp [g₁]
    simpa only [hre] using hsep s hs
  have h1 := vertical_line_separation hΩ₁ (e_rot.trans e) he₁ hmaps₁ hleft₁ hright₁ hacl₁ hdiff₁
    hR' hαβ ha₁α hβb₁ hh ha₂y hyb₂ hsep₁
  refine h1.trans_eq ?_
  let E := g '' openComplexRect α β y (y + h)
  have hpre : (fun z : ℂ ↦ I * z) ⁻¹' E = g₁ '' openComplexRect α β y (y + h) := by
    ext z
    simp only [mem_preimage, mem_image, E, g₁]
    constructor
    · rintro ⟨w, hw, heq⟩
      exact ⟨w, hw, by rw [heq, neg_I_mul_I]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (mul_I_neg_I _).symm⟩
  have hmp_E : MeasurePreserving (fun z : ℂ ↦ I * z)
      (volume.restrict (g₁ '' openComplexRect α β y (y + h))) (volume.restrict E) := by
    rw [← hpre]
    exact measurePreserving_mul_I.restrict_preimage_emb
      mulILinearIsometryEquiv.toHomeomorph.measurableEmbedding E
  have heq_norm : ∀ z : ℂ, ‖fderiv ℝ f₁ z‖ₑ = ‖fderiv ℝ f (I * z)‖ₑ := fun z ↦ by
    simp only [← ofReal_norm, f₁, norm_fderiv_comp_mul_I]
  simp_rw [heq_norm]
  exact hmp_E.lintegral_comp (measurable_fderiv ℝ f).eNorm

end SeparationInequalities

/-! ### 4. Area-Energy Bound and ACL Regularity of the Inverse -/

section InverseACL

private lemma exists_good_measurable_subset {K : ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hJ : ∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z)
    (hdil : ∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) :
    ∃ S : Set ℂ, MeasurableSet S ∧ S ⊆ Ω ∧ volume (Ω \ S) = 0 ∧
      ∀ z ∈ S, DifferentiableAt ℝ f z ∧ 0 < complexJacobian f z ∧
        ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ := by
  let P : ℂ → Prop := fun z ↦
    DifferentiableAt ℝ f z ∧ 0 < complexJacobian f z ∧
      ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖
  have hae : ∀ᵐ z : ℂ ∂volume.restrict Ω, P z := hdiff.and (hJ.and hdil)
  have hB0 : volume ({z : ℂ | ¬ P z} ∩ Ω) = 0 := by
    rw [← Measure.restrict_apply' hΩ.measurableSet]
    exact ae_iff.mp hae
  obtain ⟨N, hBN, hN_meas, hN0⟩ := exists_measurable_superset_of_null hB0
  refine ⟨Ω \ N, hΩ.measurableSet.diff hN_meas, sdiff_subset, ?_, fun z hz ↦ ?_⟩
  · refine measure_mono_null (fun z hz ↦ ?_) hN0
    by_contra hzN
    exact hz.2 ⟨hz.1, hzN⟩
  · by_contra hnot
    exact hz.2 (hBN ⟨hnot, hz.1⟩)

private lemma lintegral_fderiv_sq_image_le {K : ℝ} (hK : 1 ≤ K) {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω)
    {f g : ℂ → ℂ} (hmaps : MapsTo g Ω' Ω) (hleft : LeftInvOn g f Ω) (hright : RightInvOn g f Ω')
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') {U' : Set ℂ} (hU' : IsOpen U') (hU'Ω' : U' ⊆ Ω') :
    ∫⁻ z in g '' U', ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal K * volume U' := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  obtain ⟨S, hS_meas, hSΩ, hS_null, hS_prop⟩ :=
    exists_good_measurable_subset hΩ hf.ae_differentiableAt hf.ae_complexJacobian_pos
      hf.ae_norm_planarWirtingerDerivBar_le
  have hgU_open : IsOpen (g '' U') := isOpen_image_of_homeomorph_inv hΩ e he hleft hU' hU'Ω'
  let A : Set ℂ := g '' U' ∩ S
  have hA_meas : MeasurableSet A := hgU_open.measurableSet.inter hS_meas
  have hdiff_null : volume ((g '' U') \ A) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) hS_null
    rcases hz.1 with ⟨w, hwU', rfl⟩
    exact ⟨hmaps (hU'Ω' hwU'), fun hzS ↦ hz.2 ⟨⟨w, hwU', rfl⟩, hzS⟩⟩
  have hae_eq : (g '' U') =ᵐ[volume] A := by
    rw [ae_eq_set]
    exact ⟨hdiff_null, by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]⟩
  have hstep : ∀ z ∈ A, ‖fderiv ℝ f z‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| := fun z hz ↦ by
    obtain ⟨_, hJz, hdilz⟩ := hS_prop z hz.2
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), det_fderiv_eq_complexJac,
      abs_of_pos hJz, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (opNorm_fderiv_sq_le_mul_complexJacobian hK hdilz)
  have hfA_sub : f '' A ⊆ U' := by
    rintro w ⟨z, ⟨⟨w', hw', rfl⟩, _⟩, rfl⟩
    rwa [hright (hU'Ω' hw')]
  calc ∫⁻ z in g '' U', ‖fderiv ℝ f z‖ₑ ^ 2
      = ∫⁻ z in A, ‖fderiv ℝ f z‖ₑ ^ 2 := by rw [Measure.restrict_congr_set hae_eq]
    _ ≤ ∫⁻ z in A, ENNReal.ofReal K * ENNReal.ofReal |(fderiv ℝ f z).det| :=
          lintegral_mono_ae ((ae_restrict_iff' hA_meas).mpr (Eventually.of_forall hstep))
    _ = ENNReal.ofReal K * ∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ f z).det| * 1 := by
          simp only [mul_one]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K * ∫⁻ _ in f '' A, (1 : ℝ≥0∞) := by
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA_meas
            (fun z hz ↦ (hS_prop z hz.2).1.hasFDerivAt.hasFDerivWithinAt)
            (hleft.injOn.mono (inter_subset_right.trans hSΩ)) (fun _ ↦ (1 : ℝ≥0∞))]
    _ = ENNReal.ofReal K * volume (f '' A) := by simp
    _ ≤ ENNReal.ofReal K * volume U' := by gcongr

private lemma lintegral_sq_le_lintegral_sq_mul_measure {s : Set ℂ} {F : ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z in s, F z) ^ 2 ≤ (∫⁻ z in s, F z ^ 2) * volume s := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s)
    Real.HolderConjugate.two_two hF.aemeasurable aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, one_mul] at hcs
  have hsq := pow_le_pow_left' hcs 2
  rw [mul_pow] at hsq
  have htwo : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hr2 : (fun z : ℂ ↦ F z ^ (2 : ℝ)) = fun z : ℂ ↦ F z ^ 2 := by
    ext z; exact ENNReal.rpow_two (F z)
  rw [hr2, htwo, htwo] at hsq
  exact hsq

private lemma ae_horizontal_ac_inverse {K : ℝ} (hK : 1 ≤ K) {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω)
    {f g : ℂ → ℂ} (hmaps : MapsTo g Ω' Ω) (hleft : LeftInvOn g f Ω) (hright : RightInvOn g f Ω')
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hR' : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω') :
    ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) a₁ b₁ := by
  rcases eq_or_lt_of_le ha₂ with rfl | ha₂_lt
  · have hzero : volume.restrict (Icc a₂ a₂) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero])
    rw [hzero]
    simp
  rcases eq_or_lt_of_le ha₁ with rfl | _
  · exact Eventually.of_forall fun y ↦ AbsolutelyContinuousOnInterval.refl _ a₁
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  have hcont_g : ContinuousOn g Ω' := continuousOn_of_homeomorph_inv e he hleft
  let R' := closedComplexRect a₁ b₁ a₂ b₂
  let Kset := g '' R'
  have hK_compact : IsCompact Kset :=
    (isCompact_closedComplexRect a₁ b₁ a₂ b₂).image_of_continuousOn (hcont_g.mono hR')
  have hK_fin : volume Kset ≠ ⊤ := hK_compact.measure_lt_top.ne
  let rectTo : ℝ → Set ℂ := fun s ↦ closedComplexRect a₁ b₁ a₂ (max a₂ (min s b₂))
  let A : ℝ → ℝ := fun s ↦ (volume (g '' rectTo s)).toReal
  have hrectTo_sub : ∀ s : ℝ, rectTo s ⊆ R' := fun s z hz ↦ by
    rw [mem_closedComplexRect_iff] at hz ⊢
    exact ⟨hz.1, ⟨hz.2.1, hz.2.2.trans (max_le ha₂_lt.le (min_le_right _ _))⟩⟩
  have hA_mono : Monotone A := fun s₁ s₂ hs ↦ by
    have hsub : g '' rectTo s₁ ⊆ g '' rectTo s₂ := by
      refine image_mono fun z hz ↦ ?_
      rw [mem_closedComplexRect_iff] at hz ⊢
      exact ⟨hz.1, ⟨hz.2.1, hz.2.2.trans (max_le_max_left a₂ (min_le_min_right b₂ hs))⟩⟩
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top hK_fin (measure_mono (image_mono (hrectTo_sub s₂))))
      (measure_mono hsub)
  have hA_ae : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), y ∈ Ioo a₂ b₂ ∧ DifferentiableAt ℝ A y := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hA_mono.ae_differentiableAt] with y hy hyIoo using ⟨hyIoo, hy⟩
  filter_upwards [hA_ae] with y ⟨hyIoo, hAy⟩
  let M : ℝ := max (deriv A y) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hAy_le_M : deriv A y ≤ M := le_max_left _ _
  have huc : UniformContinuousOn g R' :=
    (isCompact_closedComplexRect a₁ b₁ a₂ b₂).uniformContinuousOn_of_continuous (hcont_g.mono hR')
  have hsq_bound : ∀ E ∈ AbsolutelyContinuousOnInterval.disjWithin a₁ b₁,
      (∑ i ∈ Finset.range E.1,
        dist (g (((E.2 i).1 : ℂ) + (y : ℂ) * I)) (g (((E.2 i).2 : ℂ) + (y : ℂ) * I))) ^ 2 ≤
        2 * K * M * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
    intro E hE
    let n := E.1
    let seg := E.2
    let α : ℕ → ℝ := fun i ↦ min (seg i).1 (seg i).2
    let β : ℕ → ℝ := fun i ↦ max (seg i).1 (seg i).2
    let d : ℕ → ℝ := fun i ↦
      dist (g (((seg i).1 : ℂ) + (y : ℂ) * I)) (g (((seg i).2 : ℂ) + (y : ℂ) * I))
    have hd_eq : ∀ i, d i = ‖g ((β i : ℂ) + (y : ℂ) * I) - g ((α i : ℂ) + (y : ℂ) * I)‖ :=
      fun i ↦ by
        rcases le_total (seg i).1 (seg i).2 with hle | hle
        · rw [show d i = dist (g ((β i : ℂ) + (y : ℂ) * I)) (g ((α i : ℂ) + (y : ℂ) * I)) by
                simp only [d, α, β, min_eq_left hle, max_eq_right hle]
                exact dist_comm _ _,
            dist_eq_norm]
        · simp only [d, α, β, min_eq_right hle, max_eq_left hle, dist_eq_norm]
    have hlen_eq : ∀ i, dist (seg i).1 (seg i).2 = β i - α i := fun i ↦ by
      rcases le_total (seg i).1 (seg i).2 with hle | hle
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
        simp only [α, β, min_eq_left hle, max_eq_right hle]; ring
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        simp only [α, β, min_eq_right hle, max_eq_left hle]
    have hab_mem : ∀ i ∈ Finset.range n, a₁ ≤ α i ∧ α i ≤ β i ∧ β i ≤ b₁ := fun i hi ↦ by
      have h1 := hE.1 i hi
      rw [uIcc_of_le ha₁] at h1
      exact ⟨le_min h1.1.1 h1.2.1, min_le_max, max_le h1.1.2 h1.2.2⟩
    let L : ℝ := ∑ i ∈ Finset.range n, dist (seg i).1 (seg i).2
    have hL_eq : L = ∑ i ∈ Finset.range n, (β i - α i) :=
      Finset.sum_congr rfl fun i _ ↦ hlen_eq i
    have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    have htau_bound : ∀ τ : ℝ, 0 < τ →
        (∑ i ∈ Finset.range n, max (d i / Real.sqrt 2 - 2 * τ) 0) ^ 2 ≤ K * M * L := by
      intro τ hτ
      let r : ℕ → ℝ := fun i ↦ max (d i / Real.sqrt 2 - 2 * τ) 0
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc τ hτ
      let h₀ : ℝ := min (b₂ - y) δ₁
      have hh₀_pos : 0 < h₀ := lt_min (sub_pos.mpr hyIoo.2) hδ₁_pos
      have hslope_le : ∀ h ∈ Ioo 0 h₀,
          (∑ i ∈ Finset.range n, r i) ^ 2 ≤ (K * L) * (h⁻¹ * (A (y + h) - A y)) := by
        intro h hh
        have hyh_le : y + h ≤ b₂ := by linarith [hh.2, min_le_left (b₂ - y) δ₁]
        have hh_lt : h < δ₁ := lt_of_lt_of_le hh.2 (min_le_right _ _)
        let E_i : ℕ → Set ℂ := fun i ↦ g '' openComplexRect (α i) (β i) y (y + h)
        have hosc : ∀ u ∈ Icc a₁ b₁, ∀ s ∈ Ioo y (y + h),
            dist (g ((u : ℂ) + (s : ℂ) * I)) (g ((u : ℂ) + (y : ℂ) * I)) < τ := by
          intro u hu s hs
          refine hδ₁ _ ?_ _ ?_ ?_
          · rw [mem_closedComplexRect_iff]
            exact ⟨by simpa using hu, ⟨by simp; linarith [hyIoo.1, hs.1],
              by simp; linarith [hs.2, hyh_le]⟩⟩
          · rw [mem_closedComplexRect_iff]
            exact ⟨by simpa using hu, ⟨by simp; linarith [hyIoo.1], by simp; linarith [hyIoo.2]⟩⟩
          · rw [dist_eq_norm]
            have hsub : ((u : ℂ) + (s : ℂ) * I) - ((u : ℂ) + (y : ℂ) * I) =
                ((s - y : ℝ) : ℂ) * I := by push_cast; ring
            rw [hsub, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (sub_pos.mpr hs.1)]
            linarith [hs.2]
        have hterm : ∀ i ∈ Finset.range n,
            r i ^ 2 ≤ (K * (β i - α i)) * ((volume (E_i i)).toReal / h) := by
          intro i hi
          obtain ⟨ha₁α, hαβ_le, hβb₁⟩ := hab_mem i hi
          by_cases hr0 : r i = 0
          · rw [hr0, zero_pow two_ne_zero]
            exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hαβ_le))
              (div_nonneg ENNReal.toReal_nonneg hh.1.le)
          · have hr_pos : 0 < r i := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hr0)
            have hr_eq : r i = d i / Real.sqrt 2 - 2 * τ :=
              max_eq_left (by
                by_contra hlt
                push Not at hlt
                exact hr0 (max_eq_right hlt.le))
            have hd_pos : 0 < d i := by
              have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
              have : 0 < d i / Real.sqrt 2 := by linarith
              exact (div_pos_iff_of_pos_right hsq2).mp this
            have hαβ_lt : α i < β i := lt_of_le_of_ne hαβ_le fun heq ↦ by
              rw [hd_eq i, heq, sub_self, norm_zero] at hd_pos
              exact lt_irrefl 0 hd_pos
            let wα := g ((α i : ℂ) + (y : ℂ) * I)
            let wβ := g ((β i : ℂ) + (y : ℂ) * I)
            have hd_sq : d i ^ 2 = (wβ.re - wα.re) ^ 2 + (wβ.im - wα.im) ^ 2 := by
              rw [hd_eq i, Complex.sq_norm, Complex.normSq_apply]
              simp only [sub_re, sub_im, wα, wβ]
              ring
            have hcoord : d i / Real.sqrt 2 ≤ |wβ.re - wα.re| ∨
                d i / Real.sqrt 2 ≤ |wβ.im - wα.im| := by
              by_contra hboth
              push Not at hboth
              have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
              have h1 : (wβ.re - wα.re) ^ 2 < d i ^ 2 / 2 := by
                have hlt : |wβ.re - wα.re| ^ 2 < (d i / Real.sqrt 2) ^ 2 :=
                  pow_lt_pow_left₀ hboth.1 (abs_nonneg _) two_ne_zero
                rwa [sq_abs, div_pow, hsq2] at hlt
              have h2 : (wβ.im - wα.im) ^ 2 < d i ^ 2 / 2 := by
                have hlt : |wβ.im - wα.im| ^ 2 < (d i / Real.sqrt 2) ^ 2 :=
                  pow_lt_pow_left₀ hboth.2 (abs_nonneg _) two_ne_zero
                rwa [sq_abs, div_pow, hsq2] at hlt
              linarith
            have hosc_re : ∀ u ∈ Icc a₁ b₁, ∀ s ∈ Ioo y (y + h),
                |(g ((u : ℂ) + (s : ℂ) * I)).re - (g ((u : ℂ) + (y : ℂ) * I)).re| < τ := by
              intro u hu s hs
              have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm _)
                (by rw [← dist_eq_norm]; exact hosc u hu s hs)
              simpa only [sub_re] using h1
            have hosc_im : ∀ u ∈ Icc a₁ b₁, ∀ s ∈ Ioo y (y + h),
                |(g ((u : ℂ) + (s : ℂ) * I)).im - (g ((u : ℂ) + (y : ℂ) * I)).im| < τ := by
              intro u hu s hs
              have h1 := lt_of_le_of_lt (Complex.abs_im_le_norm _)
                (by rw [← dist_eq_norm]; exact hosc u hu s hs)
              simpa only [sub_im] using h1
            have hα_mem : α i ∈ Icc a₁ b₁ := ⟨ha₁α, hαβ_le.trans hβb₁⟩
            have hβ_mem : β i ∈ Icc a₁ b₁ := ⟨ha₁α.trans hαβ_le, hβb₁⟩
            have hsep_int : ENNReal.ofReal (h * r i) ≤ ∫⁻ z in E_i i, ‖fderiv ℝ f z‖ₑ := by
              rcases hcoord with hre_big | him_big
              · let x₁ := min wα.re wβ.re + τ
                let x₂ := max wα.re wβ.re - τ
                have hx_diff : r i ≤ x₂ - x₁ := by
                  rcases le_total wα.re wβ.re with hle | hle
                  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hre_big
                    simp only [x₁, x₂, min_eq_left hle, max_eq_right hle]; linarith
                  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hre_big
                    simp only [x₁, x₂, min_eq_right hle, max_eq_left hle]; linarith
                have hsep_v : ∀ s ∈ Ioo y (y + h),
                    ((g ((α i : ℂ) + (s : ℂ) * I)).re < x₁ ∧
                      x₂ < (g ((β i : ℂ) + (s : ℂ) * I)).re) ∨
                    ((g ((β i : ℂ) + (s : ℂ) * I)).re < x₁ ∧
                      x₂ < (g ((α i : ℂ) + (s : ℂ) * I)).re) := fun s hs ↦ by
                  have hαs := abs_lt.mp (hosc_re (α i) hα_mem s hs)
                  have hβs := abs_lt.mp (hosc_re (β i) hβ_mem s hs)
                  rcases le_total wα.re wβ.re with hle | hle
                  · left
                    simp only [x₁, x₂, min_eq_left hle, max_eq_right hle, wα, wβ]
                    exact ⟨by linarith [hαs.2], by linarith [hβs.1]⟩
                  · right
                    simp only [x₁, x₂, min_eq_right hle, max_eq_left hle, wα, wβ]
                    exact ⟨by linarith [hβs.2], by linarith [hαs.1]⟩
                exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx_diff hh.1.le)).trans
                  (vertical_line_separation hΩ e he hmaps hleft hright hf.isACLOn
                    hf.ae_differentiableAt hR' hαβ_lt ha₁α hβb₁ hh.1 hyIoo.1.le hyh_le hsep_v)
              · let y₁ := min wα.im wβ.im + τ
                let y₂ := max wα.im wβ.im - τ
                have hy_diff : r i ≤ y₂ - y₁ := by
                  rcases le_total wα.im wβ.im with hle | hle
                  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at him_big
                    simp only [y₁, y₂, min_eq_left hle, max_eq_right hle]; linarith
                  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at him_big
                    simp only [y₁, y₂, min_eq_right hle, max_eq_left hle]; linarith
                have hsep_h : ∀ s ∈ Ioo y (y + h),
                    ((g ((α i : ℂ) + (s : ℂ) * I)).im < y₁ ∧
                      y₂ < (g ((β i : ℂ) + (s : ℂ) * I)).im) ∨
                    ((g ((β i : ℂ) + (s : ℂ) * I)).im < y₁ ∧
                      y₂ < (g ((α i : ℂ) + (s : ℂ) * I)).im) := fun s hs ↦ by
                  have hαs := abs_lt.mp (hosc_im (α i) hα_mem s hs)
                  have hβs := abs_lt.mp (hosc_im (β i) hβ_mem s hs)
                  rcases le_total wα.im wβ.im with hle | hle
                  · left
                    simp only [y₁, y₂, min_eq_left hle, max_eq_right hle, wα, wβ]
                    exact ⟨by linarith [hαs.2], by linarith [hβs.1]⟩
                  · right
                    simp only [y₁, y₂, min_eq_right hle, max_eq_left hle, wα, wβ]
                    exact ⟨by linarith [hβs.2], by linarith [hαs.1]⟩
                exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy_diff hh.1.le)).trans
                  (horizontal_line_separation hΩ e he hmaps hleft hright hf.isACLOn
                    hf.ae_differentiableAt hR' hαβ_lt ha₁α hβb₁ hh.1 hyIoo.1.le hyh_le hsep_h)
            have hE_sub_K : E_i i ⊆ Kset := by
              refine image_mono fun z hz ↦ ?_
              rw [mem_closedComplexRect_iff]
              exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
                ⟨by linarith [hz.2.1, hyIoo.1], by linarith [hz.2.2, hyh_le]⟩⟩
            have hE_fin : volume (E_i i) ≠ ⊤ :=
              ne_top_of_le_ne_top hK_fin (measure_mono hE_sub_K)
            have henergy : ∫⁻ z in E_i i, ‖fderiv ℝ f z‖ₑ ^ 2 ≤
                ENNReal.ofReal (K * (β i - α i) * h) := by
              have hrect_sub : openComplexRect (α i) (β i) y (y + h) ⊆ Ω' := fun z hz ↦ hR' (by
                rw [mem_closedComplexRect_iff]
                exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
                  ⟨by linarith [hz.2.1, hyIoo.1], by linarith [hz.2.2, hyh_le]⟩⟩)
              have h1 := lintegral_fderiv_sq_image_le hK hΩ hmaps hleft hright hf
                (isOpen_openComplexRect _ _ _ _) hrect_sub
              rw [volume_openComplexRect, add_sub_cancel_left] at h1
              rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (sub_nonneg.mpr hαβ_le)),
                ENNReal.ofReal_mul (by linarith), mul_assoc]
              exact h1
            have hsq_enn : ENNReal.ofReal ((h * r i) ^ 2) ≤
                ENNReal.ofReal (K * (β i - α i) * h * (volume (E_i i)).toReal) := by
              calc ENNReal.ofReal ((h * r i) ^ 2)
                  = (ENNReal.ofReal (h * r i)) ^ 2 :=
                      ENNReal.ofReal_pow (mul_nonneg hh.1.le hr_pos.le) 2
                _ ≤ (∫⁻ z in E_i i, ‖fderiv ℝ f z‖ₑ) ^ 2 := pow_le_pow_left' hsep_int 2
                _ ≤ (∫⁻ z in E_i i, ‖fderiv ℝ f z‖ₑ ^ 2) * volume (E_i i) :=
                      lintegral_sq_le_lintegral_sq_mul_measure (measurable_fderiv ℝ f).eNorm
                _ ≤ ENNReal.ofReal (K * (β i - α i) * h) * ENNReal.ofReal (volume (E_i i)).toReal :=
                      by rw [ENNReal.ofReal_toReal hE_fin]; gcongr
                _ = ENNReal.ofReal (K * (β i - α i) * h * (volume (E_i i)).toReal) :=
                      (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith)
                        (sub_nonneg.mpr hαβ_le)) hh.1.le)).symm
            have hsq_real : (h * r i) ^ 2 ≤ K * (β i - α i) * h * (volume (E_i i)).toReal :=
              (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
                (sub_nonneg.mpr hαβ_le)) hh.1.le) ENNReal.toReal_nonneg)).mp hsq_enn
            have hh_ne : h ≠ 0 := hh.1.ne'
            have hdiv : r i ^ 2 * h ^ 2 ≤
                (K * (β i - α i)) * ((volume (E_i i)).toReal / h) * h ^ 2 := by
              have heq1 : (K * (β i - α i)) * ((volume (E_i i)).toReal / h) * h ^ 2 =
                  K * (β i - α i) * h * (volume (E_i i)).toReal := by
                field_simp [hh_ne]
              rw [heq1]
              nlinarith
            exact le_of_mul_le_mul_right hdiv (sq_pos_of_pos hh.1)
        have hcs_sum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
          (fun i hi ↦ mul_nonneg (by linarith) (sub_nonneg.mpr (hab_mem i hi).2.1))
          (fun i _ ↦ div_nonneg ENNReal.toReal_nonneg hh.1.le)
          hterm
        have hsum_vol : ∑ i ∈ Finset.range n, (volume (E_i i)).toReal ≤ A (y + h) - A y := by
          have hE_disj : (Finset.range n : Set ℕ).PairwiseDisjoint E_i := by
            intro i hi j hj hij
            change Disjoint _ _
            rw [disjoint_left]
            rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
            have hw₁Ω' : w₁ ∈ Ω' := hR' (by
              rw [mem_closedComplexRect_iff]
              obtain ⟨h1, _, h3⟩ := hab_mem i hi
              exact ⟨⟨by linarith [hw₁.1.1], by linarith [hw₁.1.2]⟩,
                ⟨by linarith [hw₁.2.1, hyIoo.1], by linarith [hw₁.2.2, hyh_le]⟩⟩)
            have hw₂Ω' : w₂ ∈ Ω' := hR' (by
              rw [mem_closedComplexRect_iff]
              obtain ⟨h1, _, h3⟩ := hab_mem j hj
              exact ⟨⟨by linarith [hw₂.1.1], by linarith [hw₂.1.2]⟩,
                ⟨by linarith [hw₂.2.1, hyIoo.1], by linarith [hw₂.2.2, hyh_le]⟩⟩)
            have hw_eq : w₁ = w₂ := hright.injOn hw₁Ω' hw₂Ω' heq.symm
            subst hw_eq
            exact disjoint_left.mp (hE.2 hi hj hij)
              ⟨hw₁.1.1, hw₁.1.2.le⟩ ⟨hw₂.1.1, hw₂.1.2.le⟩
          have hE_meas : ∀ i ∈ Finset.range n, MeasurableSet (E_i i) := fun i hi ↦ by
            obtain ⟨h1, _, h3⟩ := hab_mem i hi
            refine (isOpen_image_of_homeomorph_inv hΩ e he hleft
              (isOpen_openComplexRect _ _ _ _) fun w hw ↦ hR' ?_).measurableSet
            rw [mem_closedComplexRect_iff]
            exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
              ⟨by linarith [hw.2.1, hyIoo.1], by linarith [hw.2.2, hyh_le]⟩⟩
          let Sy := g '' rectTo y
          let Syh := g '' rectTo (y + h)
          have hrect_y : rectTo y = closedComplexRect a₁ b₁ a₂ y := by
            simp only [rectTo, min_eq_left hyIoo.2.le, max_eq_right hyIoo.1.le]
          have ha₂_yh : a₂ ≤ y + h := by linarith [hyIoo.1, hh.1]
          have hrect_yh : rectTo (y + h) = closedComplexRect a₁ b₁ a₂ (y + h) := by
            simp only [rectTo, min_eq_left hyh_le, max_eq_right ha₂_yh]
          have hSy_meas : MeasurableSet Sy := by
            rw [show Sy = g '' rectTo y from rfl, hrect_y]
            exact ((isCompact_closedComplexRect a₁ b₁ a₂ y).image_of_continuousOn
              (hcont_g.mono (hrect_y ▸ (hrectTo_sub y).trans hR'))).isClosed.measurableSet
          have hdisj_Sy : Disjoint (⋃ i ∈ Finset.range n, E_i i) Sy := by
            rw [disjoint_left]
            rintro _ ⟨_, ⟨i, rfl⟩, ⟨_, ⟨hi, rfl⟩, ⟨w₁, hw₁, rfl⟩⟩⟩ ⟨w₂, hw₂, heq⟩
            rw [hrect_y, mem_closedComplexRect_iff] at hw₂
            have hw₁Ω' : w₁ ∈ Ω' := hR' (by
              rw [mem_closedComplexRect_iff]
              obtain ⟨h1, _, h3⟩ := hab_mem i hi
              exact ⟨⟨by linarith [hw₁.1.1], by linarith [hw₁.1.2]⟩,
                ⟨by linarith [hw₁.2.1, hyIoo.1], by linarith [hw₁.2.2, hyh_le]⟩⟩)
            have hw₂Ω' : w₂ ∈ Ω' :=
              hR' (hrectTo_sub y (by rwa [hrect_y, mem_closedComplexRect_iff]))
            have hw_eq : w₁ = w₂ := hright.injOn hw₁Ω' hw₂Ω' heq.symm
            subst hw_eq
            linarith [hw₁.2.1, hw₂.2.2]
          have hunion_sub : (⋃ i ∈ Finset.range n, E_i i) ∪ Sy ⊆ Syh := by
            refine union_subset (iUnion₂_subset fun i hi ↦ image_mono fun w hw ↦ ?_)
              (image_mono fun w hw ↦ ?_)
            · rw [hrect_yh, mem_closedComplexRect_iff]
              obtain ⟨h1, _, h3⟩ := hab_mem i hi
              exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
                ⟨by linarith [hw.2.1, hyIoo.1], by linarith [hw.2.2]⟩⟩
            · rw [hrect_y, mem_closedComplexRect_iff] at hw
              rw [hrect_yh, mem_closedComplexRect_iff]
              exact ⟨hw.1, ⟨hw.2.1, by linarith [hw.2.2, hh.1]⟩⟩
          have hSyh_fin : volume Syh ≠ ⊤ :=
            ne_top_of_le_ne_top hK_fin (measure_mono (image_mono (hrectTo_sub (y + h))))
          have hvol_le : (∑ i ∈ Finset.range n, volume (E_i i)) + volume Sy ≤ volume Syh := by
            rw [← measure_biUnion_finset hE_disj hE_meas, ← measure_union hdisj_Sy hSy_meas]
            exact measure_mono hunion_sub
          have hSy_fin : volume Sy ≠ ⊤ :=
            ne_top_of_le_ne_top hK_fin (measure_mono (image_mono (hrectTo_sub y)))
          have hsum_fin : ∑ i ∈ Finset.range n, volume (E_i i) ≠ ⊤ :=
            ne_top_of_le_ne_top hSyh_fin ((le_self_add).trans hvol_le)
          have hE_fin_i : ∀ i ∈ Finset.range n, volume (E_i i) ≠ ⊤ := fun i hi ↦
            ne_top_of_le_ne_top hsum_fin
              (Finset.single_le_sum (f := fun j ↦ volume (E_i j)) (fun _ _ ↦ zero_le) hi)
          have hreal_le := ENNReal.toReal_mono hSyh_fin hvol_le
          rw [ENNReal.toReal_add hsum_fin hSy_fin, ENNReal.toReal_sum hE_fin_i] at hreal_le
          dsimp only [A]
          linarith
        calc (∑ i ∈ Finset.range n, r i) ^ 2
            ≤ (∑ i ∈ Finset.range n, K * (β i - α i)) *
                (∑ i ∈ Finset.range n, (volume (E_i i)).toReal / h) := hcs_sum
          _ = (K * L) * ((∑ i ∈ Finset.range n, (volume (E_i i)).toReal) / h) := by
                rw [← Finset.mul_sum, ← hL_eq, ← Finset.sum_div]
          _ ≤ (K * L) * ((A (y + h) - A y) / h) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_vol hh.1.le)
                  (mul_nonneg (by linarith) hL_nonneg)
          _ = (K * L) * (h⁻¹ * (A (y + h) - A y)) := by ring
      have htend : Tendsto (fun h : ℝ ↦ (K * L) * (h⁻¹ * (A (y + h) - A y))) (𝓝[>] 0)
          (𝓝 ((K * L) * deriv A y)) := by
        simpa only [smul_eq_mul] using (hAy.hasDerivAt.tendsto_slope_zero_right).const_mul (K * L)
      have hev : ∀ᶠ h in 𝓝[>] 0,
          (∑ i ∈ Finset.range n, r i) ^ 2 ≤ (K * L) * (h⁻¹ * (A (y + h) - A y)) :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT hh₀_pos) hslope_le
      have hlim : (∑ i ∈ Finset.range n, r i) ^ 2 ≤ (K * L) * deriv A y :=
        ge_of_tendsto htend hev
      exact hlim.trans (by
        have : (K * L) * deriv A y ≤ (K * L) * M :=
          mul_le_mul_of_nonneg_left hAy_le_M (mul_nonneg (by linarith) hL_nonneg)
        linarith)
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp only [n] at hn0
      rw [hn0, Finset.range_zero, Finset.sum_empty, Finset.sum_empty, zero_pow two_ne_zero,
        mul_zero]
    · have hdiv_le : (∑ i ∈ Finset.range n, d i) / Real.sqrt 2 ≤ Real.sqrt (K * M * L) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let τ : ℝ := ε / (2 * (n : ℝ))
        have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hτ : 0 < τ := div_pos hε (by positivity)
        have h1 : (∑ i ∈ Finset.range n, d i) / Real.sqrt 2 - ε ≤
            ∑ i ∈ Finset.range n, max (d i / Real.sqrt 2 - 2 * τ) 0 := by
          have hsum_sub : (∑ i ∈ Finset.range n, d i) / Real.sqrt 2 - ε =
              ∑ i ∈ Finset.range n, (d i / Real.sqrt 2 - 2 * τ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            have hntau : (n : ℝ) * (2 * τ) = ε := by
              dsimp only [τ]
              field_simp [hn_real.ne']
            rw [hntau]
          rw [hsum_sub]
          exact Finset.sum_le_sum fun i _ ↦ le_max_left _ _
        have h2 : ∑ i ∈ Finset.range n, max (d i / Real.sqrt 2 - 2 * τ) 0 ≤
            Real.sqrt (K * M * L) :=
          Real.le_sqrt_of_sq_le (htau_bound τ hτ)
        linarith
      have hsq1 : ((∑ i ∈ Finset.range n, d i) / Real.sqrt 2) ^ 2 ≤ K * M * L := by
        have hnonneg : 0 ≤ (∑ i ∈ Finset.range n, d i) / Real.sqrt 2 :=
          div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Real.sqrt_nonneg 2)
        calc ((∑ i ∈ Finset.range n, d i) / Real.sqrt 2) ^ 2
            ≤ (Real.sqrt (K * M * L)) ^ 2 := pow_le_pow_left₀ hnonneg hdiv_le 2
          _ = K * M * L := Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith) hM_nonneg) hL_nonneg)
      rw [div_pow, Real.sq_sqrt two_pos.le] at hsq1
      linarith
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨ε ^ 2 / (2 * K * M + 1), div_pos (sq_pos_of_pos hε) (by nlinarith), fun E hE hlen ↦ ?_⟩
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range E.1,
      dist (g (((E.2 i).1 : ℂ) + (y : ℂ) * I)) (g (((E.2 i).2 : ℂ) + (y : ℂ) * I)) :=
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hL_nonneg : 0 ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 :=
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hsq := hsq_bound E hE
  have hdenom : 0 < 2 * K * M + 1 := by nlinarith
  have hlt : (∑ i ∈ Finset.range E.1,
      dist (g (((E.2 i).1 : ℂ) + (y : ℂ) * I))
        (g (((E.2 i).2 : ℂ) + (y : ℂ) * I))) ^ 2 < ε ^ 2 := by
    calc (∑ i ∈ Finset.range E.1,
            dist (g (((E.2 i).1 : ℂ) + (y : ℂ) * I)) (g (((E.2 i).2 : ℂ) + (y : ℂ) * I))) ^ 2
        ≤ (2 * K * M) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := hsq
      _ ≤ (2 * K * M + 1) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by nlinarith
      _ < (2 * K * M + 1) * (ε ^ 2 / (2 * K * M + 1)) := mul_lt_mul_of_pos_left hlen hdenom
      _ = ε ^ 2 := mul_div_cancel₀ _ hdenom.ne'
  nlinarith

/-- The inverse `g` of an analytic `K`-quasiconformal homeomorphism `f : Ω → Ω'` is absolutely
continuous on lines (`IsACLOn Ω' g`). -/
theorem isACLOn_inverse_of_isQuasiconformalHomeomorphOn {K : ℝ} (hK : 1 ≤ K) {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {f g : ℂ → ℂ} (hmaps : MapsTo g Ω' Ω)
    (hleft : LeftInvOn g f Ω) (hright : RightInvOn g f Ω')
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    IsACLOn Ω' g := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hR'
  refine ⟨ae_horizontal_ac_inverse hK hΩ hmaps hleft hright hf ha₁ ha₂ hR', ?_⟩
  let Ω'' : Set ℂ := (fun w : ℂ ↦ I * w) ⁻¹' Ω'
  let f' : ℂ → ℂ := fun z ↦ -I * f z
  let g' : ℂ → ℂ := fun w ↦ g (I * w)
  have hf' : IsQuasiconformalHomeomorphOn K f' Ω Ω'' :=
    isQuasiconformalHomeomorphOn_neg_I_mul_comp hΩ' hf
  have hmaps' : MapsTo g' Ω'' Ω := fun w hw ↦ hmaps hw
  have hleft' : LeftInvOn g' f' Ω := fun z hz ↦ by
    simp only [g', f', mul_I_neg_I, hleft hz]
  have hright' : RightInvOn g' f' Ω'' := fun w hw ↦ by
    simp only [g', f', hright hw, neg_I_mul_I]
  have hR'' : closedComplexRect a₂ b₂ (-b₁) (-a₁) ⊆ Ω'' := by
    intro w hw
    rw [mem_closedComplexRect_iff] at hw
    change I * w ∈ Ω'
    refine hR' ?_
    rw [mem_closedComplexRect_iff]
    have hre : (I * w).re = -w.im := by simp
    have him : (I * w).im = w.re := by simp
    rw [hre, him]
    exact ⟨⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩, hw.1⟩
  have hhoriz' := ae_horizontal_ac_inverse hK hΩ hmaps' hleft' hright' hf' ha₂ (by linarith) hR''
  filter_upwards [(measurePreserving_neg_Icc a₁ b₁).quasiMeasurePreserving.ae hhoriz'] with x hx_ac
  have heq : (fun y : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ g' ((y : ℂ) + ((-x : ℝ) : ℂ) * I) := by
    ext y
    simp only [g']
    congr 1
    apply Complex.ext <;> simp
  rwa [heq]

end InverseACL

/-! ### 5. Proof of Ahlfors Inverse Quasiconformality -/

section AhlforsInverseProof

/-- Complete proof under standard Lean axioms of `Complex.ahlfors_inverse_quasiconformal`: the
planar inverse `g` of
an analytic `K`-quasiconformal homeomorphism `f : Ω → Ω'` is an analytic `K`-quasiconformal
homeomorphism from `Ω'` onto `Ω`. -/
theorem ahlfors_inverse_quasiconformal_proof {K : ℝ} (hK : 1 ≤ K) {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {f g : ℂ → ℂ} (hmaps : MapsTo g Ω' Ω)
    (hleft : LeftInvOn g f Ω) (hright : RightInvOn g f Ω')
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    IsQuasiconformalHomeomorphOn K g Ω' Ω := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  have hsymm : ∀ w : Ω', (e.symm w : ℂ) = g w.1 := homeomorph_symm_eq_inv e he hleft
  have hcont_g : ContinuousOn g Ω' := continuousOn_of_homeomorph_inv e he hleft
  have hacl_g : IsACLOn Ω' g :=
    isACLOn_inverse_of_isQuasiconformalHomeomorphOn hK hΩ hΩ' hmaps hleft hright hf
  obtain ⟨S, hS_meas, hSΩ, hS_null, hS_prop⟩ :=
    exists_good_measurable_subset hΩ hf.ae_differentiableAt hf.ae_complexJacobian_pos
      hf.ae_norm_planarWirtingerDerivBar_le
  have hlusin : volume (f '' (Ω \ S)) = 0 :=
    volume_image_eq_zero_of_acl hΩ hΩ' e he hf.isACLOn hf.locallyIntegrableOn
      hf.ae_differentiableAt sdiff_subset hS_null
  have hcompl_null : volume (Ω' \ f '' S) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) hlusin
    refine ⟨g w, ⟨hmaps hw.1, fun hzS ↦ hw.2 ⟨g w, hzS, hright hw.1⟩⟩, hright hw.1⟩
  have hpt : ∀ z ∈ S, DifferentiableAt ℝ g (f z) ∧ 0 < complexJacobian g (f z) ∧
      ‖planarWirtingerDerivBar g (f z)‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv g (f z)‖ ∧
      ‖fderiv ℝ g (f z)‖ ^ 2 ≤ K * (complexJacobian f z)⁻¹ := fun z hz ↦ by
    obtain ⟨hdiffz, hJz, hdilz⟩ := hS_prop z hz
    have hfzΩ' : f z ∈ Ω' := by
      have : f z = (e ⟨z, hSΩ hz⟩ : ℂ) := (he ⟨z, hSΩ hz⟩).symm
      rw [this]
      exact (e ⟨z, hSΩ hz⟩).2
    have hfg_ev : ∀ᶠ w in 𝓝 (f z), f (g w) = w :=
      Filter.mem_of_superset (hΩ'.mem_nhds hfzΩ') hright
    obtain ⟨hdiffg, hdg, hdgbar, hJg⟩ := hasFDerivAt_inverse_of_complexJacobian_pos hdiffz hJz
      (hcont_g.continuousAt (hΩ'.mem_nhds hfzΩ')) (hleft (hSΩ hz)) hfg_ev
    have hJg_pos : 0 < complexJacobian g (f z) := by
      rw [hJg]
      exact inv_pos.mpr hJz
    have hdilg : ‖planarWirtingerDerivBar g (f z)‖ ≤
        beltramiEccentricity K * ‖planarWirtingerDeriv g (f z)‖ := by
      rw [hdgbar, hdg, norm_div, norm_div, norm_neg, norm_conj, Complex.norm_of_nonneg hJz.le,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdilz hJz.le
    have hnormg : ‖fderiv ℝ g (f z)‖ ^ 2 ≤ K * (complexJacobian f z)⁻¹ := by
      rw [← hJg]
      exact opNorm_fderiv_sq_le_mul_complexJacobian hK hdilg
    exact ⟨hdiffg, hJg_pos, hdilg, hnormg⟩
  have hae_img : ∀ᵐ w : ℂ ∂volume.restrict Ω', w ∈ f '' S := by
    rw [ae_iff, Measure.restrict_apply' hΩ'.measurableSet]
    refine measure_mono_null (fun w hw ↦ ?_) hcompl_null
    exact ⟨hw.2, hw.1⟩
  have hdiff_g : ∀ᵐ w : ℂ ∂volume.restrict Ω', DifferentiableAt ℝ g w := by
    filter_upwards [hae_img] with w hw
    rcases hw with ⟨z, hzS, rfl⟩
    exact (hpt z hzS).1
  have hJ_g : ∀ᵐ w : ℂ ∂volume.restrict Ω', 0 < complexJacobian g w := by
    filter_upwards [hae_img] with w hw
    rcases hw with ⟨z, hzS, rfl⟩
    exact (hpt z hzS).2.1
  have hdil_g : ∀ᵐ w : ℂ ∂volume.restrict Ω',
      ‖planarWirtingerDerivBar g w‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv g w‖ := by
    filter_upwards [hae_img] with w hw
    rcases hw with ⟨z, hzS, rfl⟩
    exact (hpt z hzS).2.2.1
  have hloc_g : LocallyIntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ g w‖ ^ 2) Ω' volume := by
    rw [locallyIntegrableOn_iff hΩ'.isLocallyClosed]
    intro C hCΩ' hC_compact
    refine ⟨((measurable_fderiv ℝ g).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hgC_compact : IsCompact (g '' C) := hC_compact.image_of_continuousOn (hcont_g.mono hCΩ')
    let A : Set ℂ := g '' C ∩ S
    have hA_meas : MeasurableSet A := hgC_compact.isClosed.measurableSet.inter hS_meas
    have hC_sdiff_null : volume (C \ f '' A) = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_) hcompl_null
      refine ⟨hCΩ' hw.1, fun hwS ↦ ?_⟩
      rcases hwS with ⟨z, hzS, rfl⟩
      have hzg : z ∈ g '' C := ⟨f z, hw.1, hleft (hSΩ hzS)⟩
      exact hw.2 ⟨z, ⟨hzg, hzS⟩, rfl⟩
    have hC_sub : C ⊆ f '' A ∪ (C \ f '' A) := fun w hw ↦ by
      by_cases hwA : w ∈ f '' A
      · exact Or.inl hwA
      · exact Or.inr ⟨hw, hwA⟩
    have hen_eq : ∀ w : ℂ, ‖‖fderiv ℝ g w‖ ^ 2‖ₑ = ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) := fun w ↦ by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    simp_rw [hen_eq]
    calc ∫⁻ w in C, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2)
        ≤ ∫⁻ w in f '' A ∪ (C \ f '' A), ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) :=
            lintegral_mono_set hC_sub
      _ ≤ (∫⁻ w in f '' A, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2)) +
            ∫⁻ w in C \ f '' A, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) := lintegral_union_le _ _ _
      _ = ∫⁻ w in f '' A, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) := by
            rw [setLIntegral_measure_zero _ _ hC_sdiff_null, add_zero]
      _ = ∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ f z).det| *
            ENNReal.ofReal (‖fderiv ℝ g (f z)‖ ^ 2) :=
            lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA_meas
              (fun z hz ↦ (hS_prop z hz.2).1.hasFDerivAt.hasFDerivWithinAt)
              (hleft.injOn.mono (inter_subset_right.trans hSΩ)) _
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal K := by
            refine lintegral_mono_ae ((ae_restrict_iff' hA_meas).mpr
              (Eventually.of_forall fun z hz ↦ ?_))
            have hJz : 0 < complexJacobian f z := (hS_prop z hz.2).2.1
            have hdet : |(fderiv ℝ f z).det| = complexJacobian f z := by
              change |LinearMap.det (fderiv ℝ f z).toLinearMap| = _
              rw [det_fderiv_eq_complexJac, abs_of_pos hJz]
            rw [hdet, ← ENNReal.ofReal_mul hJz.le]
            refine ENNReal.ofReal_le_ofReal ?_
            calc complexJacobian f z * ‖fderiv ℝ g (f z)‖ ^ 2
                ≤ complexJacobian f z * (K * (complexJacobian f z)⁻¹) :=
                  mul_le_mul_of_nonneg_left (hpt z hz.2).2.2.2 hJz.le
              _ = K := by field_simp [hJz.ne']
      _ = ENNReal.ofReal K * volume A := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal K * volume (g '' C) := by gcongr; exact inter_subset_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgC_compact.measure_lt_top
  exact ⟨hK, ⟨e.symm, hsymm⟩, hacl_g, hloc_g, hdiff_g, hJ_g, hdil_g⟩

end AhlforsInverseProof

end Complex
