module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiLuzin
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiDivergence
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# proof of Ahlfors–Bers–Morrey Möbius rigidity (under standard Lean axioms)

This module proves `Complex.ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux` in Lean with
standard axioms
(using only `{propext, Classical.choice, Quot.sound}`), bypassing the unproved inverse-QC
megatheorem via:

1. Planar change of variables via Courant–Lebesgue and Luzin `(N)` (`BeltramiLuzin`),
2. Pullback `W^{1,2}` null-Lagrangian divergence identity (`BeltramiDivergence`),
3. Weyl's lemma (`TauCeti.HasWeakConjWirtingerDerivOn.differentiableOn`) to deduce that
   `h := planarRestriction (Ψ ∘ Φ⁻¹)` is holomorphic on `{w : ℂ | (Ψ ∘ Φ⁻¹) w ≠ ∞}`,
4. Classification of holomorphic homeomorphisms of the Riemann sphere `OnePoint ℂ` as
   nondegenerate Möbius transformations (`Differentiable.exists_eq_mul_add_of_injective` +
   removable singularity at a pole).
-/

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal

namespace Complex

/-! ### Step 4 & Step 5: Classification of conformal automorphisms of `OnePoint ℂ` -/

section ConformalAutomorphisms

/-- A holomorphic homeomorphism `H : OnePoint ℂ ≃ₜ OnePoint ℂ` fixing `∞` is affine on `ℂ`. -/
private theorem exists_affine_of_differentiable_fix_infty {H : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hinf : H OnePoint.infty = OnePoint.infty)
    (hdiff : DifferentiableOn ℂ (planarRestriction H) Set.univ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ q : OnePoint ℂ, H q = mobiusMap a b 0 1 q := by
  let e : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty H hinf
  have hd : Differentiable ℂ (e : ℂ → ℂ) := differentiableOn_univ.mp hdiff
  obtain ⟨a, b, ha, heq⟩ := hd.exists_eq_mul_add_of_injective e.injective
  refine ⟨a, b, ha, fun q ↦ ?_⟩
  induction q using OnePoint.rec with
  | infty => simp [hinf, mobiusMap_infty]
  | coe z =>
    have hz_ne : H z ≠ OnePoint.infty := fun h ↦
      OnePoint.coe_ne_infty z (H.injective (h.trans hinf.symm))
    have hval : planarRestriction H z = a * z + b := heq z
    rw [← coe_planarRestriction_of_ne_infty hz_ne, hval, mobiusMap_coe]
    simp

/-- Every homeomorphism `H : OnePoint ℂ ≃ₜ OnePoint ℂ` whose planar restriction is holomorphic on
`{w : ℂ | H w ≠ ∞}` is a nondegenerate Möbius transformation. -/
private theorem exists_mobiusMap_of_differentiableOn_planarRestriction
    {H : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hdiff : DifferentiableOn ℂ (planarRestriction H) {w : ℂ | H w ≠ OnePoint.infty}) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ q : OnePoint ℂ, H q = mobiusMap a b c d q := by
  by_cases hinf : H OnePoint.infty = OnePoint.infty
  · have hdom : {w : ℂ | H w ≠ OnePoint.infty} = Set.univ :=
      Set.eq_univ_of_forall fun w h ↦
        OnePoint.coe_ne_infty w (H.injective (h.trans hinf.symm))
    obtain ⟨a, b, ha, hmob⟩ := exists_affine_of_differentiable_fix_infty hinf (hdom ▸ hdiff)
    exact ⟨a, b, 0, 1, by simpa using ha, hmob⟩
  · obtain ⟨c₀, hc₀⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    have hdetM : (0 : ℂ) * (-c₀) - 1 * 1 ≠ 0 := by norm_num
    let M : OnePoint ℂ ≃ₜ OnePoint ℂ := mobiusHomeomorph hdetM
    let H' : OnePoint ℂ ≃ₜ OnePoint ℂ := H.trans M
    have hM_coe (u : ℂ) : M u =
        if u - c₀ = 0 then OnePoint.infty else (((u - c₀)⁻¹ : ℂ) : OnePoint ℂ) := by
      change mobiusMap 0 1 1 (-c₀) u = _
      simp [mobiusMap_coe, sub_eq_add_neg]
    have hM_inf : M OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := by
      change mobiusMap 0 1 1 (-c₀) OnePoint.infty = _
      simp [mobiusMap_infty]
    have hH'_inf : H' OnePoint.infty = OnePoint.infty := by
      change M (H OnePoint.infty) = OnePoint.infty
      rw [← hc₀, hM_coe, sub_self, ite_eq_left rfl]
    have hsymm_ne : H.symm OnePoint.infty ≠ OnePoint.infty := fun h ↦
      hinf (H.symm.injective (by rw [H.symm_apply_apply, h]))
    obtain ⟨w₀, hw₀⟩ := OnePoint.ne_infty_iff_exists.mp hsymm_ne
    have hHw₀ : H w₀ = OnePoint.infty := by rw [hw₀, H.apply_symm_apply]
    have hH'_diff_punct : DifferentiableOn ℂ (planarRestriction H') ({w₀}ᶜ) := by
      intro w hw
      have hw_ne : w ≠ w₀ := mem_compl_singleton_iff.mp hw
      have hHw_ne_inf : H w ≠ OnePoint.infty := fun h ↦
        hw_ne (OnePoint.coe_injective (H.injective (h.trans hHw₀.symm)))
      have hHw_ne_c₀ : planarRestriction H w ≠ c₀ := fun h ↦ by
        have h1 : H w = H OnePoint.infty := by
          rw [← coe_planarRestriction_of_ne_infty hHw_ne_inf, h, hc₀]
        exact OnePoint.coe_ne_infty w (H.injective h1)
      have hloc : (fun u ↦ (planarRestriction H u - c₀)⁻¹) =ᶠ[𝓝 w] planarRestriction H' := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu
        have hu_ne : u ≠ w₀ := mem_compl_singleton_iff.mp hu
        have hHu_ne_inf : H u ≠ OnePoint.infty := fun h ↦
          hu_ne (OnePoint.coe_injective (H.injective (h.trans hHw₀.symm)))
        have hHu_ne_c₀ : planarRestriction H u ≠ c₀ := fun h ↦ by
          have h1 : H u = H OnePoint.infty := by
            rw [← coe_planarRestriction_of_ne_infty hHu_ne_inf, h, hc₀]
          exact OnePoint.coe_ne_infty u (H.injective h1)
        have hHu' : H' u = (((planarRestriction H u - c₀)⁻¹ : ℂ) : OnePoint ℂ) := by
          change M (H u) = _
          rw [← coe_planarRestriction_of_ne_infty hHu_ne_inf, hM_coe,
            ite_eq_right (sub_ne_zero.mpr hHu_ne_c₀)]
        exact (planarRestriction_of_eq_coe hHu').symm
      have hdom_open : IsOpen {u : ℂ | H u ≠ OnePoint.infty} :=
        isOpen_compl_singleton.preimage (H.continuous.comp OnePoint.continuous_coe)
      have hd_at : DifferentiableAt ℂ (fun u ↦ (planarRestriction H u - c₀)⁻¹) w :=
        ((hdiff.differentiableAt (hdom_open.mem_nhds hHw_ne_inf)).sub_const c₀).inv
          (sub_ne_zero.mpr hHw_ne_c₀)
      exact (hd_at.congr_of_eventuallyEq hloc.symm).differentiableWithinAt
    have hH'_diff : DifferentiableOn ℂ (planarRestriction H') Set.univ := by
      have hcont_w₀ : ContinuousAt (planarRestriction H') w₀ := by
        apply continuousAt_planarRestriction H'
        change M (H w₀) ≠ OnePoint.infty
        rw [hHw₀, hM_inf]
        exact OnePoint.coe_ne_infty 0
      obtain ⟨δ, hδ, hδ_bdd⟩ := Metric.continuousAt_iff.mp hcont_w₀ 1 one_pos
      have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove
        (f := planarRestriction H') (s := Metric.ball w₀ δ) (c := w₀)
        (Metric.ball_mem_nhds w₀ hδ)
        (hH'_diff_punct.mono fun u hu ↦ hu.2) ?_
      · have hlim : limUnder (𝓝[≠] w₀) (planarRestriction H') = planarRestriction H' w₀ :=
          (hcont_w₀.mono_left nhdsWithin_le_nhds).limUnder_eq
        have heq : Function.update (planarRestriction H') w₀
            (limUnder (𝓝[≠] w₀) (planarRestriction H')) = planarRestriction H' := by
          ext u; by_cases hu : u = w₀ <;> simp [hu, hlim]
        rw [heq] at hupd
        intro u _
        by_cases hu : u = w₀
        · rw [hu]
          exact (hupd.differentiableAt (Metric.ball_mem_nhds w₀ hδ)).differentiableWithinAt
        · exact (hH'_diff_punct.differentiableAt
            (isOpen_compl_singleton.mem_nhds hu)).differentiableWithinAt
      · refine ⟨‖planarRestriction H' w₀‖ + 1, ?_⟩
        rintro _ ⟨u, ⟨hu_ball, _⟩, rfl⟩
        have hlt := hδ_bdd hu_ball
        rw [dist_eq_norm] at hlt
        have htri : ‖planarRestriction H' u‖ ≤
            ‖planarRestriction H' u - planarRestriction H' w₀‖ + ‖planarRestriction H' w₀‖ :=
          norm_le_norm_sub_add _ _
        dsimp only [Function.comp_apply]
        linarith
    obtain ⟨a', b', ha', hmob'⟩ := exists_affine_of_differentiable_fix_infty hH'_inf hH'_diff
    have hdet_res : (c₀ * a') * b' - (c₀ * b' + 1) * a' ≠ 0 := by
      have heq : (c₀ * a') * b' - (c₀ * b' + 1) * a' = -a' := by ring
      rw [heq]
      exact neg_ne_zero.mpr ha'
    refine ⟨c₀ * a', c₀ * b' + 1, a', b', hdet_res, fun q ↦ ?_⟩
    have hM_inv (p : OnePoint ℂ) : H p = M.symm (H' p) := by
      change H p = M.symm (M (H p))
      rw [M.symm_apply_apply]
    have hMsymm_eq (p : OnePoint ℂ) : M.symm p = mobiusMap (-c₀) (-1) (-1) 0 p := rfl
    rw [hM_inv q, hmob' q, hMsymm_eq]
    induction q using OnePoint.rec with
    | infty =>
      simp only [mobiusMap_infty, ↓reduceIte, ha']
      rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 0), neg_div_neg_eq, div_one,
        mul_div_cancel_right₀ c₀ ha']
    | coe z =>
      simp only [mobiusMap_coe, zero_mul, zero_add, one_ne_zero, ↓reduceIte, div_one]
      by_cases hden : a' * z + b' = 0
      · simp [hden]
      · have hneg_den : (-1 : ℂ) * (a' * z + b') + 0 ≠ 0 := by
          simpa using neg_ne_zero.mpr hden
        rw [ite_eq_right hneg_den, ite_eq_right hden]
        congr 1
        rw [div_eq_div_iff hneg_den hden]
        ring

end ConformalAutomorphisms

/-! ### Main theorem: Ahlfors–Bers–Morrey `PSL₂(ℂ)` Möbius rigidity -/

section MainRigidity

/-- Pure-proof under standard Lean axioms of
`Complex.ahlforsBersMorrey_measurableRiemann_mobius_rigidity`. -/
public theorem ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    {Φ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsNormalizedSphericalBeltramiSolution k₁ μ Φ)
    (hΨ : IsSphericalBeltramiSolution k₂ μ Ψ) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ p : OnePoint ℂ, Ψ p = mobiusMap a b c d (Φ p) := by
  let f : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  let g : ℂ → ℂ := planarRestriction Ψ
  let U : Set ℂ := {z : ℂ | Ψ z ≠ OnePoint.infty}
  have hU_open : IsOpen U :=
    isOpen_compl_singleton.preimage (Ψ.continuous.comp OnePoint.continuous_coe)
  let U_opens : Opens ℂ := ⟨U, hU_open⟩
  let H : OnePoint ℂ ≃ₜ OnePoint ℂ := Φ.symm.trans Ψ
  let h : ℂ → ℂ := planarRestriction H
  let V : Set ℂ := {w : ℂ | H w ≠ OnePoint.infty}
  have hV_open : IsOpen V :=
    isOpen_compl_singleton.preimage (H.continuous.comp OnePoint.continuous_coe)
  let V_opens : Opens ℂ := ⟨V, hV_open⟩
  have hΦ_dom : {z : ℂ | Φ z ≠ OnePoint.infty} = Set.univ :=
    Set.eq_univ_of_forall fun z h0 ↦
      OnePoint.coe_ne_infty z (Φ.injective (h0.trans hΦ.map_infty.symm))
  have hf_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k₁) f Set.univ Set.univ := by
    have h1 := hΦ.1.2.1
    rw [hΦ_dom] at h1
    have himg : planarRestriction Φ '' Set.univ = Set.univ :=
      Set.image_univ_of_surjective f.surjective
    rwa [himg] at h1
  have hf_beltrami : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z := by
    have h1 := hΦ.1.2.2
    rw [hΦ_dom, Measure.restrict_univ] at h1
    exact h1
  have hg_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k₂) g U (g '' U) := hΨ.2.1
  have hg_beltrami : ∀ᵐ z : ℂ ∂volume.restrict U,
      planarWirtingerDerivBar g z = μ z * planarWirtingerDeriv g z := hΨ.2.2
  have hV_eq : V = f '' U := by
    ext w
    constructor
    · intro hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      have hΦ_eq : Φ (f.symm w) = (w : OnePoint ℂ) := by
        have h1 := coe_planarRestriction_of_ne_infty (Φ := Φ) (z := f.symm w)
          (fun h0 ↦ OnePoint.coe_ne_infty _ (Φ.injective (h0.trans hΦ.map_infty.symm)))
        have h2 : planarRestriction Φ (f.symm w) = w := f.apply_symm_apply w
        rw [h2] at h1
        exact h1.symm
      change Ψ (f.symm w) ≠ OnePoint.infty
      have hH_eq : H w = Ψ (f.symm w) := by
        change Ψ (Φ.symm w) = Ψ (f.symm w)
        rw [← hΦ_eq, Φ.symm_apply_apply]
      rwa [← hH_eq]
    · rintro ⟨z, hzU, rfl⟩
      have hΦz : Φ z = (f z : OnePoint ℂ) :=
        (coe_planarRestriction_of_ne_infty (Φ := Φ) (z := z)
          (fun h0 ↦ OnePoint.coe_ne_infty z (Φ.injective (h0.trans hΦ.map_infty.symm)))).symm
      change Ψ (Φ.symm (f z)) ≠ OnePoint.infty
      rwa [← hΦz, Φ.symm_apply_apply]
  have hhf_eq : ∀ z ∈ U, h (f z) = g z := fun z _ ↦ by
    have hΦz : Φ z = (f z : OnePoint ℂ) :=
      (coe_planarRestriction_of_ne_infty (Φ := Φ) (z := z)
        (fun h0 ↦ OnePoint.coe_ne_infty z (Φ.injective (h0.trans hΦ.map_infty.symm)))).symm
    change planarRestriction H (f z) = planarRestriction Ψ z
    simp only [planarRestriction_apply, H, Homeomorph.trans_apply, ← hΦz, Φ.symm_apply_apply]
  have hh_cont : ContinuousOn h V := fun w hw ↦
    (continuousAt_planarRestriction H hw).continuousWithinAt
  have hg_cont : ContinuousOn g U := fun z hz ↦
    (continuousAt_planarRestriction Ψ hz).continuousWithinAt
  -- Weak derivatives of `f` and `g` on `U`.
  have hf_weak : TauCeti.HasWeakFDerivOn volume U_opens f (fderiv ℝ f) :=
    hasWeakFDerivOn_of_acl f.continuous.continuousOn (hf_qc.isACLOn.mono (subset_univ _))
      (hf_qc.locallyIntegrableOn.mono_set (subset_univ _))
      (ae_restrict_of_ae_restrict_of_subset (subset_univ _) hf_qc.ae_differentiableAt)
  have hg_weak : TauCeti.HasWeakFDerivOn volume U_opens g (fderiv ℝ g) :=
    hasWeakFDerivOn_of_acl hg_cont hg_qc.isACLOn hg_qc.locallyIntegrableOn
      hg_qc.ae_differentiableAt
  -- Show `HasWeakConjWirtingerDerivOn volume V_opens h 0`.
  have hweak_hol : TauCeti.HasWeakConjWirtingerDerivOn volume V_opens h 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.mpr
      ⟨inferInstance, hh_cont.locallyIntegrableOn hV_open.measurableSet,
        locallyIntegrableOn_zero, ?_⟩
    intro φ
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    let φℂ : ℂ → ℂ := fun w ↦ ((φ : ℂ → ℝ) w : ℂ)
    have hφℂ_cd : ContDiff ℝ ∞ φℂ := Complex.ofRealCLM.contDiff.comp φ.contDiff
    have hφℂ_dbar (w : ℂ) :
        2 * planarWirtingerDerivBar φℂ w =
          Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w 1) +
            I * Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w I) := by
      rw [planarWirtingerDerivBar_eq_fderiv]
      have hfd (v : ℂ) : fderiv ℝ φℂ w v = Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w v) := by
        have hd := (φ.contDiff.differentiable (by simp) w).hasFDerivAt
        have h1 : fderiv ℝ φℂ w = Complex.ofRealCLM.comp (fderiv ℝ (φ : ℂ → ℝ) w) :=
          (Complex.ofRealCLM.hasFDerivAt.comp w hd).fderiv
        have h2 := (hd.hasLineDerivAt v).lineDeriv
        simpa [h2] using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) h1
      rw [hfd 1, hfd I]
      ring
    have hLHS_eq :
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • h w ∂volume) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • h w ∂volume) =
        2 * ∫ w in V, planarWirtingerDerivBar φℂ w * h w ∂volume := by
      have hh_loc : LocallyIntegrableOn h V_opens volume :=
        hh_cont.locallyIntegrableOn hV_open.measurableSet
      have hint1 : IntegrableOn (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w 1 • h w)
          (V_opens : Set ℂ) volume :=
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hh_loc φ 1).integrableOn
      have hintI : IntegrableOn (fun w ↦ I • (lineDeriv ℝ (φ : ℂ → ℝ) w I • h w))
          (V_opens : Set ℂ) volume :=
        ((TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hh_loc φ I).smul I).integrableOn
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := V_opens) φ 1,
        ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := V_opens) φ I,
        ← integral_smul, ← integral_add hint1 hintI, ← integral_const_mul]
      refine setIntegral_congr_fun hV_open.measurableSet fun w _ ↦ ?_
      simp only [Complex.real_smul, smul_eq_mul]
      calc Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w 1) * h w +
            I * (Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w I) * h w)
          = (Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w 1) +
              I * Complex.ofReal (lineDeriv ℝ (φ : ℂ → ℝ) w I)) * h w := by ring
        _ = 2 * (planarWirtingerDerivBar φℂ w * h w) := by rw [← hφℂ_dbar w]; ring
    rw [hLHS_eq]
    suffices hzero : ∫ w in V, planarWirtingerDerivBar φℂ w * h w ∂volume = 0 by
      rw [hzero, mul_zero]
    -- Change of variables from `V = f '' U` to `U`.
    rw [hV_eq, setIntegral_image_eq_complexJacobian hf_qc hU_open]
    have hpull_eq :
        ∫ z in U, (complexJacobian f z : ℂ) * (planarWirtingerDerivBar φℂ (f z) * h (f z))
          ∂volume =
        ∫ z in U, (complexJacobian f z : ℂ) * planarWirtingerDerivBar φℂ (f z) * g z ∂volume := by
      refine setIntegral_congr_fun hU_open.measurableSet fun z hz ↦ ?_
      rw [hhf_eq z hz, mul_assoc]
    rw [hpull_eq]
    -- Build `ψ := g * (φℂ ∘ f)` in `W^{1,2}_loc(U)` with compact support in `U`.
    let ψ : ℂ → ℂ := fun z ↦ g z * φℂ (f z)
    let Dφf : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ (fderiv ℝ φℂ (f z)).comp (fderiv ℝ f z)
    let Dψ : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
      (ContinuousLinearMap.mul ℝ ℂ).precompL ℂ (fderiv ℝ g z) (φℂ (f z)) +
        (ContinuousLinearMap.mul ℝ ℂ).precompR ℂ (g z) (Dφf z)
    have hφf_weak : TauCeti.HasWeakFDerivOn volume U_opens (fun z ↦ φℂ (f z)) Dφf :=
      hf_weak.contDiff_comp f.continuous.continuousOn (hφℂ_cd.of_le (by simp))
    have hDφf_L2 : ∀ K, IsCompact K → K ⊆ U → MemLp Dφf 2 (volume.restrict K) := by
      intro K hK hKU
      have hDfK := memLp_two_fderiv_of_locallyIntegrableOn_sq
        (hf_qc.locallyIntegrableOn.mono_set (subset_univ _)) hK hKU
      have hcont_dφ : Continuous (fun z ↦ fderiv ℝ φℂ (f z)) :=
        (hφℂ_cd.continuous_fderiv (by simp)).comp f.continuous
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_dφ.continuousOn
      have hmeas : AEStronglyMeasurable Dφf (volume.restrict K) :=
        (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂.comp_aestronglyMeasurable₂
          hcont_dφ.aestronglyMeasurable (measurable_fderiv ℝ f).aestronglyMeasurable
      refine ((hDfK.norm).const_mul (max C 0)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_left C 0)) (norm_nonneg _))
    have hψ_weak : TauCeti.HasWeakFDerivOn volume U_opens ψ Dψ := by
      have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
      have hinv : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
      exact hg_weak.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℂ)
        hp2 hp2 hp2 hp2 hinv hinv hinv hφf_weak
        (fun K hK hKU ↦ memLp_two_of_continuousOn hg_cont hK hKU)
        (fun K hK hKU ↦ memLp_two_fderiv_of_locallyIntegrableOn_sq hg_qc.locallyIntegrableOn hK hKU)
        (fun K hK _ ↦ memLp_two_of_continuousOn
          (hφℂ_cd.continuous.comp f.continuous).continuousOn hK (subset_univ _))
        hDφf_L2
    have hψ_L2 : ∀ K, IsCompact K → K ⊆ U → MemLp ψ 2 (volume.restrict K) := fun K hK hKU ↦
      memLp_two_of_continuousOn
        (hg_cont.mul (hφℂ_cd.continuous.comp f.continuous).continuousOn) hK hKU
    have hDψ_L2 : ∀ K, IsCompact K → K ⊆ U → MemLp Dψ 2 (volume.restrict K) := by
      intro K hK hKU
      have hDgK := memLp_two_fderiv_of_locallyIntegrableOn_sq hg_qc.locallyIntegrableOn hK hKU
      have hDφfK := hDφf_L2 K hK hKU
      have hcont1 : ContinuousOn (fun z ↦ φℂ (f z)) K :=
        (hφℂ_cd.continuous.comp f.continuous).continuousOn
      have hcont2 : ContinuousOn g K := hg_cont.mono hKU
      obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hcont1
      obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hcont2
      let Bmul := ContinuousLinearMap.mul ℝ ℂ
      have hterm1 : MemLp (fun z ↦ Bmul.precompL ℂ (fderiv ℝ g z) (φℂ (f z))) 2
          (volume.restrict K) := by
        have hmeas : AEStronglyMeasurable (fun z ↦ Bmul.precompL ℂ (fderiv ℝ g z) (φℂ (f z)))
            (volume.restrict K) :=
          (Bmul.precompL ℂ).continuous₂.comp_aestronglyMeasurable₂
            (measurable_fderiv ℝ g).aestronglyMeasurable
            (hcont1.aestronglyMeasurable hK.measurableSet)
        refine ((hDgK.norm).const_mul (‖Bmul.precompL ℂ‖ * max C₁ 0)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        calc ‖Bmul.precompL ℂ (fderiv ℝ g z) (φℂ (f z))‖
            ≤ ‖Bmul.precompL ℂ‖ * ‖fderiv ℝ g z‖ * ‖φℂ (f z)‖ :=
              ContinuousLinearMap.le_opNorm₂ (Bmul.precompL ℂ) _ _
          _ ≤ ‖Bmul.precompL ℂ‖ * ‖fderiv ℝ g z‖ * max C₁ 0 :=
              mul_le_mul_of_nonneg_left ((hC₁ z hz).trans (le_max_left C₁ 0)) (by positivity)
          _ = ‖Bmul.precompL ℂ‖ * max C₁ 0 * ‖fderiv ℝ g z‖ := by ring
      have hterm2 : MemLp (fun z ↦ Bmul.precompR ℂ (g z) (Dφf z)) 2 (volume.restrict K) := by
        have hmeas : AEStronglyMeasurable (fun z ↦ Bmul.precompR ℂ (g z) (Dφf z))
            (volume.restrict K) :=
          (Bmul.precompR ℂ).continuous₂.comp_aestronglyMeasurable₂
            (hcont2.aestronglyMeasurable hK.measurableSet) hDφfK.aestronglyMeasurable
        refine ((hDφfK.norm).const_mul (‖Bmul.precompR ℂ‖ * max C₂ 0)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        calc ‖Bmul.precompR ℂ (g z) (Dφf z)‖
            ≤ ‖Bmul.precompR ℂ‖ * ‖g z‖ * ‖Dφf z‖ :=
              ContinuousLinearMap.le_opNorm₂ (Bmul.precompR ℂ) _ _
          _ ≤ ‖Bmul.precompR ℂ‖ * max C₂ 0 * ‖Dφf z‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((hC₂ z hz).trans (le_max_left C₂ 0)) (norm_nonneg _))
                (norm_nonneg _)
      exact hterm1.add hterm2
    have hψ_tsupp_sub : tsupport ψ ⊆ f ⁻¹' tsupport (φ : ℂ → ℝ) := by
      refine closure_minimal ?_ ((isClosed_tsupport _).preimage f.continuous)
      intro z hz
      have hφ_ne : (φ : ℂ → ℝ) (f z) ≠ 0 := fun h0 ↦ hz (by simp [ψ, φℂ, h0])
      exact subset_tsupport _ hφ_ne
    have hKψ_cpt : IsCompact (f ⁻¹' tsupport (φ : ℂ → ℝ)) :=
      f.isCompact_preimage.mpr φ.hasCompactSupport
    have hψ_cpt : HasCompactSupport ψ :=
      hKψ_cpt.of_isClosed_subset (isClosed_tsupport ψ) hψ_tsupp_sub
    have hψ_supp_U : tsupport ψ ⊆ U := by
      intro z hz
      have hfz : f z ∈ V := φ.tsupport_subset (hψ_tsupp_sub hz)
      rw [hV_eq] at hfz
      obtain ⟨z', hz', hfeq⟩ := hfz
      rwa [f.injective hfeq] at hz'
    have hnull := setIntegral_nullLagrangian_eq_zero hf_weak hψ_weak
      (fun K hK _ ↦ memLp_two_of_continuousOn f.continuous.continuousOn hK (subset_univ _))
      (fun K hK hKU ↦ memLp_two_fderiv_of_locallyIntegrableOn_sq
        (hf_qc.locallyIntegrableOn.mono_set (subset_univ _)) hK hKU)
      hψ_L2 hDψ_L2 hψ_cpt hψ_supp_U
    have hae_cancel : ∀ᵐ z ∂volume.restrict U,
        (complexJacobian f z : ℂ) * planarWirtingerDerivBar φℂ (f z) * g z =
        (I / 2) * (fderiv ℝ f z 1 * Dψ z I - fderiv ℝ f z I * Dψ z 1) := by
      filter_upwards [ae_restrict_of_ae hf_beltrami, hg_beltrami] with z hfb hgb
      exact (wirtinger_pullback_cancellation hfb hgb).symm
    change ∫ z in U, (fderiv ℝ f z 1 * Dψ z I - fderiv ℝ f z I * Dψ z 1) ∂volume = 0 at hnull
    rw [setIntegral_congr_ae hU_open.measurableSet
      ((ae_restrict_iff' hU_open.measurableSet).mp hae_cancel),
      integral_const_mul, hnull, mul_zero]
  -- Step 4: Weyl's lemma gives `DifferentiableOn ℂ h V`.
  have hh_diff : DifferentiableOn ℂ h V := hweak_hol.differentiableOn hh_cont
  -- Step 5: Classify `H = Φ.symm.trans Ψ` as a nondegenerate Möbius transformation.
  obtain ⟨a, b, c, d, hdet, hmob⟩ := exists_mobiusMap_of_differentiableOn_planarRestriction hh_diff
  refine ⟨a, b, c, d, hdet, fun p ↦ ?_⟩
  have h1 := hmob (Φ p)
  simpa [H] using h1

end MainRigidity

end Complex
