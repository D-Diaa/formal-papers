module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCauchy
public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyPoisson
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hahn–Banach Dual Potential and Bounded Exponential on Real Denjoy Domains

Given a compact set $E \subset \mathbb{R}$ of positive Lebesgue measure, a basepoint
$\zeta \in \mathbb{C}_+$, and a finite Carleson measure $\mu$ supported $\mu$-a.e. on
$\{w \in \mathbb{C}_+ : \omega(E, w) \ge \varepsilon_1\}$ whose shifted Poisson potential
$\widetilde{\Phi}_{\mu, \zeta}$ is bounded and measurable on $E$, we construct via the
Hahn–Banach theorem on $L^2(E, \mathbb{R})$ a bounded measurable function $\theta : E \to [-1, 1]$
and an analytic exponential $G(z) = \exp(U(\zeta) - U(z))$ on $\mathbb{C} \setminus E$
satisfying $G(\zeta) = 1$, $\|G(z)\| \le e$ everywhere on $\mathbb{C} \setminus E$, and
$$\|G_\pm(x)\| \le \exp\!\left(1 - \frac{1}{C_B M}\,\widetilde{\Phi}_{\mu,\zeta}(x)\right)$$
for almost every $x \in E$.

## Main results

- `Complex.Denjoy.exists_denjoy_potential_exp`: existence of the bounded analytic exponential $G$
  with the required normalization, uniform bound $e$, and boundary decay on $E$.
-/

open Complex Filter MeasureTheory Set Topology
open PaperLib.Analysis.Complex
open scoped ENNReal

namespace Complex.Denjoy

/-! ### Section 1: Auxiliary $L^2(E)$ and Riesz-transform helpers -/

private lemma im_inv_ofReal_sub_eq (t : ℝ) (z : ℂ) :
    (((t : ℂ) - z)⁻¹).im = z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    neg_neg]
  ring

private lemma re_inv_ofReal_sub_eq (t : ℝ) (z : ℂ) :
    (((t : ℂ) - z)⁻¹).re = (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring

private lemma memLp_indicator_ofReal_of_memLp_restrict {E : Set ℝ} (hE : MeasurableSet E)
    {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict E)) :
    MemLp (E.indicator fun t : ℝ ↦ (h t : ℂ)) 2 (volume : Measure ℝ) := by
  rw [memLp_indicator_iff_restrict hE.nullMeasurableSet]
  exact Complex.ofRealCLM.comp_memLp' hh

private lemma memLp_restrict_re_of_memLp_complex {E : Set ℝ}
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ (f t).re) 2 (volume.restrict E) :=
  (Complex.reCLM.comp_memLp' hf).restrict E

private lemma integrableOn_mul_of_memLp_two {E : Set ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict E)) (hg : MemLp g 2 (volume.restrict E)) :
    IntegrableOn (fun t : ℝ ↦ f t * g t) E volume := by
  have h := hg.integrable_mul hf
  exact h.congr (.of_forall fun _ ↦ mul_comm _ _)

private lemma ae_le_zero_of_integral_mul_nonpos {E : Set ℝ} (hE : IsCompact E) {D : ℝ → ℝ}
    (hD : IntegrableOn D E volume)
    (hle : ∀ (h : Lp ℝ 2 (volume.restrict E)),
      (∀ᵐ x ∂(volume.restrict E), 0 ≤ h x) → ∫ x in E, D x * h x ≤ 0) :
    ∀ᵐ x ∂(volume.restrict E), D x ≤ 0 := by
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  let Dm : ℝ → ℝ := hD.aestronglyMeasurable.mk D
  have hDm_sm : StronglyMeasurable Dm := hD.aestronglyMeasurable.stronglyMeasurable_mk
  have hDm_ae : D =ᵐ[volume.restrict E] Dm := hD.aestronglyMeasurable.ae_eq_mk
  let S : Set ℝ := {x : ℝ | 0 < Dm x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hDm_sm.measurable
  have h1_mem : MemLp (S.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (volume.restrict E) :=
    MemLp.of_bound (stronglyMeasurable_const.indicator hS_meas).aestronglyMeasurable 1
      (.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
  let h : Lp ℝ 2 (volume.restrict E) := h1_mem.toLp _
  have hh_nn : ∀ᵐ x ∂(volume.restrict E), 0 ≤ h x := by
    filter_upwards [h1_mem.coeFn_toLp] with x hx
    rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]
  have hint_le : ∫ x in E, D x * h x ≤ 0 := hle h hh_nn
  have hmul_eq : (fun x : ℝ ↦ D x * h x) =ᵐ[volume.restrict E]
      fun x : ℝ ↦ max (Dm x) 0 := by
    filter_upwards [hDm_ae, h1_mem.coeFn_toLp] with x hDx hhx
    rw [hDx, hhx]
    by_cases hxS : 0 < Dm x
    · have : x ∈ S := hxS
      rw [Set.indicator_of_mem this, mul_one, max_eq_left hxS.le]
    · have : x ∉ S := hxS
      rw [Set.indicator_of_notMem this, mul_zero, max_eq_right (not_lt.1 hxS)]
  have hint_max : IntegrableOn (fun x : ℝ ↦ max (Dm x) 0) E volume :=
    (hD.congr hDm_ae).sup (integrableOn_const hE.measure_lt_top.ne)
  have hmax_le : ∫ x in E, max (Dm x) 0 ≤ 0 := by
    rwa [integral_congr_ae hmul_eq] at hint_le
  have hmax_ge : 0 ≤ ∫ x in E, max (Dm x) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hmax_zero : ∫ x in E, max (Dm x) 0 = 0 := le_antisymm hmax_le hmax_ge
  have hae_zero : (fun x : ℝ ↦ max (Dm x) 0) =ᵐ[volume.restrict E] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ le_max_right _ _) hint_max).1 hmax_zero
  filter_upwards [hDm_ae, hae_zero] with x hDx hzx
  rw [hDx]
  have h1 : max (Dm x) 0 = 0 := hzx
  exact le_trans (le_max_left _ _) h1.le

private lemma hilbertTransform1D_skew_adjoint_real {E : Set ℝ} (hE : MeasurableSet E)
    {θ h : ℝ → ℝ}
    (hθ : MemLp (E.indicator fun t : ℝ ↦ (θ t : ℂ)) 2 (volume : Measure ℝ))
    (hh : MemLp (E.indicator fun t : ℝ ↦ (h t : ℂ)) 2 (volume : Measure ℝ)) :
    ∫ t in E, θ t * (hilbertTransform1D (hh.toLp _) t).re =
      -(∫ x in E, (hilbertTransform1D (hθ.toLp _) x).re * h x) := by
  set Θ_E : Lp ℂ 2 (volume : Measure ℝ) := hθ.toLp _
  set H_E : Lp ℂ 2 (volume : Measure ℝ) := hh.toLp _
  have hΘ_im : ∀ᵐ t ∂(volume : Measure ℝ), (Θ_E t).im = 0 := by
    filter_upwards [hθ.coeFn_toLp] with t ht
    rw [ht]; by_cases htE : t ∈ E <;> simp [htE]
  have hH_im : ∀ᵐ t ∂(volume : Measure ℝ), (H_E t).im = 0 := by
    filter_upwards [hh.coeFn_toLp] with t ht
    rw [ht]; by_cases htE : t ∈ E <;> simp [htE]
  have hRΘ_im : ∀ᵐ t ∂(volume : Measure ℝ), (hilbertTransform1D Θ_E t).im = 0 :=
    ae_im_hilbertTransform1D_eq_zero hΘ_im
  have hRH_im : ∀ᵐ t ∂(volume : Measure ℝ), (hilbertTransform1D H_E t).im = 0 :=
    ae_im_hilbertTransform1D_eq_zero hH_im
  have hadj : inner ℂ (hilbertTransform1D H_E) Θ_E =
      -(inner ℂ H_E (hilbertTransform1D Θ_E)) := by
    rw [hilbertTransform1D_def, ← ContinuousLinearMap.adjoint_inner_right,
      TauCeti.adjoint_rieszTransform (E := ℝ) (F := ℂ) (1 : ℝ), neg_apply,
      inner_neg_right]
  have hre_inner : ∀ (u v : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ t ∂(volume : Measure ℝ), (u t).im = 0) →
      (∀ᵐ t ∂(volume : Measure ℝ), (v t).im = 0) →
      (inner ℂ u v).re = ∫ t : ℝ, (u t).re * (v t).re := fun u v hu hv ↦ by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner u v)]
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with t hut hvt
    rw [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hut, hvt]
    ring
  have hL : (inner ℂ (hilbertTransform1D H_E) Θ_E).re =
      ∫ t in E, θ t * (hilbertTransform1D H_E t).re := by
    rw [hre_inner (hilbertTransform1D H_E) Θ_E hRH_im hΘ_im, ← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [hθ.coeFn_toLp] with t ht
    rw [ht]; by_cases htE : t ∈ E <;> simp [htE, mul_comm]
  have hR : (inner ℂ H_E (hilbertTransform1D Θ_E)).re =
      ∫ x in E, (hilbertTransform1D Θ_E x).re * h x := by
    rw [hre_inner H_E (hilbertTransform1D Θ_E) hH_im hRΘ_im, ← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE, mul_comm]
  have hre_eq := congrArg Complex.re hadj
  rw [Complex.neg_re, hL, hR] at hre_eq
  exact hre_eq

/-! ### Section 2: Hahn–Banach extraction of the dual potential density $\theta$ -/

private lemma exists_dual_density_theta {E : Set ℝ} (hE : IsCompact E) {ζ : ℂ} (hζ : 0 < ζ.im)
    {φ : ℝ → ℝ} (hφ_meas : AEStronglyMeasurable φ (volume.restrict E))
    {B_φ : ℝ} (hφ_bd : ∀ x ∈ E, |φ x| ≤ B_φ)
    (hineq : ∀ (h : ℝ → ℝ) (hmem : MemLp (E.indicator fun t : ℝ ↦ (h t : ℂ)) 2
        (volume : Measure ℝ)),
      (∀ x ∈ E, 0 ≤ h x) →
      ∫ x in E, φ x * h x ≤ ∫ t in E, |adjointKernelOp E ζ h hmem t|) :
    ∃ θ : ℝ → ℝ, StronglyMeasurable θ ∧ θ = E.indicator θ ∧ (∀ t : ℝ, |θ t| ≤ 1) ∧
      ∀ (h : Lp ℝ 2 (volume.restrict E)), (∀ᵐ x ∂(volume.restrict E), 0 ≤ h x) →
        ∫ x in E, φ x * h x ≤
          ∫ t in E, θ t * adjointKernelOp E ζ (h : ℝ → ℝ)
            (memLp_indicator_ofReal_of_memLp_restrict hE.measurableSet (Lp.memLp h)) t :=
  by
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  let toMem : ∀ h : Lp ℝ 2 (volume.restrict E),
      MemLp (E.indicator fun t : ℝ ↦ ((h : ℝ → ℝ) t : ℂ)) 2 (volume : Measure ℝ) :=
    fun h ↦ memLp_indicator_ofReal_of_memLp_restrict hE.measurableSet (Lp.memLp h)
  let toC : Lp ℝ 2 (volume.restrict E) → Lp ℂ 2 (volume : Measure ℝ) := fun h ↦ (toMem h).toLp _
  have htoC_add : ∀ h₁ h₂ : Lp ℝ 2 (volume.restrict E), toC (h₁ + h₂) = toC h₁ + toC h₂ :=
    fun h₁ h₂ ↦ by
      refine Lp.ext ?_
      have h12_ind : E.indicator
          (fun t : ℝ ↦ (((h₁ + h₂ : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t : ℂ)) =ᵐ[volume]
          fun t : ℝ ↦ E.indicator (fun s : ℝ ↦ (h₁ s : ℂ)) t +
            E.indicator (fun s : ℝ ↦ (h₂ s : ℂ)) t := by
        filter_upwards [(ae_restrict_iff' hE.measurableSet).1 (Lp.coeFn_add h₁ h₂)] with t ht
        by_cases htE : t ∈ E
        · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE, Set.indicator_of_mem htE,
            ht htE, Pi.add_apply, Complex.ofReal_add]
        · simp [Set.indicator_of_notMem htE]
      filter_upwards [(toMem (h₁ + h₂)).coeFn_toLp,
        Lp.coeFn_add (toC h₁) (toC h₂),
        (toMem h₁).coeFn_toLp,
        (toMem h₂).coeFn_toLp,
        h12_ind] with t ha hb hc hd he
      rw [ha, hb, Pi.add_apply, hc, hd, he]
  have htoC_smul : ∀ (c : ℝ) (h : Lp ℝ 2 (volume.restrict E)),
      toC (c • h) = (c : ℂ) • toC h := fun c h ↦ by
    refine Lp.ext ?_
    have hch_ind : E.indicator (fun t : ℝ ↦ (((c • h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t : ℂ))
        =ᵐ[volume] fun t : ℝ ↦ (c : ℂ) * E.indicator (fun s : ℝ ↦ (h s : ℂ)) t := by
      filter_upwards [(ae_restrict_iff' hE.measurableSet).1 (Lp.coeFn_smul c h)] with t ht
      by_cases htE : t ∈ E
      · simp [Set.indicator_of_mem htE, ht htE, Pi.smul_apply, smul_eq_mul]
      · simp [Set.indicator_of_notMem htE]
    filter_upwards [(toMem (c • h)).coeFn_toLp,
      Lp.coeFn_smul (c : ℂ) (toC h),
      (toMem h).coeFn_toLp,
      hch_ind] with t ha hb hc hd
    rw [ha, hb, Pi.smul_apply, smul_eq_mul, hc, hd]
  have hQ_cont : Continuous (fun t : ℝ ↦ (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) :=
    (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun _ ↦ by positivity
  have hQ_mem : MemLp (fun t : ℝ ↦ (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) 2
      (volume.restrict E) := by
    obtain ⟨M_Q, hMQ⟩ := hE.exists_bound_of_continuousOn hQ_cont.continuousOn
    exact MemLp.of_bound hQ_cont.aestronglyMeasurable M_Q
      ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hMQ))
  have hT_mem : ∀ h : Lp ℝ 2 (volume.restrict E),
      MemLp (adjointKernelOp E ζ (h : ℝ → ℝ) (toMem h)) 2 (volume.restrict E) := fun h ↦ by
    change MemLp (fun t ↦ adjointKernelOp E ζ (h : ℝ → ℝ) (toMem h) t) 2 (volume.restrict E)
    simp_rw [adjointKernelOp_def]
    exact ((memLp_restrict_re_of_memLp_complex
      (Lp.memLp (hilbertTransform1D (toC h)))).const_mul _).sub (hQ_mem.const_mul _)
  let Tstar : Lp ℝ 2 (volume.restrict E) →ₗ[ℝ] Lp ℝ 2 (volume.restrict E) :=
    { toFun := fun h ↦ (hT_mem h).toLp _
      map_add' := fun h₁ h₂ ↦ by
        refine Lp.ext ?_
        have hR : hilbertTransform1D (toC (h₁ + h₂)) =
            hilbertTransform1D (toC h₁) + hilbertTransform1D (toC h₂) := by
          rw [htoC_add, map_add]
        have hint : ∫ x in E, ((h₁ + h₂ : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) x =
            (∫ x in E, (h₁ : ℝ → ℝ) x) + ∫ x in E, (h₂ : ℝ → ℝ) x := by
          rw [integral_congr_ae (Lp.coeFn_add h₁ h₂)]
          exact integral_add ((Lp.memLp h₁).integrable one_le_two)
            ((Lp.memLp h₂).integrable one_le_two)
        filter_upwards [(hT_mem (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((hT_mem h₁).toLp _) ((hT_mem h₂).toLp _),
          (hT_mem h₁).coeFn_toLp, (hT_mem h₂).coeFn_toLp,
          (Lp.coeFn_add (hilbertTransform1D (toC h₁))
            (hilbertTransform1D (toC h₂))).filter_mono
            (MeasureTheory.ae_mono Measure.restrict_le_self)] with t ha hb hc hd hR_ae
        rw [ha, hb, Pi.add_apply, hc, hd, adjointKernelOp_def, adjointKernelOp_def,
          adjointKernelOp_def]
        change (Real.pi / 2) * (hilbertTransform1D (toC (h₁ + h₂)) t).re -
            ((∫ x in E, ((h₁ + h₂ : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) x) / 2) *
              ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) =
          ((Real.pi / 2) * (hilbertTransform1D (toC h₁) t).re -
            ((∫ x in E, (h₁ : ℝ → ℝ) x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) +
          ((Real.pi / 2) * (hilbertTransform1D (toC h₂) t).re -
            ((∫ x in E, (h₂ : ℝ → ℝ) x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)))
        rw [hR, hR_ae, Pi.add_apply, Complex.add_re, hint]
        ring
      map_smul' := fun c h ↦ by
        refine Lp.ext ?_
        have hR : hilbertTransform1D (toC (c • h)) =
            (c : ℂ) • hilbertTransform1D (toC h) := by
          rw [htoC_smul, map_smul]
        have hint : ∫ x in E, ((c • h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) x =
            c * ∫ x in E, (h : ℝ → ℝ) x := by
          rw [integral_congr_ae (Lp.coeFn_smul c h)]
          simpa [smul_eq_mul] using integral_const_mul c (fun x : ℝ ↦ (h : ℝ → ℝ) x)
        filter_upwards [(hT_mem (c • h)).coeFn_toLp, Lp.coeFn_smul c ((hT_mem h).toLp _),
          (hT_mem h).coeFn_toLp,
          (Lp.coeFn_smul (c : ℂ) (hilbertTransform1D (toC h))).filter_mono
            (MeasureTheory.ae_mono Measure.restrict_le_self)] with t ha hb hc hR_ae
        rw [ha, RingHom.id_apply, hb, Pi.smul_apply, smul_eq_mul, hc, adjointKernelOp_def,
          adjointKernelOp_def]
        change (Real.pi / 2) * (hilbertTransform1D (toC (c • h)) t).re -
            ((∫ x in E, ((c • h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) x) / 2) *
              ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) =
          c * ((Real.pi / 2) * (hilbertTransform1D (toC h) t).re -
            ((∫ x in E, (h : ℝ → ℝ) x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)))
        rw [hR, hR_ae, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hint]
        ring }
  have hT_ineq : ∀ h : Lp ℝ 2 (volume.restrict E), (∀ᵐ x ∂(volume.restrict E), 0 ≤ h x) →
      ∫ x in E, φ x * h x ≤ ∫ t in E, |((Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| :=
    fun h hh_nn ↦ by
      let hp : ℝ → ℝ := fun x ↦ max (h x) 0
      have hhp_ae : hp =ᵐ[volume.restrict E] (h : ℝ → ℝ) := by
        filter_upwards [hh_nn] with x hx; exact max_eq_left hx
      have hhp_mem : MemLp (E.indicator fun t : ℝ ↦ (hp t : ℂ)) 2 (volume : Measure ℝ) :=
        memLp_indicator_ofReal_of_memLp_restrict hE.measurableSet ((Lp.memLp h).ae_eq hhp_ae.symm)
      have htoLp_eq : hhp_mem.toLp _ = toC h := by
        refine Lp.ext ?_
        have hind : E.indicator (fun t : ℝ ↦ (hp t : ℂ)) =ᵐ[volume]
            E.indicator (fun t : ℝ ↦ (h t : ℂ)) := by
          filter_upwards [(ae_restrict_iff' hE.measurableSet).1 hhp_ae] with t ht
          by_cases htE : t ∈ E
          · simp [Set.indicator_of_mem htE, ht htE]
          · simp [Set.indicator_of_notMem htE]
        filter_upwards [hhp_mem.coeFn_toLp,
          (toMem h).coeFn_toLp,
          hind] with t ha hb hc
        rw [ha, hb, hc]
      have hbase := hineq hp hhp_mem fun _ _ ↦ le_max_right _ _
      have hL : ∫ x in E, φ x * hp x = ∫ x in E, φ x * h x :=
        integral_congr_ae (hhp_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hR : ∫ t in E, |adjointKernelOp E ζ hp hhp_mem t| =
          ∫ t in E, |((Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| := by
        refine integral_congr_ae ?_
        filter_upwards [(hT_mem h).coeFn_toLp] with t ht
        change |adjointKernelOp E ζ hp hhp_mem t| = |((hT_mem h).toLp _ : ℝ → ℝ) t|
        rw [ht, adjointKernelOp_def, adjointKernelOp_def]
        change |(Real.pi / 2) * (hilbertTransform1D (hhp_mem.toLp _) t).re -
            ((∫ x in E, hp x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))| =
          |(Real.pi / 2) * (hilbertTransform1D (toC h) t).re -
            ((∫ x in E, (h : ℝ → ℝ) x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))|
        rw [htoLp_eq, integral_congr_ae hhp_ae]
      rw [← hL, ← hR]; exact hbase
  let S : Lp ℝ 2 (volume.restrict E) → Set ℝ := fun u ↦
    {r : ℝ | ∃ h : Lp ℝ 2 (volume.restrict E), (∀ᵐ x ∂(volume.restrict E), 0 ≤ h x) ∧
      r = (∫ t in E, |((u + Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) -
        ∫ x in E, φ x * h x}
  let p : Lp ℝ 2 (volume.restrict E) → ℝ := fun u ↦ sInf (S u)
  have hS_ne : ∀ u : Lp ℝ 2 (volume.restrict E), (S u).Nonempty := fun u ↦ by
    refine ⟨(∫ t in E, |((u + Tstar 0 : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) -
      ∫ x in E, φ x * (0 : Lp ℝ 2 (volume.restrict E)) x, 0, ?_, rfl⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict E)] with x hx; rw [hx]; rfl
  have hS_bdd : ∀ u : Lp ℝ 2 (volume.restrict E), BddBelow (S u) := fun u ↦ by
    refine ⟨-(∫ t in E, |(u : ℝ → ℝ) t|), ?_⟩
    rintro r ⟨h, hh_nn, rfl⟩
    have h1 := hT_ineq h hh_nn
    have htri : ∫ t in E, |((Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| ≤
        (∫ t in E, |((u + Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) +
          ∫ t in E, |(u : ℝ → ℝ) t| := by
      simp_rw [← Real.norm_eq_abs]
      rw [← integral_add ((Lp.memLp (u + Tstar h)).integrable one_le_two).norm
        ((Lp.memLp u).integrable one_le_two).norm]
      refine integral_mono_ae ((Lp.memLp (Tstar h)).integrable one_le_two).norm
        (((Lp.memLp (u + Tstar h)).integrable one_le_two).norm.add
          ((Lp.memLp u).integrable one_le_two).norm) ?_
      filter_upwards [Lp.coeFn_add u (Tstar h)] with t ht
      rw [ht, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa [add_sub_cancel_left] using abs_add_le (u t + Tstar h t) (-(u t))
    linarith
  have hp_le_norm : ∀ u : Lp ℝ 2 (volume.restrict E), p u ≤ ∫ t in E, |(u : ℝ → ℝ) t| := fun u ↦ by
    have hmem : (∫ t in E, |(u : ℝ → ℝ) t|) ∈ S u := by
      refine ⟨0, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict E)] with x hx; rw [hx]; rfl
      · have h0 : ∫ x in E, φ x * (0 : Lp ℝ 2 (volume.restrict E)) x = 0 :=
          integral_eq_zero_of_ae (by
            filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict E)] with x hx
            rw [hx, Pi.zero_apply, mul_zero])
        rw [map_zero, add_zero, h0, sub_zero]
    exact csInf_le (hS_bdd u) hmem
  have hp_zero : p 0 = 0 := by
    refine le_antisymm ?_ ?_
    · calc p 0 ≤ ∫ t in E, |((0 : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| := hp_le_norm 0
        _ = 0 := integral_eq_zero_of_ae (by
            filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict E)] with t ht
            rw [ht, Pi.zero_apply, abs_zero])
    · refine le_csInf (hS_ne 0) ?_
      rintro r ⟨h, hh_nn, rfl⟩
      have h1 := hT_ineq h hh_nn
      rw [zero_add]; linarith
  have hφ_mem : MemLp φ 2 (volume.restrict E) :=
    MemLp.of_bound hφ_meas B_φ ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hφ_bd))
  have hp_smul : ∀ (c : ℝ), 0 < c → ∀ u : Lp ℝ 2 (volume.restrict E), p (c • u) = c * p u :=
    fun c hc u ↦ by
    have hsc : ∀ (a : ℝ), 0 < a → ∀ (v h : Lp ℝ 2 (volume.restrict E)),
        (∫ t in E, |((a • v + Tstar (a • h) : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) -
          ∫ x in E, φ x * (a • h : Lp ℝ 2 (volume.restrict E)) x =
        a * ((∫ t in E, |((v + Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) -
          ∫ x in E, φ x * h x) :=
      fun a ha v h ↦ by
        rw [map_smul, ← smul_add]
        have h1 : ∫ t in E, |((a • (v + Tstar h) : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| =
            a * ∫ t in E, |((v + Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul a (v + Tstar h)] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
        have h2 : ∫ x in E, φ x * (a • h : Lp ℝ 2 (volume.restrict E)) x =
            a * ∫ x in E, φ x * h x := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul a h] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1, h2]; ring
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc]
      refine le_csInf (hS_ne u) ?_
      rintro r ⟨h, hh_nn, rfl⟩
      rw [div_le_iff₀' hc]
      have hch_nn : ∀ᵐ x ∂(volume.restrict E), 0 ≤ (c • h : Lp ℝ 2 (volume.restrict E)) x := by
        filter_upwards [Lp.coeFn_smul c h, hh_nn] with x hx hnn
        rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc.le hnn
      have hmem : c * ((∫ t in E, |((u + Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) -
          ∫ x in E, φ x * h x) ∈ S (c • u) := ⟨c • h, hch_nn, (hsc c hc u h).symm⟩
      exact csInf_le (hS_bdd (c • u)) hmem
    · refine le_csInf (hS_ne (c • u)) ?_
      rintro r ⟨h, hh_nn, rfl⟩
      have hinv_nn : ∀ᵐ x ∂(volume.restrict E), 0 ≤ (c⁻¹ • h : Lp ℝ 2 (volume.restrict E)) x := by
        filter_upwards [Lp.coeFn_smul c⁻¹ h, hh_nn] with x hx hnn
        rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hc.le) hnn
      have hmem : (∫ t in E, |((u + Tstar (c⁻¹ • h) : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) -
          ∫ x in E, φ x * (c⁻¹ • h : Lp ℝ 2 (volume.restrict E)) x ∈ S u :=
        ⟨c⁻¹ • h, hinv_nn, rfl⟩
      have hle := mul_le_mul_of_nonneg_left (csInf_le (hS_bdd u) hmem) hc.le
      have heq := hsc c hc u (c⁻¹ • h)
      rw [smul_inv_smul₀ hc.ne'] at heq
      linarith
  have hp_add : ∀ u₁ u₂ : Lp ℝ 2 (volume.restrict E), p (u₁ + u₂) ≤ p u₁ + p u₂ :=
    fun u₁ u₂ ↦ by
    have hstep : ∀ r₁ ∈ S u₁, p (u₁ + u₂) - r₁ ≤ p u₂ := fun r₁ hr₁ ↦ by
      rcases hr₁ with ⟨h₁, hh₁, rfl⟩
      refine le_csInf (hS_ne u₂) ?_
      rintro r₂ ⟨h₂, hh₂, rfl⟩
      have hh12 : ∀ᵐ x ∂(volume.restrict E), 0 ≤ (h₁ + h₂ : Lp ℝ 2 (volume.restrict E)) x := by
        filter_upwards [Lp.coeFn_add h₁ h₂, hh₁, hh₂] with x hx h1 h2
        rw [hx, Pi.add_apply]; linarith
      have hmem : (∫ t in E, |((u₁ + u₂ + Tstar (h₁ + h₂) : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|)
          - ∫ x in E, φ x * (h₁ + h₂ : Lp ℝ 2 (volume.restrict E)) x ∈ S (u₁ + u₂) :=
        ⟨h₁ + h₂, hh12, rfl⟩
      have htri : ∫ t in E, |((u₁ + u₂ + Tstar (h₁ + h₂) : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| ≤
          (∫ t in E, |((u₁ + Tstar h₁ : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t|) +
            ∫ t in E, |((u₂ + Tstar h₂ : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| := by
        have hsplit : u₁ + u₂ + Tstar (h₁ + h₂) = (u₁ + Tstar h₁) + (u₂ + Tstar h₂) := by
          rw [map_add]; abel
        simp_rw [← Real.norm_eq_abs]
        rw [hsplit, ← integral_add ((Lp.memLp (u₁ + Tstar h₁)).integrable one_le_two).norm
          ((Lp.memLp (u₂ + Tstar h₂)).integrable one_le_two).norm]
        refine integral_mono_ae
          ((Lp.memLp ((u₁ + Tstar h₁) + (u₂ + Tstar h₂))).integrable one_le_two).norm
          (((Lp.memLp (u₁ + Tstar h₁)).integrable one_le_two).norm.add
            ((Lp.memLp (u₂ + Tstar h₂)).integrable one_le_two).norm) ?_
        filter_upwards [Lp.coeFn_add (u₁ + Tstar h₁) (u₂ + Tstar h₂)] with t ht
        rw [ht, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_add_le _ _
      have hlin : ∫ x in E, φ x * (h₁ + h₂ : Lp ℝ 2 (volume.restrict E)) x =
          (∫ x in E, φ x * h₁ x) + ∫ x in E, φ x * h₂ x := by
        rw [← integral_add (integrableOn_mul_of_memLp_two hφ_mem (Lp.memLp h₁))
          (integrableOn_mul_of_memLp_two hφ_mem (Lp.memLp h₂))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
        rw [hx, Pi.add_apply]; ring
      have hle := csInf_le (hS_bdd (u₁ + u₂)) hmem
      linarith
    have hstep2 : p (u₁ + u₂) - p u₂ ≤ p u₁ := by
      refine le_csInf (hS_ne u₁) fun r₁ hr₁ ↦ ?_
      linarith [hstep r₁ hr₁]
    linarith
  let f₀ : Lp ℝ 2 (volume.restrict E) →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  obtain ⟨L, _, hL_le⟩ := exists_extension_of_le_sublinear f₀ p hp_smul hp_add (fun x ↦ by
    have hx0 : (x : Lp ℝ 2 (volume.restrict E)) = 0 := (Submodule.mem_bot ℝ).1 x.2
    simp [f₀, hx0, hp_zero])
  have hL_abs : ∀ u : Lp ℝ 2 (volume.restrict E), |L u| ≤ ∫ t in E, |(u : ℝ → ℝ) t| := fun u ↦ by
    refine abs_le.2 ⟨?_, (hL_le u).trans (hp_le_norm u)⟩
    have hneg := (hL_le (-u)).trans (hp_le_norm (-u))
    rw [map_neg] at hneg
    have habs_neg : ∫ t in E, |((-u : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| =
        ∫ t in E, |(u : ℝ → ℝ) t| :=
      integral_congr_ae (by
        filter_upwards [Lp.coeFn_neg u] with t ht; rw [ht, Pi.neg_apply, abs_neg])
    linarith
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict E) :=
    MemLp.of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by norm_num)
  let oneLp : Lp ℝ 2 (volume.restrict E) := h1_mem.toLp _
  have hL_bdd : ∀ u : Lp ℝ 2 (volume.restrict E), ‖L u‖ ≤ ‖oneLp‖ * ‖u‖ := fun u ↦ by
    rw [Real.norm_eq_abs]
    have hcs : ∫ t in E, |(u : ℝ → ℝ) t| ≤ ‖oneLp‖ * ‖u‖ := by
      let absU : Lp ℝ 2 (volume.restrict E) := ((Lp.memLp u).norm).toLp _
      have habsU_norm : ‖absU‖ = ‖u‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [((Lp.memLp u).norm).coeFn_toLp] with t ht
        rw [ht, norm_norm]
      have hinner : inner ℝ oneLp absU = ∫ t in E, |(u : ℝ → ℝ) t| := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1_mem.coeFn_toLp, ((Lp.memLp u).norm).coeFn_toLp] with t h1 ha
        rw [h1, ha]; simp [RCLike.inner_apply, Real.norm_eq_abs]
      rw [← hinner, ← habsU_norm]
      exact (le_abs_self _).trans (abs_real_inner_le_norm oneLp absU)
    exact (hL_abs u).trans hcs
  let L_clm : StrongDual ℝ (Lp ℝ 2 (volume.restrict E)) := L.mkContinuous ‖oneLp‖ hL_bdd
  let v : Lp ℝ 2 (volume.restrict E) :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict E))).symm L_clm
  have hL_eq_inner : ∀ u : Lp ℝ 2 (volume.restrict E),
      L u = ∫ t in E, (v : ℝ → ℝ) t * (u : ℝ → ℝ) t := fun u ↦ by
    have h1 : L u = L_clm u := rfl
    rw [h1, show L_clm = InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict E)) v from
      ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict E))).apply_symm_apply L_clm).symm,
      InnerProductSpace.toDual_apply_apply, L2.inner_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hv_le_one : ∀ᵐ t ∂(volume.restrict E), (v : ℝ → ℝ) t ≤ 1 := by
    have hle := ae_le_zero_of_integral_mul_nonpos hE
      (((Lp.memLp v).integrable one_le_two).sub
        (integrableOn_const hE.measure_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) E volume))
      fun h hh_nn ↦ by
        have h1 : ∫ t in E, ((v : ℝ → ℝ) t - 1) * h t =
            (∫ t in E, (v : ℝ → ℝ) t * h t) - ∫ t in E, h t := by
          rw [← integral_sub (integrableOn_mul_of_memLp_two (Lp.memLp v) (Lp.memLp h))
            ((Lp.memLp h).integrable one_le_two)]
          exact integral_congr_ae (.of_forall fun t ↦ by ring)
        have h2 : ∫ t in E, |h t| = ∫ t in E, h t :=
          integral_congr_ae (hh_nn.mono fun t ht ↦ abs_of_nonneg ht)
        have h1' : ∫ t in E, (((v : ℝ → ℝ) - fun _ : ℝ ↦ (1 : ℝ)) t) * h t =
            (∫ t in E, (v : ℝ → ℝ) t * h t) - ∫ t in E, h t := h1
        rw [h1', ← hL_eq_inner h, ← h2]
        linarith [hL_abs h, le_abs_self (L h)]
    filter_upwards [hle] with t ht; dsimp only [Pi.sub_apply] at ht; linarith
  have hneg_one_le_v : ∀ᵐ t ∂(volume.restrict E), -1 ≤ (v : ℝ → ℝ) t := by
    have hle := ae_le_zero_of_integral_mul_nonpos hE
      (((Lp.memLp v).integrable one_le_two).neg.sub
        (integrableOn_const hE.measure_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) E volume))
      fun h hh_nn ↦ by
        have hneg_int : IntegrableOn (fun t : ℝ ↦ -((v : ℝ → ℝ) t * h t)) E volume :=
          (integrableOn_mul_of_memLp_two (Lp.memLp v) (Lp.memLp h)).neg
        have h1 : ∫ t in E, (-(v : ℝ → ℝ) t - 1) * h t =
            -(∫ t in E, (v : ℝ → ℝ) t * h t) - ∫ t in E, h t := by
          rw [← integral_neg, ← integral_sub hneg_int ((Lp.memLp h).integrable one_le_two)]
          exact integral_congr_ae (.of_forall fun t ↦ by ring)
        have h2 : ∫ t in E, |h t| = ∫ t in E, h t :=
          integral_congr_ae (hh_nn.mono fun t ht ↦ abs_of_nonneg ht)
        have h1' : ∫ t in E, ((-(v : ℝ → ℝ) - fun _ : ℝ ↦ (1 : ℝ)) t) * h t =
            -(∫ t in E, (v : ℝ → ℝ) t * h t) - ∫ t in E, h t := h1
        rw [h1', ← hL_eq_inner h, ← h2]
        linarith [hL_abs h, neg_le_abs (L h)]
    filter_upwards [hle] with t ht; dsimp only [Pi.sub_apply, Pi.neg_apply] at ht; linarith
  let vm : ℝ → ℝ := (Lp.aestronglyMeasurable v).mk (v : ℝ → ℝ)
  let θ : ℝ → ℝ := E.indicator fun t : ℝ ↦ max (-1) (min 1 (vm t))
  have hθ_sm : StronglyMeasurable θ :=
    (stronglyMeasurable_const.sup (stronglyMeasurable_const.inf
      (Lp.aestronglyMeasurable v).stronglyMeasurable_mk)).indicator hE.measurableSet
  have hθ_ind : θ = E.indicator θ := by
    ext t; dsimp only [θ]; by_cases ht : t ∈ E <;> simp [ht]
  have hθ_bd : ∀ t : ℝ, |θ t| ≤ 1 := fun t ↦ by
    dsimp only [θ]; by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · rw [Set.indicator_of_notMem ht, abs_zero]; norm_num
  have hθ_ae : θ =ᵐ[volume.restrict E] (v : ℝ → ℝ) := by
    filter_upwards [(Lp.aestronglyMeasurable v).ae_eq_mk, hv_le_one, hneg_one_le_v,
      self_mem_ae_restrict hE.measurableSet] with t hvm hle1 hge1 htE
    have hvm' : (v : ℝ → ℝ) t = vm t := hvm
    dsimp only [θ]; rw [Set.indicator_of_mem htE, ← hvm', min_eq_right hle1, max_eq_right hge1]
  refine ⟨θ, hθ_sm, hθ_ind, hθ_bd, fun h hh_nn ↦ ?_⟩
  have hmem_neg : -(∫ x in E, φ x * h x) ∈ S (-Tstar h) := by
    refine ⟨h, hh_nn, ?_⟩
    have h0 : ∫ t in E, |((-Tstar h + Tstar h : Lp ℝ 2 (volume.restrict E)) : ℝ → ℝ) t| = 0 := by
      rw [neg_add_cancel]
      exact integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict E)] with t ht
        rw [ht, Pi.zero_apply, abs_zero])
    rw [h0, zero_sub]
  have hL_neg : L (-Tstar h) ≤ -(∫ x in E, φ x * h x) :=
    (hL_le (-Tstar h)).trans (csInf_le (hS_bdd (-Tstar h)) hmem_neg)
  rw [map_neg, hL_eq_inner (Tstar h)] at hL_neg
  have hpair : ∫ t in E, (v : ℝ → ℝ) t * (Tstar h : ℝ → ℝ) t =
      ∫ t in E, θ t * adjointKernelOp E ζ (h : ℝ → ℝ) (toMem h) t := by
    refine integral_congr_ae ?_
    filter_upwards [hθ_ae, (hT_mem h).coeFn_toLp] with t hθt hTt
    change (v : ℝ → ℝ) t * ((hT_mem h).toLp _ : ℝ → ℝ) t =
      θ t * adjointKernelOp E ζ (h : ℝ → ℝ) (toMem h) t
    rw [hθt, hTt]
  linarith

/-! ### Section 3: Analytic exponential $G(z) = \exp(U(\zeta) - U(z))$ -/

private lemma abs_im_potential_le_pi_div_two {E : Set ℝ} (hE : IsCompact E) {θ : ℝ → ℝ}
    (hθ_sm : StronglyMeasurable θ) (hθ_bd : ∀ t : ℝ, |θ t| ≤ 1) (z : ℂ) :
    |((1 / 2 : ℂ) * ∫ t in E, (θ t : ℂ) / ((t : ℂ) - z)).im| ≤ Real.pi / 2 := by
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  have hhalf : ∀ w : ℂ, ((1 / 2 : ℂ) * w).im = (1 / 2) * w.im := fun w ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hhalf]
  have hint_of_pos : ∀ {δ : ℝ}, 0 < δ → (∀ t ∈ E, δ ≤ ‖(t : ℂ) - z‖) →
      IntegrableOn (fun t : ℝ ↦ (θ t : ℂ) / ((t : ℂ) - z)) E volume := fun {δ} hδ hdist ↦ by
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ (θ t : ℂ) / ((t : ℂ) - z)) (volume.restrict E) :=
      ((Complex.continuous_ofReal.comp_stronglyMeasurable hθ_sm).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.measurable.sub
          measurable_const).inv.aestronglyMeasurable)).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine (integrableOn_const hE.measure_lt_top.ne :
        IntegrableOn (fun _ : ℝ ↦ δ⁻¹) E volume).mono' hm
      ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t ht ↦ ?_))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    calc |θ t| * ‖(t : ℂ) - z‖⁻¹ ≤ 1 * ‖(t : ℂ) - z‖⁻¹ :=
          mul_le_mul_of_nonneg_right (hθ_bd t) (inv_nonneg.2 (norm_nonneg _))
      _ = ‖(t : ℂ) - z‖⁻¹ := one_mul _
      _ ≤ δ⁻¹ := inv_anti₀ hδ (hdist t ht)
  have him_pt : ∀ t : ℝ, ((θ t : ℂ) / ((t : ℂ) - z)).im =
      θ t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2)) := fun t ↦ by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      im_inv_ofReal_sub_eq]
  rcases lt_trichotomy 0 z.im with hz | hz | hz
  · have hint := hint_of_pos hz fun t _ ↦ by
      simpa [Complex.sub_im, abs_of_pos hz] using Complex.abs_im_le_norm ((t : ℂ) - z)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply, him_pt]
    have hInt_im : IntegrableOn (fun t : ℝ ↦ θ t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2))) E volume :=
      (Complex.imCLM.integrable_comp hint).congr (.of_forall him_pt)
    have hle : |∫ t in E, θ t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2))| ≤
        Real.pi * harmonicMeasureUHP E z := by
      rw [← Real.norm_eq_abs, harmonicMeasureUHP_def, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hInt_im.norm
        ((integrable_poissonKernelUHP hz).integrableOn.const_mul Real.pi)
        hE.measurableSet fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, poissonKernelUHP_def,
        abs_of_pos (by positivity : 0 < z.im / ((t - z.re) ^ 2 + z.im ^ 2))]
      have hsq : (t - z.re) ^ 2 + z.im ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by ring
      rw [hsq]
      calc |θ t| * (z.im / ((z.re - t) ^ 2 + z.im ^ 2))
          ≤ 1 * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) :=
            mul_le_mul_of_nonneg_right (hθ_bd t) (by positivity)
        _ = Real.pi * (1 / Real.pi * (z.im / ((z.re - t) ^ 2 + z.im ^ 2))) := by
            field_simp [Real.pi_ne_zero]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    nlinarith [harmonicMeasureUHP_le_one E hz, Real.pi_pos]
  · by_cases hint : IntegrableOn (fun t : ℝ ↦ (θ t : ℂ) / ((t : ℂ) - z)) E volume
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      simp only [Complex.imCLM_apply, him_pt, ← hz, zero_div, mul_zero, integral_zero, mul_zero,
        abs_zero]
      positivity
    · rw [integral_undef hint, Complex.zero_im, mul_zero, abs_zero]; positivity
  · have hzc : 0 < (starRingEnd ℂ z).im := by simp [hz]
    have hint := hint_of_pos (neg_pos.2 hz) fun t _ ↦ by
      simpa [Complex.sub_im, abs_of_neg hz] using Complex.abs_im_le_norm ((t : ℂ) - z)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply, him_pt]
    have hInt_im : IntegrableOn (fun t : ℝ ↦ θ t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2))) E volume :=
      (Complex.imCLM.integrable_comp hint).congr (.of_forall him_pt)
    have hle : |∫ t in E, θ t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2))| ≤
        Real.pi * harmonicMeasureUHP E (starRingEnd ℂ z) := by
      rw [← Real.norm_eq_abs, harmonicMeasureUHP_def, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hInt_im.norm
        ((integrable_poissonKernelUHP hzc).integrableOn.const_mul Real.pi)
        hE.measurableSet fun t _ ↦ ?_
      have hzm : 0 < -z.im := neg_pos.2 hz
      have hsq : (t - z.re) ^ 2 + z.im ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by ring
      have hden_pos : 0 < (z.re - t) ^ 2 + z.im ^ 2 := by
        have hsq_pos : 0 < z.im ^ 2 := sq_pos_of_neg hz
        positivity
      rw [Real.norm_eq_abs, abs_mul, poissonKernelUHP_def, abs_div, abs_of_neg hz,
        abs_of_pos (by linarith [hsq, hden_pos] : 0 < (t - z.re) ^ 2 + z.im ^ 2)]
      simp only [Complex.conj_re, Complex.conj_im, neg_sq]
      rw [hsq]
      calc |θ t| * (-z.im / ((z.re - t) ^ 2 + z.im ^ 2))
          ≤ 1 * (-z.im / ((z.re - t) ^ 2 + z.im ^ 2)) :=
            mul_le_mul_of_nonneg_right (hθ_bd t) (div_nonneg hzm.le hden_pos.le)
        _ = Real.pi * (1 / Real.pi * (-z.im / ((z.re - t) ^ 2 + z.im ^ 2))) := by
            field_simp [Real.pi_ne_zero]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    nlinarith [harmonicMeasureUHP_le_one E hzc, Real.pi_pos]

private lemma invSucc_pos_pot (n : ℕ) : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity

private lemma tendsto_invSucc_pot :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall invSucc_pos_pot)

private lemma norm_one_add_mul_ge {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : 0 ≤ w.re) :
    1 ≤ ‖1 + (ε : ℂ) * w‖ ∧ ε * ‖w‖ ≤ ‖1 + (ε : ℂ) * w‖ := by
  have hsq : ‖1 + (ε : ℂ) * w‖ ^ 2 = 1 + 2 * ε * w.re + ε ^ 2 * ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    ring
  have h1 : (1 : ℝ) ^ 2 ≤ ‖1 + (ε : ℂ) * w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  have h2 : (ε * ‖w‖) ^ 2 ≤ ‖1 + (ε : ℂ) * w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  exact ⟨le_of_sq_le_sq h1 (norm_nonneg _), le_of_sq_le_sq h2 (norm_nonneg _)⟩

public section

/-- **Existence of the Denjoy bounded analytic exponential**: for every $0 < \varepsilon_1 < 1$,
there exists $C_B(\varepsilon_1) > 0$ such that for every compact $E \subset \mathbb{R}$ with
$|E| > 0$, basepoint $\zeta \in \mathbb{C}_+$, and finite Carleson measure $\mu$ on $\mathbb{C}_+$
with constant $M > 0$ supported $\mu$-a.e. on $\{w : \omega(E, w) \ge \varepsilon_1\}$ whose
shifted Poisson potential $\widetilde{\Phi}_{\mu, \zeta}$ is bounded and measurable on $E$,
there exist $G \in H^\infty(\mathbb{C} \setminus E)$ and boundary traces $G_\pm$ satisfying
$G(\zeta) = 1$, $\|G(z)\| \le e$ on $\mathbb{C} \setminus E$, and
$$\|G_\pm(x)\| \le \exp\!\left(1 - \frac{1}{C_B M}\,\widetilde{\Phi}_{\mu,\zeta}(x)\right)$$
for almost every $x \in E$. -/
theorem exists_denjoy_potential_exp {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (E : Set ℝ), IsCompact E → 0 < volume E →
        ∀ (ζ : ℂ), 0 < ζ.im →
          ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M → 0 < M →
            (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) →
            AEStronglyMeasurable (shiftedPoissonPotential μ ζ) (volume.restrict E) →
            (∃ B_Φ : ℝ, ∀ x ∈ E, |shiftedPoissonPotential μ ζ x| ≤ B_Φ) →
            ∃ (G : ℂ → ℂ) (G_plus G_minus : ℝ → ℂ),
              IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ G ∧
              G ζ = 1 ∧
              (∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖G z‖ ≤ Real.exp 1) ∧
              HasL2BoundaryValues E G G_plus G_minus ∧
              ∀ᵐ x ∂(volume.restrict E),
                ‖G_plus x‖ ≤ Real.exp (1 - (1 / (C_B * M)) * shiftedPoissonPotential μ ζ x) ∧
                ‖G_minus x‖ ≤ Real.exp (1 - (1 / (C_B * M)) * shiftedPoissonPotential μ ζ x) := by
  obtain ⟨C_B, hCB, hshift⟩ := denjoy_shifted_poisson_embedding hε₁ hε₁_lt
  refine ⟨C_B, hCB, ?_⟩
  intro E hE hE_pos ζ hζ μ M hμ_fin hCarl hM hμ_ae hΦ_meas ⟨B_Φ, hΦ_bd⟩
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  have hΩ_open : IsOpen (Complex.ofReal '' E)ᶜ :=
    (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl
  set α : ℝ := 1 / (C_B * M)
  have hα : 0 < α := by positivity
  let φ : ℝ → ℝ := fun x ↦ α * shiftedPoissonPotential μ ζ x - 1
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict E) :=
    (hΦ_meas.const_mul α).sub aestronglyMeasurable_const
  have hφ_bd : ∀ x ∈ E, |φ x| ≤ α * B_Φ + 1 := fun x hx ↦ by
    have h1 := abs_sub (α * shiftedPoissonPotential μ ζ x) 1
    rw [abs_mul, abs_of_pos hα, abs_one] at h1
    nlinarith [hΦ_bd x hx]
  have hφ_ineq : ∀ (h : ℝ → ℝ)
      (hmem : MemLp (E.indicator fun t : ℝ ↦ (h t : ℂ)) 2 (volume : Measure ℝ)),
      (∀ x ∈ E, 0 ≤ h x) →
      ∫ x in E, φ x * h x ≤ ∫ t in E, |adjointKernelOp E ζ h hmem t| :=
    fun h hmem hh_nn ↦ by
      have h0 := hshift E hE ζ hζ μ M hμ_fin hCarl hμ_ae h hmem hh_nn
      have hh_mem : MemLp h 2 (volume.restrict E) := by
        have h1 := (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).1 hmem
        exact Complex.reCLM.comp_memLp' h1
      have hh_int : IntegrableOn h E volume := hh_mem.integrable one_le_two
      have hΦh_int : IntegrableOn (fun x : ℝ ↦ shiftedPoissonPotential μ ζ x * h x) E volume :=
        integrableOn_mul_of_memLp_two
          (MemLp.of_bound hΦ_meas B_Φ ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hΦ_bd)))
          hh_mem
      have hsplit : ∫ x in E, φ x * h x =
          α * (∫ x in E, shiftedPoissonPotential μ ζ x * h x) - ∫ x in E, h x := by
        rw [← integral_const_mul, ← integral_sub (hΦh_int.const_mul α) hh_int]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp [φ]; ring)
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left h0 hα.le
      have hcancel : α * (C_B * M * ((∫ x in E, h x) +
          ∫ t in E, |adjointKernelOp E ζ h hmem t|)) =
          (∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t| := by
        dsimp [α]; field_simp [hCB.ne', hM.ne']
      linarith
  obtain ⟨θ, hθ_sm, hθ_ind, hθ_bd, hθ_ineq⟩ :=
    exists_dual_density_theta hE hζ hφ_meas hφ_bd hφ_ineq
  have hθ_mem : MemLp (E.indicator fun t : ℝ ↦ (θ t : ℂ)) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).2
      (MemLp.of_bound (Complex.continuous_ofReal.comp_stronglyMeasurable hθ_sm).aestronglyMeasurable
        1 (.of_forall fun t ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ_bd t))
  set Θ_E : Lp ℂ 2 (volume : Measure ℝ) := hθ_mem.toLp _
  let U : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * ∫ t in E, (θ t : ℂ) / ((t : ℂ) - z)
  have hU_eq : ∀ z : ℂ, U z = (Real.pi * Complex.I) * cauchyE E (fun t ↦ (θ t : ℂ)) z := fun z ↦ by
    dsimp [U]; rw [cauchyE_def]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← mul_assoc]
    congr 1; field_simp [hpi, Complex.I_ne_zero]
  have hU_diff : DifferentiableOn ℂ U (Complex.ofReal '' E)ᶜ := by
    have hθ_int : IntegrableOn (fun t : ℝ ↦ (θ t : ℂ)) E volume :=
      (MemLp.of_bound (Complex.continuous_ofReal.comp_stronglyMeasurable hθ_sm).aestronglyMeasurable
        1 (.of_forall fun t ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hθ_bd t)).integrable one_le_two
    have hd := (differentiableOn_cauchyE hE hθ_int).const_mul (Real.pi * Complex.I)
    exact hd.congr fun z _ ↦ hU_eq z
  have hU_ζ_re : (U ζ).re =
      (1 / 2) * ∫ t in E, θ t * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
    have hint : IntegrableOn (fun t : ℝ ↦ (θ t : ℂ) / ((t : ℂ) - ζ)) E volume := by
      have hm : AEStronglyMeasurable (fun t : ℝ ↦ (θ t : ℂ) / ((t : ℂ) - ζ)) (volume.restrict E) :=
        ((Complex.continuous_ofReal.comp_stronglyMeasurable hθ_sm).aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.measurable.sub
            measurable_const).inv.aestronglyMeasurable)).congr
          (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
      refine (integrableOn_const hE.measure_lt_top.ne :
          IntegrableOn (fun _ : ℝ ↦ ζ.im⁻¹) E volume).mono' hm (.of_forall fun t ↦ ?_)
      have hdist : ζ.im ≤ ‖(t : ℂ) - ζ‖ := by
        simpa [Complex.sub_im, abs_of_pos hζ] using Complex.abs_im_le_norm ((t : ℂ) - ζ)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
      calc |θ t| * ‖(t : ℂ) - ζ‖⁻¹ ≤ 1 * ‖(t : ℂ) - ζ‖⁻¹ :=
            mul_le_mul_of_nonneg_right (hθ_bd t) (inv_nonneg.2 (norm_nonneg _))
        _ = ‖(t : ℂ) - ζ‖⁻¹ := one_mul _
        _ ≤ ζ.im⁻¹ := inv_anti₀ hζ hdist
    dsimp [U]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_inv_ofReal_sub_eq]
  have hQ_cont : Continuous (fun t : ℝ ↦ (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) :=
    (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun _ ↦ by positivity
  have hθQ_int : IntegrableOn (fun t : ℝ ↦ θ t * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)))
      E volume :=
    (hQ_cont.continuousOn.integrableOn_compact hE).norm.mono'
      (hθ_sm.aestronglyMeasurable.mul hQ_cont.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hθ_bd t))
  have hae_pot_le : ∀ᵐ x ∂(volume.restrict E),
      φ x ≤ -(Real.pi / 2) * (hilbertTransform1D Θ_E x).re - (U ζ).re := by
    let D : ℝ → ℝ := fun x ↦ φ x - (-(Real.pi / 2) * (hilbertTransform1D Θ_E x).re - (U ζ).re)
    have hD_int : IntegrableOn D E volume :=
      ((MemLp.of_bound hφ_meas (α * B_Φ + 1)
          ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hφ_bd))).integrable one_le_two).sub
        (((memLp_restrict_re_of_memLp_complex (Lp.memLp (hilbertTransform1D Θ_E))).integrable
          one_le_two).const_mul _ |>.sub (integrableOn_const hE.measure_lt_top.ne))
    have hD_le := ae_le_zero_of_integral_mul_nonpos hE hD_int fun h hh_nn ↦ by
      have hh_mem := memLp_indicator_ofReal_of_memLp_restrict hE.measurableSet (Lp.memLp h)
      have h1 := hθ_ineq h hh_nn
      have hpair : ∫ t in E, θ t * adjointKernelOp E ζ (h : ℝ → ℝ) hh_mem t =
          ∫ x in E, (-(Real.pi / 2) * (hilbertTransform1D Θ_E x).re - (U ζ).re) * h x := by
        simp_rw [adjointKernelOp_def]
        have hterm1_int : IntegrableOn (fun t : ℝ ↦ θ t * ((Real.pi / 2) *
            (hilbertTransform1D (hh_mem.toLp _) t).re)) E volume :=
          integrableOn_mul_of_memLp_two
            (MemLp.of_bound hθ_sm.aestronglyMeasurable 1 (.of_forall hθ_bd))
            ((memLp_restrict_re_of_memLp_complex
              (Lp.memLp (hilbertTransform1D (hh_mem.toLp _)))).const_mul _)
        have hterm2_int : IntegrableOn (fun t : ℝ ↦ θ t * (((∫ x in E, (h : ℝ → ℝ) x) / 2) *
            ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)))) E volume :=
          (hθQ_int.const_mul ((∫ x in E, (h : ℝ → ℝ) x) / 2)).congr (.of_forall fun t ↦ by ring)
        have hsub : ∫ t in E, θ t * ((Real.pi / 2) * (hilbertTransform1D (hh_mem.toLp _) t).re -
              ((∫ x in E, (h : ℝ → ℝ) x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) =
            (∫ t in E, θ t * ((Real.pi / 2) * (hilbertTransform1D (hh_mem.toLp _) t).re)) -
              ∫ t in E, θ t * (((∫ x in E, (h : ℝ → ℝ) x) / 2) *
                ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) := by
          rw [← integral_sub hterm1_int hterm2_int]
          exact integral_congr_ae (.of_forall fun t ↦ by ring)
        rw [hsub]
        have ht1 : ∫ t in E, θ t * ((Real.pi / 2) * (hilbertTransform1D (hh_mem.toLp _) t).re) =
            ∫ x in E, (-(Real.pi / 2) * (hilbertTransform1D Θ_E x).re) * h x := by
          have heq1 : ∫ t in E, θ t * ((Real.pi / 2) * (hilbertTransform1D (hh_mem.toLp _) t).re) =
              (Real.pi / 2) * ∫ t in E, θ t * (hilbertTransform1D (hh_mem.toLp _) t).re := by
            rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
          rw [heq1, hilbertTransform1D_skew_adjoint_real hE.measurableSet hθ_mem hh_mem,
            mul_neg, ← integral_const_mul, ← integral_neg]
          exact integral_congr_ae (.of_forall fun _ ↦ by ring)
        have ht2 : ∫ t in E, θ t * (((∫ x in E, (h : ℝ → ℝ) x) / 2) *
              ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) =
            ∫ x in E, (U ζ).re * h x := by
          have heq2 : ∫ t in E, θ t * (((∫ x in E, (h : ℝ → ℝ) x) / 2) *
                ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) =
              ((∫ x in E, (h : ℝ → ℝ) x) / 2) *
                ∫ t in E, θ t * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
            rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
          rw [heq2, integral_const_mul, hU_ζ_re]; ring
        rw [ht1, ht2, ← integral_sub
          (integrableOn_mul_of_memLp_two
            ((memLp_restrict_re_of_memLp_complex
              (Lp.memLp (hilbertTransform1D Θ_E))).const_mul _)
            (Lp.memLp h))
          (((Lp.memLp h).integrable one_le_two).const_mul _)]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      have hsplit : ∫ x in E, D x * h x =
          (∫ x in E, φ x * h x) -
            ∫ x in E, (-(Real.pi / 2) * (hilbertTransform1D Θ_E x).re - (U ζ).re) * h x := by
        have hRsub : MemLp
            (fun x : ℝ ↦ -(Real.pi / 2) * (hilbertTransform1D Θ_E x).re - (U ζ).re) 2
            (volume.restrict E) :=
          ((memLp_restrict_re_of_memLp_complex
            (Lp.memLp (hilbertTransform1D Θ_E))).const_mul _).sub
            (MemLp.of_bound aestronglyMeasurable_const |(U ζ).re| (.of_forall fun _ ↦ le_rfl))
        rw [← integral_sub
          (integrableOn_mul_of_memLp_two
            (MemLp.of_bound hφ_meas (α * B_Φ + 1)
              ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hφ_bd))) (Lp.memLp h))
          (integrableOn_mul_of_memLp_two hRsub (Lp.memLp h))]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp [D]; ring)
      rw [hsplit, ← hpair]; linarith
    filter_upwards [hD_le] with x hx; dsimp [D] at hx; linarith
  have hΦ_nn : ∀ x : ℝ, 0 ≤ shiftedPoissonPotential μ ζ x := fun x ↦ by
    rw [shiftedPoissonPotential_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hμ_ae] with w hw
    exact mul_nonneg (div_nonneg hζ.le (by positivity)) (poissonKernelUHP_nonneg hw.1 x)
  have hU_bv : HasL2BoundaryValues E U
      (fun x ↦ (Real.pi * Complex.I) * ((1 / 2 : ℂ) * E.indicator (fun t ↦ (θ t : ℂ)) x +
        (Complex.I / 2) * hilbertTransform1D Θ_E x))
      (fun x ↦ (Real.pi * Complex.I) * (-(1 / 2 : ℂ) * E.indicator (fun t ↦ (θ t : ℂ)) x +
        (Complex.I / 2) * hilbertTransform1D Θ_E x)) := by
    have hc_bv : HasL2BoundaryValues E (cauchyE E fun t ↦ (θ t : ℂ))
        (fun x ↦ (1 / 2 : ℂ) * E.indicator (fun t ↦ (θ t : ℂ)) x +
          (Complex.I / 2) * hilbertTransform1D Θ_E x)
        (fun x ↦ -(1 / 2 : ℂ) * E.indicator (fun t ↦ (θ t : ℂ)) x +
          (Complex.I / 2) * hilbertTransform1D Θ_E x) :=
      (hasL2BoundaryValues_def ..).2 ⟨0, fun t ↦ (θ t : ℂ), hθ_mem, fun z _ ↦ by simp,
        .of_forall fun x ↦ by ring, .of_forall fun x ↦ by ring⟩
    have hsm := hasL2BoundaryValues_smul (Real.pi * Complex.I) hc_bv
    obtain ⟨c, ψ, hm, hr, hp, hmin⟩ := (hasL2BoundaryValues_def ..).1 hsm
    exact (hasL2BoundaryValues_def ..).2 ⟨c, ψ, hm, fun z hz ↦ (hU_eq z).trans (hr z hz), hp, hmin⟩
  set U_p : ℝ → ℂ := fun x ↦ (Real.pi * Complex.I) *
    ((1 / 2 : ℂ) * E.indicator (fun t ↦ (θ t : ℂ)) x + (Complex.I / 2) * hilbertTransform1D Θ_E x)
  set U_m : ℝ → ℂ := fun x ↦ (Real.pi * Complex.I) *
    (-(1 / 2 : ℂ) * E.indicator (fun t ↦ (θ t : ℂ)) x + (Complex.I / 2) * hilbertTransform1D Θ_E x)
  have hRΘ_im : ∀ᵐ x ∂(volume : Measure ℝ), (hilbertTransform1D Θ_E x).im = 0 :=
    ae_im_hilbertTransform1D_eq_zero (by
      filter_upwards [hθ_mem.coeFn_toLp] with t ht
      rw [ht]; by_cases htE : t ∈ E <;> simp [htE])
  have hUpm_re : ∀ᵐ x ∂(volume : Measure ℝ),
      (U_p x).re = -(Real.pi / 2) * (hilbertTransform1D Θ_E x).re ∧
      (U_m x).re = -(Real.pi / 2) * (hilbertTransform1D Θ_E x).re := by
    filter_upwards [hRΘ_im] with x hx
    constructor <;>
    · dsimp [U_p, U_m]
      by_cases hxE : x ∈ E <;>
      · simp [hxE, Complex.mul_re, Complex.mul_im, hx]; ring
  let V : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (U ζ - U z)
  let W : ℂ → ℂ := fun z ↦ Complex.exp (V z)
  have hW_re_nn : ∀ z : ℂ, 0 ≤ (W z).re := fun z ↦ by
    have hV_im : |(V z).im| ≤ Real.pi / 2 := by
      have h1 : (V z).im = (1 / 2) * ((U ζ).im - (U z).im) := by
        dsimp [V]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
      rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hζ_im := abs_im_potential_le_pi_div_two hE hθ_sm hθ_bd ζ
      have hz_im := abs_im_potential_le_pi_div_two hE hθ_sm hθ_bd z
      linarith [abs_sub (U ζ).im (U z).im]
    dsimp [W]; rw [Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.1 hV_im))
  obtain ⟨nsU, hnsU, hUp_seq, hUm_seq⟩ :=
    exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hU_bv invSucc_pos_pot tendsto_invSucc_pot
  have hW_bound : ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖W z‖ ≤ Real.exp (1 / 2) := by
    have hF_bound : ∀ {ε : ℝ}, 0 < ε → ∀ z ∈ (Complex.ofReal '' E)ᶜ,
        ‖W z / (1 + (ε : ℂ) * W z)‖ ≤ Real.exp (1 / 2) := fun {ε} hε ↦ by
      let Fε : ℂ → ℂ := fun z ↦ W z / (1 + (ε : ℂ) * W z)
      have hW_diff : DifferentiableOn ℂ W (Complex.ofReal '' E)ᶜ :=
        (((differentiableOn_const (U ζ)).sub hU_diff).const_mul (1 / 2 : ℂ)).cexp
      have hFε_diff : DifferentiableOn ℂ Fε (Complex.ofReal '' E)ᶜ :=
        hW_diff.div ((differentiableOn_const 1).add (hW_diff.const_mul (ε : ℂ))) fun z _ h0 ↦ by
          have h1 := (norm_one_add_mul_ge hε (hW_re_nn z)).1
          rw [h0, norm_zero] at h1; linarith
      have hFε_le : ∀ z : ℂ, ‖Fε z‖ ≤ 1 / ε := fun z ↦ by
        dsimp [Fε]; rw [norm_div]
        have h2 := (norm_one_add_mul_ge hε (hW_re_nn z)).2
        have hden_pos : 0 < ‖1 + (ε : ℂ) * W z‖ :=
          lt_of_lt_of_le zero_lt_one (norm_one_add_mul_ge hε (hW_re_nn z)).1
        rw [div_le_div_iff₀ hden_pos hε]
        linarith
      have hFε_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ Fε :=
        ⟨hFε_diff, 1 / ε, by positivity, fun z _ ↦ hFε_le z⟩
      obtain ⟨Fp, Fm, _, _, hFbv, _⟩ :=
        exists_Hinfty_boundary_values hE (by positivity : 0 ≤ 1 / ε) hFε_bh fun z _ ↦ hFε_le z
      obtain ⟨nsF, hnsF, hFp_seq, hFm_seq⟩ :=
        exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hFbv
          (fun k ↦ invSucc_pos_pot (nsU k)) (tendsto_invSucc_pot.comp hnsU.tendsto_atTop)
      have hF_bd_ae : ∀ᵐ x ∂(volume.restrict E),
          ‖Fp x‖ ≤ Real.exp (1 / 2) ∧ ‖Fm x‖ ≤ Real.exp (1 / 2) := by
        have hstep : ∀ (x : ℝ) (u_lim f_lim : ℂ) (s : ℝ),
            Tendsto (fun k ↦ U ((x : ℂ) + (s * (1 / ((nsU (nsF k) : ℝ) + 1)) : ℂ) * I))
              atTop (𝓝 u_lim) →
            Tendsto (fun k ↦ Fε ((x : ℂ) + (s * (1 / ((nsU (nsF k) : ℝ) + 1)) : ℂ) * I))
              atTop (𝓝 f_lim) →
            (U ζ - u_lim).re ≤ 1 →
            ‖f_lim‖ ≤ Real.exp (1 / 2) := fun x u_lim f_lim s hUlim hFlim hre ↦ by
          set w_lim : ℂ := Complex.exp ((1 / 2 : ℂ) * (U ζ - u_lim))
          have hWlim : Tendsto (fun k ↦
              W ((x : ℂ) + (s * (1 / ((nsU (nsF k) : ℝ) + 1)) : ℂ) * I)) atTop (𝓝 w_lim) :=
            Complex.continuous_exp.continuousAt.tendsto.comp
              (((tendsto_const_nhds.sub hUlim).const_mul (1 / 2 : ℂ)))
          have hw_re : 0 ≤ w_lim.re :=
            ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hWlim)
              (.of_forall fun k ↦ hW_re_nn _)
          have hden_ge := (norm_one_add_mul_ge hε hw_re).1
          have hden_ne : 1 + (ε : ℂ) * w_lim ≠ 0 :=
            norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hden_ge)
          have hFlim2 : Tendsto (fun k ↦
              Fε ((x : ℂ) + (s * (1 / ((nsU (nsF k) : ℝ) + 1)) : ℂ) * I))
              atTop (𝓝 (w_lim / (1 + (ε : ℂ) * w_lim))) :=
            hWlim.div (tendsto_const_nhds.add (hWlim.const_mul (ε : ℂ))) hden_ne
          have hfeq : f_lim = w_lim / (1 + (ε : ℂ) * w_lim) :=
            tendsto_nhds_unique hFlim hFlim2
          rw [hfeq, norm_div]
          have hw_norm : ‖w_lim‖ ≤ Real.exp (1 / 2) := by
            dsimp [w_lim]; rw [Complex.norm_exp]
            have hre2 : ((1 / 2 : ℂ) * (U ζ - u_lim)).re = (1 / 2) * (U ζ - u_lim).re := by
              rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [hre2]; exact Real.exp_le_exp.2 (by linarith)
          exact (div_le_self (norm_nonneg _) hden_ge).trans hw_norm
        filter_upwards [hae_pot_le,
          hUpm_re.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
          hUp_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
          hUm_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
          hFp_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
          hFm_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)]
          with x hφx hre_x hUp hUm hFp hFm
        have hre_p : (U ζ - U_p x).re ≤ 1 := by
          rw [Complex.sub_re, hre_x.1]; dsimp [φ] at hφx
          nlinarith [hΦ_nn x]
        have hre_m : (U ζ - U_m x).re ≤ 1 := by
          rw [Complex.sub_re, hre_x.2]; dsimp [φ] at hφx
          nlinarith [hΦ_nn x]
        refine ⟨hstep x (U_p x) (Fp x) 1 ?_ ?_ hre_p,
          hstep x (U_m x) (Fm x) (-1) ?_ ?_ hre_m⟩
        · refine (hUp.comp hnsF.tendsto_atTop).congr fun k ↦ ?_
          dsimp only [Function.comp_apply]; congr 1; push_cast; ring
        · refine hFp.congr fun k ↦ ?_
          congr 1; push_cast; ring
        · refine (hUm.comp hnsF.tendsto_atTop).congr fun k ↦ ?_
          dsimp only [Function.comp_apply]; congr 1; push_cast; ring
        · refine hFm.congr fun k ↦ ?_
          congr 1; push_cast; ring
      exact norm_le_of_ae_boundary_le hE hE_pos (Real.exp_pos _).le hFε_bh hFbv hF_bd_ae
    intro z hz
    have hlim : Tendsto (fun ε : ℝ ↦ ‖W z / (1 + (ε : ℂ) * W z)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖W z‖) := by
      have hden : Tendsto (fun ε : ℝ ↦ (1 : ℂ) + (ε : ℂ) * W z) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_id.mono_left nhdsWithin_le_nhds))
        simpa using tendsto_const_nhds.add (h0.mul_const (W z))
      have hdiv := ((tendsto_const_nhds (x := W z)).div hden one_ne_zero).norm
      simpa using hdiv
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ hF_bound hε z hz)
  let G : ℂ → ℂ := fun z ↦ Complex.exp (U ζ - U z)
  have hG_eq_W2 : ∀ z : ℂ, G z = W z ^ 2 := fun z ↦ by
    dsimp [G, W, V]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hG_bd : ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖G z‖ ≤ Real.exp 1 := fun z hz ↦ by
    rw [hG_eq_W2, norm_pow]
    calc ‖W z‖ ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hW_bound z hz) 2
      _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hG_diff : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ :=
    ((differentiableOn_const (U ζ)).sub hU_diff).cexp
  have hG_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ G :=
    ⟨hG_diff, Real.exp 1, (Real.exp_pos _).le, hG_bd⟩
  obtain ⟨Gp, Gm, _, _, hGbv, _⟩ :=
    exists_Hinfty_boundary_values hE (Real.exp_pos 1).le hG_bh hG_bd
  obtain ⟨nsG, hnsG, hGp_seq, hGm_seq⟩ :=
    exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hGbv
      (fun k ↦ invSucc_pos_pot (nsU k)) (tendsto_invSucc_pot.comp hnsU.tendsto_atTop)
  refine ⟨G, Gp, Gm, hG_bh, by simp [G], hG_bd, hGbv, ?_⟩
  filter_upwards [hae_pot_le,
    hUpm_re.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
    hUp_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
    hUm_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
    hGp_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
    hGm_seq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)]
    with x hφx hre_x hUp hUm hGp hGm
  have hGp_eq : Gp x = Complex.exp (U ζ - U_p x) :=
    tendsto_nhds_unique hGp
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hUp.comp hnsG.tendsto_atTop)))
  have hGm_eq : Gm x = Complex.exp (U ζ - U_m x) :=
    tendsto_nhds_unique hGm
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hUm.comp hnsG.tendsto_atTop)))
  rw [hGp_eq, hGm_eq, Complex.norm_exp, Complex.norm_exp, Complex.sub_re, Complex.sub_re,
    hre_x.1, hre_x.2]
  dsimp [φ] at hφx
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

end

end Complex.Denjoy
