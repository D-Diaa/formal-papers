module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.FriedrichsConvergence
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.RenormalizedHelpers

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Mollified Continuity Equation and $W^{1, 1}_t$ Primitive Representation

Proves test-function bounds, spacetime integrability helpers for mollified continuity
equations, spatial mollification commutation (`weak_mollified_pde_test`), and the a.e. primitive
representation `uε(t, x) = cε(x) + ∫_0^t gε(s, x) ds` (`uε_ae_eq_primitive`) for bounded-in-time
$L^{p'}$ weak solutions of $\partial_t u + \mathrm{div}_x(b u) = 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions Gradient InnerProductSpace
open scoped Pointwise Topology

namespace MeasureTheory.ContinuityTransportProof

section MollifiedContinuityIdentity

private def mollifyTestCont {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, (mollifierBump ε hε).normed volume (x - q.2) * χ (q.1, x)

private lemma mollifyTestCont_eq_setIntegral {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    mollifyTestCont ε hε χ q =
      ∫ x in Prod.snd '' tsupport χ,
        (mollifierBump ε hε).normed volume (x - q.2) * χ (q.1, x) := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(q.1, x), h, rfl⟩)]

private lemma tsupport_mollifyTestCont_subset {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    {T : ℝ} {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ) :
    tsupport (mollifyTestCont ε hε χ) ⊆
      (Prod.fst '' tsupport χ) ×ˢ
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) ε + Prod.snd '' tsupport χ) := by
  set Kx := Prod.snd '' tsupport χ
  have hKε : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) ε + Kx) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).add
      (hχ.hasCompactSupport.image continuous_snd)
  refine closure_minimal (fun q hq ↦ ?_)
    ((hχ.hasCompactSupport.image continuous_fst).isClosed.prod hKε.isClosed)
  rw [Function.mem_support] at hq
  constructor
  · by_contra hnt
    refine hq (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
    simp [eq_zero_of_notMem_tsupport (fun h ↦ hnt ⟨(q.1, x), h, rfl⟩)]
  · by_contra hny
    refine hq (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ Kx
    · have hnot : x - q.2 ∉ tsupport ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed
          volume) := fun hmem ↦ by
        have hsub : tsupport ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed
            volume) ⊆ closedBall 0 ε := by
          rw [tsupport, (mollifierBump ε hε).support_normed_eq, mollifierBump_rOut]
          exact closure_minimal ball_subset_closedBall isClosed_closedBall
        have hneg : q.2 - x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
          simpa [mem_closedBall, dist_zero_right, norm_sub_rev] using hsub hmem
        exact hny ⟨q.2 - x, hneg, x, hx, by abel_nf⟩
      simp [eq_zero_of_notMem_tsupport hnot]
    · simp [eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(q.1, x), h, rfl⟩)]

private lemma isSmoothCompactTestOn_mollifyTestCont {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    {T : ℝ} {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ) :
    IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) (mollifyTestCont ε hε χ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show mollifyTestCont ε hε χ = fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ x in Prod.snd '' tsupport χ,
          (mollifierBump ε hε).normed volume (x - q.2) * χ (q.1, x)
      from funext (mollifyTestCont_eq_setIntegral ε hε χ)]
    set Kx := Prod.snd '' tsupport χ
    have hKx : IsCompact Kx := hχ.hasCompactSupport.image continuous_snd
    exact ContDiff.parametric_integral (μ := volume) hKx Subset.rfl hKx.measure_lt_top.ne
      (((mollifierBump ε hε).contDiff_normed.comp
        (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))).mul
        (hχ.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))
  · have hK : IsCompact ((Prod.fst '' tsupport χ) ×ˢ
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) ε + Prod.snd '' tsupport χ)) :=
      (hχ.hasCompactSupport.image continuous_fst).prod
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).add
          (hχ.hasCompactSupport.image continuous_snd))
    exact HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport _).trans (tsupport_mollifyTestCont_subset ε hε hχ))
  · exact (tsupport_mollifyTestCont_subset ε hε hχ).trans fun q hq ↦ by
      rcases hq.1 with ⟨p, hp, hqp⟩
      exact ⟨hqp ▸ (hχ.tsupport_subset hp).1, trivial⟩

private lemma hasFDerivAt_integral_of_continuousOn_fderiv_compact
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K : Set E} (hK : IsCompact K)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → E → F} {f' : G → E → (G →L[ℝ] F)} {x₀ : G}
    (hf : Continuous (Function.uncurry f))
    (hdiff : ∀ x ∈ K, ∀ g, HasFDerivAt (fun w ↦ f w x) (f' g x) g)
    (hf' : Continuous (Function.uncurry f')) :
    HasFDerivAt (fun g ↦ ∫ x in K, f g x ∂μ) (∫ x in K, f' x₀ x ∂μ) x₀ := by
  have hfd_eq : ∀ x ∈ K, ∀ g, fderiv ℝ (fun w ↦ f w x) g = f' g x :=
    fun x hx g ↦ (hdiff x hx g).fderiv
  have hf'_on : ContinuousOn (fun p : G × E ↦ fderiv ℝ (fun w ↦ f w p.2) p.1) (univ ×ˢ K) :=
    hf'.continuousOn.congr fun p hp ↦ hfd_eq p.2 hp.2 p.1
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv (x₀ := x₀) (μ := μ) Filter.univ_mem hK
    hK.measurableSet hK.measure_lt_top.ne Subset.rfl hf.continuousOn
    (fun x hx g _ ↦ (hdiff x hx g).differentiableAt.differentiableWithinAt) hf'_on
  have heq : (∫ x in K, fderiv ℝ (fun w ↦ f w x) x₀ ∂μ) = ∫ x in K, f' x₀ x ∂μ :=
    setIntegral_congr_fun hK.measurableSet fun x hx ↦ hfd_eq x hx x₀
  exact heq ▸ hfd

private lemma deriv_fst_mollifyTestCont {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    {T : ℝ} {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ mollifyTestCont ε hε χ (s, y)) t =
      ∫ x, (mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t := by
  set Kx := Prod.snd '' tsupport χ
  have hKx : IsCompact Kx := hχ.hasCompactSupport.image continuous_snd
  rw [show (fun s ↦ mollifyTestCont ε hε χ (s, y)) =
      fun s ↦ ∫ x in Kx, (mollifierBump ε hε).normed volume (x - y) * χ (s, x)
    from funext fun s ↦ mollifyTestCont_eq_setIntegral ε hε χ (s, y)]
  set F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ (mollifierBump ε hε).normed volume (x - y) * χ (s, x)
  set F' : ℝ → EuclideanSpace ℝ (Fin d) → (ℝ →L[ℝ] ℝ) := fun s x ↦
    ((mollifierBump ε hε).normed volume (x - y) * deriv (fun r ↦ χ (r, x)) s) •
      ContinuousLinearMap.id ℝ ℝ
  have hdiff : ∀ x ∈ Kx, ∀ s, HasFDerivAt (fun r ↦ F r x) (F' s x) s := fun x _ s ↦ by
    have h1 : ContDiff ℝ ∞ (fun r : ℝ ↦ χ (r, x)) :=
      hχ.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := x)))
    have hd := (h1.differentiable (by simp) s).hasDerivAt.const_mul
      ((mollifierBump ε hε).normed volume (x - y))
    convert hd.hasFDerivAt using 1; ext; simp [F', mul_comm]
  have hF_c : Continuous (Function.uncurry F) :=
    (((mollifierBump ε hε).continuous_normed (μ := volume)).comp
      (continuous_snd.sub continuous_const)).mul hχ.contDiff.continuous
  have hF'_c : Continuous (Function.uncurry F') :=
    ((((mollifierBump ε hε).continuous_normed (μ := volume)).comp
      (continuous_snd.sub continuous_const)).mul
      (continuous_deriv_fst_smoothCompactTest hχ)).smul continuous_const
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv_compact
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hKx hF_c hdiff hF'_c (x₀ := t)
  rw [hfd.hasDerivAt.deriv]
  have hintF' : IntegrableOn (fun x ↦ F' t x) Kx volume :=
    (hF'_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hKx
  rw [ContinuousLinearMap.integral_apply hintF' 1]
  trans ∫ x in Kx, (mollifierBump ε hε).normed volume (x - y) * deriv (fun r ↦ χ (r, x)) t
  · refine setIntegral_congr_fun hKx.measurableSet fun x _ ↦ ?_
    simp [F']
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [(smoothCompactTest_derivs_zero_of_notMem_tsupport (fun h ↦ hx ⟨(t, x), h, rfl⟩)).2.1,
      mul_zero]

private lemma fderiv_snd_mollifyTestCont {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    {T : ℝ} {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ)
    (t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ mollifyTestCont ε hε χ (t, z)) y v =
      -∫ x, χ (t, x) * ⟪v, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ := by
  set Kx := Prod.snd '' tsupport χ
  have hKx : IsCompact Kx := hχ.hasCompactSupport.image continuous_snd
  rw [show (fun z ↦ mollifyTestCont ε hε χ (t, z)) =
      fun z ↦ ∫ x in Kx, (mollifierBump ε hε).normed volume (x - z) * χ (t, x)
    from funext fun z ↦ mollifyTestCont_eq_setIntegral ε hε χ (t, z)]
  set ρ : EuclideanSpace ℝ (Fin d) → ℝ := (mollifierBump ε hε).normed volume
  set F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x ↦ ρ (x - z) * χ (t, x)
  set F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun z x ↦
    -(χ (t, x) • fderiv ℝ ρ (x - z))
  have hdiff : ∀ x ∈ Kx, ∀ z, HasFDerivAt (fun w ↦ F w x) (F' z x) z := fun x _ z ↦ by
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ x - w)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z := by
      simpa [Pi.sub_def] using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hρ_cd : ContDiff ℝ 1 ρ := (mollifierBump ε hε).contDiff_normed (μ := volume)
    have hρ := ((hρ_cd.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z hsub).mul_const
      (χ (t, x))
    exact hρ.congr_fderiv (by ext w; simp [F'])
  have hF_c : Continuous (Function.uncurry F) :=
    (((mollifierBump ε hε).continuous_normed (μ := volume)).comp
      (continuous_snd.sub continuous_fst)).mul
      (hχ.contDiff.continuous.comp (continuous_const.prodMk continuous_snd))
  have hF'_c : Continuous (Function.uncurry F') :=
    ((hχ.contDiff.continuous.comp (continuous_const.prodMk continuous_snd)).smul
      ((((mollifierBump ε hε).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).comp
        (continuous_snd.sub continuous_fst))).neg
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv_compact
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hKx hF_c hdiff hF'_c (x₀ := y)
  rw [hfd.fderiv]
  have hintF' : IntegrableOn (fun x ↦ F' y x) Kx volume :=
    (hF'_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hKx
  rw [ContinuousLinearMap.integral_apply hintF' v]
  trans -∫ x in Kx, χ (t, x) * ⟪v, ∇ ρ (x - y)⟫_ℝ
  · rw [← integral_neg]
    refine setIntegral_congr_fun hKx.measurableSet fun x _ ↦ ?_
    simp only [F', neg_apply, smul_apply, smul_eq_mul]
    rw [← inner_gradient_left, real_inner_comm]
  · congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(t, x), h, rfl⟩)]

private lemma stronglyMeasurable_gradient_mollifySpace_ker {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (ε : ℝ) (hε : 0 < ε) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ y, u q.1 y • ∇ ((mollifierBump ε hε).normed volume) (q.2 - y)) :=
  ((hu_meas.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable.smul
    ((continuous_gradient_mollifierBump_normed (μ := volume) ε hε).comp
      ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable
    ).integral_prod_right'

private lemma memLp_gradient_mollifierBump {d : ℕ} (ε : ℝ) (hε : 0 < ε) (q : ℝ≥0∞) :
    MemLp (∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume)) q volume := by
  set G := ∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume)
  have hsupp : Function.support G ⊆ closedBall 0 ε := fun x hx ↦ by
    by_contra hnot
    exact hx (image_eq_zero_of_notMem_tsupport fun h ↦
      hnot (tsupport_gradient_mollifierBump_normed_subset ε hε h))
  have hind : G = (closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).indicator G := by
    ext1 x; by_cases hx : x ∈ closedBall 0 ε
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; exact Classical.byContradiction fun hne ↦ hx (hsupp hne)
  rw [MemLp, hind, eLpNorm_indicator_eq_eLpNorm_restrict
    isClosed_closedBall.measurableSet.nullMeasurableSet]
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) ε) := isCompact_closedBall 0 ε
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) ε)) :=
    ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_gradient_mollifierBump_normed ε hε).continuousOn
  exact (memLp_top_of_bound (continuous_gradient_mollifierBump_normed ε hε).aestronglyMeasurable
    C ((ae_restrict_mem isClosed_closedBall.measurableSet).mono hC)).mono_exponent le_top

private lemma norm_gradient_mollifySpace_le_of_memLp {d : ℕ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p') (ε : ℝ) (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_loc : LocallyIntegrable f volume)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : eLpNorm f p' volume ≤ ENNReal.ofReal M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (mollifySpace volume ε hε f) x‖ ≤
      M * (eLpNorm (∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume))
        p volume).toReal := by
  rw [gradient_mollifySpace_eq ε hε hf_loc x]
  set G := ∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume)
  have hG_mem : MemLp G p volume := memLp_gradient_mollifierBump ε hε p
  have hGx_m : AEStronglyMeasurable (fun y ↦ G (x - y)) volume :=
    ((continuous_gradient_mollifierBump_normed ε hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hGx_lp : eLpNorm (fun y ↦ G (x - y)) p volume = eLpNorm G p volume :=
    eLpNorm_comp_measurePreserving hG_mem.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have hL1_le : ∫⁻ y, ‖f y • G (x - y)‖ₑ ≤ ENNReal.ofReal M * eLpNorm G p volume := by
    refine (lintegral_mono fun y ↦ le_of_eq (eNorm_smul _ _)).trans ?_
    exact (lintegral_enorm_mul_enorm_le hpp'.symm hf_loc.aestronglyMeasurable hGx_m).trans
      (hGx_lp ▸ mul_le_mul_left hM (eLpNorm G p volume))
  have hint_prod : Integrable (fun y ↦ f y • G (x - y)) volume :=
    ⟨hf_loc.aestronglyMeasurable.smul hGx_m, by
      rw [hasFiniteIntegral_iff_eNorm]
      exact hL1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_mem.eLpNorm_lt_top)⟩
  calc ‖∫ y, f y • G (x - y)‖
      ≤ ∫ y, ‖f y • G (x - y)‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖f y • G (x - y)‖ₑ).toReal :=
        integral_norm_eq_lintegral_eNorm hint_prod.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal M * eLpNorm G p volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_mem.eLpNorm_lt_top.ne)
          hL1_le
    _ = M * (eLpNorm G p volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]

private lemma ae_eLpNorm_lt_top_all_compact {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {g : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hg : Measurable (Function.uncurry g))
    (hglp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (g t) p (volume.restrict K) < ⊤) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (g t) p (volume.restrict L) < ⊤ := by
  have hall : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (g t) p (volume.restrict (closedBall 0 (k + 1 : ℝ))) < ⊤ := fun k ↦
    ae_eLpNorm_lt_top_of_lintegral_lt_top p hg (hglp _ (isCompact_closedBall 0 (k + 1)))
  refine (ae_all_iff.mpr hall).mono fun t ht L hL ↦ ?_
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_gt R
  exact (eLpNorm_mono_measure (g t) (Measure.restrict_mono
    (hR.trans (closedBall_subset_closedBall (by linarith))) le_rfl)).trans_lt (ht k)

lemma ae_good_slice {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemLp (u t) p' volume ∧ eLpNorm (u t) p' volume ≤ ENNReal.ofReal M ∧
      LocallyIntegrable (u t) volume ∧
      LocallyIntegrable (b t) volume ∧
      LocallyIntegrable (Db t) volume ∧
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (b t) (Db t) ∧
      (∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (b t) p (volume.restrict L) < ⊤) ∧
      (∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (Db t) p (volume.restrict L) < ⊤) ∧
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤ := by
  obtain ⟨M, hM0, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  have hdiv_meas : Measurable (Function.uncurry fun t x ↦
      ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) :=
    measurable_spatialDiv hDb_meas
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hMt, ae_slice_locallyIntegrable_of_memLp hpp'.symm.one_le hu_bdd,
    ae_locallyIntegrable_slice hb_loc, ae_locallyIntegrable_slice hDb_loc,
    ae_hasWeakFDerivOn_of_sobolev hb_loc hDb_loc hb_weak,
    ae_eLpNorm_lt_top_all_compact hb_meas hb_lp,
    ae_eLpNorm_lt_top_all_compact hDb_meas hDb_lp,
    ae_eLpNorm_lt_top_of_lintegral_lt_top ⊤ hdiv_meas hdiv_lp]
    with t ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
  exact ⟨ht1.1, ht1.2, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩

private lemma slice_mollified_rhs_eq {d : ℕ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p') (ε : ℝ) (hε : 0 < ε)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : MemLp u p' volume) (hu_loc : LocallyIntegrable u volume)
    (hb_loc : LocallyIntegrable b volume)
    (hb_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      eLpNorm b p (volume.restrict L) < ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    -⟪b x, ∇ (mollifySpace volume ε hε u) x⟫_ℝ -
        (∑ i : Fin d, Db x (EuclideanSpace.single i 1) i) *
          mollifySpace volume ε hε u x +
        contFriedrichsCommutator ε hε b Db u x =
      -∫ y, u y * ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ := by
  set ρ := (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume
  set L := closedBall x ε
  have hL : IsCompact L := isCompact_closedBall x ε
  have hsupp_ball : ∀ y ∉ L, ρ (x - y) = 0 ∧ ∇ ρ (x - y) = 0 := fun y hy ↦
    mollifierBump_normed_eq_zero_of_notMem_closedBall hε
      (by simpa [L, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy)
  obtain ⟨Cρ, hCρ⟩ := hL.exists_bound_of_continuousOn
    ((mollifierBump ε hε).continuous_normed.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨Cg, hCg⟩ := hL.exists_bound_of_continuousOn
    ((continuous_gradient_mollifierBump_normed (E := EuclideanSpace ℝ (Fin d)) (μ := volume) ε hε
      ).comp (continuous_const.sub continuous_id)).continuousOn
  have huL := hu_loc.integrableOn_isCompact hL
  have hi_uρ : Integrable (fun y ↦ u y * ρ (x - y)) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := L) fun y hy ↦ by
      by_contra hnot; exact hy (by simp [(hsupp_ball y hnot).1])).mp ?_
    refine (huL.norm.const_mul (max Cρ 0)).mono' (huL.aestronglyMeasurable.mul
      ((mollifierBump ε hε).continuous_normed.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
    rw [norm_mul, mul_comm (max Cρ 0)]
    exact mul_le_mul_of_nonneg_left ((hCρ y hy).trans (le_max_left _ _)) (norm_nonneg _)
  have hi_ugrad : Integrable (fun y ↦ u y • ∇ ρ (x - y)) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := L) fun y hy ↦ by
      by_contra hnot; exact hy (by simp [(hsupp_ball y hnot).2])).mp ?_
    refine (huL.norm.const_mul (max Cg 0)).mono' (huL.aestronglyMeasurable.smul
      ((continuous_gradient_mollifierBump_normed ε hε).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
    rw [norm_smul, mul_comm (max Cg 0)]
    exact mul_le_mul_of_nonneg_left ((hCg y hy).trans (le_max_left _ _)) (norm_nonneg _)
  have hi_ubx : Integrable (fun y ↦ u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ) volume :=
    (((innerSL ℝ (b x)).integrable_comp hi_ugrad)).congr (ae_of_all _ fun y ↦ by
      simp only [innerSL_apply_apply, inner_smul_right])
  have hi_uby : Integrable (fun y ↦ u y * ⟪b y, ∇ ρ (x - y)⟫_ℝ) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := L) fun y hy ↦ by
      by_contra hnot; exact hy (by simp [(hsupp_ball y hnot).2])).mp ?_
    have hb_m : AEStronglyMeasurable b (volume.restrict L) := hb_loc.aestronglyMeasurable.restrict
    have hu_m : AEStronglyMeasurable u (volume.restrict L) := hu_mem.aestronglyMeasurable.restrict
    have hgr_c : Continuous (fun y ↦ ∇ ρ (x - y)) :=
      (continuous_gradient_mollifierBump_normed ε hε).comp (continuous_const.sub continuous_id)
    have h_inner_m : AEStronglyMeasurable (fun y ↦ ⟪b y, ∇ ρ (x - y)⟫_ℝ) (volume.restrict L) :=
      hb_m.inner hgr_c.aestronglyMeasurable
    have h_enorm : ∫⁻ y in L, ‖u y‖ₑ * ‖⟪b y, ∇ ρ (x - y)⟫_ℝ‖ₑ ≤
        eLpNorm u p' (volume.restrict L) *
          (ENNReal.ofReal (max Cg 0) * eLpNorm b p (volume.restrict L)) := by
      have h1 := lintegral_enorm_mul_enorm_le hpp'.symm hu_m h_inner_m
      refine h1.trans (mul_le_mul_right ?_ _)
      have hmono : eLpNorm (fun y ↦ ⟪b y, ∇ ρ (x - y)⟫_ℝ) p (volume.restrict L) ≤
          eLpNorm (fun y ↦ max Cg 0 * ‖b y‖) p (volume.restrict L) := by
        refine eLpNorm_mono_ae_real h_inner_m ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
        exact (norm_inner_le_norm _ _).trans (by
          rw [mul_comm (max Cg 0)]
          exact mul_le_mul_of_nonneg_left ((hCg y hy).trans (le_max_left Cg 0)) (norm_nonneg _))
      have hsmul : (fun y ↦ max Cg 0 * ‖b y‖) = (max Cg 0) • fun y ↦ ‖b y‖ := rfl
      have heq_lp : eLpNorm (fun y ↦ max Cg 0 * ‖b y‖) p (volume.restrict L) =
          ENNReal.ofReal (max Cg 0) * eLpNorm b p (volume.restrict L) := by
        rw [hsmul, eLpNorm_const_smul, eLpNorm_norm (f := b) hb_m,
          Real.eNorm_eq_ofReal (le_max_right Cg 0)]
      exact hmono.trans_eq heq_lp
    have hfin : ∫⁻ y in L, ‖u y * ⟪b y, ∇ ρ (x - y)⟫_ℝ‖ₑ < ⊤ :=
      (lintegral_mono fun y ↦ le_of_eq (eNorm_mul _ _)).trans_lt (h_enorm.trans_lt
        (ENNReal.mul_lt_top
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hu_mem.eLpNorm_lt_top)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hb_lp L hL))))
    exact ⟨hu_m.mul h_inner_m, hfin⟩
  have hi_tr : Integrable (fun y ↦
      u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y))) volume :=
    (hi_uρ.const_mul (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x))).congr
      (ae_of_all _ fun y ↦ by ring)
  have h1 : -⟪b x, ∇ (mollifySpace volume ε hε u) x⟫_ℝ =
      ∫ y, -(u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ) := by
    rw [gradient_mollifySpace_eq ε hε hu_loc x, ← innerSL_apply_apply ℝ (b x),
      ← (innerSL ℝ (b x)).integral_comp_comm hi_ugrad, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [innerSL_apply_apply, inner_smul_right])
  have h2 : -((∑ i : Fin d, Db x (EuclideanSpace.single i 1) i) *
      mollifySpace volume ε hε u x) =
      ∫ y, -(u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y))) := by
    rw [← trace_eq_renormalizedTransportSpatialDiv_sum, mollifySpace_apply_eq,
      ← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have h3 : contFriedrichsCommutator ε hε b Db u x =
      ∫ y, (u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ - u y * ⟪b y, ∇ ρ (x - y)⟫_ℝ +
        u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y))) := by
    rw [contFriedrichsCommutator_apply]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [inner_sub_left]; ring)
  have hsum12 : (∫ y, -(u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ)) +
        ∫ y, -(u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y))) =
      ∫ y, (-(u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ) +
        -(u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y)))) :=
    (integral_add hi_ubx.neg hi_tr.neg).symm
  have hsum123 : (∫ y, (-(u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ) +
          -(u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y))))) +
        ∫ y, (u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ - u y * ⟪b y, ∇ ρ (x - y)⟫_ℝ +
          u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y))) =
      ∫ y, ((-(u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ) +
          -(u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y)))) +
        (u y * ⟪b x, ∇ ρ (x - y)⟫_ℝ - u y * ⟪b y, ∇ ρ (x - y)⟫_ℝ +
          u y * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ (x - y)))) :=
    (integral_add (hi_ubx.neg.add hi_tr.neg) ((hi_ubx.sub hi_uby).add hi_tr)).symm
  rw [sub_eq_add_neg, h1, h2, h3, hsum12, hsum123, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

lemma integrableOn_gε_compact {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        -⟪b q.1 q.2, ∇ (mollifySpace volume ε hε (u q.1)) q.2⟫_ℝ -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            mollifySpace volume ε hε (u q.1) q.2 +
          contFriedrichsCommutator ε hε (b q.1) (Db q.1) (u q.1) q.2)
      (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, hM0, hgood⟩ := ae_good_slice hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_bdd
  have huε_meas := measurable_mollifySpace_spacetime hu_meas ε hε
  have hgrad_sm := stronglyMeasurable_gradient_mollifySpace_ker hu_meas ε hε
  have hgrad_ae : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∇ (mollifySpace volume ε hε (u q.1)) q.2) =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ K)]
      fun q ↦ ∫ y, u q.1 y • ∇ ((mollifierBump ε hε).normed volume) (q.2 - y) := by
    rw [volume_prod_restrict_Ioo_compact]
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo 0 T))
      (ν := volume.restrict K)).ae hgood] with ⟨t, x⟩ ht
    exact gradient_mollifySpace_eq ε hε ht.2.2.1 x
  have h1 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      -⟪b q.1 q.2, ∇ (mollifySpace volume ε hε (u q.1)) q.2⟫_ℝ) (Set.Ioo 0 T ×ˢ K) volume := by
    set Cg := M * (eLpNorm (∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed
      volume)) p volume).toReal
    have hbK := integrableOn_b_compact hpp' hb_meas hb_lp hK
    have hm_grad := hgrad_sm.aestronglyMeasurable.mono_measure Measure.restrict_le_self |>.congr
      hgrad_ae.symm
    refine (hbK.norm.const_mul Cg).mono'
      (continuous_inner.comp_aestronglyMeasurable (hbK.aestronglyMeasurable.prodMk hm_grad)).neg ?_
    rw [volume_prod_restrict_Ioo_compact]
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo 0 T))
      (ν := volume.restrict K)).ae hgood] with ⟨t, x⟩ ht
    rw [norm_neg]
    exact (norm_inner_le_norm _ _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_gradient_mollifySpace_le_of_memLp hpp' ε hε ht.2.2.1 hM0 ht.2.1 x) (norm_nonneg _))
  have h2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
        mollifySpace volume ε hε (u q.1) q.2) (Set.Ioo 0 T ×ˢ K) volume := by
    set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
    have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
    rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
    have hm_prod : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        divb q.1 q.2 * mollifySpace volume ε hε (u q.1) q.2) := hdiv_meas.mul huε_meas
    refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hprod_eq :
        (∫⁻ q : ℝ × EuclideanSpace ℝ (Fin d),
            ‖(∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
              mollifySpace volume ε hε (u q.1) q.2‖ₑ
            ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K))) =
          ∫⁻ t in Set.Ioo 0 T,
            ∫⁻ x in K, ‖divb t x‖ₑ * ‖mollifySpace volume ε hε (u t) x‖ₑ := by
      rw [lintegral_prod _ hm_prod.eNorm.aemeasurable]
      exact lintegral_congr fun t ↦ lintegral_congr fun x ↦ eNorm_mul _ _
    rw [hprod_eq]
    set C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)
    have hC1_fin : C1 < ⊤ := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
      exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p)).eLpNorm_lt_top
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖divb t x‖ₑ * ‖mollifySpace volume ε hε (u t) x‖ₑ ≤
          ENNReal.ofReal M * C1 * eLpNorm (divb t) ⊤ volume := by
      filter_upwards [hgood] with t ht
      have hdiv_le : ∀ᵐ x ∂volume.restrict K, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume :=
        ae_mono Measure.restrict_le_self ((eNorm_ae_le_eLpNormEssSup (divb t) volume).mono
          fun _ hx ↦ hx.trans (eLpNorm_exponent_top
            (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable).ge)
      have huε_L1 : ∫⁻ x in K, ‖mollifySpace volume ε hε (u t) x‖ₑ ≤ ENNReal.ofReal M * C1 := by
        have hle_u : eLpNorm (mollifySpace volume ε hε (u t)) p' (volume.restrict K) ≤
            ENNReal.ofReal M :=
          (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
            ((mollifySpace_eLpNorm_le ε hε p' hpp'.symm.one_le
              ht.1.aestronglyMeasurable).trans ht.2.1)
        exact (lintegral_enorm_le_eLpNorm_mul_const hpp'.symm (f := mollifySpace volume ε hε (u t))
          (huε_meas.comp measurable_prodMk_left).aestronglyMeasurable).trans
            ((mul_le_mul_right hle_u C1).trans_eq (mul_comm _ _))
      calc ∫⁻ x in K, ‖divb t x‖ₑ * ‖mollifySpace volume ε hε (u t) x‖ₑ
          ≤ ∫⁻ x in K, eLpNorm (divb t) ⊤ volume * ‖mollifySpace volume ε hε (u t) x‖ₑ :=
            lintegral_mono_ae (hdiv_le.mono fun x hx ↦ mul_le_mul_left hx _)
        _ = eLpNorm (divb t) ⊤ volume * ∫⁻ x in K, ‖mollifySpace volume ε hε (u t) x‖ₑ :=
            lintegral_const_mul _ (huε_meas.comp measurable_prodMk_left).eNorm
        _ ≤ eLpNorm (divb t) ⊤ volume * (ENNReal.ofReal M * C1) := mul_le_mul_right huε_L1 _
        _ = ENNReal.ofReal M * C1 * eLpNorm (divb t) ⊤ volume := mul_comm _ _
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖divb t x‖ₑ * ‖mollifySpace volume ε hε (u t) x‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal M * C1 * eLpNorm (divb t) ⊤ volume :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal M * C1 * ∫⁻ t in Set.Ioo 0 T, eLpNorm (divb t) ⊤ volume :=
          lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hdiv_meas)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1_fin) hdiv_lp
  have h3 := integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
    (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hDb_lp hu_meas hu_bdd hK hε hε1
  exact (h1.sub h2).add h3

private lemma integrable_ker_fst_prod {d : ℕ} {T : ℝ} {p' : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (ε : ℝ) (hε : 0 < ε)
    {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ)
    (t : ℝ) {K K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hu_mem : MemLp u p' volume) (hu_loc : LocallyIntegrable u volume) :
    Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u r.1 * ((mollifierBump ε hε).normed volume (r.2 - r.1) * deriv (fun s ↦ χ (s, r.2)) t))
      ((volume.restrict K₁).prod (volume.restrict K)) := by
  obtain ⟨_, Cdt, _, _, _, _, _, hCdt, _⟩ := exists_bounds_smoothCompactTest hχ
  obtain ⟨Cρ, hCρ⟩ :=
    ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).hasCompactSupport_normed
      (μ := volume)).exists_bound_of_continuous ((mollifierBump ε hε).continuous_normed)
  have huK1 := hu_loc.integrableOn_isCompact hK₁
  set C0 : ℝ := max Cρ 0 * Cdt
  have hdom : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      C0 * ‖u r.1‖) ((volume.restrict K₁).prod (volume.restrict K)) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (volume.restrict K) :=
      integrableOn_const hK.measure_lt_top.ne
    simpa [mul_one] using (huK1.norm.const_mul C0).mul_prod h1
  have hm_u : AEStronglyMeasurable (fun r : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ u r.1) ((volume.restrict K₁).prod (volume.restrict K)) :=
    hu_mem.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hm_k : AEStronglyMeasurable (fun r : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
      (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume (r.2 - r.1) *
        deriv (fun s ↦ χ (s, r.2)) t) ((volume.restrict K₁).prod (volume.restrict K)) :=
    (((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).continuous_normed
      (μ := volume)).comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
      ((continuous_deriv_fst_smoothCompactTest hχ).comp
        (continuous_const.prodMk continuous_snd)).aestronglyMeasurable
  refine hdom.mono' (hm_u.mul hm_k) (ae_of_all _ fun r ↦ ?_)
  rw [norm_mul, norm_mul, mul_comm C0]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ((hCρ (r.2 - r.1)).trans (le_max_left Cρ 0)) (hCdt (t, r.2))
      (norm_nonneg _) (le_max_right Cρ 0)) (norm_nonneg _)

private lemma integrable_ker_snd_abstract {d : ℕ}
    {b G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {K K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hG_cont : Continuous G) {Cgρ : ℝ} (hCgρ : ∀ z, ‖G z‖ ≤ Cgρ)
    (hψ_cont : Continuous ψ) {Cχ : ℝ} (hCχ : ∀ x, ‖ψ x‖ ≤ Cχ)
    (hu_m : AEStronglyMeasurable u (volume.restrict K₁))
    (hb_m : AEStronglyMeasurable b (volume.restrict K₁))
    (hub_K1 : IntegrableOn (fun y ↦ ‖u y‖ * ‖b y‖) K₁ volume) :
    Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u r.1 * (⟪b r.1, G (r.2 - r.1)⟫_ℝ * ψ r.2))
      ((volume.restrict K₁).prod (volume.restrict K)) := by
  have h1K : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hdom : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((max Cgρ 0 * Cχ) * (‖u r.1‖ * ‖b r.1‖)) * 1)
      ((volume.restrict K₁).prod (volume.restrict K)) :=
    (hub_K1.const_mul (max Cgρ 0 * Cχ)).mul_prod h1K
  have hm_u := hu_m.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν := volume.restrict K))
  have hm_b := hb_m.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν := volume.restrict K))
  have hm_g : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ G (r.2 - r.1))
      ((volume.restrict K₁).prod (volume.restrict K)) :=
    (hG_cont.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
  have hm_ψ : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ψ r.2)
      ((volume.restrict K₁).prod (volume.restrict K)) :=
    (hψ_cont.comp continuous_snd).aestronglyMeasurable
  have hm := hm_u.mul ((continuous_inner.comp_aestronglyMeasurable (hm_b.prodMk hm_g)).mul hm_ψ)
  refine hdom.mono' hm (ae_of_all _ fun r ↦ ?_)
  rw [norm_mul, norm_mul, mul_one]
  have h1' : ‖⟪b r.1, G (r.2 - r.1)⟫_ℝ‖ ≤ max Cgρ 0 * ‖b r.1‖ :=
    (norm_inner_le_norm _ _).trans (by
      rw [mul_comm (max Cgρ 0)]
      exact mul_le_mul_of_nonneg_left ((hCgρ (r.2 - r.1)).trans (le_max_left Cgρ 0))
        (norm_nonneg _))
  have h2' : ‖⟪b r.1, G (r.2 - r.1)⟫_ℝ‖ * ‖ψ r.2‖ ≤ (max Cgρ 0 * Cχ) * ‖b r.1‖ :=
    (mul_le_mul h1' (hCχ r.2) (norm_nonneg _)
      (mul_nonneg (le_max_right Cgρ 0) (norm_nonneg _))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h2' (norm_nonneg _)).trans_eq (by ring)

private lemma exists_bound_gradient_mollifierBump_normed {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ∃ Cgρ : ℝ, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) z‖ ≤ Cgρ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε
    ).exists_bound_of_continuousOn (continuous_gradient_mollifierBump_normed ε hε).continuousOn
  refine ⟨max C 0, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall 0 ε
  · exact (hC z hz).trans (le_max_left _ _)
  · rw [(mollifierBump_normed_eq_zero_of_notMem_closedBall hε hz).2, norm_zero]
    exact le_max_right _ _

private lemma integrable_ker_snd_prod {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (ε : ℝ) (hε : 0 < ε) {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ)
    (t : ℝ) {K K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hu_mem : MemLp u p' volume) (hb_loc : LocallyIntegrable b volume)
    (hb_lp : eLpNorm b p (volume.restrict K₁) < ⊤) :
    Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u r.1 * (⟪b r.1, ∇ ((mollifierBump ε hε).normed volume) (r.2 - r.1)⟫_ℝ * χ (t, r.2)))
      ((volume.restrict K₁).prod (volume.restrict K)) := by
  obtain ⟨Cχ, _, _, _, _, _, hCχ, _, _⟩ := exists_bounds_smoothCompactTest hχ
  obtain ⟨Cgρ, hCgρ⟩ := exists_bound_gradient_mollifierBump_normed ε hε
  exact integrable_ker_snd_abstract hK (continuous_gradient_mollifierBump_normed ε hε) hCgρ
    (hχ.contDiff.continuous.comp ((continuous_const (y := t)).prodMk continuous_id))
    (fun x ↦ hCχ (t, x)) hu_mem.aestronglyMeasurable.restrict hb_loc.aestronglyMeasurable.restrict
    (integrableOn_mul_norm_compact hpp' hu_mem hb_loc hb_lp)

private lemma slice_weak_mollified_integrable {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ) (t : ℝ)
    (hu_mem : MemLp u p' volume) (hu_loc : LocallyIntegrable u volume)
    (hb_loc : LocallyIntegrable b volume)
    (hb_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      eLpNorm b p (volume.restrict L) < ⊤) :
    Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u r.1 * ((mollifierBump ε hε).normed volume (r.2 - r.1) * deriv (fun s ↦ χ (s, r.2)) t -
        ⟪b r.1, ∇ ((mollifierBump ε hε).normed volume) (r.2 - r.1)⟫_ℝ * χ (t, r.2)))
      ((volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 + Prod.snd '' tsupport χ)).prod
        (volume.restrict (Prod.snd '' tsupport χ))) := by
  set K := Prod.snd '' tsupport χ
  set K₁ := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 + K
  have hK : IsCompact K := hχ.hasCompactSupport.image continuous_snd
  have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).add hK
  have hi1 := integrable_ker_fst_prod ε hε hχ t hK hK₁ hu_mem hu_loc
  have hi2 := integrable_ker_snd_prod hpp' ε hε hχ t hK hu_mem hb_loc (hb_lp K₁ hK₁)
  exact (hi1.sub hi2).congr (ae_of_all _ fun r ↦ by change u r.1 * _ - u r.1 * _ = _; ring)

private lemma slice_weak_mollified_left_eq {d : ℕ} {T : ℝ} (ε : ℝ) (hε : 0 < ε)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    u y * deriv (fun s ↦ mollifyTestCont ε hε χ (s, y)) t +
        fderiv ℝ (fun x ↦ mollifyTestCont ε hε χ (t, x)) y (u y • b y) =
      ∫ x in Prod.snd '' tsupport χ,
        u y * ((mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t -
          ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ * χ (t, x)) := by
  set K := Prod.snd '' tsupport χ
  have hK : IsCompact K := hχ.hasCompactSupport.image continuous_snd
  have h1 : deriv (fun s ↦ mollifyTestCont ε hε χ (s, y)) t =
      ∫ x in K, (mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t := by
    rw [deriv_fst_mollifyTestCont ε hε hχ t y]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [(smoothCompactTest_derivs_zero_of_notMem_tsupport (fun h ↦ hx ⟨(t, x), h, rfl⟩)).2.1,
      mul_zero]
  have h2 : fderiv ℝ (fun x ↦ mollifyTestCont ε hε χ (t, x)) y (u y • b y) =
      u y * (-∫ x in K, χ (t, x) * ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ) := by
    rw [map_smul, smul_eq_mul, fderiv_snd_mollifyTestCont ε hε hχ t y (b y)]
    congr 2; symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(t, x), h, rfl⟩)]
  have hi1 : IntegrableOn (fun x ↦ (mollifierBump ε hε).normed volume (x - y) *
      deriv (fun s ↦ χ (s, x)) t) K volume :=
    ((((mollifierBump ε hε).continuous_normed (μ := volume)).comp
      (continuous_id.sub continuous_const)).mul
      ((continuous_deriv_fst_smoothCompactTest hχ).comp
        (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hK
  have hi2' : IntegrableOn (fun x ↦
      -(χ (t, x) * ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ)) K volume :=
    ((hχ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).comp
        (continuous_const.prodMk ((continuous_gradient_mollifierBump_normed (μ := volume) ε hε).comp
          (continuous_id.sub continuous_const))))).neg.continuousOn.integrableOn_compact hK
  rw [h1, h2, ← integral_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul (u y)) (hi2'.const_mul (u y))]
  exact setIntegral_congr_fun hK.measurableSet fun x _ ↦ by ring

private lemma integrable_u_mul_b_inner_abstract {d : ℕ}
    {b G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {K₁ : Set (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) (hG_cont : Continuous G)
    (hG_zero : ∀ y ∉ K₁, G (x - y) = 0) {Cgρ : ℝ} (hCgρ : ∀ z, ‖G z‖ ≤ Cgρ)
    (hu_m : AEStronglyMeasurable u volume) (hb_m : AEStronglyMeasurable b volume)
    (hub_K1 : IntegrableOn (fun y ↦ ‖u y‖ * ‖b y‖) K₁ volume) :
    Integrable (fun y ↦ u y * ⟪b y, G (x - y)⟫_ℝ) volume := by
  have hm_g1 : AEStronglyMeasurable (fun y ↦ G (x - y)) volume :=
    (hG_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine (integrableOn_iff_integrable_of_support_subset (s := K₁) fun y hy ↦ by
    by_contra hy1; exact hy (by simp [hG_zero y hy1])).mp ?_
  refine (hub_K1.const_mul (max Cgρ 0)).mono'
    (hu_m.restrict.mul (continuous_inner.comp_aestronglyMeasurable
      (hb_m.restrict.prodMk hm_g1.restrict))) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul]
  have hin : ‖⟪b y, G (x - y)⟫_ℝ‖ ≤ max Cgρ 0 * ‖b y‖ :=
    (norm_inner_le_norm _ _).trans (by
      rw [mul_comm (max Cgρ 0)]
      exact mul_le_mul_of_nonneg_left ((hCgρ (x - y)).trans (le_max_left Cgρ 0)) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hin (norm_nonneg _)).trans_eq (by ring)

private lemma integrable_u_mul_b_gradBump {d : ℕ} {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {K K₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁_eq : K₁ = closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 + K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K)
    (hu_mem : MemLp u p' volume) (hb_loc : LocallyIntegrable b volume)
    (hb_lp : eLpNorm b p (volume.restrict K₁) < ⊤) :
    Integrable (fun y ↦ u y * ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ) volume := by
  obtain ⟨Cgρ, hCgρ⟩ := exists_bound_gradient_mollifierBump_normed ε hε
  refine integrable_u_mul_b_inner_abstract x (continuous_gradient_mollifierBump_normed ε hε)
    (fun y hy ↦ (mollifierBump_normed_eq_zero_of_notMem_closedBall hε fun hmem ↦ by
      have h1 : y - x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_sub_rev]
        exact (mem_closedBall_zero_iff.mp hmem).trans hε1
      exact hy (hK₁_eq ▸ ⟨y - x, h1, x, hx, by abel_nf⟩)).2)
    hCgρ hu_mem.aestronglyMeasurable hb_loc.aestronglyMeasurable
    (integrableOn_mul_norm_compact hpp' hu_mem hb_loc hb_lp)

private lemma slice_weak_mollified_right_eq {d : ℕ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (t : ℝ)
    (hu_mem : MemLp u p' volume) (hu_loc : LocallyIntegrable u volume)
    (hb_loc : LocallyIntegrable b volume)
    (hb_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      eLpNorm b p (volume.restrict L) < ⊤)
    (K K₁ : Set (EuclideanSpace ℝ (Fin d))) (hK₁ : IsCompact K₁)
    (hK₁_eq : K₁ = closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 + K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    ∫ y in K₁,
        u y * ((mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t -
          ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ * χ (t, x)) =
      mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε u x *
          deriv (fun s ↦ χ (s, x)) t +
        (-⟪b x, ∇ (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε u) x⟫_ℝ -
          (∑ i : Fin d, Db x (EuclideanSpace.single i 1) i) *
            mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε u x +
          contFriedrichsCommutator ε hε b Db u x) * χ (t, x) := by
  have hρ_zero : ∀ y ∉ K₁,
      (mollifierBump ε hε).normed volume (x - y) = 0 ∧
      ∇ ((mollifierBump ε hε).normed volume) (x - y) = 0 := fun y hy ↦
    mollifierBump_normed_eq_zero_of_notMem_closedBall hε fun hmem ↦ by
      have h1 : y - x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_sub_rev]
        exact (mem_closedBall_zero_iff.mp hmem).trans hε1
      exact hy (hK₁_eq ▸ ⟨y - x, h1, x, hx, by abel_nf⟩)
  obtain ⟨Cρ, hCρ⟩ :=
    ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).hasCompactSupport_normed
      (μ := volume)).exists_bound_of_continuous ((mollifierBump ε hε).continuous_normed)
  have huK1 := hu_loc.integrableOn_isCompact hK₁
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    obtain ⟨h0, h0'⟩ := hρ_zero y hy; rw [h0, h0']; simp]
  have h_uε_int :
      Integrable (fun y ↦ u y * (mollifierBump ε hε).normed volume (x - y)) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := K₁) fun y hy ↦ by
      by_contra hy1; exact hy (by simp [(hρ_zero y hy1).1])).mp ?_
    refine (huK1.norm.const_mul (max Cρ 0)).mono'
      (huK1.aestronglyMeasurable.mul (((mollifierBump ε hε).continuous_normed).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y; rw [norm_mul, mul_comm (max Cρ 0)]
    exact mul_le_mul_of_nonneg_left ((hCρ (x - y)).trans (le_max_left Cρ 0)) (norm_nonneg _)
  have h_uby_int := integrable_u_mul_b_gradBump hpp' ε hε hε1 hK₁_eq hx hu_mem hb_loc
    (hb_lp K₁ hK₁)
  have h_split_y : ∀ y,
      u y * ((mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t -
        ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ * χ (t, x)) =
      (u y * (mollifierBump ε hε).normed volume (x - y)) * deriv (fun s ↦ χ (s, x)) t -
      (u y * ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ) * χ (t, x) :=
    fun y ↦ by ring
  simp_rw [h_split_y]
  rw [integral_sub (h_uε_int.mul_const _) (h_uby_int.mul_const _),
    integral_mul_const, integral_mul_const, ← mollifySpace_apply_eq ε hε u x]
  have hrhs := slice_mollified_rhs_eq (Db := Db) hpp' ε hε hu_mem hu_loc hb_loc hb_lp x
  linarith [congrArg (· * χ (t, x)) hrhs]

private lemma slice_weak_mollified_eq {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ) (t : ℝ)
    (hu_mem : MemLp u p' volume) (hu_loc : LocallyIntegrable u volume)
    (hb_loc : LocallyIntegrable b volume)
    (hb_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      eLpNorm b p (volume.restrict L) < ⊤) :
    ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 + Prod.snd '' tsupport χ,
        (u y * deriv (fun s ↦ mollifyTestCont ε hε χ (s, y)) t +
           fderiv ℝ (fun x ↦ mollifyTestCont ε hε χ (t, x)) y (u y • b y)) =
      ∫ x in Prod.snd '' tsupport χ,
        (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε u x *
            deriv (fun s ↦ χ (s, x)) t +
          (-⟪b x, ∇ (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε u) x⟫_ℝ -
            (∑ i : Fin d, Db x (EuclideanSpace.single i 1) i) *
              mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε u x +
            contFriedrichsCommutator ε hε b Db u x) * χ (t, x)) := by
  set K := Prod.snd '' tsupport χ
  set K₁ := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 + K
  have hK : IsCompact K := hχ.hasCompactSupport.image continuous_snd
  have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).add hK
  have hFt_int := slice_weak_mollified_integrable hpp' hε hχ t hu_mem hu_loc hb_loc hb_lp
  calc ∫ y in K₁, (u y * deriv (fun s ↦ mollifyTestCont ε hε χ (s, y)) t +
          fderiv ℝ (fun x ↦ mollifyTestCont ε hε χ (t, x)) y (u y • b y))
      = ∫ y in K₁, ∫ x in K,
          u y * ((mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t -
            ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ * χ (t, x)) :=
        setIntegral_congr_fun hK₁.measurableSet fun y _ ↦ slice_weak_mollified_left_eq ε hε hχ t y
    _ = ∫ x in K, ∫ y in K₁,
          u y * ((mollifierBump ε hε).normed volume (x - y) * deriv (fun s ↦ χ (s, x)) t -
            ⟪b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ * χ (t, x)) :=
        integral_integral_swap hFt_int
    _ = _ :=
        setIntegral_congr_fun hK.measurableSet fun x hx ↦
          slice_weak_mollified_right_eq hpp' hε hε1 (χ := χ) t hu_mem hu_loc hb_loc hb_lp
            K K₁ hK₁ rfl hx

lemma weak_mollified_pde_test {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ) :
    ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
      (mollifySpace volume ε hε (u q.1) q.2 * deriv (fun s ↦ χ (s, q.2)) q.1 +
        (-⟪b q.1 q.2, ∇ (mollifySpace volume ε hε (u q.1)) q.2⟫_ℝ -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            mollifySpace volume ε hε (u q.1) q.2 +
          contFriedrichsCommutator ε hε (b q.1) (Db q.1) (u q.1) q.2) * χ q) = 0 := by
  set uε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ mollifySpace volume ε hε (u t) x
  set gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    -⟪b t x, ∇ (uε t) x⟫_ℝ - (∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) * uε t x +
      contFriedrichsCommutator ε hε (b t) (Db t) (u t) x
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport χ
  have hK : IsCompact K := hχ.hasCompactSupport.image continuous_snd
  set K₁ : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1 + K
  set φχ := mollifyTestCont ε hε χ
  have hφχ := isSmoothCompactTestOn_mollifyTestCont ε hε hχ
  have hφχ_supp : tsupport φχ ⊆ Set.Ioo 0 T ×ˢ K₁ :=
    (tsupport_mollifyTestCont_subset ε hε hχ).trans fun q hq ↦
      ⟨by rcases hq.1 with ⟨p, hp, hqp⟩; exact hqp ▸ (hχ.tsupport_subset hp).1,
        (add_subset_add_right (closedBall_subset_closedBall hε1)) hq.2⟩
  obtain ⟨hweak_int, hweak_eq⟩ := hu_weak φχ hφχ
  have hLHS_K1 : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (u q.1 q.2 * deriv (fun s ↦ φχ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φχ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) =
      ∫ t in Set.Ioo 0 T, ∫ y in K₁,
        (u t y * deriv (fun s ↦ φχ (s, y)) t +
          fderiv ℝ (fun x ↦ φχ (t, x)) y (u t y • b t y)) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K₁)) fun q ⟨hq, hq1⟩ ↦ by
          obtain ⟨_, h1, h2⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
            fun h ↦ hq1 ⟨hq.1, (hφχ_supp h).2⟩
          simp [h1, h2],
      volume_prod_restrict_Ioo_compact]
    exact integral_prod _ (by
      rw [← volume_prod_restrict_Ioo_compact]
      exact hweak_int.mono_set (prod_mono le_rfl (subset_univ K₁)))
  obtain ⟨Cχ, Cdt, _, _, _, _, hCχ, hCdt, _⟩ := exists_bounds_smoothCompactTest hχ
  have huε_dt_K := integrableOn_mul_of_continuous_bound
    (integrableOn_uε_compact hpp' hu_meas hu_bdd hε hK)
    (continuous_deriv_fst_smoothCompactTest hχ) hCdt
  have hgε_χ_K := integrableOn_mul_of_continuous_bound
    (integrableOn_gε_compact hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp hb_weak
      hdiv_lp hu_meas hu_bdd hε hε1 hK)
    hχ.contDiff.continuous hCχ
  have hRHS_K : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (uε q.1 q.2 * deriv (fun s ↦ χ (s, q.2)) q.1 + gε q.1 q.2 * χ q) =
      ∫ t in Set.Ioo 0 T, ∫ x in K,
        (uε t x * deriv (fun s ↦ χ (s, x)) t + gε t x * χ (t, x)) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun q ⟨hq, hqK⟩ ↦ by
          obtain ⟨h0, h1, _⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
            fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩
          simp [h0, h1],
      volume_prod_restrict_Ioo_compact]
    exact integral_prod _ (by
      rw [← volume_prod_restrict_Ioo_compact]; exact huε_dt_K.add hgε_χ_K)
  obtain ⟨_, _, hgood⟩ := ae_good_slice hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_bdd
  have h_slice_eq : ∫ t in Set.Ioo 0 T, ∫ y in K₁,
        (u t y * deriv (fun s ↦ φχ (s, y)) t +
          fderiv ℝ (fun x ↦ φχ (t, x)) y (u t y • b t y)) =
      ∫ t in Set.Ioo 0 T, ∫ x in K,
        (uε t x * deriv (fun s ↦ χ (s, x)) t + gε t x * χ (t, x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hgood] with t ⟨hu_mem, _, hu_loc, hb_tloc, _, _, htb_lp, _, _⟩
    exact slice_weak_mollified_eq hpp' hε hε1 hχ t hu_mem hu_loc hb_tloc htb_lp
  rw [hRHS_K, ← h_slice_eq, ← hLHS_K1, hweak_eq]

private lemma integrableOn_intervalIntegral_gε {d : ℕ} {T : ℝ}
    {gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (_hK : IsCompact K)
    (hgK : IntegrableOn (Function.uncurry gε) (Set.Ioo 0 T ×ˢ K) volume) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ s in (0 : ℝ)..q.1, gε s q.2)
      (Set.Ioo 0 T ×ˢ K) volume := by
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hgK ⊢
  set g' := hgK.aestronglyMeasurable.mk (Function.uncurry gε)
  have hlift := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioo 0 T))
    (ν := volume.restrict K)).ae (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgK.aestronglyMeasurable.ae_eq_mk))
  have ht_mem : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K),
      q.1 ∈ Set.Ioo 0 T :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo 0 T))
      (ν := volume.restrict K)).ae (ae_restrict_mem measurableSet_Ioo)
  have hae_H : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ s in (0 : ℝ)..q.1, gε s q.2)
      =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)]
      fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ s in Set.Ioo 0 T, (if s ≤ q.1 then g' (s, q.2) else 0) := by
    filter_upwards [hlift, ht_mem] with ⟨t, x⟩ hx ht
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    have hmeas_I : (Set.Iic t ∩ Set.Ioo 0 T) =ᵐ[volume] Set.Ioo 0 t := by
      have : Set.Iic t ∩ Set.Ioo 0 T = Set.Ioc 0 t := by
        ext s; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt ht.2⟩⟩
      rw [this]; exact Ioo_ae_eq_Ioc.symm
    rw [show ∫ s in Set.Ioo 0 t, gε s x =
        ∫ s in Set.Ioo 0 T, (Set.Iic t).indicator (fun s ↦ gε s x) s by
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Measure.restrict_congr_set hmeas_I]]
    refine integral_congr_ae (hx.mono fun s hs ↦ ?_)
    change gε s x = g' (s, x) at hs
    by_cases hst : s ≤ t <;> simp [hst, hs]
  have hsm : StronglyMeasurable (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦
      if r.2 ≤ r.1.1 then g' (r.2, r.1.2) else 0) :=
    (hgK.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ite
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      stronglyMeasurable_const
  have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ s in Set.Ioo 0 T, ‖gε s q.2‖)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo 0 T)) :=
      integrableOn_const measure_Ioo_lt_top.ne
    simpa [one_mul] using h1.mul_prod hgK.norm.integral_prod_right
  refine hdom.mono' (hsm.integral_prod_right'.aestronglyMeasurable.congr hae_H.symm) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioo 0 T))
    (ν := volume.restrict K)).ae hgK.prod_left_ae, ht_mem] with ⟨t, x⟩ hgx ht
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hgx.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right ht.2.le)))

lemma uε_ae_eq_primitive {d : ℕ} {T : ℝ} (hT : 0 < T) {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let uε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ mollifySpace volume ε hε (u t) x
    let gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      -⟪b t x, ∇ (uε t) x⟫_ℝ - (∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) * uε t x +
        contFriedrichsCommutator ε hε (b t) (Db t) (u t) x
    let α₀ : ℝ → ℝ := fun t ↦ (mollifierBump (T / 4) (by linarith)).normed volume (t - T / 2)
    let Gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ∫ s in (0 : ℝ)..t, gε s x
    let cε : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∫ r in Set.Ioo 0 T, α₀ r * (uε r x - Gε r x)
    (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uε q.1 q.2) =ᵐ[
        volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
      fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ cε q.2 + Gε q.1 q.2 := by
  intro uε gε α₀ Gε cε
  have hα₀_cd : ContDiff ℝ ∞ α₀ :=
    (mollifierBump (T / 4) (by linarith)).contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have hα₀_supp : tsupport α₀ ⊆ Set.Ioo 0 T := by
    have hsub : tsupport ((mollifierBump (E := ℝ) (T / 4) (by linarith)).normed volume) ⊆
        closedBall 0 (T / 4) := by
      rw [tsupport, (mollifierBump _ _).support_normed_eq, mollifierBump_rOut]
      exact closure_minimal ball_subset_closedBall isClosed_closedBall
    have hsub' : Function.support α₀ ⊆ Set.Icc (T / 4) (3 * T / 4) := fun t ht ↦ by
      have hball : t - T / 2 ∈ closedBall (0 : ℝ) (T / 4) :=
        hsub (subset_tsupport _ (by simpa [α₀] using ht))
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
      exact ⟨by linarith, by linarith⟩
    exact (closure_minimal hsub' isClosed_Icc).trans fun t ht ↦
      ⟨lt_of_lt_of_le (by linarith) ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  have hα₀_int : ∫ t in Set.Ioo 0 T, α₀ t = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        eq_zero_of_notMem_tsupport fun h ↦ ht (hα₀_supp h),
      integral_sub_right_eq_self (fun s ↦
        (mollifierBump (T / 4) (by linarith)).normed volume s) (T / 2),
      (mollifierBump _ _).integral_normed]
  have hα₀_cs : HasCompactSupport α₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans (hα₀_supp.trans Ioo_subset_Icc_self))
  obtain ⟨Cα₀, hCα₀⟩ := hα₀_cs.exists_bound_of_continuous hα₀_cd.continuous
  set vε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ cε x + Gε t x
  have hgε_K : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry gε) (Set.Ioo 0 T ×ˢ K) volume := fun K hK ↦
    integrableOn_gε_compact hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp hb_weak
      hdiv_lp hu_meas hu_bdd hε hε1 hK
  have h_diff_intK : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uε q.1 q.2 - Gε q.1 q.2)
        (Set.Ioo 0 T ×ˢ K) volume := fun K hK ↦
    (integrableOn_uε_compact hpp' hu_meas hu_bdd hε hK).sub
      (integrableOn_intervalIntegral_gε hK (hgε_K K hK))
  have hc_intK : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn cε K volume := fun K hK ↦ by
    have hdiff : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        α₀ q.1 * (uε q.1 q.2 - Gε q.1 q.2)) (Set.Ioo 0 T ×ˢ K) volume :=
      ((h_diff_intK K hK).norm.const_mul (max Cα₀ 0)).mono'
        ((hα₀_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (h_diff_intK K hK).aestronglyMeasurable) (ae_of_all _ fun q ↦ by
            rw [norm_mul]
            exact mul_le_mul ((hCα₀ q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _)
              (le_max_right _ _))
    rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hdiff
    exact hdiff.integral_prod_right
  have hvε_intK : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry vε) (Set.Ioo 0 T ×ˢ K) volume := fun K hK ↦ by
    have hGK := integrableOn_intervalIntegral_gε hK (hgε_K K hK)
    have hc_prod : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ cε q.2)
        (Set.Ioo 0 T ×ˢ K) volume := by
      rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
      simpa [one_mul] using
        (integrableOn_const measure_Ioo_lt_top.ne :
          Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo 0 T))).mul_prod (hc_intK K hK)
    exact hc_prod.add hGK
  have hw_loc : LocallyIntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uε q.1 q.2 - vε q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume := fun q _ ↦ by
    obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds q.2
    refine ⟨Set.Ioo 0 T ×ˢ K, ?_, (integrableOn_uε_compact hpp' hu_meas hu_bdd hε hK).sub
      (hvε_intK K hK)⟩
    rw [show Set.Ioo 0 T ×ˢ K = (univ ×ˢ K) ∩ (Set.Ioo 0 T ×ˢ univ) by ext r; simp [and_comm]]
    exact inter_mem (nhdsWithin_le_nhds (prod_mem_nhds Filter.univ_mem hK_nhds)) self_mem_nhdsWithin
  have horth_dt : ∀ χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ →
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (uε q.1 q.2 - vε q.1 q.2) * deriv (fun s ↦ χ (s, q.2)) q.1 = 0 := fun χ hχ ↦ by
    set K := Prod.snd '' tsupport χ
    have hK : IsCompact K := hχ.hasCompactSupport.image continuous_snd
    have hgK := hgε_K K hK
    have huK := integrableOn_uε_compact hpp' hu_meas hu_bdd hε hK
    have hvK := hvε_intK K hK
    obtain ⟨Cχ, Cdt, _, _, _, _, hCχ, hCdt, _⟩ := exists_bounds_smoothCompactTest hχ
    have h_uε_pde := weak_mollified_pde_test hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
      hb_weak hdiv_lp hu_meas hu_bdd hu_weak hε hε1 hχ
    have hv_dt_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        vε q.1 q.2 * deriv (fun s ↦ χ (s, q.2)) q.1) (Set.Ioo 0 T ×ˢ K) volume :=
      integrableOn_mul_of_continuous_bound hvK (continuous_deriv_fst_smoothCompactTest hχ) hCdt
    have hg_χ_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ gε q.1 q.2 * χ q)
        (Set.Ioo 0 T ×ˢ K) volume :=
      integrableOn_mul_of_continuous_bound hgK hχ.contDiff.continuous hCχ
    have hu_dt_K := integrableOn_mul_of_continuous_bound huK
      (continuous_deriv_fst_smoothCompactTest hχ) hCdt
    have hv_pde : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (vε q.1 q.2 * deriv (fun s ↦ χ (s, q.2)) q.1 + gε q.1 q.2 * χ q) = 0 := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ) (prod_mono le_rfl (subset_univ K))
          fun q ⟨hq, hqK⟩ ↦ by
            obtain ⟨h0, h1, _⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
              fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩
            simp [h0, h1], volume_prod_restrict_Ioo_compact]
      rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hv_dt_K hg_χ_K hgK
      rw [integral_add hv_dt_K hg_χ_K, integral_prod_symm _ hv_dt_K, integral_prod_symm _ hg_χ_K,
        ← integral_add hv_dt_K.integral_prod_right hg_χ_K.integral_prod_right]
      refine integral_eq_zero_of_ae (hgK.prod_left_ae.mono fun x hgx ↦ ?_)
      have hχ0 : χ (0, x) = 0 :=
        eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl 0 (hχ.tsupport_subset h).1.1
      have hχT : χ (T, x) = 0 :=
        eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (hχ.tsupport_subset h).1.2
      have h1d := integral_comp_primitive_mul_deriv_eq hT (c := cε x) (g := fun s ↦ gε s x) hgx
        contDiff_id (hχ.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := x)))) hχT
      simp only [id_eq, hχ0, mul_zero, add_zero, Function.comp_def, deriv_id'] at h1d
      simpa only [one_mul, Pi.zero_apply] using h1d
    have h_sub : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uε q.1 q.2 - vε q.1 q.2) * deriv (fun s ↦ χ (s, q.2)) q.1 =
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uε q.1 q.2 * deriv (fun s ↦ χ (s, q.2)) q.1 + gε q.1 q.2 * χ q)) -
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (vε q.1 q.2 * deriv (fun s ↦ χ (s, q.2)) q.1 + gε q.1 q.2 * χ q) := by
      have h_zero_compl : ∀ (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
          ∀ q ∈ Set.Ioo 0 T ×ˢ Set.univ, q ∉ Set.Ioo 0 T ×ˢ K →
            w q.1 q.2 * deriv (fun s ↦ χ (s, q.2)) q.1 + gε q.1 q.2 * χ q = 0 :=
        fun w q hq hqK ↦ by
          obtain ⟨h0, h1, _⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
            fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩
          simp [h0, h1]
      have hi1 := integrableOn_univ_of_compact_support hK (h_zero_compl uε) (hu_dt_K.add hg_χ_K)
      have hi2 := integrableOn_univ_of_compact_support hK (h_zero_compl vε) (hv_dt_K.add hg_χ_K)
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ by ring
    rw [h_sub, h_uε_pde, hv_pde, sub_self]
  have htest : ∀ Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Set.Ioo 0 T ×ˢ Set.univ →
      ∫ q, Φ q * (uε q.1 q.2 - vε q.1 q.2) = 0 := fun Φ hΦ hΦc hΦs ↦ by
    set KΦ : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport Φ
    have hKΦ : IsCompact KΦ := hΦc.image continuous_snd
    set mΦ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ r in Set.Icc (0 : ℝ) T, Φ (r, x)
    have hmΦ_cd : ContDiff ℝ ∞ mΦ :=
      ContDiff.parametric_integral (μ := volume) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
        (hΦ.comp (contDiff_snd.prodMk contDiff_fst))
    have hmΦ_eq : ∀ x, mΦ x = ∫ r in Set.Ioo 0 T, Φ (r, x) := fun x ↦ by
      dsimp only [mΦ]; rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hmΦ_zero : ∀ x ∉ KΦ, mΦ x = 0 := fun x hx ↦
      setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦
        eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(r, x), h, rfl⟩
    set H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ Φ q - α₀ q.1 * mΦ q.2
    have hH_cd : ContDiff ℝ ∞ H :=
      hΦ.sub ((hα₀_cd.comp contDiff_fst).mul (hmΦ_cd.comp contDiff_snd))
    have hH_int_zero : ∀ x : EuclideanSpace ℝ (Fin d), ∫ r in Set.Ioo 0 T, H (r, x) = 0 :=
      fun x ↦ by
        have hi1 : IntegrableOn (fun r ↦ Φ (r, x)) (Set.Ioo 0 T) volume :=
          (hΦ.continuous.comp
            (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun r ↦ α₀ r * mΦ x) (Set.Ioo 0 T) volume :=
          (hα₀_cd.continuous.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        simp only [H]
        rw [integral_sub hi1 hi2, integral_mul_const, hα₀_int, one_mul, ← hmΦ_eq x, sub_self]
    set χ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ ∫ s in Set.Icc (0 : ℝ) 1, q.1 * H (s * q.1, q.2)
    have hχ_cd : ContDiff ℝ ∞ χ :=
      ContDiff.parametric_integral (μ := volume) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
        ((contDiff_fst.comp contDiff_fst).mul
          (hH_cd.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
            (contDiff_snd.comp contDiff_fst))))
    have hχ_eq : ∀ t x, χ (t, x) = ∫ s in (0 : ℝ)..t, H (s, x) := fun t x ↦ by
      simp only [χ]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      simpa [mul_comm, smul_eq_mul] using
        intervalIntegral.smul_integral_comp_add_mul (f := fun s ↦ H (s, x)) (a := (0 : ℝ))
          (b := 1) t 0
    have hχ_deriv : ∀ t x, deriv (fun s ↦ χ (s, x)) t = H (t, x) := fun t x ↦ by
      rw [show (fun s ↦ χ (s, x)) = fun s ↦ ∫ r in (0 : ℝ)..s, H (r, x) from
        funext fun s ↦ hχ_eq s x]
      have hcont : Continuous (fun s : ℝ ↦ H (s, x)) :=
        hH_cd.continuous.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).deriv
    set Kt : Set ℝ := (Prod.fst '' tsupport Φ) ∪ tsupport α₀
    have hKt_cpt : IsCompact Kt := (hΦc.image continuous_fst).union hα₀_cs.isCompact
    have hKt_sub : Kt ⊆ Set.Ioo 0 T := Set.union_subset
      (fun t ⟨p, hp, hpt⟩ ↦ hpt ▸ (hΦs hp).1) hα₀_supp
    have hKt_ne : Kt.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hα₀_0 : α₀ = 0 := funext fun t ↦ eq_zero_of_notMem_tsupport fun h ↦ by
        have : t ∈ Kt := Set.mem_union_right _ h
        rw [hemp] at this; exact this
      have : (1 : ℝ) = 0 := by rw [← hα₀_int, hα₀_0]; simp
      norm_num at this
    obtain ⟨a, ha_mem, ha_min⟩ := hKt_cpt.exists_isMinOn hKt_ne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := hKt_cpt.exists_isMaxOn hKt_ne continuousOn_id
    have ha0 : 0 < a := (hKt_sub ha_mem).1
    have hbT : b < T := (hKt_sub hb_mem).2
    have hab : a ≤ b := ha_min hb_mem
    have hH_zero_s : ∀ x s, s ∉ Kt → H (s, x) = 0 := fun x s hs ↦ by
      simp [H, eq_zero_of_notMem_tsupport fun h ↦ hs (Set.mem_union_left _ ⟨(s, x), h, rfl⟩),
        eq_zero_of_notMem_tsupport fun h ↦ hs (Set.mem_union_right _ h)]
    have hχ_supp : Function.support χ ⊆ Set.Icc a b ×ˢ KΦ := fun ⟨t, x⟩ htx ↦ by
      rw [Function.mem_support] at htx
      have hx : x ∈ KΦ := by
        by_contra hnx
        refine htx ?_
        rw [hχ_eq, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s _ ↦ by
          simp [H, eq_zero_of_notMem_tsupport (fun h ↦ hnx ⟨(s, x), h, rfl⟩), hmΦ_zero x hnx],
          intervalIntegral.integral_zero]
      have hta : a ≤ t := by
        by_contra hlt; have hlt' : t < a := not_le.mp hlt
        refine htx ?_
        rw [hχ_eq, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦
          hH_zero_s x s fun h ↦ (ha_min h).not_gt (lt_of_le_of_lt hs.2 (max_lt ha0 hlt')),
          intervalIntegral.integral_zero]
      have htb : t ≤ b := by
        by_contra hgt; have hgt' : b < t := not_le.mp hgt
        have ht0 : 0 < t := lt_trans (lt_of_lt_of_le ha0 hab) hgt'
        have hred_Ioo : ∀ r, b < r → ∫ s in Set.Ioo 0 r, H (s, x) = ∫ s in Set.Icc a b, H (s, x) :=
          fun r hbr ↦ setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
            (fun s hs ↦ ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hbr⟩)
            fun s ⟨_, hs⟩ ↦ hH_zero_s x s fun h ↦ hs ⟨ha_min h, hb_max h⟩
        refine htx ?_
        rw [hχ_eq, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo,
          hred_Ioo t hgt', ← hred_Ioo T hbT, hH_int_zero x]
      exact ⟨⟨hta, htb⟩, hx⟩
    have hχ_tsupp : tsupport χ ⊆ Set.Icc a b ×ˢ KΦ :=
      closure_minimal hχ_supp (isClosed_Icc.prod hKΦ.isClosed)
    have hχ_test : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) χ :=
      ⟨hχ_cd, HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hKΦ) hχ_supp,
        hχ_tsupp.trans fun q hq ↦ ⟨⟨lt_of_lt_of_le ha0 hq.1.1, lt_of_le_of_lt hq.1.2 hbT⟩, trivial⟩⟩
    have horth := horth_dt χ hχ_test
    simp_rw [hχ_deriv] at horth
    have hmΦ_cs : HasCompactSupport mΦ :=
      HasCompactSupport.of_support_subset_isCompact hKΦ fun x hx ↦
        Classical.byContradiction fun hnx ↦ hx (hmΦ_zero x hnx)
    obtain ⟨CΦ, hCΦ⟩ := hΦc.exists_bound_of_continuous hΦ.continuous
    obtain ⟨CmΦ, hCmΦ⟩ := hmΦ_cs.exists_bound_of_continuous hmΦ_cd.continuous
    have hwK : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uε q.1 q.2 - vε q.1 q.2)
        (Set.Ioo 0 T ×ˢ KΦ) volume :=
      (integrableOn_uε_compact hpp' hu_meas hu_bdd hε hKΦ).sub (hvε_intK KΦ hKΦ)
    have h1_int := integrableOn_univ_of_compact_support hKΦ
      (fun q hq hqK ↦ by
        rw [eq_zero_of_notMem_tsupport (fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩), mul_zero])
      (integrableOn_mul_of_continuous_bound hwK hΦ.continuous hCΦ)
    have h2_intK := integrableOn_mul_of_continuous_bound hwK
      (g := fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ α₀ q.1 * mΦ q.2)
      ((hα₀_cd.continuous.comp continuous_fst).mul (hmΦ_cd.continuous.comp continuous_snd))
      (fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hCα₀ q.1).trans (le_max_left Cα₀ 0))
          ((hCmΦ q.2).trans (le_max_left CmΦ 0)) (abs_nonneg _) (le_max_right Cα₀ 0))
    have h2_int := integrableOn_univ_of_compact_support hKΦ (fun q hq hqK ↦ by
      have : α₀ q.1 * mΦ q.2 = 0 := by
        have hnx : q.2 ∉ KΦ := fun h ↦ hqK ⟨hq.1, h⟩
        simp [hmΦ_zero q.2 hnx]
      rw [this, mul_zero]) h2_intK
    have h2_zero : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (uε q.1 q.2 - vε q.1 q.2) * (α₀ q.1 * mΦ q.2) = 0 := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ) (prod_mono le_rfl (subset_univ KΦ))
          (fun q ⟨hq, hqK⟩ ↦ by
            have hnx : q.2 ∉ KΦ := fun h ↦ hqK ⟨hq.1, h⟩
            simp [hmΦ_zero q.2 hnx]),
        volume_prod_restrict_Ioo_compact]
      rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at h2_intK
      rw [integral_prod_symm _ h2_intK]
      refine integral_eq_zero_of_ae ?_
      have hdiffK := h_diff_intK KΦ hKΦ
      rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hdiffK
      filter_upwards [hdiffK.prod_left_ae] with x hdx
      have hα_mul : IntegrableOn (fun t ↦ α₀ t * (uε t x - Gε t x)) (Set.Ioo 0 T) volume :=
        (integrableOn_mul_of_continuous_bound hdx hα₀_cd.continuous hCα₀).congr_fun
          (fun t _ ↦ mul_comm _ _) measurableSet_Ioo
      have hα_c : IntegrableOn (fun t ↦ α₀ t * cε x) (Set.Ioo 0 T) volume :=
        (hα₀_cd.continuous.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have h_inner : ∫ t in Set.Ioo 0 T, (uε t x - vε t x) * (α₀ t * mΦ x) =
          mΦ x * ∫ t in Set.Ioo 0 T, (α₀ t * (uε t x - Gε t x) - α₀ t * cε x) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [vε]; ring
      rw [h_inner, integral_sub hα_mul hα_c, integral_mul_const, hα₀_int, one_mul]
      simp [cε]
    have hsplit : ∫ q in Set.Ioo 0 T ×ˢ Set.univ, (uε q.1 q.2 - vε q.1 q.2) * H q =
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ, (uε q.1 q.2 - vε q.1 q.2) * Φ q) -
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ, (uε q.1 q.2 - vε q.1 q.2) * (α₀ q.1 * mΦ q.2) := by
      rw [← integral_sub h1_int h2_int]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ ?_
      dsimp only [H]; ring
    rw [hsplit, h2_zero, sub_zero] at horth
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T ×ˢ Set.univ)
      fun q hq ↦ by simp [eq_zero_of_notMem_tsupport fun h ↦ hq (hΦs h)]]
    trans ∫ q in Set.Ioo 0 T ×ˢ Set.univ, (uε q.1 q.2 - vε q.1 q.2) * Φ q
    · refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ ?_; ring
    · exact horth
  have hae := (isOpen_Ioo.prod isOpen_univ).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hw_loc (fun Φ hΦ hΦc hΦs ↦ by
      simpa only [smul_eq_mul] using htest Φ (by simpa using hΦ) hΦc hΦs)
  rw [← ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)] at hae
  exact hae.mono fun q hq ↦ sub_eq_zero.mp hq

end MollifiedContinuityIdentity

end MeasureTheory.ContinuityTransportProof
