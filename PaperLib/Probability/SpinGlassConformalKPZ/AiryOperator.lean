module
public import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
public import PaperLib.Probability.SpinGlassConformalKPZ.FredholmDet
public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Airy Integral Operator, Tracy–Widom Resolvent Function `twQ`, and Painlevé II

Constructs the concrete Hankel and Hankel-squared Airy integral operators on $L^2((0, \infty))$
via `FredholmDet`, proves the strict operator-norm contraction $\|K_s\| < 1$ for every
$s \in \mathbb{R}$ from the Airy transform Plancherel isometry and entire analyticity, constructs
the Tracy–Widom resolvent function `twQ : ℝ → ℝ`, and proves via Hilbert-space operator calculus
that `twQ` is $C^2$, solves the Painlevé II ODE $q''(s) = s q(s) + 2 q(s)^3$, satisfies the
right-tail asymptotic $q(s) / \mathrm{Ai}(s) \to 1$ as $s \to +\infty$, and represents the
Tracy–Widom GUE CDF via `tracyWidomPainleveCdf twQ s = tracyWidomGUECdf s`.
-/

@[expose] public section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace ProbabilityTheory

/-! ### 1. Exponential decay of `Ai` and `Ai'`, Airy operators, and Fredholm bridge -/

section CoreAiryOps

/-- `Real.airyAi` has exponential right-tail decay on every `[s, ∞)`. -/
theorem airyAi_hasExpDecayOnIci : HasExpDecayOnIci Real.airyAi := by
  rw [hasExpDecayOnIci_iff]; intro s
  obtain ⟨C, hC, hbd⟩ := exists_airyAi_exp_bound 1 s zero_lt_one
  exact ⟨C, hC, fun x hx ↦ by simpa [neg_one_mul] using hbd x hx⟩

/-- `deriv Real.airyAi` has exponential right-tail decay on every `[s, ∞)`. -/
theorem deriv_airyAi_hasExpDecayOnIci : HasExpDecayOnIci (deriv Real.airyAi) := by
  rw [hasExpDecayOnIci_iff]; intro s
  obtain ⟨C, hC, hbd⟩ := exists_deriv_airyAi_exp_bound 1 s zero_lt_one
  exact ⟨C, hC, fun x hx ↦ by simpa [neg_one_mul] using hbd x hx⟩

/-- The Hankel-squared kernel of `Real.airyAi` equals the real Airy kernel. -/
@[simp] theorem hankelSqKernel_airyAi_eq (x y : ℝ) :
    hankelSqKernel Real.airyAi x y = (airyKernel (x : ℂ) (y : ℂ)).re := by
  rw [hankelSqKernel_def, re_airyKernel_ofReal_eq_integral]

/-- The shifted Airy Hankel Hilbert–Schmidt operator
$(A_s f)(u) = \int_0^\infty \mathrm{Ai}(s + u + v) f(v)\,dv$ on $L^2((0, \infty))$. -/
noncomputable def airyHankelOp (s : ℝ) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s

lemma airyHankelOp_def (s : ℝ) :
    airyHankelOp s = hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s := rfl

/-- The shifted Airy trace-class kernel operator $K_s = A_s^2$ on $L^2((0, \infty))$. -/
noncomputable def airyKernelOp (s : ℝ) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  hankelSqOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s

lemma airyKernelOp_def (s : ℝ) :
    airyKernelOp s = hankelSqOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s := rfl

@[simp] lemma airyKernelOp_eq_comp (s : ℝ) :
    airyKernelOp s = (airyHankelOp s).comp (airyHankelOp s) := by
  rw [airyKernelOp_def, hankelSqOp_def, airyHankelOp_def]

/-- Exact equality between the scalar Fredholm determinant of `hankelSqKernel Real.airyAi`
on `(s, ∞)` and `tracyWidomGUECdf s`. -/
theorem fredholmDet_airyHankelSqKernel_eq_tracyWidomGUECdf (s : ℝ) :
    fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel Real.airyAi) =
      tracyWidomGUECdf s := by
  have hker : hankelSqKernel Real.airyAi = fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re := by
    ext u v; exact hankelSqKernel_airyAi_eq u v
  rw [hker, fredholmDet_airyKernel_eq_tracyWidomGUECdf]

end CoreAiryOps

/-! ### 2. Strict operator-norm contraction `‖airyKernelOp s‖ < 1` -/

section NormContraction

private lemma l2_norm_sq_eq_integral {μ : Measure ℝ} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x : ℝ, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
private noncomputable abbrev aVec (s : ℝ) : HalfLineL2 :=
  shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
private noncomputable abbrev bVec (s : ℝ) : HalfLineL2 :=
  shiftVec (deriv Real.airyAi) (Real.contDiff_airyAi.continuous_deriv (by simp))
    deriv_airyAi_hasExpDecayOnIci s
private lemma coeFn_aVec (s : ℝ) :
    (aVec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ Real.airyAi (s + u) :=
  coeFn_shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
private lemma coeFn_bVec (s : ℝ) :
    (bVec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ deriv Real.airyAi (s + u) :=
  coeFn_shiftVec (deriv Real.airyAi) (Real.contDiff_airyAi.continuous_deriv (by simp))
    deriv_airyAi_hasExpDecayOnIci s
private lemma continuous_aVec : Continuous aVec :=
  continuous_shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci
private lemma hasDerivAt_deriv_airyAi (x : ℝ) :
    HasDerivAt (deriv Real.airyAi) (x * Real.airyAi x) x := by
  rw [← Real.deriv_deriv_airyAi x]
  have h2 : ContDiff ℝ (1 + 1) Real.airyAi := Real.contDiff_airyAi.of_le (by simp)
  exact ((h2.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
private lemma tendsto_airyAi_atTop : Tendsto Real.airyAi atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_airyAi_exp_bound 1 0 zero_lt_one
  refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simpa [Real.norm_eq_abs] using hC x hx
private lemma isSelfAdjoint_airyHankelOp (s : ℝ) : IsSelfAdjoint (airyHankelOp s) := by
  rw [airyHankelOp_def]
  exact isSelfAdjoint_hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
private lemma isSelfAdjoint_airyKernelOp (s : ℝ) : IsSelfAdjoint (airyKernelOp s) := by
  rw [airyKernelOp_def]
  exact isSelfAdjoint_hankelSqOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
private lemma coeFn_airyHankelOp_eq_inner (s : ℝ) (f : HalfLineL2) :
    (airyHankelOp s f : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ ⟪aVec (s + u), f⟫_ℝ := by
  rw [airyHankelOp_def]
  exact coeFn_hankelOp_eq_inner Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s f
private noncomputable def restrictLp (S : Set ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).restrict S).toLp (u : ℝ → ℝ)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).restrict S),
          Lp.coeFn_add (((Lp.memLp u).restrict S).toLp u) (((Lp.memLp v).restrict S).toLp v),
          MemLp.coeFn_toLp ((Lp.memLp u).restrict S), MemLp.coeFn_toLp ((Lp.memLp v).restrict S),
          ae_restrict_of_ae (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • u)).restrict S),
          Lp.coeFn_smul c (((Lp.memLp u).restrict S).toLp u),
          MemLp.coeFn_toLp ((Lp.memLp u).restrict S),
          ae_restrict_of_ae (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4] }
    1 fun u ↦ by
      change ‖((Lp.memLp u).restrict S).toLp (u : ℝ → ℝ)‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
private lemma coeFn_restrictLp (S : Set ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    (restrictLp S u : ℝ → ℝ) =ᵐ[volume.restrict S] (u : ℝ → ℝ) :=
  MemLp.coeFn_toLp ((Lp.memLp u).restrict S)
private def TestIoi : Submodule ℝ (ℝ → ℝ) where
  carrier := {g : ℝ → ℝ | ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioi (0 : ℝ)}
  add_mem' := fun ⟨hc₁, hs₁, ht₁⟩ ⟨hc₂, hs₂, ht₂⟩ ↦
    ⟨hc₁.add hc₂, hs₁.add hs₂, (tsupport_add _ _).trans (union_subset ht₁ ht₂)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c g ⟨hc, hs, ht⟩ ↦
    ⟨contDiff_const.smul hc, hs.smul_left,
      (tsupport_smul_subset_right (fun _ : ℝ ↦ c) g).trans ht⟩
private lemma TestIoi.cd (g : TestIoi) : ContDiff ℝ ∞ (g : ℝ → ℝ) := g.2.1
private lemma TestIoi.hcs (g : TestIoi) : HasCompactSupport (g : ℝ → ℝ) := g.2.2.1
private lemma TestIoi.tsupp (g : TestIoi) : tsupport (g : ℝ → ℝ) ⊆ Ioi (0 : ℝ) := g.2.2.2
private lemma inner_aVec_eq (x y : ℝ) : ⟪aVec x, aVec y⟫_ℝ = hankelSqKernel Real.airyAi x y :=
  inner_shiftVec_eq_hankelSqKernel Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci x y
private lemma memLp_testIoi (g : TestIoi) : MemLp (g : ℝ → ℝ) 2 halfLineMeasure :=
  ((TestIoi.cd g).continuous.memLp_of_hasCompactSupport (TestIoi.hcs g)).restrict _
private noncomputable def embedTestIoi : TestIoi →ₗ[ℝ] HalfLineL2 where
  toFun := fun g ↦ (memLp_testIoi g).toLp (g : ℝ → ℝ)
  map_add' := fun g₁ g₂ ↦ Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_testIoi (g₁ + g₂)),
      Lp.coeFn_add ((memLp_testIoi g₁).toLp (g₁ : ℝ → ℝ)) ((memLp_testIoi g₂).toLp (g₂ : ℝ → ℝ)),
      MemLp.coeFn_toLp (memLp_testIoi g₁), MemLp.coeFn_toLp (memLp_testIoi g₂)] with x h1 h2 h3 h4
    simp only [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' := fun c g ↦ Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_testIoi (c • g)),
      Lp.coeFn_smul c ((memLp_testIoi g).toLp (g : ℝ → ℝ)),
      MemLp.coeFn_toLp (memLp_testIoi g)] with x h1 h2 h3
    simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl
private lemma coeFn_embedTestIoi (g : TestIoi) :
    (embedTestIoi g : ℝ → ℝ) =ᵐ[halfLineMeasure] (g : ℝ → ℝ) :=
  MemLp.coeFn_toLp (memLp_testIoi g)
private lemma denseRange_embedTestIoi : DenseRange embedTestIoi := by
  have hcl : (LinearMap.range embedTestIoi).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    refine eq_bot_iff.mpr fun h hh ↦ ?_
    rw [Submodule.mem_bot]
    have hae : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → (h : ℝ → ℝ) x = 0 := by
      refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp h).locallyIntegrable one_le_two)) fun g hg_cd hg_supp hg_tsupp ↦ ?_
      let g' : TestIoi := ⟨g, ⟨hg_cd, hg_supp, hg_tsupp⟩⟩
      have horth : ⟪embedTestIoi g', h⟫_ℝ = 0 :=
        hh (embedTestIoi g') (subset_closure ⟨g', rfl⟩)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg_tsupp hm)
        simp [h0]]
      calc ∫ x in Ioi (0 : ℝ), g x • (h : ℝ → ℝ) x
          = ∫ x in Ioi (0 : ℝ), (embedTestIoi g' : ℝ → ℝ) x * (h : ℝ → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [coeFn_embedTestIoi g'] with x hx; rw [hx]; rfl
        _ = ⟪embedTestIoi g', h⟫_ℝ := by
            rw [L2.inner_def]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])
        _ = 0 := horth
    apply Lp.ext
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hae,
      Lp.coeFn_zero ℝ 2 halfLineMeasure] with x hx hz
    rw [hx, hz]; rfl
  rw [DenseRange, dense_iff_closure_eq]
  simpa [LinearMap.coe_range, Submodule.topologicalClosure_coe] using congrArg SetLike.coe hcl
private lemma memLp_airyTransform_testIoi (s : ℝ) (g : TestIoi) :
    MemLp (fun t : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.airyAi (s + t + y) * g.1 y) 2 volume ∧
    (∫ t : ℝ, (∫ y in Ioi (0 : ℝ), Real.airyAi (s + t + y) * g.1 y) ^ 2) =
      ‖embedTestIoi g‖ ^ 2 := by
  let gs : ℝ → ℝ := fun x ↦ g.1 (x - s)
  have hgs_cd : ContDiff ℝ 2 gs :=
    ((TestIoi.cd g).of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hgs_supp : HasCompactSupport gs := (TestIoi.hcs g).comp_homeomorph (Homeomorph.subRight s)
  have hzero_compl : ∀ y ∉ Ioi (0 : ℝ), g.1 y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy (TestIoi.tsupp g hm)
  have hpoint : ∀ t : ℝ, (∫ y in Ioi (0 : ℝ), Real.airyAi (s + t + y) * g.1 y) =
      ∫ x : ℝ, Real.airyAi (t + x) * gs x := fun t ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hzero_compl y hy],
      ← MeasureTheory.integral_add_right_eq_self (fun x : ℝ ↦ Real.airyAi (t + x) * gs x) s]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [gs]; rw [add_sub_cancel_right]; ring_nf)
  have hint_sq : Integrable (fun t : ℝ ↦ (∫ x : ℝ, Real.airyAi (t + x) * gs x) ^ 2) volume := by
    have h1 := integrable_norm_sq_airyTransform (Complex.ofRealCLM.contDiff.comp hgs_cd)
      (hgs_supp.comp_left Complex.ofReal_zero)
    refine h1.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have heq : airyTransform (Complex.ofRealCLM ∘ gs) t =
        ((∫ x : ℝ, Real.airyAi (t + x) * gs x : ℝ) : ℂ) := by
      rw [airyTransform_def, show ((∫ x : ℝ, Real.airyAi (t + x) * gs x : ℝ) : ℂ) =
          ∫ x : ℝ, ((Real.airyAi (t + x) * gs x : ℝ) : ℂ) from (integral_ofReal (𝕜 := ℂ)).symm]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcont : Continuous fun t : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.airyAi (s + t + y) * g.1 y := by
    have heq : (fun t : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.airyAi (s + t + y) * g.1 y) =
        fun t ↦ ⟪aVec (s + t), embedTestIoi g⟫_ℝ := funext fun t ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_aVec (s + t), coeFn_embedTestIoi g] with y ha hg
      rw [ha, hg, RCLike.inner_apply, conj_trivial, mul_comm, add_assoc]
    rw [heq]
    exact (continuous_aVec.comp (continuous_const.add continuous_id)).inner continuous_const
  have hnorm_g : ∫ x : ℝ, (gs x) ^ 2 = ‖embedTestIoi g‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    calc ∫ x : ℝ, (gs x) ^ 2 = ∫ y : ℝ, (g.1 y) ^ 2 := by
          simpa [gs] using MeasureTheory.integral_sub_right_eq_self (fun x : ℝ ↦ (g.1 x) ^ 2) s
      _ = ∫ y in Ioi (0 : ℝ), (g.1 y) ^ 2 :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            simp [hzero_compl y hy]).symm
      _ = ∫ y in Ioi (0 : ℝ), (embedTestIoi g : ℝ → ℝ) y ^ 2 :=
          integral_congr_ae ((coeFn_embedTestIoi g).mono fun y hy ↦ by simp [hy])
  refine ⟨(memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_, ?_⟩
  · simpa only [hpoint] using hint_sq
  · simp_rw [hpoint]; rw [integral_norm_sq_airyTransform_real hgs_cd hgs_supp, hnorm_g]
private lemma norm_airyHankelOp_le_one_and_ker_eq_bot (s : ℝ) :
    ‖airyHankelOp s‖ ≤ 1 ∧ ∀ f : HalfLineL2, airyKernelOp s f = f → f = 0 := by
  let fMap : TestIoi →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    { toFun := fun g ↦ (memLp_airyTransform_testIoi s g).1.toLp
        (fun t ↦ ∫ y in Ioi (0 : ℝ), Real.airyAi (s + t + y) * g.1 y)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_airyTransform_testIoi s (g₁ + g₂)).1,
          Lp.coeFn_add ((memLp_airyTransform_testIoi s g₁).1.toLp _)
            ((memLp_airyTransform_testIoi s g₂).1.toLp _),
          MemLp.coeFn_toLp (memLp_airyTransform_testIoi s g₁).1,
          MemLp.coeFn_toLp (memLp_airyTransform_testIoi s g₂).1] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        have hi : ∀ g : TestIoi, IntegrableOn (fun y ↦ Real.airyAi (s + t + y) * g.1 y)
            (Ioi (0 : ℝ)) := fun g ↦
          ((memLp_shift Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci
            (s + t)).integrable_mul (memLp_testIoi g)).congr (Eventually.of_forall fun _ ↦ rfl)
        rw [← integral_add (hi g₁) (hi g₂)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          change Real.airyAi (s + t + y) * (g₁.1 y + g₂.1 y) = _; ring)
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_airyTransform_testIoi s (c • g)).1,
          Lp.coeFn_smul c ((memLp_airyTransform_testIoi s g).1.toLp _),
          MemLp.coeFn_toLp (memLp_airyTransform_testIoi s g).1] with t h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          change Real.airyAi (s + t + y) * (c * g.1 y) = _; ring) }
  have hnorm_eq : ∀ g : TestIoi, ‖fMap g‖ = ‖embedTestIoi g‖ := fun g ↦ by
    have hsq : ‖fMap g‖ ^ 2 = ‖embedTestIoi g‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral, ← (memLp_airyTransform_testIoi s g).2]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_airyTransform_testIoi s g).1] with t ht
      change ((fMap g : ℝ → ℝ) t) ^ 2 = _; rw [show (fMap g : ℝ → ℝ) t = _ from ht]
    nlinarith [norm_nonneg (fMap g), norm_nonneg (embedTestIoi g)]
  let Ts : HalfLineL2 →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    fMap.extendOfIsometry denseRange_embedTestIoi hnorm_eq
  have hTs_ae : ∀ f : HalfLineL2, (Ts f : ℝ → ℝ) =ᵐ[volume] fun t ↦ ⟪aVec (s + t), f⟫_ℝ := by
    intro f
    have hIcc : ∀ n : ℕ, (Ts f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (-(n : ℝ)) n)]
        fun t ↦ ⟪aVec (s + t), f⟫_ℝ := fun n ↦ by
      let S : Set ℝ := Icc (-(n : ℝ)) n
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuous_aVec.comp (continuous_const.add continuous_id)).continuousOn (s := S)
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      have hB_memLp : ∀ u : HalfLineL2, MemLp (fun t ↦ ⟪aVec (s + t), u⟫_ℝ) 2 (volume.restrict S) :=
        fun u ↦
          have hc : Continuous fun t ↦ ⟪aVec (s + t), u⟫_ℝ :=
            (continuous_aVec.comp (continuous_const.add continuous_id)).inner continuous_const
          (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (hc.pow 2).integrableOn_Icc
      let BM : HalfLineL2 →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
        LinearMap.mkContinuous
          { toFun := fun u ↦ (hB_memLp u).toLp (fun t ↦ ⟪aVec (s + t), u⟫_ℝ)
            map_add' := fun u v ↦ Lp.ext <| by
              filter_upwards [MemLp.coeFn_toLp (hB_memLp (u + v)),
                Lp.coeFn_add ((hB_memLp u).toLp _) ((hB_memLp v).toLp _),
                MemLp.coeFn_toLp (hB_memLp u), MemLp.coeFn_toLp (hB_memLp v)] with t h1 h2 h3 h4
              rw [h1, h2, Pi.add_apply, h3, h4, inner_add_right]
            map_smul' := fun c u ↦ Lp.ext <| by
              filter_upwards [MemLp.coeFn_toLp (hB_memLp (c • u)),
                Lp.coeFn_smul c ((hB_memLp u).toLp _),
                MemLp.coeFn_toLp (hB_memLp u)] with t h1 h2 h3
              rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, inner_smul_right, smul_eq_mul] }
          (max C 0 * Real.sqrt ((volume S).toReal)) fun u ↦ by
            change ‖(hB_memLp u).toLp (fun t ↦ ⟪aVec (s + t), u⟫_ℝ)‖ ≤ _
            have hsq : ‖(hB_memLp u).toLp (fun t ↦ ⟪aVec (s + t), u⟫_ℝ)‖ ^ 2 ≤
                (max C 0 * Real.sqrt ((volume S).toReal) * ‖u‖) ^ 2 := by
              rw [l2_norm_sq_eq_integral, integral_congr_ae (g := fun t ↦ ⟪aVec (s + t), u⟫_ℝ ^ 2)
                ((MemLp.coeFn_toLp (hB_memLp u)).mono fun t ht ↦ by simp [ht])]
              have hle : ∫ t in S, ⟪aVec (s + t), u⟫_ℝ ^ 2 ≤
                  ∫ _t in S, (max C 0 * ‖u‖) ^ 2 := by
                refine setIntegral_mono_on (hB_memLp u).integrable_sq
                  (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t ht ↦ ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left C 0))
                    (norm_nonneg u))) 2
              rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
              exact hle.trans_eq (by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring)
            nlinarith [norm_nonneg ((hB_memLp u).toLp (fun t ↦ ⟪aVec (s + t), u⟫_ℝ)),
              mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg ((volume S).toReal))) (norm_nonneg u)]
      have heq_clm : (restrictLp S).comp Ts.toContinuousLinearMap = BM := by
        refine ContinuousLinearMap.ext fun u ↦ denseRange_embedTestIoi.induction ?_
          (isClosed_eq ((restrictLp S).comp Ts.toContinuousLinearMap).continuous BM.continuous) u
        rintro _ ⟨g, rfl⟩
        change restrictLp S (Ts (embedTestIoi g)) = BM (embedTestIoi g)
        rw [LinearMap.extendOfIsometry_eq]; apply Lp.ext
        filter_upwards [coeFn_restrictLp S (fMap g),
          ae_restrict_of_ae (MemLp.coeFn_toLp (memLp_airyTransform_testIoi s g).1),
          MemLp.coeFn_toLp (hB_memLp (embedTestIoi g))] with t h1 h2 h3
        change (restrictLp S (fMap g) : ℝ → ℝ) t =
          (((hB_memLp (embedTestIoi g)).toLp (fun t ↦ ⟪aVec (s + t), embedTestIoi g⟫_ℝ) :
            ℝ → ℝ) t)
        rw [h1, show (fMap g : ℝ → ℝ) t = _ from h2, h3, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_aVec (s + t), coeFn_embedTestIoi g] with y ha hg
        rw [ha, hg, RCLike.inner_apply, conj_trivial, mul_comm, add_assoc]
      have hfu : restrictLp S (Ts f) = BM f :=
        congrArg (fun T : HalfLineL2 →L[ℝ] Lp ℝ 2 (volume.restrict S) ↦ T f) heq_clm
      filter_upwards [coeFn_restrictLp S (Ts f), MemLp.coeFn_toLp (hB_memLp f)] with t h1 h3
      rw [← h1, hfu]; exact h3
    filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp (hIcc n)]
      with t ht
    exact ht (Nat.ceil |t|)
      ⟨by linarith [neg_abs_le t, Nat.le_ceil |t|], (le_abs_self t).trans (Nat.le_ceil |t|)⟩
  have hsplit : ∀ f : HalfLineL2,
      ‖f‖ ^ 2 = ‖airyHankelOp s f‖ ^ 2 + ∫ t in Iic (0 : ℝ), ⟪aVec (s + t), f⟫_ℝ ^ 2 := fun f ↦ by
    have h1 : ‖f‖ ^ 2 = (∫ t in Ioi (0 : ℝ), (Ts f : ℝ → ℝ) t ^ 2) +
        ∫ t in Iic (0 : ℝ), (Ts f : ℝ → ℝ) t ^ 2 := by
      rw [← Ts.norm_map f, l2_norm_sq_eq_integral,
        ← integral_add_compl measurableSet_Ioi (Lp.memLp (Ts f)).integrable_sq, Set.compl_Ioi]
    rw [h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [l2_norm_sq_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hTs_ae f), coeFn_airyHankelOp_eq_inner s f] with t h1 h2
      rw [h1, h2]
    · exact integral_congr_ae ((ae_restrict_of_ae (hTs_ae f)).mono fun t h1 ↦ by simp [h1])
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_, fun f hf ↦ ?_⟩
  · rw [one_mul]
    have hnn : 0 ≤ ∫ t in Iic (0 : ℝ), ⟪aVec (s + t), f⟫_ℝ ^ 2 :=
      setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _
    nlinarith [hsplit f, norm_nonneg f, norm_nonneg (airyHankelOp s f)]
  · have hA_norm : ‖airyHankelOp s f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp s),
        ← ContinuousLinearMap.comp_apply, ← airyKernelOp_eq_comp, hf, real_inner_self_eq_norm_sq]
    have hae0 : (fun t : ℝ ↦ ⟪aVec (s + t), f⟫_ℝ ^ 2) =ᵐ[volume.restrict (Iic (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((Lp.memLp (Ts f)).integrable_sq.restrict).congr
          ((ae_restrict_of_ae (hTs_ae f)).mono fun t ht ↦ by dsimp only; rw [ht]))).mp
        (by linarith [hsplit f])
    have hzero_Iic : ∀ t ≤ (0 : ℝ), ⟪aVec (s + t), f⟫_ℝ = 0 := fun t ht ↦ by
      by_contra hne
      have hopen : IsOpen {r : ℝ | ⟪aVec (s + r), f⟫_ℝ ≠ 0} := isOpen_ne.preimage
        ((continuous_aVec.comp (continuous_const.add continuous_id)).inner continuous_const)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t hne
      have hsub : Ioo (t - δ) t ⊆ {r : ℝ | ⟪aVec (s + r), f⟫_ℝ ≠ 0} ∩ Iic (0 : ℝ) := fun r hr ↦
        ⟨hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hr.2])]; linarith [hr.1]),
          show r ≤ 0 by linarith [hr.2]⟩
      have hnull : volume.restrict (Iic (0 : ℝ)) {r : ℝ | ⟪aVec (s + r), f⟫_ℝ ≠ 0} = 0 := by
        rwa [show {r : ℝ | ⟪aVec (s + r), f⟫_ℝ ≠ 0} = {r : ℝ | ⟪aVec (s + r), f⟫_ℝ ^ 2 = 0}ᶜ by
          ext r; simp]
      have hle : volume (Ioo (t - δ) t) ≤ 0 := by
        rw [← hnull, Measure.restrict_apply hopen.measurableSet]; exact measure_mono hsub
      rw [Real.volume_Ioo] at hle
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by linarith))) hle
    let F : ℂ → ℂ := fun z ↦
      ∫ y in Ioi (0 : ℝ), TauCeti.airyAi ((z + (s : ℂ)) + (y : ℂ)) * ((f : ℝ → ℝ) y : ℂ)
    have hF_real : ∀ t : ℝ, F (t : ℂ) = ((⟪aVec (s + t), f⟫_ℝ : ℝ) : ℂ) := fun t ↦ by
      dsimp only [F]; rw [L2.inner_def,
        show ((∫ a : ℝ, ⟪(aVec (s + t) : ℝ → ℝ) a, (f : ℝ → ℝ) a⟫_ℝ ∂halfLineMeasure : ℝ) : ℂ) =
          ∫ a : ℝ, (⟪(aVec (s + t) : ℝ → ℝ) a, (f : ℝ → ℝ) a⟫_ℝ : ℂ) ∂halfLineMeasure from
          (integral_ofReal (𝕜 := ℂ)).symm]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_aVec (s + t)] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, ← Complex.ofReal_add, ← Complex.ofReal_add,
        TauCeti.airyAi_ofReal, Complex.ofReal_mul, mul_comm, add_comm t s, add_assoc]
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
      rw [Filter.frequently_iff]; intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      refine ⟨((-(ε / 2) : ℝ) : ℂ), hball ⟨?_, Complex.ofReal_ne_zero.mpr (by linarith)⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]; linarith
      · rw [hF_real, hzero_Iic _ (by linarith), Complex.ofReal_zero]
    have hF0 : ∀ z : ℂ, F z = 0 := fun z ↦
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr
        ((differentiable_airyTransform_Ioi (Lp.memLp f)).comp
          (differentiable_id.add_const (s : ℂ)))).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ trivial hfreq (mem_univ z)
    have hTs0 : Ts f = 0 := Lp.ext <| by
      filter_upwards [hTs_ae f, Lp.coeFn_zero ℝ 2 volume] with t h1 h2
      rw [h1, h2]; change ⟪aVec (s + t), f⟫_ℝ = 0
      exact Complex.ofReal_injective (by rw [← hF_real t, hF0 t, Complex.ofReal_zero])
    exact norm_eq_zero.mp (by rw [← Ts.norm_map f, hTs0, norm_zero])

/-- Strict operator-norm contraction `‖airyKernelOp s‖ < 1` for every `s : ℝ`. -/
theorem norm_airyKernelOp_lt_one (s : ℝ) : ‖airyKernelOp s‖ < 1 := by
  classical
  have ⟨hAnorm, hker⟩ := norm_airyHankelOp_le_one_and_ker_eq_bot s
  let As := airyHankelOp s; let Ks := airyKernelOp s
  have hAs_symm : ((As : HalfLineL2 →L[ℝ] HalfLineL2) : HalfLineL2 →ₗ[ℝ] HalfLineL2).IsSymmetric :=
    fun x y ↦ by
      change ⟪As x, y⟫_ℝ = ⟪x, As y⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp s)]
  obtain ⟨S, b, ν, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s)
    hAs_symm
  have heig : ∀ i : S, As (b i) = ν i • b i := fun i ↦ by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev i).1
  have heig2 : ∀ i : S, Ks (b i) = (ν i ^ 2) • b i := fun i ↦ by
    rw [show Ks = As.comp As from airyKernelOp_eq_comp s, ContinuousLinearMap.comp_apply,
      heig i, map_smul, heig i, smul_smul, sq]
  have hsum : Summable fun i : S ↦ ν i ^ 2 :=
    ((isHilbertSchmidt_hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci
      s).summable_norm_sq_apply b).congr fun i ↦ by
      rw [← airyHankelOp_def, heig i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs,
        sq_abs]
  have hν_lt1 : ∀ i : S, ν i ^ 2 < 1 := fun i ↦ by
    have hle : ν i ^ 2 ≤ 1 := by
      have h1 : ‖As (b i)‖ ≤ ‖b i‖ := by
        simpa [one_mul] using (As.le_opNorm (b i)).trans
          (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _))
      rw [heig i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs] at h1
      nlinarith [sq_abs (ν i), abs_nonneg (ν i)]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hb0 : b i = 0 := hker (b i) (by rw [heig2 i, heq, one_smul])
    have hb1 := b.orthonormal.1 i; rw [hb0, norm_zero] at hb1; norm_num at hb1
  have hfin : {i : S | (1 / 2 : ℝ) ≤ ν i ^ 2}.Finite :=
    (hsum.tendsto_cofinite_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).subset
      fun i hi ↦ not_lt.mpr hi
  let F : Finset S := hfin.toFinset
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i : S, ν i ^ 2 ≤ r := by
    by_cases hne : F.Nonempty
    · refine ⟨F.sup' hne (fun i ↦ ν i ^ 2),
        le_trans (sq_nonneg _) (Finset.le_sup' (fun i ↦ ν i ^ 2) hne.choose_spec),
        (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hν_lt1 i, fun i ↦ ?_⟩
      by_cases hi : i ∈ F
      · exact Finset.le_sup' (fun i ↦ ν i ^ 2) hi
      · have hlt : ν i ^ 2 < 1 / 2 := not_le.mp (by simpa [F] using hi)
        have hhalf : (1 / 2 : ℝ) ≤ ν hne.choose ^ 2 := by simpa [F] using hne.choose_spec
        exact hlt.le.trans (hhalf.trans (Finset.le_sup' (fun i ↦ ν i ^ 2) hne.choose_spec))
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦
        (not_le.mp fun hi ↦ hne ⟨i, by simpa [F] using hi⟩).le⟩
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hr0 fun f ↦ ?_) hr1
  have hsq : ‖Ks f‖ ^ 2 ≤ (r * ‖f‖) ^ 2 := by
    have hK_sa := ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyKernelOp s)
    have h1 := b.hasSum_norm_sq_inner (Ks f)
    have h2 := (b.hasSum_norm_sq_inner f).mul_left (r ^ 2)
    have hle : ∑' i : S, ‖⟪b i, Ks f⟫_ℝ‖ ^ 2 ≤ ∑' i : S, r ^ 2 * ‖⟪b i, f⟫_ℝ‖ ^ 2 := by
      refine Summable.tsum_le_tsum (fun i ↦ ?_) h1.summable h2.summable
      rw [← ContinuousLinearMap.adjoint_inner_left, hK_sa, heig2 i, inner_smul_left, conj_trivial,
        norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (hr i) 2) (sq_nonneg _)
    rw [h1.tsum_eq, h2.tsum_eq] at hle; linarith [mul_pow r ‖f‖ 2]
  nlinarith [norm_nonneg (Ks f), mul_nonneg hr0 (norm_nonneg f)]

end NormContraction

/-! ### 3. Tracy–Widom resolvent function `twQ` and Hilbert-space derivatives -/

section TracyWidomCalculus

/-- The Tracy–Widom resolvent function
$q(s) = \mathrm{Ai}(s) + \langle A_s a_s, (I - K_s)^{-1} a_s \rangle_{L^2(0, \infty)}$. -/
noncomputable def twQ (s : ℝ) : ℝ :=
  Real.airyAi s + @inner ℝ HalfLineL2 _
    (airyHankelOp s (shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s))
    (hankelSqResolvent Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
      (norm_airyKernelOp_lt_one s)
      (shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s))

lemma twQ_def (s : ℝ) :
    twQ s = Real.airyAi s + @inner ℝ HalfLineL2 _
      (airyHankelOp s (shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s))
      (hankelSqResolvent Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
        (norm_airyKernelOp_lt_one s)
        (shiftVec Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s)) := rfl
private noncomputable abbrev resOp (s : ℝ) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  hankelSqResolvent Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s
    (norm_airyKernelOp_lt_one s)
private noncomputable abbrev k0Vec (s : ℝ) : HalfLineL2 := airyHankelOp s (aVec s)
private noncomputable abbrev qVec (s : ℝ) : HalfLineL2 := resOp s (aVec s)
private noncomputable abbrev pVec (s : ℝ) : HalfLineL2 := resOp s (bVec s)
private noncomputable abbrev twR (s : ℝ) : ℝ := ⟪aVec s, qVec s⟫_ℝ
private noncomputable abbrev twV (s : ℝ) : ℝ := ⟪bVec s, qVec s⟫_ℝ
private noncomputable abbrev twP (s : ℝ) : ℝ := deriv Real.airyAi s + ⟪k0Vec s, pVec s⟫_ℝ
private noncomputable abbrev rankOneCLM (u v : HalfLineL2) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  (innerSL ℝ v).smulRight u
private lemma one_sub_airyKernelOp_comp_resOp (s : ℝ) :
    (1 - airyKernelOp s).comp (resOp s) = 1 :=
  one_sub_hankelSqOp_comp_hankelSqResolvent Real.airyAi Real.continuous_airyAi
    airyAi_hasExpDecayOnIci s (norm_airyKernelOp_lt_one s)
private lemma resOp_comp_one_sub_airyKernelOp (s : ℝ) :
    (resOp s).comp (1 - airyKernelOp s) = 1 :=
  hankelSqResolvent_comp_one_sub_hankelSqOp Real.airyAi Real.continuous_airyAi
    airyAi_hasExpDecayOnIci s (norm_airyKernelOp_lt_one s)
private lemma isSelfAdjoint_resOp (s : ℝ) : IsSelfAdjoint (resOp s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have h1K : ContinuousLinearMap.adjoint (1 - airyKernelOp s) = 1 - airyKernelOp s := by
    rw [map_sub, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyKernelOp s)]
  have hleft : (ContinuousLinearMap.adjoint (resOp s)).comp (1 - airyKernelOp s) = 1 := by
    calc (ContinuousLinearMap.adjoint (resOp s)).comp (1 - airyKernelOp s)
        = (ContinuousLinearMap.adjoint (resOp s)).comp
            (ContinuousLinearMap.adjoint (1 - airyKernelOp s)) := by rw [h1K]
      _ = ContinuousLinearMap.adjoint ((1 - airyKernelOp s).comp (resOp s)) :=
          (ContinuousLinearMap.adjoint_comp _ _).symm
      _ = 1 := by rw [one_sub_airyKernelOp_comp_resOp, ContinuousLinearMap.adjoint_one]
  calc ContinuousLinearMap.adjoint (resOp s)
      = (ContinuousLinearMap.adjoint (resOp s)).comp 1 := ContinuousLinearMap.ext fun _ ↦ rfl
    _ = (ContinuousLinearMap.adjoint (resOp s)).comp ((1 - airyKernelOp s).comp (resOp s)) := by
        rw [one_sub_airyKernelOp_comp_resOp]
    _ = ((ContinuousLinearMap.adjoint (resOp s)).comp (1 - airyKernelOp s)).comp (resOp s) :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = resOp s := by rw [hleft]; exact ContinuousLinearMap.ext fun _ ↦ rfl
private lemma airyHankelOp_comp_resOp (s : ℝ) :
    (airyHankelOp s).comp (resOp s) = (resOp s).comp (airyHankelOp s) := by
  have hcomm : (1 - airyKernelOp s).comp (airyHankelOp s) =
      (airyHankelOp s).comp (1 - airyKernelOp s) :=
    ContinuousLinearMap.ext fun x ↦ by
      simp [airyKernelOp_eq_comp, sub_apply, one_apply_eq_self]
  calc (airyHankelOp s).comp (resOp s)
      = ((resOp s).comp (1 - airyKernelOp s)).comp ((airyHankelOp s).comp (resOp s)) := by
        rw [resOp_comp_one_sub_airyKernelOp]; exact ContinuousLinearMap.ext fun _ ↦ rfl
    _ = (resOp s).comp (((1 - airyKernelOp s).comp (airyHankelOp s)).comp (resOp s)) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (resOp s).comp ((airyHankelOp s).comp ((1 - airyKernelOp s).comp (resOp s))) := by
        rw [hcomm, ContinuousLinearMap.comp_assoc]
    _ = (resOp s).comp (airyHankelOp s) := by
        rw [one_sub_airyKernelOp_comp_resOp]; exact ContinuousLinearMap.ext fun _ ↦ rfl
private lemma twV_eq_inner_aVec_pVec (s : ℝ) : twV s = ⟪aVec s, pVec s⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_resOp s), real_inner_comm]
private lemma coeFn_k0Vec (s : ℝ) :
    (k0Vec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ hankelSqKernel Real.airyAi (s + u) s := by
  filter_upwards [coeFn_airyHankelOp_eq_inner s (aVec s)] with u hu
  rw [hu, inner_aVec_eq]
private lemma memLp_exp_neg_halfLine_local :
    MemLp (fun t : ℝ ↦ Real.exp (-t)) 2 halfLineMeasure :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun
      (fun t _ ↦ by rw [sq, ← Real.exp_add]; ring_nf) measurableSet_Ioi)
private lemma memLp_mul_airyAi (s : ℝ) :
    MemLp (fun u : ℝ ↦ u * Real.airyAi (s + u)) 2 halfLineMeasure := by
  obtain ⟨C, _, hbd⟩ := exists_airyAi_exp_bound 2 s (by norm_num)
  refine (memLp_exp_neg_halfLine_local.const_mul (C * Real.exp (-2 * s))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu]
  calc u * |Real.airyAi (s + u)| ≤ Real.exp u * (C * Real.exp (-2 * (s + u))) :=
        mul_le_mul (by linarith [Real.add_one_le_exp u]) (hbd (s + u) (by linarith))
          (abs_nonneg _) (Real.exp_pos u).le
    _ = C * Real.exp (-2 * s) * Real.exp (-u) := by
        rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
private noncomputable def maVec (s : ℝ) : HalfLineL2 :=
  (memLp_mul_airyAi s).toLp (fun u ↦ u * Real.airyAi (s + u))
private lemma coeFn_maVec (s : ℝ) :
    (maVec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ u * Real.airyAi (s + u) :=
  MemLp.coeFn_toLp (memLp_mul_airyAi s)
private lemma hasDerivAt_of_norm_sub_le_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {s : ℝ}
    (h : ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ 1 → ‖f (s + h) - f s - h • v‖ ≤ C * h ^ 2) :
    HasDerivAt f v s := by
  obtain ⟨C, hC, hbd⟩ := h
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let δ : ℝ := min 1 (c / (C + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have h1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have h2 : |h| < c / (C + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  calc ‖f (s + h) - f s - h • v‖ ≤ C * h ^ 2 := hbd h h1
    _ = C * |h| * |h| := by rw [← sq_abs, sq, mul_assoc]
    _ ≤ (C + 1) * (c / (C + 1)) * |h| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h2.le (abs_nonneg h) (by linarith))
          (abs_nonneg h)
    _ = c * ‖h‖ := by rw [Real.norm_eq_abs, mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)]
private lemma abs_sub_le_of_deriv_le {g g' : ℝ → ℝ} (hg' : ∀ x, HasDerivAt g (g' x) x)
    {x h B : ℝ} (hbd : ∀ τ : ℝ, |τ| ≤ |h| → |g' (x + τ)| ≤ B) :
    |g (x + h) - g x| ≤ B * |h| := by
  have hmv := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ g (x + τ)) (f' := fun τ ↦ g' (x + τ)) (C := B)
    (fun τ _ ↦ (((hg' (x + τ)).comp τ ((hasDerivAt_id τ).const_add x)).congr_deriv
      (mul_one _)).hasDerivWithinAt)
    (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hbd τ (abs_le.mpr hτ))
    ⟨by linarith [abs_nonneg h], abs_nonneg h⟩ (abs_le.mp le_rfl)
  simpa [Real.norm_eq_abs] using hmv
private lemma abs_sub_sub_mul_deriv_le {g g' g'' : ℝ → ℝ}
    (hg' : ∀ x, HasDerivAt g (g' x) x) (hg'' : ∀ x, HasDerivAt g' (g'' x) x)
    {x h B : ℝ} (hB : 0 ≤ B) (hbd : ∀ τ : ℝ, |τ| ≤ |h| → |g'' (x + τ)| ≤ B) :
    |g (x + h) - g x - h * g' x| ≤ B * h ^ 2 := by
  let φ : ℝ → ℝ := fun τ ↦ g (x + τ) - τ * g' x
  have hφ : ∀ τ, HasDerivAt φ (g' (x + τ) - g' x) τ := fun τ ↦
    (((hg' (x + τ)).comp τ ((hasDerivAt_id τ).const_add x)).congr_deriv (mul_one _)).sub
      ((hasDerivAt_id τ).mul_const (g' x) |>.congr_deriv (one_mul _))
  have h1 := abs_sub_le_of_deriv_le (g := φ) (g' := fun τ ↦ g' (x + τ) - g' x) hφ (x := 0) (h := h)
    (B := B * |h|) fun τ hτ ↦ by
      rw [zero_add]
      exact (abs_sub_le_of_deriv_le hg'' fun σ hσ ↦ hbd σ (hσ.trans hτ)).trans
        (mul_le_mul_of_nonneg_left hτ hB)
  dsimp only [φ] at h1
  simp only [zero_add, add_zero, zero_mul, sub_zero] at h1
  rw [sub_right_comm]
  exact h1.trans_eq (by rw [mul_assoc, ← sq, sq_abs])
private lemma l2_norm_le_of_ae_exp_bound {u : HalfLineL2} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂halfLineMeasure, |(u : ℝ → ℝ) x| ≤ B * Real.exp (-x)) : ‖u‖ ≤ B := by
  have hsq : ‖u‖ ^ 2 ≤ B ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hint_e : IntegrableOn (fun x : ℝ ↦ B ^ 2 * Real.exp (-(2 * x))) (Ioi (0 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun
        (fun x _ ↦ by ring_nf) measurableSet_Ioi).const_mul _
    have hle : ∫ x in Ioi (0 : ℝ), (u : ℝ → ℝ) x ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), B ^ 2 * Real.exp (-(2 * x)) := by
      refine integral_mono_ae (Lp.memLp u).integrable_sq hint_e ?_
      filter_upwards [h] with x hx
      rw [← sq_abs]
      calc |(u : ℝ → ℝ) x| ^ 2 ≤ (B * Real.exp (-x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = B ^ 2 * Real.exp (-(2 * x)) := by
            rw [mul_pow, sq (Real.exp (-x)), ← Real.exp_add]; congr 2; ring
    have hexp : ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) = 1 / 2 := by
      have hc : ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) =
          ∫ x in Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_mul]
      rw [hc, integral_exp_mul_Ioi (a := -2) (by norm_num) 0]; norm_num
    rw [integral_const_mul, hexp] at hle; nlinarith [sq_nonneg B]
  nlinarith [norm_nonneg u]
private lemma abs_le_mul_exp_shift {a x : ℝ} (hax : a ≤ x) :
    |x| ≤ (|a| + 1) * Real.exp (x - a) := by
  have h1 : |x| ≤ |a| + (x - a) := by
    have htri := abs_add_le a (x - a)
    rw [add_sub_cancel, abs_of_nonneg (show 0 ≤ x - a by linarith)] at htri; exact htri
  have h2 : 1 + (x - a) ≤ Real.exp (x - a) := by linarith [Real.add_one_le_exp (x - a)]
  nlinarith [abs_nonneg a, show 0 ≤ x - a by linarith]
private lemma hasDerivAt_shiftVec_of_twice_diff {g g' g'' : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_dec : HasExpDecayOnIci g)
    (hg' : ∀ x, HasDerivAt g (g' x) x) (hg'' : ∀ x, HasDerivAt g' (g'' x) x)
    (s : ℝ) (v : HalfLineL2) (hv : (v : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ g' (s + u))
    (hbd'' : ∃ C ≥ 0, ∀ x : ℝ, s - 1 ≤ x → |g'' x| ≤ C * Real.exp (-x)) :
    HasDerivAt (shiftVec g hg_cont hg_dec) v s := by
  obtain ⟨C, hC, hbd⟩ := hbd''
  refine hasDerivAt_of_norm_sub_le_sq ⟨C * Real.exp (1 - s), by positivity, fun h hh ↦ ?_⟩
  refine l2_norm_le_of_ae_exp_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (shiftVec g hg_cont hg_dec (s + h) - shiftVec g hg_cont hg_dec s)
      (h • v), Lp.coeFn_sub (shiftVec g hg_cont hg_dec (s + h)) (shiftVec g hg_cont hg_dec s),
    Lp.coeFn_smul h v, coeFn_shiftVec g hg_cont hg_dec (s + h), coeFn_shiftVec g hg_cont hg_dec s,
    hv, ae_restrict_mem measurableSet_Ioi] with u h1 h2 h3 h4 h5 h6 (hu : 0 < u)
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6,
    add_right_comm s h u]
  have hstep := abs_sub_sub_mul_deriv_le hg' hg'' (x := s + u) (h := h)
    (B := C * Real.exp (1 - s) * Real.exp (-u)) (by positivity) fun τ hτ ↦ by
      have hτ1 : -1 ≤ τ := (abs_le.mp (hτ.trans hh)).1
      calc |g'' (s + u + τ)| ≤ C * Real.exp (-(s + u + τ)) := hbd _ (by linarith)
        _ ≤ C * Real.exp (1 - s - u) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
        _ = C * Real.exp (1 - s) * Real.exp (-u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  linarith [show C * Real.exp (1 - s) * Real.exp (-u) * h ^ 2 =
      C * Real.exp (1 - s) * h ^ 2 * Real.exp (-u) by ring]
private lemma hasDerivAt_aVec (s : ℝ) : HasDerivAt aVec (bVec s) s := by
  refine hasDerivAt_shiftVec_of_twice_diff Real.continuous_airyAi airyAi_hasExpDecayOnIci
    (fun x ↦ (Real.differentiable_airyAi x).hasDerivAt) hasDerivAt_deriv_airyAi s (bVec s)
    (coeFn_bVec s) ?_
  obtain ⟨C, hC, hbd⟩ := exists_airyAi_exp_bound 2 (s - 1) (by norm_num)
  refine ⟨C * (|s - 1| + 1) * Real.exp (-(s - 1)), by positivity, fun x hx ↦ ?_⟩
  rw [abs_mul]
  calc |x| * |Real.airyAi x|
      ≤ ((|s - 1| + 1) * Real.exp (x - (s - 1))) * (C * Real.exp (-2 * x)) :=
        mul_le_mul (abs_le_mul_exp_shift hx) (hbd x hx) (abs_nonneg _) (by positivity)
    _ = C * (|s - 1| + 1) * Real.exp (-(s - 1)) * Real.exp (-x) := by
        have he : Real.exp (x - (s - 1)) * Real.exp (-2 * x) =
            Real.exp (-(s - 1)) * Real.exp (-x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination C * (|s - 1| + 1) * he
private lemma hasDerivAt_bVec (s : ℝ) : HasDerivAt bVec (s • aVec s + maVec s) s := by
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x * Real.airyAi x)
      (Real.airyAi x + x * deriv Real.airyAi x) x := fun x ↦
    ((hasDerivAt_id x).mul (Real.differentiable_airyAi x).hasDerivAt).congr_deriv (by
      dsimp only [id_eq]; ring)
  have hv : ((s • aVec s + maVec s : HalfLineL2) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun u ↦ (s + u) * Real.airyAi (s + u) := by
    filter_upwards [Lp.coeFn_add (s • aVec s) (maVec s), Lp.coeFn_smul s (aVec s),
      coeFn_aVec s, coeFn_maVec s] with u h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]; ring
  refine hasDerivAt_shiftVec_of_twice_diff (Real.contDiff_airyAi.continuous_deriv (by simp))
    deriv_airyAi_hasExpDecayOnIci hasDerivAt_deriv_airyAi hd2 s (s • aVec s + maVec s) hv ?_
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_airyAi_exp_bound 1 (s - 1) zero_lt_one
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_deriv_airyAi_exp_bound 2 (s - 1) (by norm_num)
  refine ⟨C₁ + C₂ * (|s - 1| + 1) * Real.exp (-(s - 1)), by positivity, fun x hx ↦ ?_⟩
  have ht2 : |x * deriv Real.airyAi x| ≤
      C₂ * (|s - 1| + 1) * Real.exp (-(s - 1)) * Real.exp (-x) := by
    rw [abs_mul]
    calc |x| * |deriv Real.airyAi x|
        ≤ ((|s - 1| + 1) * Real.exp (x - (s - 1))) * (C₂ * Real.exp (-2 * x)) :=
          mul_le_mul (abs_le_mul_exp_shift hx) (hbd2 x hx) (abs_nonneg _) (by positivity)
      _ = C₂ * (|s - 1| + 1) * Real.exp (-(s - 1)) * Real.exp (-x) := by
          have he : Real.exp (x - (s - 1)) * Real.exp (-2 * x) =
              Real.exp (-(s - 1)) * Real.exp (-x) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination C₂ * (|s - 1| + 1) * he
  calc |Real.airyAi x + x * deriv Real.airyAi x|
      ≤ |Real.airyAi x| + |x * deriv Real.airyAi x| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (-x) + C₂ * (|s - 1| + 1) * Real.exp (-(s - 1)) * Real.exp (-x) :=
        add_le_add (by simpa [neg_one_mul] using hbd1 x hx) ht2
    _ = (C₁ + C₂ * (|s - 1| + 1) * Real.exp (-(s - 1))) * Real.exp (-x) := by ring
private lemma hasDerivAt_k0Vec (s : ℝ) : HasDerivAt k0Vec (-(Real.airyAi s) • aVec s) s := by
  obtain ⟨C₁, hC₁, hAi⟩ := exists_airyAi_exp_bound 1 (s - 1) zero_lt_one
  obtain ⟨C₂, hC₂, hdAi⟩ := exists_deriv_airyAi_exp_bound 1 (s - 1) zero_lt_one
  let B : ℝ := 2 * C₁ * C₂ * Real.exp (2 - 2 * s)
  refine hasDerivAt_of_norm_sub_le_sq ⟨B, by positivity, fun h hh ↦ ?_⟩
  refine l2_norm_le_of_ae_exp_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (k0Vec (s + h) - k0Vec s) (h • (-(Real.airyAi s) • aVec s)),
    Lp.coeFn_sub (k0Vec (s + h)) (k0Vec s), Lp.coeFn_smul h (-(Real.airyAi s) • aVec s),
    Lp.coeFn_smul (-(Real.airyAi s)) (aVec s), coeFn_k0Vec (s + h), coeFn_k0Vec s, coeFn_aVec s,
    ae_restrict_mem measurableSet_Ioi] with u h1 h2 h3 h4 h5 h6 h7 (hu : 0 < u)
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, h5, h6, h7, hankelSqKernel_airyAi_eq, hankelSqKernel_airyAi_eq]
  have hsub := re_airyKernel_ofReal_sub_shift_eq_intervalIntegral (s + u) s h
  have hdiff : (airyKernel ((s + h + u : ℝ) : ℂ) ((s + h : ℝ) : ℂ)).re -
      (airyKernel ((s + u : ℝ) : ℂ) (s : ℂ)).re =
      -∫ t in (0 : ℝ)..h, Real.airyAi (s + u + t) * Real.airyAi (s + t) := by
    rw [add_right_comm s h u]; linarith
  have hconst : h * (-Real.airyAi s * Real.airyAi (s + u)) =
      -∫ _t in (0 : ℝ)..h, Real.airyAi (s + u) * Real.airyAi s := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  let g : ℝ → ℝ := fun t ↦ Real.airyAi (s + u + t) * Real.airyAi (s + t)
  have hg' : ∀ t : ℝ, HasDerivAt g (deriv Real.airyAi (s + u + t) * Real.airyAi (s + t) +
      Real.airyAi (s + u + t) * deriv Real.airyAi (s + t)) t := fun t ↦
    (((Real.differentiable_airyAi _).hasDerivAt.comp t ((hasDerivAt_id t).const_add (s + u))).mul
      ((Real.differentiable_airyAi _).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add s))).congr_deriv
          (by dsimp only [Function.comp_apply, id_eq]; ring)
  rw [hdiff, hconst, sub_neg_eq_add, neg_add_eq_sub, ← intervalIntegral.integral_sub
    intervalIntegrable_const ((by fun_prop : Continuous g).intervalIntegrable 0 h),
    ← Real.norm_eq_abs]
  have hbound : ‖∫ t in (0 : ℝ)..h, (g 0 - g t)‖ ≤ (B * |h| * Real.exp (-u)) * |h - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht_le : |t| ≤ |h| := by
      rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith
      · rw [abs_of_nonpos h2, abs_of_neg (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_sub_comm]
    have hstep := abs_sub_le_of_deriv_le hg' (x := 0) (h := t) (B := B * Real.exp (-u))
      fun τ hτ ↦ by
        have hτ1 : -1 ≤ τ := (abs_le.mp (hτ.trans (ht_le.trans hh))).1
        rw [zero_add]
        have h1 : ∀ {f : ℝ → ℝ} {C : ℝ}, 0 ≤ C → (∀ x, s - 1 ≤ x → |f x| ≤ C * Real.exp (-1 * x)) →
            ∀ v : ℝ, 0 ≤ v → |f (s + v + τ)| ≤ C * Real.exp (1 - s - v) := fun hC hf v hv ↦
          (hf _ (by linarith)).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith : -1 * (s + v + τ) ≤ 1 - s - v)) hC)
        have hA1 : |Real.airyAi (s + τ)| ≤ C₁ * Real.exp (1 - s) := by
          simpa using h1 hC₁.le hAi 0 le_rfl
        have hd1 : |deriv Real.airyAi (s + τ)| ≤ C₂ * Real.exp (1 - s) := by
          simpa using h1 hC₂.le hdAi 0 le_rfl
        have hex : Real.exp (1 - s - u) * Real.exp (1 - s) =
            Real.exp (2 - 2 * s) * Real.exp (-u) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        calc |deriv Real.airyAi (s + u + τ) * Real.airyAi (s + τ) +
                Real.airyAi (s + u + τ) * deriv Real.airyAi (s + τ)|
            ≤ |deriv Real.airyAi (s + u + τ)| * |Real.airyAi (s + τ)| +
                |Real.airyAi (s + u + τ)| * |deriv Real.airyAi (s + τ)| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (C₂ * Real.exp (1 - s - u)) * (C₁ * Real.exp (1 - s)) +
                (C₁ * Real.exp (1 - s - u)) * (C₂ * Real.exp (1 - s)) :=
              add_le_add (mul_le_mul (h1 hC₂.le hdAi u hu.le) hA1 (abs_nonneg _) (by positivity))
                (mul_le_mul (h1 hC₁.le hAi u hu.le) hd1 (abs_nonneg _) (by positivity))
          _ = B * Real.exp (-u) := by dsimp only [B]; linear_combination 2 * C₁ * C₂ * hex
    rw [zero_add] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ht_le (by dsimp only [B]; positivity)).trans_eq
      (by ring))
  have hfin : (B * |h| * Real.exp (-u)) * |h - 0| = B * h ^ 2 * Real.exp (-u) := by
    rw [sub_zero]; have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
    linear_combination B * Real.exp (-u) * hsq
  simpa only [g, add_zero] using hbound.trans_eq hfin
private lemma hasDerivAt_airyKernelOp (s : ℝ) :
    HasDerivAt airyKernelOp (-rankOneCLM (aVec s) (aVec s)) s := by
  have hinner_K : ∀ (r : ℝ) (f g : HalfLineL2),
      ⟪g, airyKernelOp r f⟫_ℝ = ∫ x in Ioi r, ⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ ∧
      IntegrableOn (fun x : ℝ ↦ ⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ) (Ioi r) := fun r f g ↦ by
    have hmp : MeasurePreserving (fun u : ℝ ↦ r + u) halfLineMeasure (volume.restrict (Ioi r)) := by
      have h := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) r).restrict_preimage
        (s := Ioi r) measurableSet_Ioi
      rwa [show (fun u : ℝ ↦ r + u) ⁻¹' Ioi r = Ioi (0 : ℝ) by ext x; simp] at h
    have hint_u : Integrable (fun u : ℝ ↦ ⟪aVec (r + u), g⟫_ℝ * ⟪aVec (r + u), f⟫_ℝ)
        halfLineMeasure :=
      ((Lp.memLp (airyHankelOp r g)).integrable_mul (Lp.memLp (airyHankelOp r f))).congr <| by
        filter_upwards [coeFn_airyHankelOp_eq_inner r g, coeFn_airyHankelOp_eq_inner r f]
          with u h1 h2; dsimp only [Pi.mul_apply]; rw [h1, h2]
    refine ⟨?_, (hmp.integrable_comp_emb (measurableEmbedding_addLeft r)
      (g := fun x : ℝ ↦ ⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ)).mp hint_u⟩
    rw [airyKernelOp_eq_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp r),
      L2.inner_def, ← hmp.integral_comp (measurableEmbedding_addLeft r)
        (fun x : ℝ ↦ ⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyHankelOp_eq_inner r g, coeFn_airyHankelOp_eq_inner r f] with u h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuous_aVec.continuousAt (x := s))
    (min 1 (c / (2 * ‖aVec s‖ + 1))) (lt_min one_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  let T : HalfLineL2 →L[ℝ] HalfLineL2 :=
    airyKernelOp (s + h) - airyKernelOp s - h • (-rankOneCLM (aVec s) (aVec s))
  refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hc.le (norm_nonneg h)) fun f ↦ ?_
  have hinner_bd : ∀ g : HalfLineL2, |⟪g, T f⟫_ℝ| ≤ c * ‖h‖ * ‖g‖ * ‖f‖ := fun g ↦ by
    have h1 := hinner_K (s + h) f g; have h2 := hinner_K s f g
    have hT_eq : ⟪g, T f⟫_ℝ = -∫ x in s..(s + h),
        (⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ - ⟪aVec s, g⟫_ℝ * ⟪aVec s, f⟫_ℝ) := by
      dsimp only [T]
      rw [sub_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_sub_right, inner_sub_right, inner_smul_right, inner_neg_right,
        inner_smul_right, h1.1, h2.1, intervalIntegral.integral_Ioi_sub_Ioi' h1.2 h2.2,
        intervalIntegral.integral_symm, intervalIntegral.integral_sub
          (((continuous_aVec.inner continuous_const).mul
            (continuous_aVec.inner continuous_const)).intervalIntegrable _ _)
          intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, real_inner_comm g (aVec s)]; ring
    rw [hT_eq, abs_neg, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h)
      (f := fun x ↦ ⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ - ⟪aVec s, g⟫_ℝ * ⟪aVec s, f⟫_ℝ)
      (C := c * ‖g‖ * ‖f‖) fun x hx ↦ by
        have hxs : dist x s < δ := by
          rw [Real.dist_eq]
          rcases Set.mem_uIoc.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · rw [abs_of_pos (by linarith : 0 < x - s)]
            exact lt_of_le_of_lt (show x - s ≤ h by linarith)
              (by rwa [abs_of_pos (by linarith : 0 < h)] at hh)
          · rw [abs_of_nonpos (by linarith : x - s ≤ 0)]
            exact lt_of_le_of_lt (show -(x - s) ≤ -h by linarith)
              (by rwa [abs_of_neg (by linarith : h < 0)] at hh)
        have ha_diff := hball hxs; rw [dist_eq_norm] at ha_diff
        have hle1 : ‖aVec x - aVec s‖ ≤ 1 := (lt_of_lt_of_le ha_diff (min_le_left _ _)).le
        have hle2 : ‖aVec x - aVec s‖ ≤ c / (2 * ‖aVec s‖ + 1) :=
          (lt_of_lt_of_le ha_diff (min_le_right _ _)).le
        have hax_le : ‖aVec x‖ ≤ ‖aVec s‖ + 1 := by linarith [norm_sub_norm_le (aVec x) (aVec s)]
        rw [Real.norm_eq_abs, show ⟪aVec x, g⟫_ℝ * ⟪aVec x, f⟫_ℝ - ⟪aVec s, g⟫_ℝ * ⟪aVec s, f⟫_ℝ =
            ⟪aVec x - aVec s, g⟫_ℝ * ⟪aVec x, f⟫_ℝ + ⟪aVec s, g⟫_ℝ * ⟪aVec x - aVec s, f⟫_ℝ by
              rw [inner_sub_left, inner_sub_left]; ring]
        calc |⟪aVec x - aVec s, g⟫_ℝ * ⟪aVec x, f⟫_ℝ + ⟪aVec s, g⟫_ℝ * ⟪aVec x - aVec s, f⟫_ℝ|
            ≤ |⟪aVec x - aVec s, g⟫_ℝ| * |⟪aVec x, f⟫_ℝ| +
                |⟪aVec s, g⟫_ℝ| * |⟪aVec x - aVec s, f⟫_ℝ| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (‖aVec x - aVec s‖ * ‖g‖) * (‖aVec x‖ * ‖f‖) +
                (‖aVec s‖ * ‖g‖) * (‖aVec x - aVec s‖ * ‖f‖) :=
              add_le_add (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) (by positivity)) (mul_le_mul (abs_real_inner_le_norm _ _)
                (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity))
          _ = ‖aVec x - aVec s‖ * (‖aVec x‖ + ‖aVec s‖) * ‖g‖ * ‖f‖ := by ring
          _ ≤ (c / (2 * ‖aVec s‖ + 1)) * (2 * ‖aVec s‖ + 1) * ‖g‖ * ‖f‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hle2 (by linarith)
                (by positivity) (by positivity)) (norm_nonneg g)) (norm_nonneg f)
          _ = c * ‖g‖ * ‖f‖ := by rw [div_mul_cancel₀ _ (by positivity)]
    rw [add_sub_cancel_left] at hbd
    exact hbd.trans_eq (by rw [Real.norm_eq_abs]; ring)
  have hsq : ‖T f‖ ^ 2 ≤ c * ‖h‖ * ‖T f‖ * ‖f‖ := by
    rw [← real_inner_self_eq_norm_sq]; exact (le_abs_self _).trans (hinner_bd (T f))
  by_cases h0 : ‖T f‖ = 0
  · rw [h0]; positivity
  · nlinarith [norm_nonneg (T f), show 0 < ‖T f‖ from lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)]
private lemma resOp_sub_eq (s t : ℝ) :
    resOp t - resOp s = (resOp t).comp ((airyKernelOp t - airyKernelOp s).comp (resOp s)) := by
  have h1 : airyKernelOp t - airyKernelOp s = (1 - airyKernelOp s) - (1 - airyKernelOp t) := by abel
  rw [h1, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    one_sub_airyKernelOp_comp_resOp, ← ContinuousLinearMap.comp_assoc,
    resOp_comp_one_sub_airyKernelOp]
  exact ContinuousLinearMap.ext fun _ ↦ rfl
private lemma continuousAt_resOp (s : ℝ) : ContinuousAt resOp s := by
  have hKc := (hasDerivAt_airyKernelOp s).continuousAt
  have hbdd : ∀ᶠ t in 𝓝 s, ‖resOp t‖ ≤ 2 * ‖resOp s‖ := by
    have hε : 0 < (2 * (‖resOp s‖ + 1))⁻¹ := by positivity
    filter_upwards [hKc.eventually (Metric.ball_mem_nhds (airyKernelOp s) hε)] with t ht
    rw [dist_eq_norm] at ht
    have h1 : ‖resOp t‖ - ‖resOp s‖ ≤ ‖resOp t‖ * (‖airyKernelOp t - airyKernelOp s‖ * ‖resOp s‖) :=
      (norm_sub_norm_le _ _).trans <| by
        rw [resOp_sub_eq s t]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg (resOp t)))
    have h2 : ‖airyKernelOp t - airyKernelOp s‖ * ‖resOp s‖ ≤ 1 / 2 :=
      (mul_le_mul ht.le (show ‖resOp s‖ ≤ ‖resOp s‖ + 1 by linarith) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [show ‖resOp s‖ + 1 ≠ 0 by positivity])
    nlinarith [norm_nonneg (resOp t)]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hKc).const_mul (2 * ‖resOp s‖ ^ 2))
  filter_upwards [hbdd] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _), resOp_sub_eq s t]
  have h1 := (ContinuousLinearMap.opNorm_comp_le (resOp t)
      ((airyKernelOp t - airyKernelOp s).comp (resOp s))).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg (resOp t)))
  calc ‖(resOp t).comp ((airyKernelOp t - airyKernelOp s).comp (resOp s))‖
      ≤ (2 * ‖resOp s‖) * (‖airyKernelOp t - airyKernelOp s‖ * ‖resOp s‖) :=
        h1.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = 2 * ‖resOp s‖ ^ 2 * ‖airyKernelOp t - airyKernelOp s‖ := by ring
private lemma hasDerivAt_resOp (s : ℝ) :
    HasDerivAt resOp (-rankOneCLM (qVec s) (qVec s)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hK := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_airyKernelOp s)
  have hcompL : Continuous fun p : (HalfLineL2 →L[ℝ] HalfLineL2) ×
      (HalfLineL2 →L[ℝ] HalfLineL2) ↦ p.1.comp p.2 :=
    (ContinuousLinearMap.compL ℝ HalfLineL2 HalfLineL2 HalfLineL2).isBoundedBilinearMap.continuous
  have hlim : Tendsto (fun t : ℝ ↦ (resOp t).comp ((slope airyKernelOp s t).comp (resOp s)))
      (𝓝[≠] s) (𝓝 ((resOp s).comp ((-rankOneCLM (aVec s) (aVec s)).comp (resOp s)))) :=
    hcompL.continuousAt.tendsto.comp
      (((continuousAt_resOp s).tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (hcompL.continuousAt.tendsto.comp (hK.prodMk_nhds tendsto_const_nhds)))
  have hlim_eq : (resOp s).comp ((-rankOneCLM (aVec s) (aVec s)).comp (resOp s)) =
      -rankOneCLM (qVec s) (qVec s) := by
    ext f
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_neg, map_smul]
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_resOp s)]
  rw [hlim_eq] at hlim
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [slope, vsub_eq_sub]
  rw [resOp_sub_eq s t, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

end TracyWidomCalculus

/-! ### 4. The Tracy–Widom ODE system and Painlevé II for `twQ` -/

section PainleveII

private lemma hasDerivAt_qVec (s : ℝ) : HasDerivAt qVec (pVec s - twR s • qVec s) s := by
  refine ((hasDerivAt_resOp s).clm_apply (hasDerivAt_aVec s)).congr_deriv ?_
  rw [neg_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_comm (aVec s) (qVec s)]
  abel
private lemma hasDerivAt_twQ (s : ℝ) : HasDerivAt twQ (twP s - twR s * twQ s) s := by
  have heq : twQ = fun t ↦ Real.airyAi t + ⟪k0Vec t, qVec t⟫_ℝ := funext fun t ↦ twQ_def t
  rw [heq]
  refine ((Real.differentiable_airyAi s).hasDerivAt.add
    ((hasDerivAt_k0Vec s).inner ℝ (hasDerivAt_qVec s))).congr_deriv ?_
  rw [inner_smul_left, conj_trivial, inner_sub_right, inner_smul_right]; dsimp only; ring
private lemma hasDerivAt_twR_one (s : ℝ) : HasDerivAt twR (2 * twV s - twR s ^ 2) s := by
  refine ((hasDerivAt_aVec s).inner ℝ (hasDerivAt_qVec s)).congr_deriv ?_
  rw [inner_sub_right, inner_smul_right, ← twV_eq_inner_aVec_pVec]; ring
private lemma twR_eq_diag_add_inner_k0 (s : ℝ) :
    twR s = hankelSqKernel Real.airyAi s s + ⟪k0Vec s, resOp s (k0Vec s)⟫_ℝ := by
  have h1 : ⟪k0Vec s, resOp s (k0Vec s)⟫_ℝ = ⟪aVec s, resOp s (airyKernelOp s (aVec s))⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp s)]
    have hcomm := congrArg (fun T : HalfLineL2 →L[ℝ] HalfLineL2 ↦ T (airyHankelOp s (aVec s)))
      (airyHankelOp_comp_resOp s)
    dsimp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, ← ContinuousLinearMap.comp_apply (airyHankelOp s), ← airyKernelOp_eq_comp]
  have hsum : aVec s + resOp s (airyKernelOp s (aVec s)) = qVec s := by
    have h := congrArg (fun T : HalfLineL2 →L[ℝ] HalfLineL2 ↦ T (aVec s))
      (resOp_comp_one_sub_airyKernelOp s)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub] at h
    exact eq_add_of_sub_eq h |>.symm
  rw [h1, ← inner_aVec_eq, ← inner_add_right, hsum]
private lemma hasDerivAt_twR_two (s : ℝ) : HasDerivAt twR (-(twQ s) ^ 2) s := by
  have heq : twR = fun t ↦ hankelSqKernel Real.airyAi t t + ⟪k0Vec t, resOp t (k0Vec t)⟫_ℝ :=
    funext twR_eq_diag_add_inner_k0
  rw [heq]
  have hdiag : HasDerivAt (fun t : ℝ ↦ hankelSqKernel Real.airyAi t t)
      (-(Real.airyAi s) ^ 2) s := by
    have hf : (fun t : ℝ ↦ hankelSqKernel Real.airyAi t t) =
        fun t ↦ deriv Real.airyAi t ^ 2 - t * Real.airyAi t ^ 2 := funext fun t ↦ by
      rw [hankelSqKernel_airyAi_eq, airyKernel_ofReal_diag, Complex.ofReal_re]
    rw [hf]
    refine (((hasDerivAt_pow 2 (deriv Real.airyAi s)).comp s (hasDerivAt_deriv_airyAi s)).sub
      ((hasDerivAt_id s).mul ((hasDerivAt_pow 2 (Real.airyAi s)).comp s
        (Real.differentiable_airyAi s).hasDerivAt))).congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]; ring
  have hW : HasDerivAt (fun t ↦ resOp t (k0Vec t)) (-(twQ s) • qVec s) s := by
    refine ((hasDerivAt_resOp s).clm_apply (hasDerivAt_k0Vec s)).congr_deriv ?_
    rw [neg_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
      real_inner_comm (k0Vec s) (qVec s)]
    change -(⟪k0Vec s, qVec s⟫_ℝ • qVec s) + (-Real.airyAi s) • qVec s = -(twQ s) • qVec s
    rw [← neg_smul, ← add_smul, twQ_def]; congr 1; ring
  refine (hdiag.add ((hasDerivAt_k0Vec s).inner ℝ hW)).congr_deriv ?_
  have hsym : ⟪aVec s, resOp s (k0Vec s)⟫_ℝ = ⟪k0Vec s, qVec s⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_resOp s), real_inner_comm]
  rw [inner_smul_left, conj_trivial, inner_smul_right, hsym, twQ_def]; ring
private lemma two_mul_twV_sub_twR_sq (s : ℝ) : 2 * twV s - twR s ^ 2 = -(twQ s) ^ 2 :=
  (hasDerivAt_twR_one s).unique (hasDerivAt_twR_two s)
private lemma coeFn_qVec_eq (s : ℝ) :
    (qVec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ Real.airyAi (s + u) +
      ∫ v in Ioi (0 : ℝ), hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v := by
  have hq_eq : qVec s = aVec s + airyKernelOp s (qVec s) := by
    have h := congrArg (fun T : HalfLineL2 →L[ℝ] HalfLineL2 ↦ T (aVec s))
      (one_sub_airyKernelOp_comp_resOp s)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] at h
    exact eq_add_of_sub_eq h
  filter_upwards [show (qVec s : ℝ → ℝ) =ᵐ[halfLineMeasure] ((aVec s + airyKernelOp s (qVec s) :
      HalfLineL2) : ℝ → ℝ) by rw [← hq_eq],
    Lp.coeFn_add (aVec s) (airyKernelOp s (qVec s)), coeFn_aVec s,
    coeFn_hankelSqOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s (qVec s)]
    with u h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3]; exact congrArg (Real.airyAi (s + u) + ·) h4
private lemma norm_aVec_exp_bound (s c : ℝ) (hc : 1 ≤ c) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u → ‖aVec (s + u)‖ ≤ C * Real.exp (-c * u) := by
  obtain ⟨C, hC, hAi⟩ := exists_airyAi_exp_bound c s (by linarith)
  refine ⟨C * Real.exp (-c * s), by positivity, fun u hu ↦
    l2_norm_le_of_ae_exp_bound (by positivity) ?_⟩
  filter_upwards [coeFn_aVec (s + u), ae_restrict_mem measurableSet_Ioi] with t ht (ht0 : 0 < t)
  rw [ht]
  calc |Real.airyAi (s + u + t)| ≤ C * Real.exp (-c * (s + u + t)) := hAi _ (by linarith)
    _ ≤ C * Real.exp (-c * (s + u) - t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le
    _ = C * Real.exp (-c * s) * Real.exp (-c * u) * Real.exp (-t) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
private lemma memLp_mul_qVec (s : ℝ) :
    MemLp (fun u : ℝ ↦ u * (qVec s : ℝ → ℝ) u) 2 halfLineMeasure := by
  obtain ⟨C, hC, hnorm_a⟩ := norm_aVec_exp_bound s 2 (by norm_num)
  let I_q : ℝ := ∫ v in Ioi (0 : ℝ), Real.exp (-2 * v) * |(qVec s : ℝ → ℝ) v|
  have hIq_int : IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * v) * |(qVec s : ℝ → ℝ) v|)
      (Ioi (0 : ℝ)) := by
    have he2 : MemLp (fun v : ℝ ↦ Real.exp (-2 * v)) 2 halfLineMeasure :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        ((integrableOn_exp_mul_Ioi (a := -4) (by norm_num) 0).congr_fun
          (fun v _ ↦ by rw [sq, ← Real.exp_add]; ring_nf) measurableSet_Ioi)
    exact he2.integrable_mul (Lp.memLp (qVec s)).abs
  have hIq_nn : 0 ≤ I_q := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  let M : ℝ := C ^ 2 * I_q
  have htail : MemLp (fun u : ℝ ↦ u * ∫ v in Ioi (0 : ℝ),
      hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v) 2 halfLineMeasure := by
    refine (memLp_exp_neg_halfLine_local.const_mul M).mono' ?_ ?_
    · exact continuous_id.aestronglyMeasurable.mul
        ((Lp.memLp (airyKernelOp s (qVec s))).aestronglyMeasurable.congr
          (coeFn_hankelSqOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s (qVec s)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu]
      have hpw : ∀ v : ℝ, 0 < v → |hankelSqKernel Real.airyAi (s + u) (s + v) *
          (qVec s : ℝ → ℝ) v| ≤ (C ^ 2 * Real.exp (-2 * u)) *
          (Real.exp (-2 * v) * |(qVec s : ℝ → ℝ) v|) := fun v hv ↦ by
        rw [abs_mul, ← inner_aVec_eq]
        calc |⟪aVec (s + u), aVec (s + v)⟫_ℝ| * |(qVec s : ℝ → ℝ) v|
            ≤ (‖aVec (s + u)‖ * ‖aVec (s + v)‖) * |(qVec s : ℝ → ℝ) v| :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ ≤ ((C * Real.exp (-2 * u)) * (C * Real.exp (-2 * v))) * |(qVec s : ℝ → ℝ) v| :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hnorm_a u hu.le) (hnorm_a v hv.le)
                (norm_nonneg _) (by positivity)) (abs_nonneg _)
          _ = (C ^ 2 * Real.exp (-2 * u)) * (Real.exp (-2 * v) * |(qVec s : ℝ → ℝ) v|) := by ring
      have hint_v : IntegrableOn (fun v : ℝ ↦
          hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v) (Ioi (0 : ℝ)) :=
        (hIq_int.const_mul (C ^ 2 * Real.exp (-2 * u))).mono'
          (((continuous_hankelSqKernel Real.airyAi Real.continuous_airyAi
              airyAi_hasExpDecayOnIci).comp
            (continuous_const.prodMk (continuous_const.add continuous_id))).aestronglyMeasurable.mul
            (Lp.memLp (qVec s)).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
            rw [Real.norm_eq_abs]; exact hpw v hv)
      have habs_int : |∫ v in Ioi (0 : ℝ),
          hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v| ≤
          M * Real.exp (-2 * u) :=
        abs_integral_le_integral_abs.trans <|
          (setIntegral_mono_on hint_v.abs (hIq_int.const_mul _) measurableSet_Ioi hpw).trans_eq
            (by rw [integral_const_mul]; dsimp only [M, I_q]; ring)
      have hu_exp : u * Real.exp (-2 * u) ≤ Real.exp (-u) :=
        (mul_le_mul_of_nonneg_right (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u])
          (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      calc u * |∫ v in Ioi (0 : ℝ),
            hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v|
          ≤ M * (u * Real.exp (-2 * u)) := by
            linarith [mul_le_mul_of_nonneg_left habs_int hu.le]
        _ ≤ M * Real.exp (-u) := mul_le_mul_of_nonneg_left hu_exp (by dsimp only [M]; positivity)
  refine ((memLp_mul_airyAi s).add htail).ae_eq ?_
  filter_upwards [coeFn_qVec_eq s] with u hu; dsimp only [Pi.add_apply]; rw [hu, mul_add]
private noncomputable def uqVec (s : ℝ) : HalfLineL2 :=
  (memLp_mul_qVec s).toLp (fun u ↦ u * (qVec s : ℝ → ℝ) u)
private lemma coeFn_uqVec (s : ℝ) :
    (uqVec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun u ↦ u * (qVec s : ℝ → ℝ) u :=
  MemLp.coeFn_toLp (memLp_mul_qVec s)
private lemma sub_mul_hankelSqKernel_airyAi (x y : ℝ) :
    (x - y) * hankelSqKernel Real.airyAi x y =
      Real.airyAi x * deriv Real.airyAi y - deriv Real.airyAi x * Real.airyAi y := by
  have hc := congrArg Complex.re (sub_mul_airyKernel (x : ℂ) (y : ℂ))
  rw [← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← hankelSqKernel_airyAi_eq, Complex.sub_re, TauCeti.airyAi_ofReal,
    TauCeti.airyAi_ofReal, TauCeti.deriv_airyAi_ofReal, TauCeti.deriv_airyAi_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hc
  exact hc
private lemma integral_airyAi_mul_qVec (s : ℝ) :
    IntegrableOn (fun v ↦ Real.airyAi (s + v) * (qVec s : ℝ → ℝ) v) (Ioi (0 : ℝ)) ∧
    (∫ v in Ioi (0 : ℝ), Real.airyAi (s + v) * (qVec s : ℝ → ℝ) v) = twR s :=
  ⟨(memLp_shift Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s).integrable_mul
      (Lp.memLp (qVec s)), by
    dsimp only [twR]; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_aVec s] with v hv
    rw [hv, RCLike.inner_apply, conj_trivial, mul_comm]⟩
private lemma integral_deriv_airyAi_mul_qVec (s : ℝ) :
    IntegrableOn (fun v ↦ deriv Real.airyAi (s + v) * (qVec s : ℝ → ℝ) v) (Ioi (0 : ℝ)) ∧
    (∫ v in Ioi (0 : ℝ), deriv Real.airyAi (s + v) * (qVec s : ℝ → ℝ) v) = twV s :=
  ⟨(memLp_shift (deriv Real.airyAi) (Real.contDiff_airyAi.continuous_deriv (by simp))
      deriv_airyAi_hasExpDecayOnIci s).integrable_mul (Lp.memLp (qVec s)), by
    dsimp only [twV]; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_bVec s] with v hv
    rw [hv, RCLike.inner_apply, conj_trivial, mul_comm]⟩
private lemma resOp_maVec (s : ℝ) :
    resOp s (maVec s) = uqVec s - twV s • qVec s + twR s • pVec s := by
  obtain ⟨C, hC, hnorm_a⟩ := norm_aVec_exp_bound s 1 le_rfl
  have hK_int : ∀ u : ℝ,
      IntegrableOn (fun v ↦ hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v)
        (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun v ↦ hankelSqKernel Real.airyAi (s + u) (s + v) * (uqVec s : ℝ → ℝ) v)
        (Ioi (0 : ℝ)) := fun u ↦ by
    have hK_mem : MemLp (fun v : ℝ ↦ hankelSqKernel Real.airyAi (s + u) (s + v)) 2
        halfLineMeasure := by
      refine (memLp_exp_neg_halfLine_local.const_mul (‖aVec (s + u)‖ * C)).mono'
        (((continuous_hankelSqKernel Real.airyAi Real.continuous_airyAi
            airyAi_hasExpDecayOnIci).comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [Real.norm_eq_abs, ← inner_aVec_eq]
      calc |⟪aVec (s + u), aVec (s + v)⟫_ℝ| ≤ ‖aVec (s + u)‖ * ‖aVec (s + v)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖aVec (s + u)‖ * (C * Real.exp (-1 * v)) :=
            mul_le_mul_of_nonneg_left (hnorm_a v hv.le) (norm_nonneg _)
        _ = ‖aVec (s + u)‖ * C * Real.exp (-v) := by rw [neg_one_mul, mul_assoc]
    exact ⟨hK_mem.integrable_mul (Lp.memLp (qVec s)), hK_mem.integrable_mul (Lp.memLp (uqVec s))⟩
  have hkey : (1 - airyKernelOp s) (uqVec s) = maVec s + twV s • aVec s - twR s • bVec s := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (uqVec s) (airyKernelOp s (uqVec s)), coeFn_uqVec s,
      coeFn_qVec_eq s,
      coeFn_hankelSqOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci s (uqVec s),
      Lp.coeFn_sub (maVec s + twV s • aVec s) (twR s • bVec s),
      Lp.coeFn_add (maVec s) (twV s • aVec s),
      Lp.coeFn_smul (twV s) (aVec s), Lp.coeFn_smul (twR s) (bVec s),
      coeFn_maVec s, coeFn_aVec s, coeFn_bVec s] with u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    rw [sub_apply, one_apply_eq_self, h1, Pi.sub_apply, h2, h3, airyKernelOp_def, h4, h5,
      Pi.sub_apply, h6, Pi.add_apply, h7, h8, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, h9, h10, h11, mul_add, add_sub_assoc (u * Real.airyAi (s + u)),
      add_sub_assoc (u * Real.airyAi (s + u))]
    congr 1
    rw [← integral_const_mul, ← integral_sub ((hK_int u).1.const_mul u) (hK_int u).2]
    have hcongr : ∫ v in Ioi (0 : ℝ),
        (u * (hankelSqKernel Real.airyAi (s + u) (s + v) * (qVec s : ℝ → ℝ) v) -
          hankelSqKernel Real.airyAi (s + u) (s + v) * (uqVec s : ℝ → ℝ) v) =
        ∫ v in Ioi (0 : ℝ),
          (Real.airyAi (s + u) * (deriv Real.airyAi (s + v) * (qVec s : ℝ → ℝ) v) -
            deriv Real.airyAi (s + u) * (Real.airyAi (s + v) * (qVec s : ℝ → ℝ) v)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_uqVec s] with v hv
      rw [hv]
      have hcd := sub_mul_hankelSqKernel_airyAi (s + u) (s + v)
      rw [add_sub_add_left_eq_sub] at hcd
      linear_combination (qVec s : ℝ → ℝ) v * hcd
    rw [hcongr, integral_sub ((integral_deriv_airyAi_mul_qVec s).1.const_mul _)
      ((integral_airyAi_mul_qVec s).1.const_mul _), integral_const_mul, integral_const_mul,
      (integral_deriv_airyAi_mul_qVec s).2, (integral_airyAi_mul_qVec s).2]; ring
  have happ := congrArg (resOp s) hkey
  have hlhs : resOp s ((1 - airyKernelOp s) (uqVec s)) = uqVec s := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun T : HalfLineL2 →L[ℝ] HalfLineL2 ↦ T (uqVec s))
        (resOp_comp_one_sub_airyKernelOp s)
  rw [hlhs, map_sub, map_add, map_smul, map_smul] at happ
  rw [happ]; abel
private lemma inner_k0Vec_uqVec (s : ℝ) :
    ⟪k0Vec s, uqVec s⟫_ℝ = deriv Real.airyAi s * twR s - Real.airyAi s * twV s := by
  rw [L2.inner_def]
  have hcongr : ∫ u in Ioi (0 : ℝ), ⟪(k0Vec s : ℝ → ℝ) u, (uqVec s : ℝ → ℝ) u⟫_ℝ =
      ∫ u in Ioi (0 : ℝ),
        (deriv Real.airyAi s * (Real.airyAi (s + u) * (qVec s : ℝ → ℝ) u) -
          Real.airyAi s * (deriv Real.airyAi (s + u) * (qVec s : ℝ → ℝ) u)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_k0Vec s, coeFn_uqVec s] with u hk huq
    rw [hk, huq, RCLike.inner_apply, conj_trivial]
    have hcd := sub_mul_hankelSqKernel_airyAi (s + u) s
    rw [add_sub_cancel_left] at hcd
    linear_combination (qVec s : ℝ → ℝ) u * hcd
  rw [hcongr, integral_sub ((integral_airyAi_mul_qVec s).1.const_mul _)
    ((integral_deriv_airyAi_mul_qVec s).1.const_mul _), integral_const_mul, integral_const_mul,
    (integral_airyAi_mul_qVec s).2, (integral_deriv_airyAi_mul_qVec s).2]
private lemma hasDerivAt_pVec (s : ℝ) :
    HasDerivAt pVec (uqVec s + (s - 2 * twV s) • qVec s + twR s • pVec s) s := by
  refine ((hasDerivAt_resOp s).clm_apply (hasDerivAt_bVec s)).congr_deriv ?_
  rw [neg_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    map_add, map_smul, resOp_maVec, real_inner_comm (bVec s) (qVec s), sub_smul, two_mul, add_smul]
  abel
private lemma hasDerivAt_twP (s : ℝ) :
    HasDerivAt twP ((s - 2 * twV s) * twQ s + twR s * twP s) s := by
  refine ((hasDerivAt_deriv_airyAi s).add
    ((hasDerivAt_k0Vec s).inner ℝ (hasDerivAt_pVec s))).congr_deriv ?_
  rw [inner_smul_left, conj_trivial, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_k0Vec_uqVec, ← twV_eq_inner_aVec_pVec, twQ_def]
  ring

/-- The Tracy–Widom resolvent function `twQ` is globally differentiable on `ℝ`. -/
theorem differentiable_twQ : Differentiable ℝ twQ := fun s ↦ (hasDerivAt_twQ s).differentiableAt
private lemma hasDerivAt_deriv_twQ (s : ℝ) :
    HasDerivAt (deriv twQ) (s * twQ s + 2 * twQ s ^ 3) s := by
  have hfn : deriv twQ = fun t ↦ twP t - twR t * twQ t := funext fun t ↦ (hasDerivAt_twQ t).deriv
  rw [hfn]
  refine ((hasDerivAt_twP s).sub ((hasDerivAt_twR_two s).mul (hasDerivAt_twQ s))).congr_deriv ?_
  linear_combination (-twQ s) * two_mul_twV_sub_twR_sq s

/-- The derivative `deriv twQ` is globally differentiable on `ℝ`. -/
theorem differentiable_deriv_twQ : Differentiable ℝ (deriv twQ) :=
  fun s ↦ (hasDerivAt_deriv_twQ s).differentiableAt

/-- **Painlevé II ODE**: `twQ` satisfies $q''(s) = s q(s) + 2 q(s)^3$ everywhere on $\mathbb{R}$. -/
theorem deriv_deriv_twQ (s : ℝ) : deriv (deriv twQ) s = s * twQ s + 2 * twQ s ^ 3 :=
  (hasDerivAt_deriv_twQ s).deriv

end PainleveII

/-! ### 5. Right-tail Airy asymptotics and Tracy–Widom Painlevé II CDF identity -/

section TailAndCdf

private lemma airyAi_shift_le_mul_exp_neg {s u : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) :
    Real.airyAi (s + u) ≤ Real.airyAi s * Real.exp (-u) := by
  have hanti : ∀ (f f' : ℝ → ℝ), (∀ t, HasDerivAt f (f' t) t) → (∀ t > 1, f' t ≤ 0) →
      AntitoneOn f (Ici 1) := fun f f' hd hle ↦ antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hle t ht
  have hEa : AntitoneOn (fun t ↦ deriv Real.airyAi t ^ 2 - Real.airyAi t ^ 2) (Ici 1) :=
    hanti _ (fun t ↦ 2 * deriv Real.airyAi t * (t * Real.airyAi t - Real.airyAi t)) (fun t ↦
      (((hasDerivAt_pow 2 (deriv Real.airyAi t)).comp t (hasDerivAt_deriv_airyAi t)).sub
        ((hasDerivAt_pow 2 (Real.airyAi t)).comp t
          (Real.differentiable_airyAi t).hasDerivAt)).congr_deriv (by ring)) fun t ht ↦ by
      have hpos := airyAi_pos_of_nonneg (by linarith : 0 ≤ t)
      have hneg := deriv_airyAi_neg_of_nonneg (by linarith : 0 ≤ t)
      have hsub : 0 ≤ t * Real.airyAi t - Real.airyAi t := by nlinarith
      nlinarith
  have hlim_dAi : Tendsto (deriv Real.airyAi) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := exists_deriv_airyAi_exp_bound 1 0 zero_lt_one
    refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simpa [Real.norm_eq_abs] using hC x hx
  have hEl : Tendsto (fun t ↦ deriv Real.airyAi t ^ 2 - Real.airyAi t ^ 2) atTop (𝓝 0) := by
    simpa using (hlim_dAi.pow 2).sub (tendsto_airyAi_atTop.pow 2)
  have hga : AntitoneOn (fun x ↦ Real.exp x * Real.airyAi x) (Ici 1) :=
    hanti _ (fun t ↦ Real.exp t * (Real.airyAi t + deriv Real.airyAi t)) (fun t ↦
      ((Real.hasDerivAt_exp t).mul (Real.differentiable_airyAi t).hasDerivAt).congr_deriv (by ring))
      fun t ht ↦ by
        have hEt : 0 ≤ deriv Real.airyAi t ^ 2 - Real.airyAi t ^ 2 := by
          by_contra hlt; push Not at hlt
          obtain ⟨y, hy1, hy2⟩ :=
            ((hEl.eventually (Ioi_mem_nhds hlt)).and (eventually_ge_atTop t)).exists
          exact not_lt_of_ge (hEa ht.le (ht.le.trans hy2) hy2) hy1
        have hpos := airyAi_pos_of_nonneg (by linarith : 0 ≤ t)
        have hneg := deriv_airyAi_neg_of_nonneg (by linarith : 0 ≤ t)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg t) (by nlinarith)
  calc Real.airyAi (s + u)
      = Real.exp (-s - u) * (Real.exp (s + u) * Real.airyAi (s + u)) := by
        rw [← mul_assoc, ← Real.exp_add, show -s - u + (s + u) = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-s - u) * (Real.exp s * Real.airyAi s) :=
        mul_le_mul_of_nonneg_left (hga hs (show 1 ≤ s + u by linarith) (by linarith))
          (Real.exp_pos _).le
    _ = Real.airyAi s * Real.exp (-u) := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
private lemma norm_aVec_le_airyAi {s : ℝ} (hs : 1 ≤ s) : ‖aVec s‖ ≤ Real.airyAi s := by
  refine l2_norm_le_of_ae_exp_bound (airyAi_pos_of_nonneg (by linarith)).le ?_
  filter_upwards [coeFn_aVec s, ae_restrict_mem measurableSet_Ioi] with u hu (hu0 : 0 < u)
  rw [hu, abs_of_pos (airyAi_pos_of_nonneg (by linarith))]
  exact airyAi_shift_le_mul_exp_neg hs hu0.le
private lemma norm_airyHankelOp_le_airyAi {s : ℝ} (hs : 1 ≤ s) :
    ‖airyHankelOp s‖ ≤ Real.airyAi s := by
  refine ContinuousLinearMap.opNorm_le_bound _ (airyAi_pos_of_nonneg (by linarith)).le fun f ↦
    l2_norm_le_of_ae_exp_bound (mul_nonneg (airyAi_pos_of_nonneg (by linarith)).le (norm_nonneg f))
      ?_
  filter_upwards [coeFn_airyHankelOp_eq_inner s f, ae_restrict_mem measurableSet_Ioi]
    with u hu (hu0 : 0 < u)
  rw [hu]
  calc |⟪aVec (s + u), f⟫_ℝ| ≤ ‖aVec (s + u)‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.airyAi (s + u) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (norm_aVec_le_airyAi (by linarith)) (norm_nonneg f)
    _ ≤ (Real.airyAi s * Real.exp (-u)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (airyAi_shift_le_mul_exp_neg hs hu0.le) (norm_nonneg f)
    _ = Real.airyAi s * ‖f‖ * Real.exp (-u) := by ring
private lemma eventually_norm_resOp_le_two : ∀ᶠ s : ℝ in atTop, ‖resOp s‖ ≤ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_airyAi_atTop.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs hAi
  have hK_le : ‖airyKernelOp s‖ ≤ 1 / 2 := by
    rw [airyKernelOp_eq_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hA := (norm_airyHankelOp_le_airyAi hs).trans hAi.le
    nlinarith [norm_nonneg (airyHankelOp s)]
  refine ContinuousLinearMap.opNorm_le_bound (resOp s) (by norm_num) fun f ↦ ?_
  have h1 : ‖resOp s f‖ - ‖airyKernelOp s (resOp s f)‖ ≤ ‖f‖ := by
    have hsub := congrArg (fun T : HalfLineL2 →L[ℝ] HalfLineL2 ↦ T f)
      (one_sub_airyKernelOp_comp_resOp s)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] at hsub
    simpa only [hsub] using norm_sub_norm_le (resOp s f) (airyKernelOp s (resOp s f))
  have h2 : ‖airyKernelOp s (resOp s f)‖ ≤ (1 / 2) * ‖resOp s f‖ :=
    ((airyKernelOp s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
  linarith

/-- Right-tail Airy asymptotic: `twQ s / Real.airyAi s → 1` as `s → +∞`. -/
theorem tendsto_twQ_div_airyAi_atTop :
    Tendsto (fun s : ℝ ↦ twQ s / Real.airyAi s) atTop (𝓝 1) := by
  have hsub : Tendsto (fun s : ℝ ↦ twQ s / Real.airyAi s - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_airyAi_atTop.pow 2).const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_norm_resOp_le_two] with s hs hR
    have hAi_pos := airyAi_pos_of_nonneg (by linarith : 0 ≤ s)
    have hdiv : twQ s / Real.airyAi s - 1 = ⟪k0Vec s, qVec s⟫_ℝ / Real.airyAi s := by
      rw [twQ_def, add_div, div_self hAi_pos.ne', add_sub_cancel_left]
    rw [hdiv, Real.norm_eq_abs, abs_div, abs_of_pos hAi_pos]
    have hk0 : ‖k0Vec s‖ ≤ Real.airyAi s ^ 2 :=
      calc ‖airyHankelOp s (aVec s)‖ ≤ ‖airyHankelOp s‖ * ‖aVec s‖ := (airyHankelOp s).le_opNorm _
        _ ≤ Real.airyAi s * Real.airyAi s := mul_le_mul (norm_airyHankelOp_le_airyAi hs)
            (norm_aVec_le_airyAi hs) (norm_nonneg _) hAi_pos.le
        _ = Real.airyAi s ^ 2 := by ring
    have hq : ‖qVec s‖ ≤ 2 * Real.airyAi s :=
      ((resOp s).le_opNorm _).trans
        (mul_le_mul hR (norm_aVec_le_airyAi hs) (norm_nonneg _) (by norm_num))
    calc |⟪k0Vec s, qVec s⟫_ℝ| / Real.airyAi s
        ≤ (Real.airyAi s ^ 2 * (2 * Real.airyAi s)) / Real.airyAi s :=
          div_le_div_of_nonneg_right
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul hk0 hq (norm_nonneg _) (sq_nonneg _))) hAi_pos.le
      _ = 2 * Real.airyAi s ^ 2 := by field_simp [hAi_pos.ne']
  simpa using hsub.add_const 1
private lemma integrableOn_mul_twQ_sq (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (1 + |x|) * twQ x ^ 2) (Ioi a) := by
  have hcont : Continuous fun x : ℝ ↦ (1 + |x|) * twQ x ^ 2 := by
    have := differentiable_twQ.continuous; fun_prop
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_twQ_div_airyAi_atTop.eventually
    (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    (tendsto_twQ_div_airyAi_atTop.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  let X : ℝ := max (max a 1) M
  obtain ⟨C, hC, hAi⟩ := exists_airyAi_exp_bound 1 X zero_lt_one
  have htail : IntegrableOn (fun x : ℝ ↦ (1 + |x|) * twQ x ^ 2) (Ioi X) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (8 * C ^ 2) * Real.exp (-x)) (Ioi X) :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) X).congr_fun
        (fun x _ ↦ by ring_nf) measurableSet_Ioi).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : X < x)
    have hxM : M ≤ x := (le_max_right _ _).trans hx.le
    have hx1 : 1 ≤ x := ((le_max_right a 1).trans (le_max_left _ _)).trans hx.le
    have hAi_pos := airyAi_pos_of_nonneg (by linarith : 0 ≤ x)
    have hqt : |twQ x| ≤ 2 * Real.airyAi x := by
      have ⟨h1, h2⟩ := hM x hxM
      rw [div_lt_iff₀ hAi_pos] at h1; rw [lt_div_iff₀ hAi_pos] at h2
      rw [abs_of_pos (by linarith)]; linarith
    have hsq : twQ x ^ 2 ≤ 4 * C ^ 2 * Real.exp (-2 * x) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hqt.trans (mul_le_mul_of_nonneg_left
        (by simpa [abs_of_pos hAi_pos] using hAi x hx.le) (by norm_num))) 2).trans_eq ?_
      rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
        show -x + -x = -2 * x by ring]; ring
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (show 1 + |x| ≤ 2 * Real.exp x by
      rw [abs_of_pos (by linarith)]; linarith [Real.add_one_le_exp x, Real.exp_pos x])
      hsq (sq_nonneg _) (by positivity)).trans_eq ?_
    have he : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination 8 * C ^ 2 * he
  rw [(Ioc_union_Ioi_eq_Ioi ((le_max_left a 1).trans (le_max_left _ _))).symm]
  exact hcont.integrableOn_Ioc.union htail
private lemma integrableOn_twQ_sq (a : ℝ) : IntegrableOn (fun x : ℝ ↦ twQ x ^ 2) (Ioi a) :=
  (integrableOn_mul_twQ_sq a).mono' (differentiable_twQ.continuous.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [abs_nonneg x, sq_nonneg (twQ x)])
private lemma integrableOn_id_mul_twQ_sq (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * twQ x ^ 2) (Ioi a) :=
  (integrableOn_mul_twQ_sq a).mono'
    (continuous_id.mul (differentiable_twQ.continuous.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (twQ x))]
      nlinarith [sq_nonneg (twQ x)])
private lemma hasDerivAt_setIntegral_Ioi_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ a : ℝ, IntegrableOn f (Ioi a)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in Ioi s, f x) (-f t) t := by
  have h1 : ∀ s : ℝ, ∫ x in Ioi s, f x = (∫ x in Ioi t, f x) - ∫ x in t..s, f x := fun s ↦ by
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' (hint s) (hint t)
    rw [intervalIntegral.integral_symm] at hsub; linarith
  rw [funext h1]
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  exact ((hasDerivAt_const t (∫ x in Ioi t, f x)).sub hd).congr_deriv (by ring)

/-- **Tracy–Widom Painlevé II representation theorem**:
$\exp\bigl(-\int_s^\infty (x - s) q(x)^2\,dx\bigr) = F_2(s)$ for every $s \in \mathbb{R}$. -/
theorem tracyWidomPainleveCdf_twQ_eq (s : ℝ) :
    tracyWidomPainleveCdf twQ s = tracyWidomGUECdf s := by
  have htwR_lim : Tendsto twR atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_airyAi_atTop.pow 2).const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_norm_resOp_le_two] with x hx hR
    rw [Real.norm_eq_abs]
    calc |⟪aVec x, resOp x (aVec x)⟫_ℝ| ≤ ‖aVec x‖ * ‖resOp x (aVec x)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖aVec x‖ * (‖resOp x‖ * ‖aVec x‖) :=
          mul_le_mul_of_nonneg_left ((resOp x).le_opNorm _) (norm_nonneg _)
      _ ≤ Real.airyAi x * (2 * Real.airyAi x) := mul_le_mul (norm_aVec_le_airyAi hx)
          (mul_le_mul hR (norm_aVec_le_airyAi hx) (norm_nonneg _) (by norm_num))
          (by positivity) (airyAi_pos_of_nonneg (by linarith)).le
      _ = 2 * Real.airyAi x ^ 2 := by ring
  have htwR_eq : ∀ t : ℝ, twR t = ∫ x in Ioi t, twQ x ^ 2 := fun t ↦ by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (m := 0)
      (fun x _ ↦ hasDerivAt_twR_two x) (integrableOn_twQ_sq t).neg htwR_lim
    rw [integral_neg, zero_sub] at h; linarith
  let G : ℝ → ℝ := fun t ↦ Real.log (tracyWidomGUECdf t) + ∫ x in Ioi t, (x - t) * twQ x ^ 2
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := fun t ↦ by
    have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (tracyWidomGUECdf r)) (twR t) t := by
      rw [show (fun r : ℝ ↦ Real.log (tracyWidomGUECdf r)) = fun r ↦
          Real.log (fredholmDet (volume.restrict (Ioi r)) (hankelSqKernel Real.airyAi)) from
        funext fun r ↦ by rw [fredholmDet_airyHankelSqKernel_eq_tracyWidomGUECdf]]
      exact hasDerivAt_log_fredholmDet_hankelSqKernel Real.airyAi Real.continuous_airyAi
        airyAi_hasExpDecayOnIci t (norm_airyKernelOp_lt_one t)
    have hI : HasDerivAt (fun r : ℝ ↦ ∫ x in Ioi r, (x - r) * twQ x ^ 2) (-twR t) t := by
      rw [show (fun r : ℝ ↦ ∫ x in Ioi r, (x - r) * twQ x ^ 2) = fun r ↦
          (∫ x in Ioi r, x * twQ x ^ 2) - r * ∫ x in Ioi r, twQ x ^ 2 from funext fun r ↦ by
        rw [← integral_const_mul, ← integral_sub (integrableOn_id_mul_twQ_sq r)
          ((integrableOn_twQ_sq r).const_mul r)]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring]
      refine ((hasDerivAt_setIntegral_Ioi_of_continuous (f := fun x ↦ x * twQ x ^ 2)
        (continuous_id.mul (differentiable_twQ.continuous.pow 2)) integrableOn_id_mul_twQ_sq t).sub
        ((hasDerivAt_id t).mul (hasDerivAt_setIntegral_Ioi_of_continuous (f := fun x ↦ twQ x ^ 2)
          (differentiable_twQ.continuous.pow 2) integrableOn_twQ_sq t))).congr_deriv ?_
      rw [htwR_eq t]; dsimp only [id_eq]; ring
    exact (hlog.add hI).congr_deriv (add_neg_cancel _)
  have hG_const : ∀ t : ℝ, G t = G s := fun t ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hG_deriv r).differentiableAt)
      (fun r ↦ (hG_deriv r).deriv) t s
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlog_lim : Tendsto (fun t : ℝ ↦ Real.log (tracyWidomGUECdf t)) atTop (𝓝 0) := by
      have hF_lim : Tendsto tracyWidomGUECdf atTop (𝓝 1) := by
        simpa only [fredholmDet_airyHankelSqKernel_eq_tracyWidomGUECdf] using
          tendsto_fredholmDet_hankelSqKernel_atTop Real.airyAi Real.continuous_airyAi
            airyAi_hasExpDecayOnIci
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hF_lim
    have hint_lim : Tendsto (fun t : ℝ ↦ ∫ x in Ioi t, (x - t) * twQ x ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ ∫ x in Ioi t, (1 + |x|) * twQ x ^ 2) atTop (𝓝 0) := by
        have h : Tendsto (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, (1 + |x|) * twQ x ^ 2) atTop
            (𝓝 (∫ x in Ioi (0 : ℝ), (1 + |x|) * twQ x ^ 2)) :=
          intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) (integrableOn_mul_twQ_sq 0)
            tendsto_id
        have hsub : Tendsto (fun t : ℝ ↦ (∫ x in Ioi (0 : ℝ), (1 + |x|) * twQ x ^ 2) -
            ∫ x in (0 : ℝ)..t, (1 + |x|) * twQ x ^ 2) atTop (𝓝 0) := by
          have h1 := (tendsto_const_nhds (x := ∫ x in Ioi (0 : ℝ), (1 + |x|) * twQ x ^ 2)).sub h
          rwa [sub_self] at h1
        refine hsub.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_)
        have hi := intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_mul_twQ_sq t)
          (integrableOn_mul_twQ_sq 0)
        rw [intervalIntegral.integral_symm] at hi; linarith
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x (hx : t < x) ↦
        mul_nonneg (by linarith) (sq_nonneg _))]
      refine setIntegral_mono_on
        (((integrableOn_id_mul_twQ_sq t).sub ((integrableOn_twQ_sq t).const_mul t)).congr_fun
          (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi)
        (integrableOn_mul_twQ_sq t) measurableSet_Ioi fun x (hx : t < x) ↦ ?_
      rw [abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    simpa using hlog_lim.add hint_lim
  have hGs : G s = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hG_const t).symm) hG_lim
  have hpos : 0 < tracyWidomGUECdf s := by
    rw [← fredholmDet_airyHankelSqKernel_eq_tracyWidomGUECdf]
    exact fredholmDet_hankelSqKernel_pos Real.airyAi Real.continuous_airyAi
      airyAi_hasExpDecayOnIci s (norm_airyKernelOp_lt_one s)
  rw [tracyWidomPainleveCdf_def, show -∫ x in Ioi s, (x - s) * twQ x ^ 2 =
      Real.log (tracyWidomGUECdf s) by linarith [hGs], Real.exp_log hpos]

end TailAndCdf

end ProbabilityTheory
