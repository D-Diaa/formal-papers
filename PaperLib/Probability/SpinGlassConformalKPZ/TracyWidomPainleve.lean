module

public import PaperLib.Probability.SpinGlassConformalKPZ.AiryOperator
public import PaperLib.Probability.SpinGlassConformalKPZ.AiryWavePacket
public import PaperLib.Probability.SpinGlassConformalKPZ.HastingsMcLeod

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hastings–McLeod Painlevé II Representation of the Tracy–Widom GUE Distribution

Assembles the pure-proof under standard Lean axioms that the operator-theoretic Painlevé II
solution `twQ` constructed in
`AiryOperator` is a two-sided Hastings–McLeod solution (`IsTwoSidedHastingsMcLeodSolution twQ`)
satisfying `tracyWidomPainleveCdf twQ s = tracyWidomGUECdf s` for all `s : ℝ`.

The proof feeds the orthonormal Airy wave packets of `AiryWavePacket` into the spectral upper
bound `fredholmDet_hankelSqKernel_le_prod_one_sub_inner` from `FredholmDet`, turning the
super-exponential left-tail decay of `tracyWidomGUECdf (-t)` into the energy lower bound
`c₀ * t^(3/2) * log t ≤ ∫_{x > -t} (x + t) * twQ x ^ 2` required by
`isTwoSidedHastingsMcLeodSolution_of_painleve_spectral` from `HastingsMcLeod`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ProbabilityTheory

private lemma setIntegral_Ioi_shift_of_support {f : ℝ → ℝ} {t : ℝ}
    (hsupp : Function.support f ⊆ Ioi (-t)) (g : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), g (-t + x) * f (-t + x) = ∫ y : ℝ, g y * f y := by
  have hshift : ∫ x in Ioi (0 : ℝ), g (-t + x) * f (-t + x) =
      ∫ y in Ioi (-t), g y * f y := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hcomp : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun x ↦ g (-t + x) * f (-t + x)) x) =
        fun x : ℝ ↦ (Ioi (-t)).indicator (fun y ↦ g y * f y) (-t + x) := by
      ext x; by_cases hx : 0 < x
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, show ¬ -t < -t + x by linarith]
    rw [hcomp, MeasureTheory.integral_add_left_eq_self]
  rw [hshift]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  have hf0 : f y = 0 := by
    by_contra hne
    exact hy (hsupp (Function.mem_support.mpr hne))
  simp [hf0]

private lemma memLp_shift_compactSupport {f : ℝ → ℝ} (hcont : Continuous f)
    (hcs : HasCompactSupport f) (t : ℝ) :
    MemLp (fun x : ℝ ↦ f (-t + x)) 2 halfLineMeasure := by
  have hg_cont : Continuous fun x : ℝ ↦ f (-t + x) :=
    hcont.comp (continuous_const.add continuous_id)
  have hg_cs : HasCompactSupport fun x : ℝ ↦ f (-t + x) :=
    hcs.comp_homeomorph (Homeomorph.addLeft (-t))
  exact (hg_cont.memLp_of_hasCompactSupport (μ := volume) hg_cs).restrict _

/-- **Two-sided Hastings–McLeod Painlevé II solution for `twQ`**: the Airy-resolvent function
`twQ` satisfies `IsTwoSidedHastingsMcLeodSolution twQ` under standard Lean axioms. -/
theorem isTwoSidedHastingsMcLeodSolution_twQ : IsTwoSidedHastingsMcLeodSolution twQ := by
  refine isTwoSidedHastingsMcLeodSolution_of_painleve_spectral differentiable_twQ
    differentiable_deriv_twQ deriv_deriv_twQ tendsto_twQ_div_airyAi_atTop ?_
  obtain ⟨c₀, hc₀, T₀, hT₀, hwp⟩ := exists_orthonormal_airy_wave_packets
  refine ⟨c₀, hc₀, T₀, hT₀, fun t ht ↦ ?_⟩
  obtain ⟨m, f, hf_reg, hf_orth, _, hf_prod⟩ := hwp t ht
  have hg_mem : ∀ i : Fin m, MemLp (fun x : ℝ ↦ f i (-t + x)) 2 halfLineMeasure := fun i ↦
    memLp_shift_compactSupport (hf_reg i).1.continuous (hf_reg i).2.1 t
  let v : Fin m → HalfLineL2 := fun i ↦ (hg_mem i).toLp (fun x : ℝ ↦ f i (-t + x))
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hcongr : ∫ x : ℝ, inner ℝ (v i x) (v j x) ∂halfLineMeasure =
        ∫ x in Ioi (0 : ℝ), f i (-t + x) * f j (-t + x) := by
      refine integral_congr_ae ?_
      filter_upwards [(hg_mem i).coeFn_toLp, (hg_mem j).coeFn_toLp] with x hi hj
      rw [hi, hj, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    rw [hcongr, setIntegral_Ioi_shift_of_support (hf_reg j).2.2 (f i), hf_orth i j]
  have hinner_eq : ∀ i : Fin m,
      @inner ℝ HalfLineL2 _ (v i) (airyKernelOp (-t) (v i)) =
        ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2 := by
    intro i
    rw [airyKernelOp_eq_comp, ContinuousLinearMap.comp_apply, airyHankelOp_def]
    have hsa := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci (-t))
    rw [← ContinuousLinearMap.adjoint_inner_left, hsa, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hankelOp Real.airyAi Real.continuous_airyAi airyAi_hasExpDecayOnIci (-t)
      (v i)] with u hu
    rw [hu, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, ← sq]
    congr 1
    have hstep : ∫ x in Ioi (0 : ℝ), Real.airyAi (-t + u + x) * v i x =
        ∫ x in Ioi (0 : ℝ), Real.airyAi (u + (-t + x)) * f i (-t + x) := by
      refine integral_congr_ae ?_
      filter_upwards [(hg_mem i).coeFn_toLp] with x hx
      rw [hx]; ring_nf
    rw [hstep, setIntegral_Ioi_shift_of_support (hf_reg i).2.2 (fun y ↦ Real.airyAi (u + y))]
  have hdet_le : tracyWidomGUECdf (-t) ≤ Real.exp (-(c₀ * t ^ ((3 : ℝ) / 2) * Real.log t)) := by
    rw [← fredholmDet_airyHankelSqKernel_eq_tracyWidomGUECdf (-t)]
    have hspec := fredholmDet_hankelSqKernel_le_prod_one_sub_inner Real.airyAi
      Real.continuous_airyAi airyAi_hasExpDecayOnIci (-t) (norm_airyKernelOp_lt_one (-t)) v horth
    calc fredholmDet (volume.restrict (Ioi (-t))) (hankelSqKernel Real.airyAi)
        ≤ ∏ i : Fin m, (1 - @inner ℝ HalfLineL2 _ (v i) (airyKernelOp (-t) (v i))) := by
          simpa only [airyKernelOp_def] using hspec
      _ = ∏ i : Fin m,
            (1 - ∫ u in Ioi (0 : ℝ), (∫ y : ℝ, Real.airyAi (u + y) * f i y) ^ 2) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [hinner_eq i]
      _ ≤ Real.exp (-(c₀ * t ^ ((3 : ℝ) / 2) * Real.log t)) := hf_prod
  rw [← tracyWidomPainleveCdf_twQ_eq (-t), tracyWidomPainleveCdf_def, Real.exp_le_exp] at hdet_le
  have heq : (∫ x in Ioi (-t), (x + t) * twQ x ^ 2) = ∫ x in Ioi (-t), (x - -t) * twQ x ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; ring
  linarith

end ProbabilityTheory
