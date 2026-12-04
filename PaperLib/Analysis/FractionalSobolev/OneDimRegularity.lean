module

public import PaperLib.Analysis.FractionalSobolev.ContinuousEmbedding

import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# One-Dimensional Fractional Sobolev Regularity, Differentiation, and Algebra Closure

This module develops the one-dimensional `C¹` Sobolev embedding, bounded spatial derivative
operator `derivCLM : RealFracSobolev ℝ s →L[ℝ] RealFracSobolev ℝ (s - 1)` for `1 ≤ s`,
time-differentiation exchange along Sobolev paths, `±∞` decay and `L²` integrability of `C¹`
functions in `H^s(ℝ)` (`3 / 2 < s`), pointwise algebra and positive-power closure above the
critical exponent `s = 1 / 2`, and the smooth positive inverse Japanese bracket witness
`x ↦ (1 + x²)^{-1/2}` lying in `H^s(ℝ)` for all `s : ℝ` while failing `L¹(ℝ)` integrability.

## Main declarations

* `FractionalSobolev.finrank_real_lt_two_mul`,
  `FractionalSobolev.contDiff_one_toZeroAtInfty`,
  `FractionalSobolev.deriv_mem_realSobolevFunctions`, `FractionalSobolev.derivCLM`,
  `FractionalSobolev.toTemperedDistribution_derivCLM`, `FractionalSobolev.inclusion_derivCLM`,
  `FractionalSobolev.derivCLM_coe_ae_of_contDiff`,
  `FractionalSobolev.toZeroAtInfty_derivCLM_apply`, `FractionalSobolev.derivCLM_reflectCLM`,
  `FractionalSobolev.hasDerivWithinAt_toZeroAtInfty_eval`,
  `FractionalSobolev.hasDerivAt_toZeroAtInfty_eval`,
  `FractionalSobolev.continuousOn_uncurry_deriv_toZeroAtInfty`:
  one-dimensional `C¹` regularity for `3 / 2 < s`, bounded spatial differentiation `derivCLM` for
  `1 ≤ s`, reflection anti-commutation, time-derivative exchange, and joint spacetime continuity.
* `FractionalSobolev.tendsto_atTop_of_mem_realSobolevFunctions`,
  `FractionalSobolev.tendsto_atBot_of_mem_realSobolevFunctions`,
  `FractionalSobolev.contDiff_one_of_mem_realSobolevFunctions`,
  `FractionalSobolev.memLp_deriv_of_mem_realSobolevFunctions`,
  `FractionalSobolev.tendsto_deriv_atTop_of_mem_realSobolevFunctions`,
  `FractionalSobolev.tendsto_deriv_atBot_of_mem_realSobolevFunctions`,
  `FractionalSobolev.c1_decay_of_mem_realSobolevFunctions`:
  decay at `±∞` and `L²(ℝ)` integrability of continuous `H^s(ℝ)` functions and their derivatives.
* `FractionalSobolev.pow_mem_realSobolevFunctions`,
  `FractionalSobolev.mul_mem_realSobolevFunctions_of_half_lt`,
  `FractionalSobolev.pow_mem_realSobolevFunctions_of_half_lt`:
  pointwise product and positive integer power closure in `realSobolevFunctions` above the
  critical exponent.
* `FractionalSobolev.invJapaneseBracket_mem_realSobolevFunctions`,
  `FractionalSobolev.invJapaneseBracket`, `FractionalSobolev.invJapaneseBracket_def`,
  `FractionalSobolev.invJapaneseBracket_coe_ae`,
  `FractionalSobolev.toZeroAtInfty_invJapaneseBracket_apply`,
  `FractionalSobolev.invJapaneseBracket_pos_ae`, `FractionalSobolev.invJapaneseBracket_ne_zero`,
  `FractionalSobolev.not_integrable_one_add_sq_rpow_neg_half`,
  `FractionalSobolev.not_integrable_invJapaneseBracket`,
  `FractionalSobolev.eLpNorm_invJapaneseBracket_one_eq_top`:
  the smooth positive profile `x ↦ (1 + x²)^{-1/2}` lies in `H^s(ℝ)` for every `s : ℝ` while
  failing `L¹(ℝ)` integrability.
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Module Set TauCeti TemperedDistribution
  TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal LineDeriv Real SchwartzMap Topology ZeroAtInfty

section OneDimensionalC1AndDeriv

/-- On `ℝ`, `1 / 2 < s` implies `dim_ℝ ℝ < 2 s`, discharging the dimension hypothesis of
`toZeroAtInfty` and Sobolev algebra theorems. -/
theorem finrank_real_lt_two_mul {s : ℝ} (hs : 1 / 2 < s) :
    (finrank ℝ ℝ : ℝ) < 2 * s := by
  rw [Module.finrank_self]
  push_cast
  linarith

private theorem finrank_real_add_two_lt_two_mul {s : ℝ} (hs : 3 / 2 < s) :
    (finrank ℝ ℝ : ℝ) + 2 * (1 : ℕ) < 2 * s := by
  rw [Module.finrank_self]
  push_cast
  linarith

/-- For `3 / 2 < s`, the `C₀(ℝ, ℝ)` representative `toZeroAtInfty _ u` of any
`u : RealFracSobolev ℝ s` is continuously differentiable (`C¹`). -/
theorem contDiff_one_toZeroAtInfty {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev ℝ s) :
    ContDiff ℝ 1 (toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) u) := by
  set hs' := finrank_real_lt_two_mul (s := s) (by linarith)
  exact TemperedDistribution.contDiff_of_mem_realSobolevFunctions
    (finrank_real_add_two_lt_two_mul hs)
    (mem_realSobolevFunctions_of_ae_eq_coe (coe_ae_eq_toZeroAtInfty hs' u))
    (toZeroAtInfty hs' u).continuous

/-- For `1 ≤ s`, the classical derivative `deriv f` of any `C¹` function
`f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2` belongs to
`TemperedDistribution.realSobolevFunctions ℝ (s - 1) 2`. -/
theorem deriv_mem_realSobolevFunctions {s : ℝ} (hs : 1 ≤ s) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) :
    deriv f ∈ TemperedDistribution.realSobolevFunctions ℝ (s - 1) 2 := by
  have hmem' : f ∈ TemperedDistribution.realSobolevFunctions ℝ (s - 1 + 1) 2 := by
    rwa [sub_add_cancel]
  simpa only [fderiv_eq_smul_deriv, one_smul] using
    TemperedDistribution.fderiv_apply_mem_realSobolevFunctions ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (by linarith : 0 ≤ s - 1) hf hmem' (1 : ℝ)

private def realToDistrCLM : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] 𝓢'(ℝ, ℂ) :=
  ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ))

private theorem realToDistrCLM_injective : Function.Injective realToDistrCLM := by
  intro u v huv
  have h1 : Complex.ofRealCLM.compLp u = Complex.ofRealCLM.compLp v :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2))
      huv
  have hu : (Complex.ofRealCLM.compLp v : ℝ → ℂ) =ᵐ[volume] fun x ↦ Complex.ofRealCLM (u x) :=
    h1 ▸ Complex.ofRealCLM.coeFn_compLp u
  refine Lp.ext ?_
  filter_upwards [hu, Complex.ofRealCLM.coeFn_compLp v] with x hux hvx
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_re] using
    congrArg Complex.re (hux.symm.trans hvx)

private theorem exists_deriv_realFracSobolev {s : ℝ} (hs : 1 ≤ s) (u : RealFracSobolev ℝ s) :
    ∃ v : RealFracSobolev ℝ (s - 1),
      realToDistrCLM v.toLp = ∂_{(1 : ℝ)} (realToDistrCLM u.toLp) := by
  have hd : TemperedDistribution.MemSobolev (s - 1) 2
      (∂_{(1 : ℝ)} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) :=
    u.mem_sobolev.lineDerivOp
  obtain ⟨u', hu'⟩ :=
    Lp.exists_lineDerivOp_toTemperedDistribution_ofReal_eq_of_memSobolev_zero u.toLp (1 : ℝ)
      (hd.mono (by linarith))
  exact ⟨⟨u', hu' ▸ hd⟩, hu'.symm⟩

private theorem eq_of_realToDistrCLM_eq {r : ℝ} {v w : RealFracSobolev ℝ r}
    (h : realToDistrCLM v.toLp = realToDistrCLM w.toLp) : v = w :=
  toLp_injective (realToDistrCLM_injective h)

private def derivLinear {s : ℝ} (hs : 1 ≤ s) :
    RealFracSobolev ℝ s →ₗ[ℝ] RealFracSobolev ℝ (s - 1) where
  toFun u := (exists_deriv_realFracSobolev hs u).choose
  map_add' u v := eq_of_realToDistrCLM_eq <| by
    rw [(exists_deriv_realFracSobolev hs (u + v)).choose_spec, toLp_add, map_add,
      LineDeriv.lineDerivOp_add, toLp_add, map_add,
      (exists_deriv_realFracSobolev hs u).choose_spec,
      (exists_deriv_realFracSobolev hs v).choose_spec]
  map_smul' c u := eq_of_realToDistrCLM_eq <| by
    rw [(exists_deriv_realFracSobolev hs (c • u)).choose_spec, toLp_smul, map_smul,
      LineDeriv.lineDerivOp_smul, RingHom.id_apply, toLp_smul, map_smul,
      (exists_deriv_realFracSobolev hs u).choose_spec]

private theorem realToDistrCLM_derivLinear {s : ℝ} (hs : 1 ≤ s) (u : RealFracSobolev ℝ s) :
    realToDistrCLM (derivLinear hs u).toLp = ∂_{(1 : ℝ)} (realToDistrCLM u.toLp) :=
  (exists_deriv_realFracSobolev hs u).choose_spec

private theorem derivLinear_closedGraph {s : ℝ} (hs : 1 ≤ s) (u : ℕ → RealFracSobolev ℝ s)
    (w : RealFracSobolev ℝ s) (d : RealFracSobolev ℝ (s - 1))
    (hu : Tendsto u atTop (𝓝 w)) (hd : Tendsto (derivLinear hs ∘ u) atTop (𝓝 d)) :
    d = derivLinear hs w := by
  let Ts : RealFracSobolev ℝ s →L[ℝ] 𝓢'(ℝ, ℂ) := realToDistrCLM.comp toLpCLM
  let Td : RealFracSobolev ℝ (s - 1) →L[ℝ] 𝓢'(ℝ, ℂ) := realToDistrCLM.comp toLpCLM
  have hlim1 : Tendsto (fun n ↦ Td (derivLinear hs (u n))) atTop (𝓝 (Td d)) :=
    (Td.continuous.tendsto d).comp hd
  have hlim2 :
      Tendsto (fun n ↦ Td (derivLinear hs (u n))) atTop (𝓝 (∂_{(1 : ℝ)} (Ts w))) := by
    have heq : (fun n ↦ Td (derivLinear hs (u n))) = fun n ↦ ∂_{(1 : ℝ)} (Ts (u n)) := by
      funext n
      simpa only [Td, Ts, ContinuousLinearMap.comp_apply, toLpCLM_apply] using
        realToDistrCLM_derivLinear hs (u n)
    rw [heq]
    exact ((LineDeriv.continuous_lineDerivOp (1 : ℝ)).tendsto (Ts w)).comp
      ((Ts.continuous.tendsto w).comp hu)
  have heq_lim := tendsto_nhds_unique hlim1 hlim2
  simp only [Td, Ts, ContinuousLinearMap.comp_apply, toLpCLM_apply] at heq_lim
  exact eq_of_realToDistrCLM_eq (heq_lim.trans (realToDistrCLM_derivLinear hs w).symm)

/-- Bounded spatial differentiation operator
`RealFracSobolev ℝ s →L[ℝ] RealFracSobolev ℝ (s - 1)` for `1 ≤ s`, characterized by
distributional differentiation in direction `1 : ℝ`. -/
def derivCLM {s : ℝ} (hs : 1 ≤ s) : RealFracSobolev ℝ s →L[ℝ] RealFracSobolev ℝ (s - 1) :=
  .ofSeqClosedGraph (g := derivLinear hs) (derivLinear_closedGraph hs)

/-- Distributional characterization of `derivCLM`: the complexified tempered distribution of
`(derivCLM hs u).toLp` equals `∂_{1}` applied to that of `u.toLp`. -/
theorem toTemperedDistribution_derivCLM {s : ℝ} (hs : 1 ≤ s) (u : RealFracSobolev ℝ s) :
    Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (derivCLM hs u).toLp) =
      ∂_{(1 : ℝ)} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) :=
  realToDistrCLM_derivLinear hs u

@[simp, grind =]
theorem inclusion_derivCLM {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (u : RealFracSobolev ℝ s) :
    inclusion (sub_le_sub_right hrs 1) (derivCLM (hr.trans hrs) u) =
      derivCLM hr (inclusion hrs u) :=
  eq_of_realToDistrCLM_eq <| by
    change Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
      (inclusion (sub_le_sub_right hrs 1) (derivCLM (hr.trans hrs) u)).toLp) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (derivCLM hr (inclusion hrs u)).toLp)
    rw [toLp_inclusion, toTemperedDistribution_derivCLM, toTemperedDistribution_derivCLM,
      toLp_inclusion]

/-- If `u : RealFracSobolev ℝ s` (`1 ≤ s`) agrees almost everywhere with a `C¹` function `f`,
then `derivCLM hs u` agrees almost everywhere with the classical derivative `deriv f`. -/
theorem derivCLM_coe_ae_of_contDiff {s : ℝ} (hs : 1 ≤ s) {u : RealFracSobolev ℝ s} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hae : (u : ℝ → ℝ) =ᵐ[volume] f) :
    (derivCLM hs u : ℝ → ℝ) =ᵐ[volume] deriv f := by
  have hline : HasWeakLineDerivOn volume ⊤ f (derivCLM hs u).toLp (1 : ℝ) :=
    ((hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
      u.toLp (derivCLM hs u).toLp (1 : ℝ)).mpr
        (toTemperedDistribution_derivCLM hs u).symm).congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hae)
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable one_ne_zero x
  have hl_eq : ∀ x, lineDeriv ℝ f x (1 : ℝ) = deriv f x := fun x ↦ by
    rw [(hdiff x).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv, one_smul]
  have hint : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ f x (1 : ℝ)) (⊤ : Opens ℝ) volume := by
    simpa only [hl_eq] using
      (hf.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _
  have hae' := hline.ae_eq_lineDeriv hint fun x _ ↦ (hdiff x).lineDifferentiableAt
  simpa only [Opens.coe_top, Measure.restrict_univ, hl_eq] using hae'

/-- For `3 / 2 < s`, the `C₀(ℝ, ℝ)` representative of `derivCLM _ u` coincides everywhere with
the classical derivative of `toZeroAtInfty _ u`. -/
@[simp, grind =]
theorem toZeroAtInfty_derivCLM_apply {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev ℝ s)
    (x : ℝ) :
    toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (derivCLM (by linarith) u) x =
      deriv (toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) u) x := by
  have hc1 := contDiff_one_toZeroAtInfty hs u
  exact toZeroAtInfty_apply_eq_of_continuous (finrank_real_lt_two_mul (by linarith))
    (hc1.continuous_deriv le_rfl)
    (derivCLM_coe_ae_of_contDiff (by linarith) hc1
      (coe_ae_eq_toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) u)) x

/-- Spatial reflection anti-commutes with `derivCLM` for `3 / 2 < s`. -/
theorem derivCLM_reflectCLM {s : ℝ} (hs : 3 / 2 < s) (u : RealFracSobolev ℝ s) :
    derivCLM (by linarith) (reflectCLM s u) =
      -reflectCLM (s - 1) (derivCLM (by linarith) u) := by
  set hs0 := finrank_real_lt_two_mul (s := s - 1) (by linarith)
  set hs1 := finrank_real_lt_two_mul (s := s) (by linarith)
  refine toZeroAtInfty_injective hs0 (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  have hfun :
      (toZeroAtInfty hs1 (reflectCLM s u) : ℝ → ℝ) = fun y ↦ toZeroAtInfty hs1 u (-y) :=
    funext (toZeroAtInfty_reflectCLM_apply hs1 u)
  rw [toZeroAtInfty_derivCLM_apply hs, hfun, deriv_comp_neg, map_neg]
  have hneg : (-toZeroAtInfty hs0 (reflectCLM (s - 1) (derivCLM (by linarith) u))) x =
      -(toZeroAtInfty hs0 (reflectCLM (s - 1) (derivCLM (by linarith) u)) x) := rfl
  rw [hneg, toZeroAtInfty_reflectCLM_apply hs0, toZeroAtInfty_derivCLM_apply hs]

/-- For `3 / 2 < s`, differentiating `τ ↦ U τ` within `I` at `t` in the `H^{s-1}(ℝ)` topology
implies pointwise differentiation of `τ ↦ toZeroAtInfty _ (U τ) x` at every `x : ℝ`. -/
theorem hasDerivWithinAt_toZeroAtInfty_eval {s : ℝ} (hs : 3 / 2 < s)
    {U : ℝ → RealFracSobolev ℝ s} {v : RealFracSobolev ℝ (s - 1)} {I : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ)) v I t)
    (x : ℝ) :
    HasDerivWithinAt
      (fun τ ↦ toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U τ) x)
      (toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) v x) I t := by
  set hs1 := finrank_real_lt_two_mul (s := s - 1) (by linarith)
  have hd := (evalCLM hs1 x).hasFDerivAt.comp_hasDerivWithinAt t hU
  simpa only [Function.comp_def, evalCLM_apply, toZeroAtInfty_inclusion] using hd

/-- For `3 / 2 < s`, differentiating `τ ↦ U τ` at `t` in the `H^{s-1}(ℝ)` topology implies
pointwise differentiation of `τ ↦ toZeroAtInfty _ (U τ) x` at every `x : ℝ`. -/
theorem hasDerivAt_toZeroAtInfty_eval {s : ℝ} (hs : 3 / 2 < s)
    {U : ℝ → RealFracSobolev ℝ s} {v : RealFracSobolev ℝ (s - 1)} {t : ℝ}
    (hU : HasDerivAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ)) v t)
    (x : ℝ) :
    HasDerivAt
      (fun τ ↦ toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U τ) x)
      (toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) v x) t := by
  set hs1 := finrank_real_lt_two_mul (s := s - 1) (by linarith)
  have hd := (evalCLM hs1 x).hasFDerivAt.comp_hasDerivAt t hU
  simpa only [Function.comp_def, evalCLM_apply, toZeroAtInfty_inclusion] using hd

/-- Joint continuity on `I ×ˢ univ` of `(t, x) ↦ deriv (toZeroAtInfty _ (U t)) x` along any
path `U : ℝ → RealFracSobolev ℝ s` (`3 / 2 < s`) continuous on `I`. -/
theorem continuousOn_uncurry_deriv_toZeroAtInfty {s : ℝ} (hs : 3 / 2 < s) {I : Set ℝ}
    {U : ℝ → RealFracSobolev ℝ s} (hU : ContinuousOn U I) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        deriv (toZeroAtInfty (finrank_real_lt_two_mul (by linarith)) (U p.1)) p.2)
      (I ×ˢ univ) := by
  have hcont := continuousOn_uncurry_toZeroAtInfty
    (finrank_real_lt_two_mul (s := s - 1) (by linarith))
    ((derivCLM (s := s) (by linarith)).continuous.comp_continuousOn hU)
  simpa only [Function.comp_def, toZeroAtInfty_derivCLM_apply hs] using hcont

/-- Every continuous function in `TemperedDistribution.realSobolevFunctions ℝ s 2` with
`1 / 2 < s` tends to `0` at `+∞`. -/
theorem tendsto_atTop_of_mem_realSobolevFunctions {s : ℝ} (hs : 1 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    Tendsto f atTop (𝓝 0) :=
  (TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions
    (finrank_real_lt_two_mul hs) hmem hcont).mono_left atTop_le_cocompact

/-- Every continuous function in `TemperedDistribution.realSobolevFunctions ℝ s 2` with
`1 / 2 < s` tends to `0` at `-∞`. -/
theorem tendsto_atBot_of_mem_realSobolevFunctions {s : ℝ} (hs : 1 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    Tendsto f atBot (𝓝 0) :=
  (TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions
    (finrank_real_lt_two_mul hs) hmem hcont).mono_left atBot_le_cocompact

/-- Every continuous function in `TemperedDistribution.realSobolevFunctions ℝ s 2` with
`3 / 2 < s` is continuously differentiable (`C¹`). -/
theorem contDiff_one_of_mem_realSobolevFunctions {s : ℝ} (hs : 3 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    ContDiff ℝ 1 f :=
  TemperedDistribution.contDiff_of_mem_realSobolevFunctions
    (finrank_real_add_two_lt_two_mul hs) hmem hcont

/-- For any continuous `f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2` with `3 / 2 < s`,
the classical derivative `deriv f` belongs to `L²(ℝ)`. -/
theorem memLp_deriv_of_mem_realSobolevFunctions {s : ℝ} (hs : 3 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    MemLp (deriv f) 2 volume :=
  TemperedDistribution.memLp_of_mem_realSobolevFunctions <|
    deriv_mem_realSobolevFunctions (by linarith)
      (contDiff_one_of_mem_realSobolevFunctions hs hmem hcont) hmem

/-- For any continuous `f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2` with `3 / 2 < s`,
`deriv f` tends to `0` at `+∞`. -/
theorem tendsto_deriv_atTop_of_mem_realSobolevFunctions {s : ℝ} (hs : 3 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  have hc1 := contDiff_one_of_mem_realSobolevFunctions hs hmem hcont
  exact tendsto_atTop_of_mem_realSobolevFunctions (s := s - 1) (by linarith)
    (deriv_mem_realSobolevFunctions (by linarith) hc1 hmem) (hc1.continuous_deriv le_rfl)

/-- For any continuous `f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2` with `3 / 2 < s`,
`deriv f` tends to `0` at `-∞`. -/
theorem tendsto_deriv_atBot_of_mem_realSobolevFunctions {s : ℝ} (hs : 3 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    Tendsto (deriv f) atBot (𝓝 0) := by
  have hc1 := contDiff_one_of_mem_realSobolevFunctions hs hmem hcont
  exact tendsto_atBot_of_mem_realSobolevFunctions (s := s - 1) (by linarith)
    (deriv_mem_realSobolevFunctions (by linarith) hc1 hmem) (hc1.continuous_deriv le_rfl)

/-- Combined `C¹` regularity, `L²` integrability, and `±∞` decay package for any continuous
`f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2` with `3 / 2 < s`. -/
theorem c1_decay_of_mem_realSobolevFunctions {s : ℝ} (hs : 3 / 2 < s) {f : ℝ → ℝ}
    (hmem : f ∈ TemperedDistribution.realSobolevFunctions ℝ s 2) (hcont : Continuous f) :
    ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto (deriv f) atTop (𝓝 0) ∧ Tendsto (deriv f) atBot (𝓝 0) :=
  ⟨contDiff_one_of_mem_realSobolevFunctions hs hmem hcont,
    TemperedDistribution.memLp_of_mem_realSobolevFunctions hmem,
    memLp_deriv_of_mem_realSobolevFunctions hs hmem hcont,
    tendsto_atTop_of_mem_realSobolevFunctions (by linarith) hmem hcont,
    tendsto_atBot_of_mem_realSobolevFunctions (by linarith) hmem hcont,
    tendsto_deriv_atTop_of_mem_realSobolevFunctions hs hmem hcont,
    tendsto_deriv_atBot_of_mem_realSobolevFunctions hs hmem hcont⟩

end OneDimensionalC1AndDeriv

section SobolevAlgebraClosure

/-- Positive integer powers of functions in `TemperedDistribution.realSobolevFunctions E r 2`
remain in `realSobolevFunctions E r 2` when `dim_ℝ E < 2 r`. -/
theorem pow_mem_realSobolevFunctions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r) {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E r 2) {k : ℕ} (hk : 1 ≤ k) :
    (fun x ↦ f x ^ k) ∈ TemperedDistribution.realSobolevFunctions E r 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simpa only [zero_add, pow_one] using hf
  | succ m ih =>
    have hmul := TemperedDistribution.mul_mem_realSobolevFunctions hr (ih (by omega)) hf
    simpa only [Pi.mul_def, ← pow_succ] using hmul

/-- Pointwise multiplication preserves `TemperedDistribution.realSobolevFunctions ℝ r 2`
whenever `1 / 2 < r`. -/
theorem mul_mem_realSobolevFunctions_of_half_lt {r : ℝ} (hr : 1 / 2 < r) {f g : ℝ → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions ℝ r 2)
    (hg : g ∈ TemperedDistribution.realSobolevFunctions ℝ r 2) :
    f * g ∈ TemperedDistribution.realSobolevFunctions ℝ r 2 :=
  TemperedDistribution.mul_mem_realSobolevFunctions (finrank_real_lt_two_mul hr) hf hg

/-- Positive integer powers `(fun x ↦ f x ^ k)` (`1 ≤ k`) preserve
`TemperedDistribution.realSobolevFunctions ℝ r 2` whenever `1 / 2 < r`. -/
theorem pow_mem_realSobolevFunctions_of_half_lt {r : ℝ} (hr : 1 / 2 < r) {f : ℝ → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions ℝ r 2) {k : ℕ} (hk : 1 ≤ k) :
    (fun x ↦ f x ^ k) ∈ TemperedDistribution.realSobolevFunctions ℝ r 2 :=
  pow_mem_realSobolevFunctions (finrank_real_lt_two_mul hr) hf hk

end SobolevAlgebraClosure

section InvJapaneseBracketWitness

private theorem invJB_eq_norm_form :
    (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  ext x
  rw [Real.norm_eq_abs, sq_abs]

private theorem contDiff_invJB :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) :=
  (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun x ↦ by positivity

private theorem memLp_iteratedDeriv_invJB (k : ℕ) :
    MemLp (iteratedDeriv k (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)))) 2 volume := by
  have hcont : Continuous (iteratedDeriv k (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)))) :=
    contDiff_invJB.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := ℝ) (-(1 / 2 : ℝ)) k
  have hw : MemLp (fun x : ℝ ↦ |C| * (1 + ‖x‖ ^ 2) ^ (-(1 + (k : ℝ)) / 2)) 2 volume :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq (volume : Measure ℝ) (s := 1 + (k : ℝ))
      (by rw [Module.finrank_self]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul
      |C|
  refine hw.of_le hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, invJB_eq_norm_form]
  refine (hC x).trans ?_
  rw [show -(1 / 2 : ℝ) - (k : ℝ) / 2 = -(1 + (k : ℝ)) / 2 by ring]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg ‖x‖)) _)).trans (Real.le_norm_self _)

private theorem iteratedDeriv_invJB_mem_nat (m : ℕ) :
    ∀ k : ℕ, iteratedDeriv k (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) ∈
      TemperedDistribution.realSobolevFunctions ℝ (m : ℝ) 2 := by
  induction m with
  | zero =>
    intro k
    rw [Nat.cast_zero, TemperedDistribution.mem_realSobolevFunctions_zero_iff]
    exact memLp_iteratedDeriv_invJB k
  | succ m ih =>
    intro k
    rw [Nat.cast_succ]
    have hc1 : ContDiff ℝ 1 (iteratedDeriv k (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)))) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
        (contDiff_infty.mp contDiff_invJB (k + 1))).2
    refine TemperedDistribution.mem_realSobolevFunctions_add_one_of_fderiv_apply
      ENNReal.one_lt_two ENNReal.ofNat_ne_top hc1 (ih k) fun v ↦ ?_
    have hfv : (fun x ↦ fderiv ℝ
        (iteratedDeriv k (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)))) x v) =
        v • iteratedDeriv (k + 1) (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) := by
      ext x
      rw [fderiv_eq_smul_deriv, Pi.smul_apply, iteratedDeriv_succ]
    rw [hfv]
    exact (TemperedDistribution.realSobolevFunctions ℝ (m : ℝ) 2).smul_mem v (ih (k + 1))

/-- The inverse Japanese bracket `x ↦ (1 + x²)^{-1/2}` lies in
`TemperedDistribution.realSobolevFunctions ℝ s 2` for every order `s : ℝ`. -/
theorem invJapaneseBracket_mem_realSobolevFunctions (s : ℝ) :
    (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) ∈
      TemperedDistribution.realSobolevFunctions ℝ s 2 := by
  have hm := iteratedDeriv_invJB_mem_nat ⌈s⌉₊ 0
  rw [iteratedDeriv_zero] at hm
  exact TemperedDistribution.realSobolevFunctions_mono ENNReal.one_lt_two ENNReal.ofNat_ne_top
    (Nat.le_ceil s) hm

/-- The inverse Japanese bracket profile `x ↦ (1 + x²)^{-1/2}` bundled as an element of
`RealFracSobolev ℝ s` for any `s : ℝ`. -/
def invJapaneseBracket (s : ℝ) : RealFracSobolev ℝ s :=
  ofRealSobolevFunction (invJapaneseBracket_mem_realSobolevFunctions s)

/-- Definitional formula for `FractionalSobolev.invJapaneseBracket`. -/
theorem invJapaneseBracket_def (s : ℝ) :
    invJapaneseBracket s =
      ofRealSobolevFunction (invJapaneseBracket_mem_realSobolevFunctions s) := by rfl

/-- `invJapaneseBracket s` agrees almost everywhere with `x ↦ (1 + x²)^{-1/2}`. -/
theorem invJapaneseBracket_coe_ae (s : ℝ) :
    (invJapaneseBracket s : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) :=
  ofRealSobolevFunction_coe_ae _

/-- Evaluating the `C₀(ℝ, ℝ)` representative of `invJapaneseBracket s` (`1 / 2 < s`) gives
`(1 + x^2)^(-1/2)` everywhere. -/
theorem toZeroAtInfty_invJapaneseBracket_apply {s : ℝ} (hs : 1 / 2 < s) (x : ℝ) :
    toZeroAtInfty (finrank_real_lt_two_mul hs) (invJapaneseBracket s) x =
      (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) :=
  toZeroAtInfty_ofRealSobolevFunction (finrank_real_lt_two_mul hs)
    (invJapaneseBracket_mem_realSobolevFunctions s) contDiff_invJB.continuous x

/-- `invJapaneseBracket s` is strictly positive almost everywhere on `ℝ`. -/
theorem invJapaneseBracket_pos_ae (s : ℝ) :
    ∀ᵐ x ∂volume, 0 < invJapaneseBracket s x :=
  (invJapaneseBracket_coe_ae s).mono fun x hx ↦ by rw [hx]; positivity

/-- `invJapaneseBracket s` is nonzero in `RealFracSobolev ℝ s` for every `s : ℝ`. -/
theorem invJapaneseBracket_ne_zero (s : ℝ) : invJapaneseBracket s ≠ 0 := by
  intro h0
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), False := by
    filter_upwards [invJapaneseBracket_pos_ae s, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
      with x hpos hz
    rw [h0, coe_apply, toLp_zero, hz, Pi.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  exact absurd (ae_iff.mp hae) (by simp)

/-- The critical-decay profile `x ↦ (1 + x²)^{-1/2}` is not integrable with respect to Lebesgue
measure on `ℝ`. -/
theorem not_integrable_one_add_sq_rpow_neg_half :
    ¬ Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) volume := by
  intro hint
  refine TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (volume : Measure ℝ) (r := 1)
    (by rw [Module.finrank_self]; norm_num) isOpen_univ (fun _ _ _ _ ↦ trivial)
    (mem_univ (1 : ℝ)) one_ne_zero ?_
  rw [integrableOn_univ]
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, neg_div]

/-- For every `s : ℝ`, `invJapaneseBracket s` is not in `L¹(ℝ)`, witnessing that `H^s(ℝ)` is
not contained in `L¹(ℝ)` at any Sobolev order `s`. -/
theorem not_integrable_invJapaneseBracket (s : ℝ) :
    ¬ Integrable (invJapaneseBracket s : ℝ → ℝ) volume :=
  fun hint ↦ not_integrable_one_add_sq_rpow_neg_half (hint.congr (invJapaneseBracket_coe_ae s))

/-- The `L¹(ℝ)` extended norm of `invJapaneseBracket s` equals `⊤` for every `s : ℝ`. -/
theorem eLpNorm_invJapaneseBracket_one_eq_top (s : ℝ) :
    eLpNorm (invJapaneseBracket s : ℝ → ℝ) 1 volume = ⊤ := by
  by_contra hne
  exact not_integrable_invJapaneseBracket s
    (memLp_one_iff_integrable.mp (lt_top_iff_ne_top.mpr hne))

end InvJapaneseBracketWitness

end FractionalSobolev
