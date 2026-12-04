module

public import PaperLib.Dynamics.RationalParameterTeichmuller.BeltramiSmooth
public import TauCeti.Analysis.Complex.Beltrami.Linear

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper

/-!
# Global Diffeomorphism and Uniform Bounds for Smooth Small-Distortion Beltrami Maps

Pure-proof under standard Lean axioms that for every smooth compactly supported Beltrami
coefficient
$\mu \in C_c^\infty(\mathbb{C}, \mathbb{C})$ with $\|\mu\|_\infty \le \varepsilon_0$ and
$\mathrm{supp}\,\mu \subseteq \overline{B(0, R)}$, the normalized $L^4$ Beltrami solution
$\psi_\mu(w) = w + (P h_\mu)(w)$ from `TinyBeltrami`:

1. is $C^2(\mathbb{C})$ and solves $\bar\partial \psi_\mu = \mu\,\partial \psi_\mu$ everywhere;
2. has nonvanishing holomorphic derivative $\partial \psi_\mu(z) = e^{s(z)} \neq 0$ everywhere;
3. is a global $C^1$ diffeomorphism $\mathbb{C} \simeq_t \mathbb{C}$ with $C^1$ inverse;
4. satisfies uniform displacement and inverse $1/2$-Hölder bounds depending ONLY on $R$.

## Main declarations

- `Dynamics.conjWirtingerDeriv_wirtingerDeriv_comm`: mixed Wirtinger derivatives commute for $C^2$.
- `Dynamics.tendsto_wirtingerDeriv_cobounded_zero`: $\partial u(w) \to 0$ at $\infty$ for $C^1$ $u$.
- `Dynamics.contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth`: $C^2$ and $\partial \psi_\mu \ne 0$.
- `Dynamics.exists_beltramiSmoothHomeo`: global homeomorphism $\mathbb{C} \simeq_t \mathbb{C}$
  with $C^1$ inverse for smooth $\mu$.
- `Dynamics.exists_uniform_beltramiSmooth_bounds`: uniform displacement and lower $1/2$-Hölder
  bounds depending only on the support radius $R$.
-/

@[expose] public section

open MeasureTheory Complex Metric Set Filter Function Bornology Topology TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff

namespace Dynamics

local instance instFactOneLeFourDiffeo : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance instFactOneLeFourThirdsDiffeo : Fact ((1 : ℝ≥0∞) ≤ 4 / 3) := by
  refine ⟨?_⟩
  have h43 : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top h43, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

local instance instHolderConjugateFourDiffeo : (4 : ℝ≥0∞).HolderConjugate (4 / 3 : ℝ≥0∞) := by
  rw [ENNReal.holderConjugate_iff]
  have h43inv : (4 / 3 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [ENNReal.div_eq_zero_iff])
  have h4inv : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨h4inv, h43inv⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add h4inv h43inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

local instance instHolderConjugateFourThirdsDiffeo :
    (4 / 3 : ℝ≥0∞).HolderConjugate (4 : ℝ≥0∞) :=
  instHolderConjugateFourDiffeo.symm

/-- For a `C²` map `u : ℂ → ℂ`, mixed Wirtinger derivatives commute:
`bar∂(∂ u) = ∂(bar∂ u)`. -/
theorem conjWirtingerDeriv_wirtingerDeriv_comm {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    conjWirtingerDeriv (fun w ↦ wirtingerDeriv u w 1) z 1 =
      wirtingerDeriv (fun w ↦ conjWirtingerDeriv u w 1) z 1 := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt
  have hsymm := hu2.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd_w : HasFDerivAt (fun w ↦ wirtingerDeriv u w 1)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ u) z).flip 1 -
        I • (fderiv ℝ (fderiv ℝ u) z).flip I)) z := by
    refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).sub
      ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)).const_smul I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (.of_forall fun w ↦ by simp [wirtingerDeriv_apply]) |>.congr_fderiv ?_
    ext a; simp
  have hfd_c := hu2.hasFDerivAt_conjWirtingerDeriv_apply (1 : ℂ)
  rw [conjWirtingerDeriv_apply, wirtingerDeriv_apply, hfd_w.fderiv, hfd_c.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
    ContinuousLinearMap.flip_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul, mul_one]
  rw [hsymm I 1]
  ring

/-- Decay `∂ u(w) → 0` at `∞` for any `C¹` function `u` with compactly supported `bar∂ u`
and `u(w) → 0` at `∞`. -/
theorem tendsto_wirtingerDeriv_cobounded_zero {u : ℂ → ℂ} {R : ℝ} (hu : ContDiff ℝ 1 u)
    (hbar_supp : support (fun z ↦ conjWirtingerDeriv u z 1) ⊆ closedBall (0 : ℂ) R)
    (hinf : Tendsto u (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun w ↦ wirtingerDeriv u w 1) (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hinf) (ε / 2) (half_pos hε)
  obtain ⟨R₁, _, hR₁⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hev
  refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mpr
    ⟨max R R₁ + 2, trivial, fun w hw ↦ ?_⟩
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
  have hhol_cl : DifferentiableOn ℂ u (closedBall w 1) := by
    intro z hz
    have hz_out : z ∉ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, not_le]
      rw [mem_closedBall, dist_eq_norm] at hz
      have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
        have := norm_sub_le z (z - w); simpa using this
      linarith [le_max_left R R₁]
    have hbar0 : conjWirtingerDeriv u z = 0 :=
      conjWirtingerDeriv_eq_zero_iff_apply_one_eq_zero.mpr
        (notMem_support.mp fun h0 ↦ hz_out (hbar_supp h0))
    have hda : DifferentiableAt ℂ u z := by
      have hre : DifferentiableAt ℝ u z := hu.differentiable one_ne_zero z
      have hfd : fderiv ℝ u z = (wirtingerDeriv u z).restrictScalars ℝ := by
        ext v
        have h := wirtingerDeriv_add_conjWirtingerDeriv u z v
        rw [hbar0, zero_apply, add_zero] at h
        exact h.symm
      have hre' : HasFDerivAt u ((wirtingerDeriv u z).restrictScalars ℝ) z :=
        hre.hasFDerivAt.congr_fderiv hfd
      refine ⟨wirtingerDeriv u z, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
      simpa using hasFDerivAt_iff_isLittleO_nhds_zero.mp hre'
    exact hda.differentiableWithinAt
  have hdw : wirtingerDeriv u w 1 = deriv u w := by
    have hda := hhol_cl.differentiableAt (closedBall_mem_nhds w one_pos)
    rw [hda.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv, one_smul]
  rw [dist_zero_right, hdw]
  have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1) (C := ε / 2)
    one_pos ⟨hhol_cl.mono ball_subset_closedBall,
      hhol_cl.continuousOn.mono closure_ball_subset_closedBall⟩ fun z hz ↦ by
      rw [mem_sphere, dist_eq_norm] at hz
      have hz_out : z ∉ closedBall (0 : ℂ) R₁ := by
        rw [mem_closedBall_zero_iff, not_le]
        have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
          have := norm_sub_le z (z - w); simpa using this
        linarith [le_max_right R R₁]
      have hlt := hR₁ hz_out
      rw [dist_zero_right] at hlt
      exact hlt.le
  rw [div_one] at hbd
  linarith

/-- For smooth compactly supported `μ` (`‖μ‖_∞ ≤ beltramiEps`), `beltramiMap μ` is `C²`,
solves `bar∂ ψ = μ ∂ ψ` everywhere, and satisfies `∂ ψ(z) ≠ 0` everywhere! -/
theorem contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth {μ : ℂ → ℂ} {R : ℝ}
    (hμ : ContDiff ℝ (∞ : ℕ∞ω) μ) (hμc : HasCompactSupport μ)
    (hμb : ∀ z, ‖μ z‖ ≤ beltramiEps) (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    let ψ := beltramiMap hμ.continuous.aestronglyMeasurable (.of_forall hμb) hμsupp
    ContDiff ℝ 2 ψ ∧
    (∀ z, conjWirtingerDeriv ψ z 1 = μ z * wirtingerDeriv ψ z 1) ∧
    (∀ z, wirtingerDeriv ψ z 1 ≠ 0) ∧
    Tendsto (fun w ↦ ψ w - w) (cobounded ℂ) (𝓝 0) := by
  intro ψ
  have hμm : AEStronglyMeasurable μ volume := hμ.continuous.aestronglyMeasurable
  have hμb_ae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps := .of_forall hμb
  obtain ⟨hP_c2, hP_eq, hP_inf⟩ :=
    contDiff_two_cauchyTransform_beltramiInv hμ hμc hμb hμsupp hμ hμc hμsupp
  set Pfun := cauchyTransform
      (fun z ↦ μ z + μ z * (beurlingT4 (beltramiInvL4 μ hμm hμb_ae
        ((hμ.continuous.memLp_of_hasCompactSupport hμc (p := 4) (μ := volume)).toLp μ)) :
          ℂ → ℂ) z)
  have hψ_eq : ψ = fun w ↦ w + Pfun w := by
    funext w
    dsimp only [ψ, Pfun]
    rw [beltramiMap_apply]
    congr 1
    simp only [cauchyTransform_apply]
    congr 1
    have hlp_eq : (memLp4_of_support_subset_closedBall hμm hμb_ae hμsupp).toLp μ =
        (hμ.continuous.memLp_of_hasCompactSupport hμc (p := 4) (μ := volume)).toLp μ :=
      Lp.ext ((memLp4_of_support_subset_closedBall hμm hμb_ae hμsupp).coeFn_toLp.trans
        (hμ.continuous.memLp_of_hasCompactSupport hμc (p := 4) (μ := volume)).coeFn_toLp.symm)
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [beltramiSource_apply, beltramiSourceLp_def, hlp_eq]
    congr 1; ring
  have hψ_c2 : ContDiff ℝ 2 ψ := by rw [hψ_eq]; exact contDiff_id.add hP_c2
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_c2.of_le (by norm_num)
  have hP_c1 : ContDiff ℝ 1 (fun w ↦ ψ w - w) := by
    have heq : (fun w ↦ ψ w - w) = Pfun := by funext w; rw [hψ_eq]; ring
    rw [heq]; exact hP_c2.of_le (by norm_num)
  have hψ_bar : ∀ z, conjWirtingerDeriv ψ z 1 = μ z * wirtingerDeriv ψ z 1 := fun z ↦ by
    have heq : ψ = id + Pfun := by funext w; rw [hψ_eq]; rfl
    have hPd : DifferentiableAt ℝ Pfun z := (hP_c2.of_le (by norm_num)).differentiable one_ne_zero z
    rw [heq, conjWirtingerDeriv_add differentiableAt_id hPd,
      wirtingerDeriv_add differentiableAt_id hPd]
    simp only [FunLike.coe_add, Pi.add_apply, conjWirtingerDeriv_id,
      zero_add, wirtingerDeriv_id,
      ContinuousLinearMap.id_apply, mul_add, mul_one]
    exact hP_eq z
  have hψ_inf : Tendsto (fun w ↦ ψ w - w) (cobounded ℂ) (𝓝 0) := by
    have heq : (fun w ↦ ψ w - w) = Pfun := by funext w; rw [hψ_eq]; ring
    rwa [heq]
  -- Construct s = P q solving bar∂ s = ∂ μ + μ ∂ s, and prove exp(-s) * ∂ ψ ≡ 1!
  set dμ : ℂ → ℂ := fun z ↦ wirtingerDeriv μ z 1
  have hdμ_sm : ContDiff ℝ (∞ : ℕ∞ω) dμ := by
    have hfd := hμ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
    have h1 : ContDiff ℝ (∞ : ℕ∞ω) (fun z ↦ fderiv ℝ μ z 1) :=
      hfd.clm_apply contDiff_const
    have hI : ContDiff ℝ (∞ : ℕ∞ω) (fun z ↦ fderiv ℝ μ z I) :=
      hfd.clm_apply contDiff_const
    have heq : dμ = fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ μ z 1 - I * fderiv ℝ μ z I) := by
      funext z; simp [dμ, wirtingerDeriv_apply]
    rw [heq]
    exact contDiff_const.mul (h1.sub (contDiff_const.mul hI))
  have hdμ_supp : support dμ ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
    by_contra hnot
    apply hz
    have hzero_nhds : μ =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
      exact notMem_support.mp fun h0 ↦ hw (hμsupp h0)
    have hf0 : fderiv ℝ μ z = 0 := by
      rw [hzero_nhds.fderiv_eq]; exact fderiv_const_apply 0
    simp [dμ, wirtingerDeriv_apply, hf0]
  have hdμ_cs : HasCompactSupport dμ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hdμ_supp
  obtain ⟨hs_c2, hs_eq, hs_inf⟩ :=
    contDiff_two_cauchyTransform_beltramiInv hμ hμc hμb hμsupp hdμ_sm hdμ_cs hdμ_supp
  set s := cauchyTransform (fun z ↦ dμ z + μ z * (beurlingT4 (beltramiInvL4 μ hμm hμb_ae
      ((hdμ_sm.continuous.memLp_of_hasCompactSupport hdμ_cs (p := 4) (μ := volume)).toLp dμ)) :
        ℂ → ℂ) z)
  have hs_c1 : ContDiff ℝ 1 s := hs_c2.of_le (by norm_num)
  set dψ : ℂ → ℂ := fun z ↦ wirtingerDeriv ψ z 1
  have hdψ_c1 : ContDiff ℝ 1 dψ := by
    have hfd := hψ_c2.fderiv_right (m := 1) (by norm_num)
    have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ ψ z 1) := hfd.clm_apply contDiff_const
    have hI : ContDiff ℝ 1 (fun z ↦ fderiv ℝ ψ z I) := hfd.clm_apply contDiff_const
    have heq : dψ = fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 - I * fderiv ℝ ψ z I) := by
      funext z; simp [dψ, wirtingerDeriv_apply]
    rw [heq]
    exact contDiff_const.mul (h1.sub (contDiff_const.mul hI))
  set G : ℂ → ℂ := fun z ↦ Complex.exp (-s z) * dψ z
  have hG_c1 : ContDiff ℝ 1 G := hs_c1.neg.cexp.mul hdψ_c1
  have hG_eq : ∀ z, conjWirtingerDeriv G z 1 = μ z * wirtingerDeriv G z 1 := by
    intro z
    have hes : DifferentiableAt ℝ (fun w ↦ Complex.exp (-s w)) z :=
      (hs_c1.neg.differentiable one_ne_zero z).cexp
    have hdψ_d : DifferentiableAt ℝ dψ z := hdψ_c1.differentiable one_ne_zero z
    have hs_d : DifferentiableAt ℝ s z := hs_c1.differentiable one_ne_zero z
    have hμ_d : DifferentiableAt ℝ μ z := (hμ.of_le (by simp)).differentiable one_ne_zero z
    have hfd_exp : ∀ v, fderiv ℝ (fun w ↦ Complex.exp (-s w)) z v =
        -Complex.exp (-s z) * fderiv ℝ s z v := fun v ↦ by
      have hc1 := (Complex.hasDerivAt_exp (-s z)).hasFDerivAt.restrictScalars ℝ
      have hc2 := hs_d.hasFDerivAt.neg
      have hf := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) (hc1.comp z hc2).fderiv
      simpa [ContinuousLinearMap.comp_apply, neg_apply, smul_eq_mul, Function.comp_def,
        mul_comm] using hf
    have hexp_bar : conjWirtingerDeriv (fun w ↦ Complex.exp (-s w)) z 1 =
        -Complex.exp (-s z) * conjWirtingerDeriv s z 1 := by
      simp only [conjWirtingerDeriv_apply, hfd_exp, smul_eq_mul, mul_one]
      ring
    have hexp_del : wirtingerDeriv (fun w ↦ Complex.exp (-s w)) z 1 =
        -Complex.exp (-s z) * wirtingerDeriv s z 1 := by
      simp only [wirtingerDeriv_apply, hfd_exp, smul_eq_mul, mul_one]
      ring
    have hbar_dψ : conjWirtingerDeriv dψ z 1 =
        dμ z * dψ z + μ z * wirtingerDeriv dψ z 1 := by
      rw [conjWirtingerDeriv_wirtingerDeriv_comm hψ_c2 z]
      have heq_f : (fun w ↦ conjWirtingerDeriv ψ w 1) = fun w ↦ μ w * dψ w := funext hψ_bar
      rw [heq_f]
      simp only [wirtingerDeriv_apply, dμ, fderiv_fun_mul hμ_d hdψ_d,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    have hbar_G : conjWirtingerDeriv G z 1 =
        Complex.exp (-s z) * conjWirtingerDeriv dψ z 1 +
          dψ z * conjWirtingerDeriv (fun w ↦ Complex.exp (-s w)) z 1 := by
      have := congrArg (fun L ↦ L 1) (conjWirtingerDeriv_fun_mul hes hdψ_d)
      simpa [G, smul_eq_mul] using this
    have hdel_G : wirtingerDeriv G z 1 =
        Complex.exp (-s z) * wirtingerDeriv dψ z 1 +
          dψ z * wirtingerDeriv (fun w ↦ Complex.exp (-s w)) z 1 := by
      simp only [G, wirtingerDeriv_apply, fderiv_fun_mul hes hdψ_d,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    rw [hbar_G, hdel_G, hexp_bar, hexp_del, hbar_dψ, hs_eq z]
    ring
  have hdψ_inf : Tendsto dψ (cobounded ℂ) (𝓝 1) := by
    have hbar_P_supp : support (fun z ↦ conjWirtingerDeriv (fun w ↦ ψ w - w) z 1) ⊆
        closedBall (0 : ℂ) R := fun z hz ↦ by
      refine hμsupp fun h0 ↦ hz ?_
      change conjWirtingerDeriv (ψ - id) z 1 = 0
      rw [conjWirtingerDeriv_sub (hψ_c1.differentiable one_ne_zero z) differentiableAt_id]
      simp [hψ_bar z, h0]
    have hlim0 := tendsto_wirtingerDeriv_cobounded_zero hP_c1 hbar_P_supp hψ_inf
    have heq_d : dψ = fun w ↦ 1 + wirtingerDeriv (fun z ↦ ψ z - z) w 1 := by
      funext w
      change wirtingerDeriv ψ w 1 = 1 + wirtingerDeriv (ψ - id) w 1
      rw [wirtingerDeriv_sub (hψ_c1.differentiable one_ne_zero w) differentiableAt_id]
      simp
    rw [heq_d]
    simpa using tendsto_const_nhds.add hlim0
  have hG_inf : Tendsto (fun w ↦ G w - 1) (cobounded ℂ) (𝓝 0) := by
    have hexp_lim : Tendsto (fun w ↦ Complex.exp (-s w)) (cobounded ℂ) (𝓝 1) := by
      have hneg : Tendsto (fun w ↦ -s w) (cobounded ℂ) (𝓝 0) := by simpa using hs_inf.neg
      simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hneg
    simpa [G] using (hexp_lim.mul hdψ_inf).sub (tendsto_const_nhds (x := (1 : ℂ)))
  set u : ℂ → ℂ := fun w ↦ G w - 1
  have hu_c1 : ContDiff ℝ 1 u := hG_c1.sub contDiff_const
  have hu_bar_eq : ∀ z, conjWirtingerDeriv u z 1 = μ z * wirtingerDeriv u z 1 := fun z ↦ by
    change conjWirtingerDeriv (G - fun _ ↦ 1) z 1 = μ z * wirtingerDeriv (G - fun _ ↦ 1) z 1
    rw [conjWirtingerDeriv_sub (hG_c1.differentiable one_ne_zero z) (differentiableAt_const 1),
      wirtingerDeriv_sub (hG_c1.differentiable one_ne_zero z) (differentiableAt_const 1)]
    simp [wirtingerDeriv_apply, hG_eq z]
  have hu_supp : HasCompactSupport (fun z ↦ conjWirtingerDeriv u z 1) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦
      hμsupp fun h0 ↦ hz (by dsimp only; rw [hu_bar_eq z, h0, zero_mul])
  have hu_bar_cont : Continuous (fun z ↦ conjWirtingerDeriv u z 1) := by
    have hd := hu_c1.continuous_fderiv one_ne_zero
    simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
  have hu_mem : MemLp (fun z ↦ conjWirtingerDeriv u z 1) 4 volume :=
    hu_bar_cont.memLp_of_hasCompactSupport hu_supp
  obtain ⟨hu_P, hu_T⟩ := eq_cauchyTransform_of_contDiff_tendsto_zero hu_c1 hu_supp hu_mem hG_inf
  have hzero_Lp : hu_mem.toLp _ = 0 := by
    have huniq := beltramiInvL4_unique μ hμm hμb_ae (h := hu_mem.toLp _) (g := 0) (by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (hu_mem.toLp _)
          (beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae (hu_mem.toLp _)),
        hu_mem.coeFn_toLp,
        coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb_ae (beurlingT4 (hu_mem.toLp _)),
        hu_T, Lp.coeFn_zero ℂ (4 : ℝ≥0∞) volume] with z h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, beltramiOpL4_apply, Pi.zero_apply] at h1 h5 ⊢
      rw [h1, h2, h3, ← h4, h5, hu_bar_eq z, sub_self])
    simpa using huniq
  have hG_one : ∀ z, G z = 1 := fun z ↦ by
    have h0 : u z = 0 := by
      rw [hu_P z]
      simp only [cauchyTransform_apply]
      have hae0 : (fun w ↦ conjWirtingerDeriv u w 1) =ᵐ[volume] 0 := by
        filter_upwards [hu_mem.coeFn_toLp, Lp.coeFn_zero ℂ (4 : ℝ≥0∞) volume] with w h1 h2
        rw [← h1, hzero_Lp, h2]
      have hint0 : ∫ w, (z - w)⁻¹ • conjWirtingerDeriv u w 1 ∂volume = 0 := by
        refine (integral_congr_ae (g := fun _ ↦ (0 : ℂ)) ?_).trans (integral_zero ℂ ℂ)
        filter_upwards [hae0] with w hw; simp [hw]
      rw [hint0, smul_zero]
    exact sub_eq_zero.mp h0
  refine ⟨hψ_c2, hψ_bar, fun z ↦ ?_, hψ_inf⟩
  intro h0
  have h1 := hG_one z
  dsimp only [G, dψ] at h1
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Global homeomorphism `ℂ ≃ₜ ℂ` with `C¹` inverse for any smooth compactly supported
Beltrami coefficient `μ` with `‖μ‖_∞ ≤ beltramiEps`. -/
theorem exists_beltramiSmoothHomeo {μ : ℂ → ℂ} {R : ℝ}
    (hμ : ContDiff ℝ (∞ : ℕ∞ω) μ) (hμc : HasCompactSupport μ)
    (hμb : ∀ z, ‖μ z‖ ≤ beltramiEps) (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    let ψ := beltramiMap hμ.continuous.aestronglyMeasurable (.of_forall hμb) hμsupp
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = ψ z) ∧ ContDiff ℝ 1 e.symm ∧
      (∀ w, ‖conjWirtingerDeriv e.symm w 1‖ ≤
        beltramiEps * ‖wirtingerDeriv e.symm w 1‖) ∧
      (∀ w, e.symm w ∉ closedBall (0 : ℂ) R → conjWirtingerDeriv e.symm w 1 = 0) := by
  intro ψ
  obtain ⟨hψ_c2, hψ_bar, hψ_del, hψ_inf⟩ :=
    contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth hμ hμc hμb hμsupp
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_c2.of_le (by norm_num)
  have hcle : ∀ z : ℂ, ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z := by
    intro z
    have hnsq : Complex.normSq (μ z) ≠ 1 := by
      rw [← Complex.sq_norm]
      have h1 : ‖μ z‖ ≤ 1 / 4 := (hμb z).trans beltramiEps_le_quarter
      nlinarith [norm_nonneg (μ z)]
    let a := wirtingerDeriv ψ z 1
    have ha0 : a ≠ 0 := hψ_del z
    let mulE : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun v ↦ a * v
        invFun := fun v ↦ a⁻¹ * v
        map_add' := fun x y ↦ mul_add a x y
        map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
        left_inv := fun v ↦ inv_mul_cancel_left₀ ha0 v
        right_inv := fun v ↦ mul_inv_cancel_left₀ ha0 v
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    let L : ℂ ≃L[ℝ] ℂ := (Beltrami.linearEquiv (μ z) hnsq).trans mulE
    refine ⟨L, ?_⟩
    have hfd_eq : fderiv ℝ ψ z = (L : ℂ →L[ℝ] ℂ) := by
      ext v
      rw [fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv, hψ_bar z]
      simp only [smul_eq_mul, L, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.trans_apply, Beltrami.linearEquiv_apply]
      change v * a + conj v * (μ z * a) = a * (v + μ z * conj v)
      ring
    rw [← hfd_eq]
    exact (hψ_c1.differentiable one_ne_zero z).hasFDerivAt
  have hloc : IsLocalHomeomorph ψ := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    intro z _
    obtain ⟨L, hL⟩ := hcle z
    refine ⟨hψ_c1.contDiffAt.toOpenPartialHomeomorph ψ hL one_ne_zero,
      hψ_c1.contDiffAt.mem_toOpenPartialHomeomorph_source hL one_ne_zero,
      (hψ_c1.contDiffAt.toOpenPartialHomeomorph_coe hL one_ne_zero).symm⟩
  have hproper : ∀ K ⊆ (univ : Set ℂ), IsCompact K → IsCompact (ψ ⁻¹' K) := by
    intro K _ hK
    have hclosed : IsClosed (ψ ⁻¹' K) := hK.isClosed.preimage hψ_c1.continuous
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hev : ∀ᶠ w in cobounded ℂ, ‖ψ w - w‖ < 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hψ_inf) 1 one_pos] with w hw
      simpa [dist_zero_right] using hw
    obtain ⟨R₀, _, hR₀⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hev
    have hbdd : Bornology.IsBounded (ψ ⁻¹' K) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max R₀ (M + 1), fun z hz ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      by_cases h1 : z ∈ closedBall (0 : ℂ) R₀
      · rw [mem_closedBall_zero_iff] at h1; exact h1.trans (le_max_left _ _)
      · have hlt := hR₀ h1
        have hψM : ‖ψ z‖ ≤ M := by simpa [mem_closedBall_zero_iff] using hM hz
        have htri : ‖z‖ ≤ ‖ψ z‖ + ‖ψ z - z‖ := by
          have := norm_sub_le (ψ z) (ψ z - z); simpa using this
        exact (by linarith : ‖z‖ ≤ M + 1).trans (le_max_right _ _)
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcov : IsCoveringMap ψ := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hloc) hproper
  let idC : C((univ : Set ℂ), ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Φ, ⟨hΦ0, hΦ_comp⟩, _⟩ := hcov.existsUnique_continuousMap_lifts_of_convex
    convex_univ idC ⟨ψ 0, mem_univ _⟩ 0 rfl
  let φ : ℂ → ℂ := fun w ↦ Φ ⟨w, mem_univ w⟩
  have hφ_cont : Continuous φ := Φ.continuous.comp (continuous_id.subtype_mk _)
  have hψφ : ∀ w, ψ (φ w) = w := fun w ↦ congrFun hΦ_comp ⟨w, mem_univ w⟩
  have hφψ : ∀ z, φ (ψ z) = z := by
    let ψC : C((univ : Set ℂ), ℂ) :=
      ⟨fun x ↦ ψ x.1, hψ_c1.continuous.comp continuous_subtype_val⟩
    let L₁ : C((univ : Set ℂ), ℂ) := ⟨fun x ↦ φ (ψ x.1),
      hφ_cont.comp (hψ_c1.continuous.comp continuous_subtype_val)⟩
    let L₂ : C((univ : Set ℂ), ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨_, _, huniq⟩ := hcov.existsUnique_continuousMap_lifts_of_convex
      convex_univ ψC ⟨0, mem_univ 0⟩ 0 rfl
    have hL₁ : L₁ = L₂ := by
      have h1 := huniq L₁ ⟨hΦ0, funext fun x ↦ hψφ (ψ x.1)⟩
      have h2 := huniq L₂ ⟨rfl, rfl⟩
      exact h1.trans h2.symm
    intro z
    exact congrFun (congrArg DFunLike.coe hL₁) ⟨z, mem_univ z⟩
  let e : ℂ ≃ₜ ℂ :=
    { toFun := ψ
      invFun := φ
      left_inv := hφψ
      right_inv := hψφ
      continuous_toFun := hψ_c1.continuous
      continuous_invFun := hφ_cont }
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    set z := φ w
    obtain ⟨L, hL⟩ := hcle z
    let loc := hψ_c1.contDiffAt.toOpenPartialHomeomorph ψ hL one_ne_zero
    have hloc_c1 : ContDiffAt ℝ 1 (hψ_c1.contDiffAt.localInverse hL one_ne_zero) (ψ z) :=
      hψ_c1.contDiffAt.to_localInverse hL one_ne_zero
    have hev : φ =ᶠ[𝓝 w] hψ_c1.contDiffAt.localInverse hL one_ne_zero := by
      have hopen : IsOpen loc.target := loc.open_target
      have hmem : w ∈ loc.target := by
        rw [← hψφ w]
        exact hψ_c1.contDiffAt.image_mem_toOpenPartialHomeomorph_target hL one_ne_zero
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have h1 : ψ (loc.symm y) = y := loc.right_inv hy
      calc φ y = φ (ψ (loc.symm y)) := by rw [h1]
        _ = loc.symm y := hφψ _
    rw [hψφ w] at hloc_c1
    exact hloc_c1.congr_of_eventuallyEq hev
  have hφ_beltrami : ∀ w,
      conjWirtingerDeriv φ w 1 =
        -(wirtingerDeriv ψ (φ w) 1 / conj (wirtingerDeriv ψ (φ w) 1)) * μ (φ w) *
          wirtingerDeriv φ w 1 := by
    intro w
    set z := φ w
    have hcomp_id : (fderiv ℝ φ w).comp (fderiv ℝ ψ z) = ContinuousLinearMap.id ℝ ℂ := by
      have hφd : HasFDerivAt φ (fderiv ℝ φ w) (ψ z) := by
        rw [hψφ w]
        exact (hφ_c1.differentiable one_ne_zero w).hasFDerivAt
      have h1 := hφd.comp z (hψ_c1.differentiable one_ne_zero z).hasFDerivAt
      have heq : φ ∘ ψ = id := funext hφψ
      rw [heq] at h1
      exact h1.fderiv.symm.trans fderiv_id
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hcomp_id
    have hI := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 hI
    rw [fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
      fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv] at h1 hI
    set a := wirtingerDeriv ψ z 1
    set b := conjWirtingerDeriv ψ z 1
    set c := wirtingerDeriv φ w 1
    set d := conjWirtingerDeriv φ w 1
    have hb : b = μ z * a := hψ_bar z
    have ha0 : a ≠ 0 := hψ_del z
    have hca0 : conj a ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr ha0
    have hlin : (a + b) * c + conj (a + b) * d + I * ((I * a - I * b) * c +
        conj (I * a - I * b) * d) = 0 := by
      have h1' : (a + b) * c + conj (a + b) * d = 1 := by
        simpa [a, b, c, d, smul_eq_mul, map_one] using h1
      have hI' : (I * a - I * b) * c + conj (I * a - I * b) * d = I := by
        have hI1 : (I • a + conj I • b) • c + conj (I • a + conj I • b) • d = I := hI
        have hsub : I • a + conj I • b = I * a - I * b := by
          simp [smul_eq_mul]; ring
        rw [hsub] at hI1
        simpa [smul_eq_mul] using hI1
      rw [h1', hI']; simp
    have hsimp : b * c + conj a * d = 0 := by
      have h2 : 2 * (b * c + conj a * d) = 0 := by
        calc 2 * (b * c + conj a * d)
            = (a + b) * c + conj (a + b) * d +
                I * ((I * a - I * b) * c + conj (I * a - I * b) * d) := by
              simp only [map_add, map_sub, map_mul, Complex.conj_I]
              ring_nf
              rw [Complex.I_sq]
              ring
          _ = 0 := hlin
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hb] at hsimp
    have hd_eq : conj a * d = -(a * μ z * c) := by linear_combination hsimp
    field_simp [hca0]
    linear_combination hd_eq
  refine ⟨e, fun _ ↦ rfl, hφ_c1, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · change ‖conjWirtingerDeriv φ w 1‖ ≤ beltramiEps * ‖wirtingerDeriv φ w 1‖
    rw [hφ_beltrami w, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (hψ_del (φ w))), one_mul]
    exact mul_le_mul_of_nonneg_right (hμb (φ w)) (norm_nonneg _)
  · change conjWirtingerDeriv φ w 1 = 0
    rw [hφ_beltrami w]
    have hμ0 : μ (φ w) = 0 := notMem_support.mp fun h0 ↦ hw (hμsupp h0)
    simp [hμ0]

/-- Uniform $L^4$ norm bound on `beltramiSource` depending only on the support radius `R`. -/
theorem toReal_eLpNorm_beltramiSource_le {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    (eLpNorm (beltramiSource hμm hμb hsupp) 4 volume).toReal ≤
      2 * beltramiEps * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) := by
  have hae := beltramiSource_ae_eq_beltramiSourceLp hμm hμb hsupp
  rw [eLpNorm_congr_ae hae, ← Lp.norm_def]
  have hinv := norm_beltramiInvL4_apply_le μ hμm hμb
    ((memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ)
  have hμ_L4 : ‖(memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ‖ ≤
      beltramiEps * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) := by
    rw [Lp.norm_toLp]
    have hmBall : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
      measurableSet_closedBall.nullMeasurableSet
    have hle : eLpNorm μ 4 volume ≤
        eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ beltramiEps)) 4 volume := by
      refine eLpNorm_mono_ae hμm ?_
      filter_upwards [hμb] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) R
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg beltramiEps_pos.le]; exact hz
      · have hz0 : μ z = 0 := notMem_support.mp fun h0 ↦ hmem (hsupp h0)
        rw [hz0, indicator_of_notMem hmem, norm_zero, norm_zero]
    have hind : eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ beltramiEps)) 4 volume =
        ENNReal.ofReal beltramiEps * (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) := by
      rw [eLpNorm_indicator_const (p := (4 : ℝ≥0∞)) hmBall (by norm_num) ENNReal.ofNat_ne_top,
        Real.eNorm_eq_ofReal beltramiEps_pos.le]
      norm_num
    have hfin : ENNReal.ofReal beltramiEps *
        (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
    calc (eLpNorm μ 4 volume).toReal
        ≤ (ENNReal.ofReal beltramiEps *
            (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ)).toReal :=
          ENNReal.toReal_mono hfin (hle.trans_eq hind)
      _ = beltramiEps * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal beltramiEps_pos.le, ENNReal.toReal_rpow]
  calc ‖beltramiSourceLp hμm hμb hsupp‖
      ≤ 2 * ‖(memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ‖ := hinv
    _ ≤ 2 * (beltramiEps * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hμ_L4 zero_le_two
    _ = 2 * beltramiEps * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) := by ring

/-- Uniform displacement and lower $1/2$-Hölder bounds for smooth Beltrami diffeomorphisms,
with constants depending ONLY on the support radius `R` (independent of `μ` and its
derivatives)! -/
theorem exists_uniform_beltramiSmooth_bounds (R : ℝ) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {μ : ℂ → ℂ} (hμ : ContDiff ℝ (∞ : ℕ∞ω) μ), HasCompactSupport μ →
        ∀ (hμb : ∀ z, ‖μ z‖ ≤ beltramiEps) (hμsupp : support μ ⊆ closedBall (0 : ℂ) R),
        let ψ := beltramiMap hμ.continuous.aestronglyMeasurable (.of_forall hμb) hμsupp
        (∀ w, ‖ψ w - w‖ ≤ C₀) ∧
        (∀ z₁ z₂,
          ‖z₁ - z₂‖ ≤ ‖ψ z₁ - ψ z₂‖ + C₁ * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨Ch, hCh_pos, hCh⟩ := exists_holder_cauchyTransform_memLp4
  set R0 := max R 0
  set V4 : ℝ := (volume (closedBall (0 : ℂ) R0)).toReal ^ (1 / 4 : ℝ)
  set K0 : ℝ :=
    Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (2 * R0 + 1)) (4 / 3) volume).toReal
  set C0 : ℝ := max (2 * beltramiEps * V4 * K0 + 2 * beltramiEps * V4 *
    (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) * Real.pi⁻¹) 1
  set R1 := R0 + C0
  set V4_1 : ℝ := (volume (closedBall (0 : ℂ) R1)).toReal ^ (1 / 4 : ℝ)
  set C1 : ℝ := Ch * (2 * beltramiEps * V4_1) + 1
  have hC0_pos : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC1_pos : 0 < C1 := by have := beltramiEps_pos; positivity
  refine ⟨C0, C1, hC0_pos, hC1_pos, fun {μ} hμ hμc hμb hμsupp ↦ ?_⟩
  intro ψ
  have hμm : AEStronglyMeasurable μ volume := hμ.continuous.aestronglyMeasurable
  have hμb_ae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps := .of_forall hμb
  have hμsupp0 : support μ ⊆ closedBall (0 : ℂ) R0 :=
    hμsupp.trans (closedBall_subset_closedBall (le_max_left R 0))
  have hh_norm : (eLpNorm (beltramiSource hμm hμb_ae hμsupp) 4 volume).toReal ≤
      2 * beltramiEps * V4 := by
    have h0 := toReal_eLpNorm_beltramiSource_le hμm hμb_ae hμsupp
    have hvol : (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) ≤ V4 := by
      refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
      exact ENNReal.toReal_mono measure_closedBall_lt_top.ne
        (measure_mono (closedBall_subset_closedBall (le_max_left R 0)))
    have hb0 : 0 ≤ 2 * beltramiEps := by have := beltramiEps_pos; positivity
    exact h0.trans (mul_le_mul_of_nonneg_left hvol hb0)
  have hdisp : ∀ w, ‖ψ w - w‖ ≤ C0 := by
    intro w
    have hsub : ψ w - w = cauchyTransform (beltramiSource hμm hμb_ae hμsupp) w := by
      dsimp only [ψ]; rw [beltramiMap_apply]; ring
    rw [hsub]
    set h := beltramiSource hμm hμb_ae hμsupp
    have hh_supp0 : support h ⊆ closedBall (0 : ℂ) R0 :=
      (support_beltramiSource_subset hμm hμb_ae hμsupp).trans
        (closedBall_subset_closedBall (le_max_left R 0))
    have hh_mem : MemLp h 4 volume := memLp_beltramiSource hμm hμb_ae hμsupp
    by_cases hw : w ∈ closedBall (0 : ℂ) (R0 + 1)
    · have hnb := norm_cauchyTransform_le (p := 4) (q := 4 / 3) four_thirds_lt_two
        hh_mem hh_supp0 hw
      have hK_eq : Real.pi⁻¹ *
          (eLpNorm (truncatedCauchyKernel (R0 + (R0 + 1))) (4 / 3) volume).toReal = K0 := by
        dsimp only [K0]; ring_nf
      rw [hK_eq] at hnb
      have hnn : 0 ≤ 2 * beltramiEps * V4 *
          (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) * Real.pi⁻¹ := by
        have := beltramiEps_pos; positivity
      calc ‖cauchyTransform h w‖
          ≤ K0 * (eLpNorm h 4 volume).toReal := hnb
        _ ≤ K0 * (2 * beltramiEps * V4) := mul_le_mul_of_nonneg_left hh_norm (by positivity)
        _ ≤ C0 := (by linarith : K0 * (2 * beltramiEps * V4) ≤
            2 * beltramiEps * V4 * K0 + 2 * beltramiEps * V4 *
              (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) * Real.pi⁻¹).trans
            (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hw
      have hh_int : Integrable h volume := by
        have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R0)) :=
          isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
        have h2 := (integrable_indicator_iff measurableSet_closedBall).2
          ((hh_mem.restrict (closedBall (0 : ℂ) R0)).integrable (by norm_num))
        rwa [indicator_eq_self.2 hh_supp0] at h2
      have hL1 : ∫ z, ‖h z‖ ∂volume ≤
          (eLpNorm h 4 volume).toReal *
            (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) := by
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (μ := volume.restrict (closedBall (0 : ℂ) R0)) (f := h) (p := 1) (q := 4)
          (by norm_num) hh_mem.aestronglyMeasurable.restrict
        have h1eq : ∫ z, ‖h z‖ ∂volume =
            (eLpNorm h 1 (volume.restrict (closedBall (0 : ℂ) R0))).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hh_mem.aestronglyMeasurable.restrict]
          simp_rw [← ofReal_norm]
          rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            hh_mem.aestronglyMeasurable.restrict.norm]
          symm
          rw [← integral_indicator measurableSet_closedBall]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          by_cases hmem : z ∈ closedBall (0 : ℂ) R0
          · simp [indicator_of_mem hmem]
          · have hz0 : h z = 0 := notMem_support.mp fun h0 ↦ hmem (hh_supp0 h0)
            simp [hz0, indicator_of_notMem hmem]
        have h4le : eLpNorm h 4 (volume.restrict (closedBall (0 : ℂ) R0)) ≤
            eLpNorm h 4 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal : ℝ) = 3 / 4 := by
          norm_num
        rw [Measure.restrict_apply_univ, hexp] at hcomp
        have hfin : eLpNorm h 4 volume *
            (volume (closedBall (0 : ℂ) R0)) ^ (3 / 4 : ℝ) ≠ ⊤ :=
          ENNReal.mul_ne_top hh_mem.eLpNorm_lt_top.ne
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
        rw [h1eq]
        calc (eLpNorm h 1 (volume.restrict (closedBall (0 : ℂ) R0))).toReal
            ≤ (eLpNorm h 4 volume *
                (volume (closedBall (0 : ℂ) R0)) ^ (3 / 4 : ℝ)).toReal :=
              ENNReal.toReal_mono hfin (hcomp.trans (mul_le_mul_left h4le _))
          _ = (eLpNorm h 4 volume).toReal *
                (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_rpow]
      have hbd : ‖cauchyTransform h w‖ ≤ Real.pi⁻¹ * ∫ z, ‖h z‖ ∂volume := by
        rw [cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∫ z, (w - z)⁻¹ • h z‖
            ≤ ∫ z, ‖(w - z)⁻¹ • h z‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z, ‖h z‖ := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hh_int.norm
                (.of_forall fun z ↦ ?_)
              dsimp only
              by_cases hmem : z ∈ closedBall (0 : ℂ) R0
              · rw [mem_closedBall_zero_iff] at hmem
                rw [norm_smul, norm_inv]
                have hge1 : 1 ≤ ‖w - z‖ := by
                  have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
                    have := norm_add_le (w - z) z; simpa using this
                  linarith
                calc ‖w - z‖⁻¹ * ‖h z‖ ≤ 1 * ‖h z‖ :=
                      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge1) (norm_nonneg _)
                  _ = ‖h z‖ := one_mul _
              · have hz0 : h z = 0 := notMem_support.mp fun h0 ↦ hmem (hh_supp0 h0)
                simp [hz0]
      have hnn1 : 0 ≤ 2 * beltramiEps * V4 * K0 := by have := beltramiEps_pos; positivity
      calc ‖cauchyTransform h w‖
          ≤ Real.pi⁻¹ * ∫ z, ‖h z‖ ∂volume := hbd
        _ ≤ Real.pi⁻¹ * ((eLpNorm h 4 volume).toReal *
              (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ ≤ Real.pi⁻¹ * ((2 * beltramiEps * V4) *
              (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ)) := by
            gcongr
        _ ≤ C0 := (by linarith : Real.pi⁻¹ * ((2 * beltramiEps * V4) *
              (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ)) ≤
            2 * beltramiEps * V4 * K0 + 2 * beltramiEps * V4 *
              (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) * Real.pi⁻¹).trans
            (le_max_left _ _)
  obtain ⟨e, he_eq, hφ_c1, hφ_b, hφ_supp⟩ := exists_beltramiSmoothHomeo hμ hμc hμb hμsupp
  set φ := e.symm
  have hψφ_all : ∀ w, ψ (φ w) = w := fun w ↦ by
    dsimp only [ψ]; rw [← he_eq (φ w)]; exact e.apply_symm_apply w
  have hφψ_all : ∀ z, φ (ψ z) = z := fun z ↦ by
    dsimp only [ψ]; rw [← he_eq z]; exact e.symm_apply_apply z
  set ν : ℂ → ℂ := fun w ↦
    if wirtingerDeriv φ w 1 = 0 then 0
    else conjWirtingerDeriv φ w 1 / wirtingerDeriv φ w 1
  have hν_eq : ∀ w, conjWirtingerDeriv φ w 1 = ν w * wirtingerDeriv φ w 1 := fun w ↦ by
    dsimp only [ν]
    by_cases h0 : wirtingerDeriv φ w 1 = 0
    · simp only [h0, ↓reduceIte, zero_mul]
      have hb := hφ_b w
      rw [h0, norm_zero, mul_zero] at hb
      exact norm_le_zero_iff.mp hb
    · simp only [h0, ↓reduceIte, div_mul_cancel₀ _ h0]
  have hν_b : ∀ w, ‖ν w‖ ≤ beltramiEps := fun w ↦ by
    dsimp only [ν]
    by_cases h0 : wirtingerDeriv φ w 1 = 0
    · simp [h0, beltramiEps_pos.le]
    · simp only [h0, ↓reduceIte, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr (hφ_b w)
  have hν_supp : support ν ⊆ closedBall (0 : ℂ) R1 := fun w hw ↦ by
    by_contra hnot
    apply hw
    dsimp only [ν]
    have hz_out : φ w ∉ closedBall (0 : ℂ) R := fun hz ↦ hnot (by
      rw [mem_closedBall_zero_iff] at hz ⊢
      have hd := hdisp (φ w)
      rw [hψφ_all w] at hd
      have htri : ‖w‖ ≤ ‖φ w‖ + ‖w - φ w‖ := by
        have := norm_add_le (φ w) (w - φ w); simpa using this
      linarith [le_max_left R 0])
    simp [hφ_supp w hz_out]
  have hν_meas : AEStronglyMeasurable ν volume := by
    have hd := hφ_c1.continuous_fderiv one_ne_zero
    have h1 : Continuous (fun w ↦ wirtingerDeriv φ w 1) := by
      simp only [wirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
    have h2 : Continuous (fun w ↦ conjWirtingerDeriv φ w 1) := by
      simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (isClosed_singleton.preimage h1 |>.measurableSet)
      measurable_const (h2.measurable.div h1.measurable)
  have hφ_inf : Tendsto (fun w ↦ φ w - w) (cobounded ℂ) (𝓝 0) := by
    have hψ_inf :=
      (contDiff_two_and_wirtingerDeriv_ne_zero_of_smooth hμ hμc hμb hμsupp).2.2.2
    rw [Metric.tendsto_nhds] at hψ_inf ⊢
    intro ε hε
    obtain ⟨R₂, _, hR₂⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp (hψ_inf ε hε)
    refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mpr
      ⟨max R₂ 0 + C0, trivial, fun w hw ↦ ?_⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    have hφ_out : φ w ∉ closedBall (0 : ℂ) R₂ := by
      rw [mem_closedBall_zero_iff, not_le]
      have hd := hdisp (φ w); rw [hψφ_all w] at hd
      have htri : ‖w‖ ≤ ‖φ w‖ + ‖w - φ w‖ := by
        have := norm_add_le (φ w) (w - φ w); simpa using this
      linarith [le_max_left R₂ 0]
    have hlt := hR₂ hφ_out
    rw [dist_zero_right] at hlt ⊢
    change ‖ψ (φ w) - φ w‖ < ε at hlt
    rwa [hψφ_all w, norm_sub_rev] at hlt
  have hφ_eq :=
    beltramiMap_eq_of_contDiff hν_meas (.of_forall hν_b) hν_supp hφ_c1 hφ_inf hν_eq
  have hν_L4 : (eLpNorm (beltramiSource hν_meas (.of_forall hν_b) hν_supp) 4 volume).toReal ≤
      2 * beltramiEps * V4_1 :=
    toReal_eLpNorm_beltramiSource_le hν_meas (.of_forall hν_b) hν_supp
  refine ⟨hdisp, fun z₁ z₂ ↦ ?_⟩
  set Pν := cauchyTransform (beltramiSource hν_meas (.of_forall hν_b) hν_supp)
  have hh_bd := hCh (memLp_beltramiSource hν_meas (.of_forall hν_b) hν_supp)
    (support_beltramiSource_subset hν_meas (.of_forall hν_b) hν_supp) (ψ z₁) (ψ z₂)
  have hnn : 0 ≤ ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hPν_bd : ‖Pν (ψ z₁) - Pν (ψ z₂)‖ ≤ C1 * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ) :=
    calc ‖Pν (ψ z₁) - Pν (ψ z₂)‖
        ≤ Ch * (eLpNorm (beltramiSource hν_meas (.of_forall hν_b) hν_supp) 4 volume).toReal *
            ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ) := hh_bd
      _ ≤ Ch * (2 * beltramiEps * V4_1) * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ C1 * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ) := by gcongr; dsimp only [C1]; linarith
  calc ‖z₁ - z₂‖
      = ‖φ (ψ z₁) - φ (ψ z₂)‖ := by rw [hφψ_all z₁, hφψ_all z₂]
    _ = ‖(ψ z₁ + Pν (ψ z₁)) - (ψ z₂ + Pν (ψ z₂))‖ := by
          rw [hφ_eq (ψ z₁), hφ_eq (ψ z₂), beltramiMap_apply, beltramiMap_apply]
    _ = ‖(ψ z₁ - ψ z₂) + (Pν (ψ z₁) - Pν (ψ z₂))‖ := by ring_nf
    _ ≤ ‖ψ z₁ - ψ z₂‖ + ‖Pν (ψ z₁) - Pν (ψ z₂)‖ := norm_add_le _ _
    _ ≤ ‖ψ z₁ - ψ z₂‖ + C1 * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ) := add_le_add le_rfl hPν_bd

end Dynamics
