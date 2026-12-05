module

public import PaperLib.Analysis.PDE.HyperbolicGTV.BressanMarson
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Sharpness of $L^1$-Path Continuity in Regular Variations for Hyperbolic Conservation Laws

In Bressan and Marson's variational calculus for discontinuous solutions of strictly hyperbolic
conservation laws (Bressan and Marson 1995, *Comm. Partial Differential Equations* 20(9-10),
1491–1552, Section 2), a *Regular Variation* $\varepsilon \mapsto (\gamma(\varepsilon),
x^\varepsilon)$ on $[0, \varepsilon_0]$ is required to be a Lipschitz continuous path into
$u + L^1(\mathbb{R}; \mathbb{R}^n)$ in addition to enjoying continuous jump locations
$\varepsilon \mapsto x_\alpha^\varepsilon$ and a uniform spatial piecewise Lipschitz bound $L$.

This module proves, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external megatheorems, that the $L^1$-continuity / $L^1$-Lipschitz path
condition on $\varepsilon \mapsto \gamma(\varepsilon)$ is **indispensable** for short-time
generalized tangent vector (GTV) existence:

1. **Pointwise-slice relaxation (`IsPointwiseLipschitzRV`)**: Dropping the $L^1$-Lipschitz path
   bound from `IsRegularVariation` while retaining $\gamma(0) = u$, $x^0 = x_J$, continuity of
   $\varepsilon \mapsto x_\alpha^\varepsilon$ on $[0, \varepsilon_0]$, and a uniform spatial
   piecewise Lipschitz constant $L$ allows compactly supported $O(\varepsilon^2)$ perturbations
   modulated by $\varepsilon^2 \mathbf{1}_{\mathbb{Q}}(\varepsilon)$ (`rationalSqIndicator`) that
   still satisfy `GeneratesGTV` at $\varepsilon = 0^+$ with $(\bar{v}, \bar{\xi}) = (0, 0)$ yet are
   discontinuous in $L^1(\mathbb{R})$ at every $\varepsilon > 0$.
2. **Burgers + Baire-Category obstruction**: For scalar Burgers' equation
   $\partial_t u + \partial_x(u^2 / 2) = 0$ around the stationary compressive Lax shock
   $u^- = 1$, $u^+ = -1$, $x_0(t) \equiv 0$, perturbing the left state on a compact tent collar by
   $\varepsilon^2 \mathbf{1}_{\mathbb{Q}}(\varepsilon)$ satisfies `IsBressanMarsonHyperbolicSystem`,
   `IsAdmissiblePiecewiseLipschitzShockSolution`, `IsPointwiseLipschitzRV`, `GeneratesGTV`, compact
   interior range, and single-shock Rankine–Hugoniot/Lax admissibility for every
   $\varepsilon \in [0, 1/2]$. Yet any perturbed shock family $(u^\varepsilon, x^\varepsilon)$ on
   $[0, \tau_0] \times [0, \varepsilon_1]$ must satisfy $x^\varepsilon(0) = 0$ and
   $\partial_t^+ x^\varepsilon(0) = \varepsilon^2 \mathbf{1}_{\mathbb{Q}}(\varepsilon) / 2$, so its
   secant velocities $x^\varepsilon(t_k) / t_k$ ($t_k = \tau_0 / (k + 2)$) cannot be continuous in
   $\varepsilon$ on $[0, \varepsilon_1]$ by the Baire Category Theorem on $(\varepsilon_1 / 2,
   \varepsilon_1)$.

## Main declarations

- **Pointwise-slice regular-variation relaxation and characterization**:
  `IsPointwiseLipschitzRV`, `isPointwiseLipschitzRV_iff`,
  `IsRegularVariation.isPointwiseLipschitzRV`,
  `isRegularVariation_iff_pointwiseLipschitzRV_and_l1Lipschitz`,
  `exists_not_isPointwiseLipschitzRV`.
- **Rational-indicator collar perturbation on scalar Burgers' equation**:
  `rationalSqIndicator`, `collarTentRamp`, `burgersRationalTentVariation`,
  `not_isRegularVariation_burgersRationalTentVariation`,
  `exists_isPointwiseLipschitzRV_generatesGTV_not_isRegularVariation`.
- **Baire-category refutation of short-time shock evolution without $L^1$-path continuity**:
  `not_exists_shortTime_shockEvolution_burgersRationalTent`,
  `not_forall_shortTime_gtv_existence_of_isPointwiseLipschitzRV`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Interval
open PaperLib.Analysis.PDE.HyperbolicGTV

namespace PaperLib.PDE.HyperbolicGTV

/-! ### Section 1: Pointwise-Slice Relaxation of Regular Variations -/

section PointwiseLipschitzRV

variable {n N : ℕ}

/-- Pointwise-slice relaxation of `IsRegularVariation` omitting the $L^1$-Lipschitz path condition
on $\varepsilon \mapsto \gamma(\varepsilon)$: requires $\varepsilon_0 > 0$, $\gamma(0) = u$,
$x^0 = x_J$, continuity of each jump-location curve $\varepsilon \mapsto x_\alpha^\varepsilon$ on
$[0, \varepsilon_0]$, and a uniform spatial piecewise Lipschitz constant $L$ across
$\varepsilon \in [0, \varepsilon_0]$. -/
@[expose] def IsPointwiseLipschitzRV (ε₀ : ℝ) (u : ℝ → Fin n → ℝ) (xJ : Fin N → ℝ)
    (γ : ℝ → ℝ → Fin n → ℝ) (xEps : ℝ → Fin N → ℝ) : Prop :=
  0 < ε₀ ∧ γ 0 = u ∧ xEps 0 = xJ ∧
    (∀ α : Fin N, ContinuousOn (fun ε ↦ xEps ε α) (Icc 0 ε₀)) ∧
    ∃ L : ℝ≥0, ∀ ε ∈ Icc 0 ε₀, IsPiecewiseLipschitzWithJumps L (xEps ε) (γ ε)

@[grind =]
lemma isPointwiseLipschitzRV_iff {ε₀ : ℝ} {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ} :
    IsPointwiseLipschitzRV ε₀ u xJ γ xEps ↔
      0 < ε₀ ∧ γ 0 = u ∧ xEps 0 = xJ ∧
        (∀ α : Fin N, ContinuousOn (fun ε ↦ xEps ε α) (Icc 0 ε₀)) ∧
        ∃ L : ℝ≥0, ∀ ε ∈ Icc 0 ε₀, IsPiecewiseLipschitzWithJumps L (xEps ε) (γ ε) := Iff.rfl

/-- Every Bressan–Marson `IsRegularVariation` satisfies `IsPointwiseLipschitzRV`. -/
lemma IsRegularVariation.isPointwiseLipschitzRV {ε₀ : ℝ} {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    (h : IsRegularVariation ε₀ u xJ γ xEps) :
    IsPointwiseLipschitzRV ε₀ u xJ γ xEps := by
  rw [isRegularVariation_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Exact decomposition of `IsRegularVariation` into `IsPointwiseLipschitzRV` plus the
$L^1$-Lipschitz path condition on $[0, \varepsilon_0]$. -/
theorem isRegularVariation_iff_pointwiseLipschitzRV_and_l1Lipschitz
    {ε₀ : ℝ} {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ} :
    IsRegularVariation ε₀ u xJ γ xEps ↔
      IsPointwiseLipschitzRV ε₀ u xJ γ xEps ∧
        ∃ L_path : ℝ≥0, ∀ ε₁ ∈ Icc 0 ε₀, ∀ ε₂ ∈ Icc 0 ε₀,
          Integrable (fun x : ℝ ↦ ‖γ ε₁ x - γ ε₂ x‖) ∧
          (∫ x : ℝ, ‖γ ε₁ x - γ ε₂ x‖) ≤ L_path * |ε₁ - ε₂| := by
  rw [isRegularVariation_iff, isPointwiseLipschitzRV_iff]
  tauto

/-- Non-tautology negative witness for `IsPointwiseLipschitzRV`. -/
theorem exists_not_isPointwiseLipschitzRV :
    ∃ (ε₀ : ℝ) (u : ℝ → Fin 1 → ℝ) (xJ : Fin 1 → ℝ)
      (γ : ℝ → ℝ → Fin 1 → ℝ) (xEps : ℝ → Fin 1 → ℝ),
      ¬ IsPointwiseLipschitzRV ε₀ u xJ γ xEps :=
  ⟨0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun h ↦ lt_irrefl 0 h.1⟩

end PointwiseLipschitzRV

/-! ### Section 2: Scalar Burgers System and Rational-Indicator Collar Perturbation -/

section BurgersRationalTentCounterexample

private noncomputable def burgersSharpFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (u 0) ^ 2 / 2

private def burgersSharpG : Set (Fin 1 → ℝ) := Set.univ

private def burgersSharpUK : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ ↦ Ioo (-10 : ℝ) 10)

private def burgersSharpK : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ ↦ Icc (-5 : ℝ) 5)

private def burgersSharpK0 : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ ↦ Icc (-3 : ℝ) 3)

private noncomputable def burgersSharpLamAvg : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
  fun _ p ↦ (p.1 0 + p.2 0) / 2

private def burgersSharpOneVec : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ :=
  fun _ _ _ ↦ 1

private def burgersSharpUMinus : Fin 1 → ℝ := fun _ ↦ 1

private def burgersSharpUPlus : Fin 1 → ℝ := fun _ ↦ -1

private lemma jacobianMatrix_burgersSharpFlux (u : Fin 1 → ℝ) :
    jacobianMatrix burgersSharpFlux u = Matrix.of (fun _ _ ↦ u 0) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, jacobianMatrix_apply]
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (u 0) (u 0) := by
    convert (hasDerivAt_pow 2 (u 0)).div_const 2 using 1
    ring
  have hcomp : HasFDerivAt (fun v : Fin 1 → ℝ ↦ burgersSharpFlux v 0)
      ((ContinuousLinearMap.toSpanSingleton ℝ (u 0)).comp proj0) u := by
    simpa [Function.comp_def, burgersSharpFlux, proj0] using
      hsq.hasFDerivAt.comp u (proj0.hasFDerivAt (x := u))
  rw [hcomp.fderiv]
  simp [proj0]

private lemma averagedJacobian_burgersSharpFlux (uPlus uMinus : Fin 1 → ℝ) :
    averagedJacobian (jacobianMatrix burgersSharpFlux) uPlus uMinus =
      Matrix.of (fun _ _ ↦ (uPlus 0 + uMinus 0) / 2) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, averagedJacobian_apply]
  simp_rw [jacobianMatrix_burgersSharpFlux, Matrix.of_apply, segmentPoint_apply]
  let G : ℝ → ℝ := fun θ ↦ uMinus 0 * θ + (uPlus 0 - uMinus 0) * θ ^ 2 / 2
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (θ * uPlus 0 + (1 - θ) * uMinus 0) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ uMinus 0 * τ) (uMinus 0 * 1) θ :=
      (hasDerivAt_id θ).const_mul (uMinus 0)
    have h2 : HasDerivAt (fun τ : ℝ ↦ (uPlus 0 - uMinus 0) * τ ^ 2 / 2)
        ((uPlus 0 - uMinus 0) * (2 * θ ^ 1) / 2) θ := by
      simpa [mul_div_assoc] using ((hasDerivAt_pow 2 θ).const_mul (uPlus 0 - uMinus 0)).div_const 2
    convert h1.add h2 using 1
    ring
  have hcont : ContinuousOn (fun θ : ℝ ↦ θ * uPlus 0 + (1 - θ) * uMinus 0) (Set.uIcc 0 1) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [G]
  ring

private lemma isBressanMarsonHyperbolicSystem_burgersSharp :
    IsBressanMarsonHyperbolicSystem 1 burgersSharpFlux burgersSharpG burgersSharpUK burgersSharpK
      burgersSharpLamAvg burgersSharpOneVec burgersSharpOneVec := by
  rw [isBressanMarsonHyperbolicSystem_iff]
  have hUK_open : IsOpen burgersSharpUK :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hUK_conv : Convex ℝ burgersSharpUK :=
    convex_pi fun _ _ ↦ convex_Ioo _ _
  have hK_comp : IsCompact burgersSharpK :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_conv : Convex ℝ burgersSharpK :=
    convex_pi fun _ _ ↦ convex_Icc _ _
  have hK_sub : burgersSharpK ⊆ burgersSharpUK :=
    Set.pi_mono fun _ _ ↦ Icc_subset_Ioo (by norm_num) (by norm_num)
  have hf_c3 : ContDiffOn ℝ 3 burgersSharpFlux burgersSharpG := by
    have hf : ContDiff ℝ 3 burgersSharpFlux :=
      contDiff_pi.mpr fun _ ↦ ((contDiff_pi.mp contDiff_id 0).pow 2).div_const 2
    exact hf.contDiffOn
  refine ⟨le_rfl, isOpen_univ, hUK_open, hUK_conv, subset_univ _, hK_comp, hK_conv, hK_sub, hf_c3,
    ?_, ?_, ?_, ?_⟩
  · intro p _
    rw [averagedJacobian_burgersSharpFlux, isStrictlyHyperbolicAt_iff]
    refine ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne, fun i ↦ ?_, fun i ↦ ?_,
      fun i ↦ ?_⟩
    · rw [isLeftEigenpair_iff]
      refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      ext j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [burgersSharpOneVec, burgersSharpLamAvg, Matrix.vecMul, dotProduct]
    · rw [isRightEigenpair_iff]
      refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      ext j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [burgersSharpOneVec, burgersSharpLamAvg, Matrix.mulVec, dotProduct]
    · rw [Subsingleton.elim i 0]
      simp [burgersSharpOneVec, dotProduct]
  · intro i
    rw [Subsingleton.elim i 0]
    have hlam : ContDiff ℝ 2 (burgersSharpLamAvg 0) :=
      ((contDiff_pi.mp contDiff_fst 0).add (contDiff_pi.mp contDiff_snd 0)).div_const 2
    exact ⟨hlam.contDiffOn, contDiffOn_const, contDiffOn_const⟩
  · exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  · intro i
    rw [Subsingleton.elim i 0]
    left
    intro u _
    have hfun : (fun v : Fin 1 → ℝ ↦ burgersSharpLamAvg 0 (v, v)) = fun v ↦ v 0 := by
      ext v; simp [burgersSharpLamAvg]
    rw [hfun]
    let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    have hfd : HasFDerivAt (fun v : Fin 1 → ℝ ↦ v 0) proj0 u := proj0.hasFDerivAt (x := u)
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    simp [proj0, burgersSharpOneVec]

private noncomputable def burgersSharpUBar (x : ℝ) : Fin 1 → ℝ :=
  translatingJumpProfile burgersSharpUMinus burgersSharpUPlus 0 x

private noncomputable def burgersSharpU (_ : ℝ) (x : ℝ) : Fin 1 → ℝ :=
  burgersSharpUBar x

private def burgersSharpXJ (_ : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 0

private lemma isAdmissible_burgersSharp_jump (q : ℝ) (hq : 0 ≤ q) :
    IsAdmissibleSimpleDiscontinuity burgersSharpFlux burgersSharpLamAvg
      burgersSharpOneVec burgersSharpOneVec 0 (q / 2) burgersSharpUPlus (fun _ ↦ 1 + q) := by
  rw [isAdmissibleSimpleDiscontinuity_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [burgersSharpLamAvg, burgersSharpUPlus]
  · rw [satisfiesAveragedRankineHugoniot_iff, averagedJacobian_burgersSharpFlux]
    ext i
    rw [Subsingleton.elim i 0]
    simp [Matrix.mulVec, dotProduct, burgersSharpUPlus]
  · simp only [burgersSharpOneVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
      burgersSharpUPlus, one_mul]
    linarith
  · simp only [burgersSharpLamAvg, burgersSharpUPlus]
    linarith
  · simp only [burgersSharpLamAvg]
    linarith
  · refine linearIndependent_shockLopatinskiiBasis_fin_one burgersSharpOneVec 0 (fun h ↦ ?_)
    have h0 := congrFun h 0
    simp only [burgersSharpUPlus] at h0
    linarith

private lemma burgersSharpU_eventually_const {q : ℝ × ℝ} (hne : q.2 ≠ 0) :
    (fun p : ℝ × ℝ ↦ burgersSharpU p.1 p.2) =ᶠ[𝓝 q] fun _ ↦ burgersSharpU q.1 q.2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
    filter_upwards [hopen.mem_nhds hlt] with p hp
    change translatingJumpProfile burgersSharpUMinus burgersSharpUPlus 0 p.2 =
      translatingJumpProfile burgersSharpUMinus burgersSharpUPlus 0 q.2
    rw [translatingJumpProfile_of_lt hp, translatingJumpProfile_of_lt hlt]
  · have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [hopen.mem_nhds hgt] with p hp
    change translatingJumpProfile burgersSharpUMinus burgersSharpUPlus 0 p.2 =
      translatingJumpProfile burgersSharpUMinus burgersSharpUPlus 0 q.2
    rw [translatingJumpProfile_of_ge (le_of_lt hp), translatingJumpProfile_of_ge (le_of_lt hgt)]

private lemma isAdmissibleShockSolution_burgersSharp :
    IsAdmissiblePiecewiseLipschitzShockSolution burgersSharpFlux burgersSharpK burgersSharpLamAvg
      burgersSharpOneVec burgersSharpOneVec (fun _ : Fin 1 ↦ (0 : Fin 1)) 1
      burgersSharpU burgersSharpUBar burgersSharpXJ
      (fun _ _ ↦ burgersSharpUPlus) (fun _ _ ↦ burgersSharpUMinus) := by
  rw [isAdmissiblePiecewiseLipschitzShockSolution_iff]
  refine ⟨zero_lt_one, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, fun _ ↦ contDiffOn_const, ?_⟩
  · intro _ _ x _ _
    dsimp [burgersSharpU, burgersSharpUBar]
    rw [translatingJumpProfile_def]
    split_ifs <;> simp only [burgersSharpUMinus, burgersSharpUPlus, mem_Icc] <;> norm_num
  · refine ⟨0, fun _ _ ↦ ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne, ?_⟩⟩
    intro a b hab x hx y hy
    have hsame : burgersSharpUBar x = burgersSharpUBar y := by
      by_cases hxc : x < 0
      · have hyc : y < 0 := by
          by_contra hcy; push Not at hcy
          exact hab 0 ⟨lt_trans hx.1 hxc, lt_of_le_of_lt hcy hy.2⟩
        simp [burgersSharpUBar, translatingJumpProfile_of_lt hxc, translatingJumpProfile_of_lt hyc]
      · have hyc : ¬ y < 0 := fun hlt ↦ by
          push Not at hxc
          exact hab 0 ⟨lt_trans hy.1 hlt, lt_of_le_of_lt hxc hx.2⟩
        simp [burgersSharpUBar, translatingJumpProfile_of_ge (not_lt.mp hxc),
          translatingJumpProfile_of_ge (not_lt.mp hyc)]
    change edist (burgersSharpUBar x) (burgersSharpUBar y) ≤ ↑(0 : ℝ≥0) * edist x y
    simp [hsame]
  · intro q hq
    exact (continuousAt_const.congr_of_eventuallyEq
      (burgersSharpU_eventually_const (hq.2 0))).continuousWithinAt
  · intro K_st hK_sub hK_comp
    rcases K_st.eq_empty_or_nonempty with rfl | hne_st
    · exact ⟨0, lipschitzOnWith_empty 0 _⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hK_comp.exists_isMinOn hne_st continuous_snd.abs.continuousOn
      have hm_pos : 0 < |q₀.2| := abs_pos.mpr ((hK_sub hq₀).2 0)
      let C_real : ℝ := dist burgersSharpUMinus burgersSharpUPlus / (2 * |q₀.2|)
      have hC_nn : 0 ≤ C_real := by positivity
      refine ⟨⟨C_real, hC_nn⟩, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
      change dist (burgersSharpUBar p.2) (burgersSharpUBar q.2) ≤ C_real * dist p q
      by_cases hside : (p.2 < 0 ↔ q.2 < 0)
      · have heq : burgersSharpUBar p.2 = burgersSharpUBar q.2 := by
          by_cases hplt : p.2 < 0
          · simp [burgersSharpUBar, translatingJumpProfile_of_lt hplt,
              translatingJumpProfile_of_lt (hside.mp hplt)]
          · have hqlt : ¬ q.2 < 0 := fun h ↦ hplt (hside.mpr h)
            simp [burgersSharpUBar, translatingJumpProfile_of_ge (not_lt.mp hplt),
              translatingJumpProfile_of_ge (not_lt.mp hqlt)]
        rw [heq, dist_self]
        exact mul_nonneg hC_nn dist_nonneg
      · have hdu : dist (burgersSharpUBar p.2) (burgersSharpUBar q.2) ≤
            dist burgersSharpUMinus burgersSharpUPlus := by
          dsimp [burgersSharpUBar]; rw [translatingJumpProfile_def, translatingJumpProfile_def]
          split_ifs <;> simp [dist_comm]
        have hp_min : |q₀.2| ≤ |p.2| := hmin hp
        have hq_min : |q₀.2| ≤ |q.2| := hmin hq
        have hp_ne : p.2 ≠ 0 := (hK_sub hp).2 0
        have hq_ne : q.2 ≠ 0 := (hK_sub hq).2 0
        have hopp : 2 * |q₀.2| ≤ |p.2 - q.2| := by
          rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
          · have hq_pos : 0 < q.2 := by
              rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
              · exfalso; exact hside ⟨fun _ ↦ hq_neg, fun _ ↦ hp_neg⟩
              · exact hq_pos
            have hpm : |q₀.2| ≤ -p.2 := by simpa [abs_of_neg hp_neg] using hp_min
            have hqm : |q₀.2| ≤ q.2 := by simpa [abs_of_pos hq_pos] using hq_min
            have hsub : |p.2 - q.2| = q.2 - p.2 := by
              rw [abs_of_neg (by linarith)]
              ring
            linarith
          · have hq_neg : q.2 < 0 := by
              rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
              · exact hq_neg
              · exfalso; exact hside ⟨fun h ↦ absurd h (not_lt.mpr hp_pos.le),
                  fun h ↦ absurd h (not_lt.mpr hq_pos.le)⟩
            have hpm : |q₀.2| ≤ p.2 := by simpa [abs_of_pos hp_pos] using hp_min
            have hqm : |q₀.2| ≤ -q.2 := by simpa [abs_of_neg hq_neg] using hq_min
            have hsub : |p.2 - q.2| = p.2 - q.2 := abs_of_pos (by linarith)
            linarith
        have hd2 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_right _ _
        have h1_le : 1 ≤ dist p q / (2 * |q₀.2|) :=
          (one_le_div (by positivity)).mpr (hopp.trans hd2)
        calc
          dist (burgersSharpUBar p.2) (burgersSharpUBar q.2)
              ≤ dist burgersSharpUMinus burgersSharpUPlus * 1 := by rw [mul_one]; exact hdu
          _ ≤ dist burgersSharpUMinus burgersSharpUPlus * (dist p q / (2 * |q₀.2|)) :=
                mul_le_mul_of_nonneg_left h1_le dist_nonneg
          _ = C_real * dist p q := by dsimp [C_real]; ring
  · have hline_null : volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
      have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 = 0} :=
        (isClosed_eq continuous_snd continuous_const).measurableSet
      change (volume.prod volume) {q : ℝ × ℝ | q.2 = 0} = 0
      rw [Measure.prod_apply hmeas]
      have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' {q : ℝ × ℝ | q.2 = 0}) = 0 := fun t ↦ by
        have hpre : Prod.mk t ⁻¹' {q : ℝ × ℝ | q.2 = 0} = {(0 : ℝ)} := by ext x; simp
        rw [hpre, measure_singleton]
      simp_rw [hslice]; simp
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hline_null] with q hq i
    have hne : q.2 ≠ 0 := hq
    have hdt : HasDerivAt (fun t ↦ burgersSharpU t q.2 i) 0 q.1 :=
      hasDerivAt_const q.1 (burgersSharpUBar q.2 i)
    have hx_ev : (fun x ↦ burgersSharpFlux (burgersSharpU q.1 x) i) =ᶠ[𝓝 q.2]
        fun _ ↦ burgersSharpFlux (burgersSharpU q.1 q.2) i := by
      have hcont : ContinuousAt (fun x : ℝ ↦ (q.1, x)) q.2 :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.eventually (burgersSharpU_eventually_const hne)] with x hx
      exact congrFun (congrArg burgersSharpFlux hx) i
    have hdx :=
      (hasDerivAt_const q.2 (burgersSharpFlux (burgersSharpU q.1 q.2) i)).congr_of_eventuallyEq
        hx_ev
    exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv, add_zero]⟩
  · intro t ht α
    rw [Subsingleton.elim α 0]
    have htr_plus : Tendsto (fun x ↦ burgersSharpU t x) (𝓝[>] 0) (𝓝 burgersSharpUPlus) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (translatingJumpProfile_of_ge (le_of_lt hx)).symm
    have htr_minus : Tendsto (fun x ↦ burgersSharpU t x) (𝓝[<] 0) (𝓝 burgersSharpUMinus) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (translatingJumpProfile_of_lt hx).symm
    have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) t = 0 :=
      (hasDerivWithinAt_const t (Icc 0 1) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    refine ⟨htr_plus, htr_minus, ?_⟩
    dsimp [burgersSharpXJ]
    rw [hd0]
    have h0 : (0 : ℝ) = 0 / 2 := by norm_num
    have hm : burgersSharpUMinus = fun _ ↦ 1 + (0 : ℝ) := by ext; simp [burgersSharpUMinus]
    rw [h0, hm]
    exact isAdmissible_burgersSharp_jump 0 le_rfl

/-- Rational quadratic amplitude $q(\varepsilon) \coloneqq \varepsilon^2 \mathbf{1}_{\mathbb{Q}}
(\varepsilon)$, equal to $0$ on irrational parameters and $\varepsilon^2$ on rational parameters:
$O(\varepsilon^2)$ at $\varepsilon = 0$ yet discontinuous at every non-zero parameter. -/
@[expose] noncomputable def rationalSqIndicator (ε : ℝ) : ℝ :=
  (Set.range ((↑) : ℚ → ℝ)).indicator (fun z ↦ z ^ 2) ε

/-- Explicit indicator formula for `rationalSqIndicator`. -/
lemma rationalSqIndicator_def (ε : ℝ) :
    rationalSqIndicator ε = (Set.range ((↑) : ℚ → ℝ)).indicator (fun z ↦ z ^ 2) ε := rfl

@[simp]
lemma rationalSqIndicator_ratCast (r : ℚ) : rationalSqIndicator (r : ℝ) = (r : ℝ) ^ 2 := by
  rw [rationalSqIndicator_def, Set.indicator_of_mem (Set.mem_range_self (f := ((↑) : ℚ → ℝ)) r)]

@[simp]
lemma rationalSqIndicator_zero : rationalSqIndicator 0 = 0 := by
  simpa using rationalSqIndicator_ratCast 0

@[simp]
lemma rationalSqIndicator_of_irrational {z : ℝ} (hz : Irrational z) :
    rationalSqIndicator z = 0 := by
  have hnot : z ∉ Set.range ((↑) : ℚ → ℝ) := hz
  rw [rationalSqIndicator_def, Set.indicator_of_notMem hnot]

/-- Nonnegativity of `rationalSqIndicator`. -/
lemma rationalSqIndicator_nonneg (ε : ℝ) : 0 ≤ rationalSqIndicator ε :=
  Set.indicator_nonneg (fun z _ ↦ sq_nonneg z) ε

/-- Quadratic upper bound `rationalSqIndicator ε ≤ ε ^ 2`. -/
lemma rationalSqIndicator_le_sq (ε : ℝ) : rationalSqIndicator ε ≤ ε ^ 2 := by
  rw [rationalSqIndicator_def]
  by_cases h : ε ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg ε

/-- Piecewise-linear $1$-Lipschitz left-collar ramp $\psi(x) \coloneqq \max(0, \min(1, x + 2))$,
vanishing for $x \le -2$ and equal to $1$ on $[-1, \infty)$. -/
@[expose] def collarTentRamp (x : ℝ) : ℝ :=
  max 0 (min 1 (x + 2))

lemma collarTentRamp_def (x : ℝ) : collarTentRamp x = max 0 (min 1 (x + 2)) := rfl

/-- Unit-interval bounds $0 \le \psi(x) \le 1$ on `collarTentRamp`. -/
lemma collarTentRamp_bounds (x : ℝ) : 0 ≤ collarTentRamp x ∧ collarTentRamp x ≤ 1 := by
  unfold collarTentRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma collarTentRamp_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : collarTentRamp x = 0 := by
  unfold collarTentRamp
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma collarTentRamp_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) : collarTentRamp x = 1 := by
  unfold collarTentRamp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma continuous_collarTentRamp : Continuous collarTentRamp := by
  unfold collarTentRamp
  fun_prop

private lemma lipschitzWith_collarTentRamp : LipschitzWith 1 collarTentRamp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, collarTentRamp, max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_abs_le (x - y)]

/-- Initial one-parameter family $\bar{u}^\varepsilon(x)$ for scalar Burgers' equation perturbing
the left state of the stationary Lax shock $(1, -1)$ on $[-2, 0)$ by
`rationalSqIndicator ε * collarTentRamp x` while keeping the initial jump fixed at $0$. -/
@[expose] noncomputable def burgersRationalTentVariation (ε x : ℝ) : Fin 1 → ℝ :=
  if x < 0 then (fun _ ↦ 1 + rationalSqIndicator ε * collarTentRamp x) else fun _ ↦ -1

lemma burgersRationalTentVariation_def (ε x : ℝ) :
    burgersRationalTentVariation ε x =
      if x < 0 then (fun _ ↦ 1 + rationalSqIndicator ε * collarTentRamp x) else fun _ ↦ -1 := rfl

private def burgersSharpXBarEps (_ : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 0

private noncomputable def burgersSharpUBarPlus (_ : ℝ) : Fin 1 → Fin 1 → ℝ :=
  fun _ ↦ burgersSharpUPlus

private noncomputable def burgersSharpUBarMinus (ε : ℝ) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ 1 + rationalSqIndicator ε

private lemma burgersSharpK0_subset_interior : burgersSharpK0 ⊆ interior burgersSharpK := by
  let U : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ ↦ Ioo (-5 : ℝ) 5)
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_sub : U ⊆ burgersSharpK := Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
  have hK0_U : burgersSharpK0 ⊆ U :=
    Set.pi_mono fun _ _ ↦ Icc_subset_Ioo (by norm_num) (by norm_num)
  exact hK0_U.trans (interior_maximal hU_sub hU_open)

private lemma dist_fin_one_eq (v w : Fin 1 → ℝ) : dist v w = |v 0 - w 0| := by
  rw [dist_pi_def]
  simp [Real.dist_eq]

private lemma norm_const_fin_one_eq (c : ℝ) : ‖(fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [← dist_zero_right, dist_fin_one_eq]
  simp

private lemma isPointwiseLipschitzRV_burgersRationalTent :
    IsPointwiseLipschitzRV (1 / 2) burgersSharpUBar (burgersSharpXJ 0)
      burgersRationalTentVariation burgersSharpXBarEps := by
  rw [isPointwiseLipschitzRV_iff]
  refine ⟨by norm_num, ?_, rfl, fun _ ↦ continuousOn_const, 1, ?_⟩
  · ext x i
    rw [Subsingleton.elim i 0]
    dsimp [burgersRationalTentVariation, burgersSharpUBar]
    rw [translatingJumpProfile_def]
    split_ifs <;> simp [burgersSharpUMinus, burgersSharpUPlus]
  · intro ε hε
    refine ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne, ?_⟩
    intro a b hab
    have hq_nn : 0 ≤ rationalSqIndicator ε := rationalSqIndicator_nonneg ε
    have hq_le1 : rationalSqIndicator ε ≤ 1 :=
      (rationalSqIndicator_le_sq ε).trans (by nlinarith [hε.1, hε.2])
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    by_cases hlt0 : x < 0
    · have hylt0 : y < 0 := by
        by_contra hyge; push Not at hyge
        exact hab 0 ⟨lt_trans hx.1 hlt0, lt_of_le_of_lt hyge hy.2⟩
      rw [dist_fin_one_eq]
      simp only [burgersRationalTentVariation, hlt0, hylt0, ↓reduceIte]
      rw [show (1 + rationalSqIndicator ε * collarTentRamp x) -
            (1 + rationalSqIndicator ε * collarTentRamp y) =
            rationalSqIndicator ε * (collarTentRamp x - collarTentRamp y) by ring,
        abs_mul, abs_of_nonneg hq_nn]
      have htent : |collarTentRamp x - collarTentRamp y| ≤ dist x y := by
        simpa [Real.dist_eq] using lipschitzWith_collarTentRamp.dist_le_mul x y
      nlinarith [abs_nonneg (collarTentRamp x - collarTentRamp y), dist_nonneg (x := x) (y := y)]
    · have hyge0 : ¬ y < 0 := fun hylt ↦ by
        push Not at hlt0
        exact hab 0 ⟨lt_trans hy.1 hylt, lt_of_le_of_lt hlt0 hx.2⟩
      simp [burgersRationalTentVariation, hlt0, hyge0]

private lemma generatesGTV_burgersRationalTent :
    GeneratesGTV burgersSharpUBar (burgersSharpXJ 0)
      (fun _ ↦ burgersSharpUMinus) (fun _ ↦ burgersSharpUPlus)
      burgersRationalTentVariation burgersSharpXBarEps 0 0 := by
  let g : ℝ → ℝ := (Icc (-2 : ℝ) 0).indicator collarTentRamp
  have hg_int : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      continuous_collarTentRamp.continuousOn.integrableOn_Icc
  have hg_nn : 0 ≤ ∫ x : ℝ, g x :=
    integral_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ (collarTentRamp_bounds y).1) x
  have hae_eq : ∀ ε : ℝ,
      (fun x : ℝ ↦ ‖burgersRationalTentVariation ε x -
        firstOrderVariation burgersSharpUBar 0 (burgersSharpXJ 0) 0
          (fun _ ↦ burgersSharpUMinus) (fun _ ↦ burgersSharpUPlus) ε x‖) =ᵐ[volume]
      fun x : ℝ ↦ rationalSqIndicator ε * g x := by
    intro ε
    have h0_null : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with x hx
    have hne : x ≠ 0 := hx
    have hfov : firstOrderVariation burgersSharpUBar 0 (burgersSharpXJ 0) 0
        (fun _ ↦ burgersSharpUMinus) (fun _ ↦ burgersSharpUPlus) ε x = burgersSharpUBar x := by
      simp [firstOrderVariation_def]
    rw [hfov]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : burgersRationalTentVariation ε x - burgersSharpUBar x =
          fun _ ↦ rationalSqIndicator ε * collarTentRamp x := by
        ext i
        have h1 : burgersRationalTentVariation ε x i =
            1 + rationalSqIndicator ε * collarTentRamp x := by
          simp [burgersRationalTentVariation, hlt]
        have h2 : burgersSharpUBar x i = 1 := by
          simp [burgersSharpUBar, translatingJumpProfile_of_lt hlt, burgersSharpUMinus]
        simp [h1, h2]
      rw [hdiff, norm_const_fin_one_eq,
        abs_of_nonneg (mul_nonneg (rationalSqIndicator_nonneg ε) (collarTentRamp_bounds x).1)]
      by_cases hx2 : -2 ≤ x
      · have hmem : x ∈ Icc (-2 : ℝ) 0 := ⟨hx2, hlt.le⟩
        simp [g, Set.indicator_of_mem hmem]
      · push Not at hx2
        have hnot : x ∉ Icc (-2 : ℝ) 0 := fun h ↦ not_lt_of_ge h.1 hx2
        simp [g, Set.indicator_of_notMem hnot, collarTentRamp_of_le_neg_two hx2.le]
    · have hnot : x ∉ Icc (-2 : ℝ) 0 := fun h ↦ not_lt_of_ge h.2 hgt
      have hlt_false : ¬ x < 0 := not_lt.mpr hgt.le
      have hzero : burgersRationalTentVariation ε x - burgersSharpUBar x = 0 := by
        ext i
        simp [burgersRationalTentVariation, hlt_false, burgersSharpUBar, burgersSharpUPlus,
          translatingJumpProfile_of_ge hgt.le]
      rw [hzero, norm_zero]
      simp [g, Set.indicator_of_notMem hnot]
  refine generatesGTV_of_firstOrderExpansion (R := fun ε ↦ ε * ∫ x : ℝ, g x)
    (fun _ ↦ hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact (hg_int.const_mul (rationalSqIndicator ε)).congr (hae_eq ε).symm
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    rw [integral_congr_ae (hae_eq ε), integral_const_mul]
    calc
      ε⁻¹ * (rationalSqIndicator ε * ∫ x : ℝ, g x)
          ≤ ε⁻¹ * (ε ^ 2 * ∫ x : ℝ, g x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (rationalSqIndicator_le_sq ε) hg_nn)
              (inv_nonneg.mpr hε_pos.le)
      _ = ε * ∫ x : ℝ, g x := by field_simp [hε_pos.ne']
  · have ht0 : Tendsto (fun ε : ℝ ↦ ε * ∫ x : ℝ, g x) (𝓝 0) (𝓝 (0 * ∫ x : ℝ, g x)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds

private lemma initialAdmissibility_burgersRationalTent :
    (∀ ε ∈ Icc (0 : ℝ) (1 / 2), ∀ x : ℝ, burgersRationalTentVariation ε x ∈ burgersSharpK0) ∧
    burgersSharpUBarPlus 0 = (fun _ ↦ burgersSharpUPlus) ∧
    burgersSharpUBarMinus 0 = (fun _ ↦ burgersSharpUMinus) ∧
    (∀ ε ∈ Icc (0 : ℝ) (1 / 2), ∀ α : Fin 1,
      Tendsto (fun x ↦ burgersRationalTentVariation ε x) (𝓝[>] burgersSharpXBarEps ε α)
        (𝓝 (burgersSharpUBarPlus ε α)) ∧
      Tendsto (fun x ↦ burgersRationalTentVariation ε x) (𝓝[<] burgersSharpXBarEps ε α)
        (𝓝 (burgersSharpUBarMinus ε α)) ∧
      IsAdmissibleSimpleDiscontinuity burgersSharpFlux burgersSharpLamAvg
        burgersSharpOneVec burgersSharpOneVec ((fun _ : Fin 1 ↦ (0 : Fin 1)) α)
        (burgersSharpLamAvg ((fun _ : Fin 1 ↦ (0 : Fin 1)) α)
          (burgersSharpUBarPlus ε α, burgersSharpUBarMinus ε α))
        (burgersSharpUBarPlus ε α) (burgersSharpUBarMinus ε α)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro ε hε x _ _
    have hq0 := rationalSqIndicator_nonneg ε
    have hq4 : rationalSqIndicator ε ≤ 1 / 4 :=
      (rationalSqIndicator_le_sq ε).trans (by nlinarith [hε.1, hε.2])
    obtain ⟨hc0, hc1⟩ := collarTentRamp_bounds x
    dsimp [burgersRationalTentVariation]
    split_ifs <;> simp only [mem_Icc] <;> constructor <;> nlinarith
  · ext _ _; simp [burgersSharpUBarMinus, burgersSharpUMinus]
  · intro ε _ α
    rw [Subsingleton.elim α 0]
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hge : ¬ x < 0 := not_lt.mpr (le_of_lt hx)
      ext i
      simp [burgersRationalTentVariation, hge, burgersSharpUBarPlus, burgersSharpUPlus]
    · dsimp [burgersSharpXBarEps]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with x hx
      have hlt : x < 0 := hx.2
      ext i
      simp [burgersRationalTentVariation, hlt, collarTentRamp_of_neg_one_le hx.1.le,
        burgersSharpUBarMinus]
    · change IsAdmissibleSimpleDiscontinuity burgersSharpFlux burgersSharpLamAvg
        burgersSharpOneVec burgersSharpOneVec 0
        (burgersSharpLamAvg 0 (burgersSharpUPlus, fun _ ↦ 1 + rationalSqIndicator ε))
        burgersSharpUPlus (fun _ ↦ 1 + rationalSqIndicator ε)
      have hspeed :
          burgersSharpLamAvg 0 (burgersSharpUPlus, fun _ ↦ 1 + rationalSqIndicator ε) =
            rationalSqIndicator ε / 2 := by
        simp [burgersSharpLamAvg, burgersSharpUPlus]
      rw [hspeed]
      exact isAdmissible_burgersSharp_jump (rationalSqIndicator ε) (rationalSqIndicator_nonneg ε)

/-- For every $\varepsilon_1 > 0$, `burgersRationalTentVariation` fails `IsRegularVariation` on
$[0, \varepsilon_1]$ because rational and irrational parameters arbitrarily close inside
$(\varepsilon_1 / 2, \varepsilon_1)$ maintain an $L^1(\mathbb{R})$ gap of at least
$\varepsilon_1^2 / 4 > 0$. -/
theorem not_isRegularVariation_burgersRationalTentVariation {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ¬ IsRegularVariation ε₁ (translatingJumpProfile (fun _ ↦ 1) (fun _ ↦ -1) 0)
        (fun _ : Fin 1 ↦ 0) burgersRationalTentVariation (fun _ _ ↦ 0) := by
  intro hRV
  rw [isRegularVariation_iff] at hRV
  obtain ⟨_, _, _, _, ⟨L_path, hLpath⟩, _⟩ := hRV
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show ε₁ / 2 < ε₁ by linarith)
  have hr_pos : 0 < (r : ℝ) := by linarith
  let δ : ℝ := min (ε₁ - (r : ℝ)) ((r : ℝ) ^ 2 / (2 * ((L_path : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hr_hi) (by positivity)
  obtain ⟨z, hz_irr, hz_lo, hz_hi⟩ :=
    exists_irrational_btwn (show (r : ℝ) < (r : ℝ) + δ by linarith)
  have hr_mem : (r : ℝ) ∈ Icc 0 ε₁ := ⟨hr_pos.le, hr_hi.le⟩
  have hδ1 : δ ≤ ε₁ - (r : ℝ) := min_le_left _ _
  have hz_mem : z ∈ Icc 0 ε₁ := ⟨by linarith, by linarith⟩
  obtain ⟨hint, hle⟩ := hLpath (r : ℝ) hr_mem z hz_mem
  have hplateau : ∀ x ∈ Ioo (-1 : ℝ) 0,
      ‖burgersRationalTentVariation (r : ℝ) x - burgersRationalTentVariation z x‖ =
        (r : ℝ) ^ 2 := by
    intro x hx
    have hlt : x < 0 := hx.2
    have hdiff : burgersRationalTentVariation (r : ℝ) x - burgersRationalTentVariation z x =
        fun _ ↦ (r : ℝ) ^ 2 := by
      ext i
      simp [burgersRationalTentVariation, hlt, collarTentRamp_of_neg_one_le hx.1.le,
        rationalSqIndicator_of_irrational hz_irr]
    rw [hdiff, norm_const_fin_one_eq, abs_of_nonneg (sq_nonneg _)]
  have hind_le : (fun x : ℝ ↦ (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (r : ℝ) ^ 2) x) ≤
      fun x : ℝ ↦ ‖burgersRationalTentVariation (r : ℝ) x - burgersRationalTentVariation z x‖ := by
    intro x
    dsimp only
    by_cases hx : x ∈ Ioo (-1 : ℝ) 0
    · rw [Set.indicator_of_mem hx, hplateau x hx]
    · rw [Set.indicator_of_notMem hx]
      exact norm_nonneg _
  have hind_int : Integrable (fun x : ℝ ↦ (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (r : ℝ) ^ 2) x) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hint_lb : (r : ℝ) ^ 2 ≤
      ∫ x : ℝ, ‖burgersRationalTentVariation (r : ℝ) x - burgersRationalTentVariation z x‖ := by
    have hmono := integral_mono hind_int hint hind_le
    rw [integral_indicator_const ((r : ℝ) ^ 2) measurableSet_Ioo] at hmono
    simpa [Measure.real, Real.volume_Ioo] using hmono
  have hdist_lt : |(r : ℝ) - z| < δ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz_lo)]
    linarith
  have hδ_le : δ ≤ (r : ℝ) ^ 2 / (2 * ((L_path : ℝ) + 1)) := min_le_right _ _
  have hprod_lt : (L_path : ℝ) * |(r : ℝ) - z| < (r : ℝ) ^ 2 := by
    have hden_pos : 0 < 2 * ((L_path : ℝ) + 1) := by positivity
    calc
      (L_path : ℝ) * |(r : ℝ) - z|
          ≤ ((L_path : ℝ) + 1) * δ := by
            nlinarith [L_path.coe_nonneg, abs_nonneg ((r : ℝ) - z)]
      _ ≤ ((L_path : ℝ) + 1) * ((r : ℝ) ^ 2 / (2 * ((L_path : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = (r : ℝ) ^ 2 / 2 := by field_simp [hden_pos.ne']
      _ < (r : ℝ) ^ 2 := half_lt_self (sq_pos_of_pos hr_pos)
  linarith

/-- Concrete separation witness between `IsPointwiseLipschitzRV` and `IsRegularVariation`:
`burgersRationalTentVariation` satisfies `IsPointwiseLipschitzRV` and `GeneratesGTV` with
$(\bar{v}, \bar{\xi}) = (0, 0)$ on $[0, 1/2]$, yet fails `IsRegularVariation` on
$[0, \varepsilon_1]$ for every $\varepsilon_1 > 0$. -/
theorem exists_isPointwiseLipschitzRV_generatesGTV_not_isRegularVariation :
    let u₀ : ℝ → Fin 1 → ℝ := translatingJumpProfile (fun _ ↦ 1) (fun _ ↦ -1) 0
    let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    IsPointwiseLipschitzRV (1 / 2) u₀ x₀ burgersRationalTentVariation (fun _ _ ↦ 0) ∧
      GeneratesGTV u₀ x₀ (fun _ _ ↦ 1) (fun _ _ ↦ -1)
        burgersRationalTentVariation (fun _ _ ↦ 0) 0 0 ∧
      ∀ ε₁ > 0, ¬ IsRegularVariation ε₁ u₀ x₀ burgersRationalTentVariation (fun _ _ ↦ 0) :=
  ⟨isPointwiseLipschitzRV_burgersRationalTent,
    generatesGTV_burgersRationalTent,
    fun _ hε₁ ↦ not_isRegularVariation_burgersRationalTentVariation hε₁⟩

/-! ### Section 3: Baire-Category Obstruction to Short-Time Shock and GTV Evolution -/

/-- **Baire-Category Shock-Evolution Obstruction**: for scalar Burgers' equation around the
stationary compressive Lax shock $(1, -1)$ perturbed on $[-2, 0)$ by `burgersRationalTentVariation`,
there exist **no** positive horizon $\tau_0 > 0$, positive parameter range
$\varepsilon_1 \in (0, 1/2]$, and perturbed admissible shock solutions $(u^\varepsilon,
x^\varepsilon)$ starting from `burgersRationalTentVariation` with $x^\varepsilon(0) = 0$ whose
shock position $\varepsilon \mapsto x^\varepsilon(t)_0$ is continuous on $[0, \varepsilon_1]$ at
positive times $t \in (0, \tau_0)$. -/
theorem not_exists_shortTime_shockEvolution_burgersRationalTent :
    ¬ ∃ (τ₀ ε₁ : ℝ) (uEps : ℝ → ℝ → ℝ → Fin 1 → ℝ) (xEps : ℝ → ℝ → Fin 1 → ℝ)
        (uPlusEps uMinusEps : ℝ → ℝ → Fin 1 → Fin 1 → ℝ),
        0 < τ₀ ∧ ε₁ ∈ Ioc (0 : ℝ) (1 / 2) ∧
        (∀ ε ∈ Icc 0 ε₁,
          IsAdmissiblePiecewiseLipschitzShockSolution
            (fun u : Fin 1 → ℝ ↦ fun _ ↦ (u 0) ^ 2 / 2)
            (Set.pi Set.univ (fun _ ↦ Icc (-5 : ℝ) 5))
            (fun _ p ↦ (p.1 0 + p.2 0) / 2)
            (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 0) τ₀
            (fun t x ↦ uEps ε t x) (burgersRationalTentVariation ε)
            (fun t α ↦ xEps ε t α) (fun t α ↦ uPlusEps ε t α) (fun t α ↦ uMinusEps ε t α) ∧
          xEps ε 0 = fun _ ↦ 0) ∧
        (∀ t ∈ Ioo 0 τ₀, ContinuousOn (fun ε ↦ xEps ε t 0) (Icc 0 ε₁)) := by
  rintro ⟨τ₀, ε₁, uEps, xEps, uPlusEps, uMinusEps, hτ₀, hε₁, hAdmEps, hxContPos⟩
  obtain ⟨_, _, _, hInitTr⟩ := initialAdmissibility_burgersRationalTent
  -- Step 1: At t = 0, every perturbed shock curve starts at 0 with right velocity q(ε) / 2.
  have hx0_zero : ∀ ε ∈ Icc 0 ε₁, xEps ε 0 0 = 0 := fun ε hε ↦ by
    rw [(hAdmEps ε hε).2]
  have hxDeriv : ∀ ε ∈ Icc 0 ε₁,
      HasDerivWithinAt (fun s ↦ xEps ε s 0) (rationalSqIndicator ε / 2) (Icc 0 τ₀) 0 := by
    intro ε hε
    have hAdm := isAdmissiblePiecewiseLipschitzShockSolution_iff.mp (hAdmEps ε hε).1
    have hu0 : ∀ x : ℝ, uEps ε 0 x = burgersRationalTentVariation ε x := hAdm.2.1
    have hx_c1 : ContDiffOn ℝ 1 (fun s ↦ xEps ε s 0) (Icc 0 τ₀) := hAdm.2.2.2.2.2.2.2.1 0
    have hx_diff : DifferentiableWithinAt ℝ (fun s ↦ xEps ε s 0) (Icc 0 τ₀) 0 :=
      hx_c1.differentiableOn one_ne_zero 0 ⟨le_rfl, hτ₀.le⟩
    obtain ⟨htr_plus, htr_minus, hAdm_disc⟩ := hAdm.2.2.2.2.2.2.2.2 0 ⟨le_rfl, hτ₀.le⟩ 0
    rw [hx0_zero ε hε] at htr_plus htr_minus
    have htr_plus' : Tendsto (burgersRationalTentVariation ε) (𝓝[>] 0) (𝓝 (uPlusEps ε 0 0)) :=
      htr_plus.congr hu0
    have htr_minus' : Tendsto (burgersRationalTentVariation ε) (𝓝[<] 0) (𝓝 (uMinusEps ε 0 0)) :=
      htr_minus.congr hu0
    have hε_half : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε.1, hε.2.trans hε₁.2⟩
    have hRV_tr := hInitTr ε hε_half 0
    have huPlus_eq : uPlusEps ε 0 0 = burgersSharpUPlus :=
      tendsto_nhds_unique htr_plus' hRV_tr.1
    have huMinus_eq : uMinusEps ε 0 0 = fun _ ↦ 1 + rationalSqIndicator ε :=
      tendsto_nhds_unique htr_minus' hRV_tr.2.1
    have hspeed_eq :
        derivWithin (fun s ↦ xEps ε s 0) (Icc 0 τ₀) 0 = rationalSqIndicator ε / 2 := by
      have hs := (isAdmissibleSimpleDiscontinuity_iff.mp hAdm_disc).1
      rw [huPlus_eq, huMinus_eq] at hs
      simpa [burgersSharpUPlus] using hs
    rw [← hspeed_eq]
    exact hx_diff.hasDerivWithinAt
  -- Step 2: Secant velocities along tSeq k = τ₀ / (k + 2) → 0⁺ converge pointwise to q(ε) / 2.
  let tSeq : ℕ → ℝ := fun k ↦ τ₀ / ((k : ℝ) + 2)
  have htSeq_pos : ∀ k : ℕ, 0 < tSeq k := fun k ↦ div_pos hτ₀ (by positivity)
  have htSeq_lt : ∀ k : ℕ, tSeq k < τ₀ := fun k ↦
    div_lt_self hτ₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have htSeq_zero : Tendsto tSeq atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul τ₀
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    dsimp [tSeq]
    push_cast
    ring
  have htSeq_nhdsWithin : Tendsto tSeq atTop (𝓝[Icc 0 τ₀ \ {0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htSeq_zero,
      Eventually.of_forall fun k ↦ ⟨⟨(htSeq_pos k).le, (htSeq_lt k).le⟩, (htSeq_pos k).ne'⟩⟩
  have hlim_seq : ∀ ε ∈ Icc 0 ε₁,
      Tendsto (fun k : ℕ ↦ xEps ε (tSeq k) 0 / tSeq k) atTop
        (𝓝 (rationalSqIndicator ε / 2)) := by
    intro ε hε
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hxDeriv ε hε)).comp htSeq_nhdsWithin
    refine hslope.congr fun k ↦ ?_
    simp [slope_def_field, hx0_zero ε hε]
  -- Step 3: Apply the Baire Category Theorem on the open interval U = Ioo (ε₁ / 2) ε₁.
  let U : Set ℝ := Ioo (ε₁ / 2) ε₁
  have : BaireSpace U := isOpen_Ioo.baireSpace
  have : Nonempty U := ⟨⟨3 * ε₁ / 4, by linarith [hε₁.1], by linarith [hε₁.1]⟩⟩
  let F : ℕ → U → ℝ := fun k x ↦ xEps (x : ℝ) (tSeq k) 0 / tSeq k
  have hU_sub : U ⊆ Icc 0 ε₁ := fun z hz ↦ ⟨by linarith [hz.1, hε₁.1], hz.2.le⟩
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦ by
    have hcont_Icc : ContinuousOn (fun ε ↦ xEps ε (tSeq k) 0) (Icc 0 ε₁) :=
      hxContPos (tSeq k) ⟨htSeq_pos k, htSeq_lt k⟩
    have hcont_U : Continuous (fun x : U ↦ xEps (x : ℝ) (tSeq k) 0) :=
      (hcont_Icc.mono hU_sub).comp_continuous continuous_subtype_val (fun x ↦ x.2)
    exact hcont_U.div_const (tSeq k)
  let η : ℝ := ε₁ ^ 2 / 16
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hε₁.1) (by norm_num)
  let C : ℕ → Set U := fun N ↦ ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x : U | |F k x - F N x| ≤ η / 2}
  have hC_closed : ∀ N : ℕ, IsClosed (C N) := fun N ↦
    isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hF_cont k).sub (hF_cont N)).abs continuous_const
  have hC_univ : (⋃ N : ℕ, C N) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have ht := Metric.tendsto_atTop.mp (hlim_seq (x : ℝ) (hU_sub x.2))
      (η / 4) (div_pos hη_pos (by norm_num))
    obtain ⟨N, hN⟩ := ht
    refine ⟨N, mem_iInter.mpr fun k ↦ mem_iInter.mpr fun hk ↦ ?_⟩
    have hk1 : |F k x - rationalSqIndicator (x : ℝ) / 2| < η / 4 := by
      simpa [Real.dist_eq, F] using hN k hk
    have hN1 : |F N x - rationalSqIndicator (x : ℝ) / 2| < η / 4 := by
      simpa [Real.dist_eq, F] using hN N le_rfl
    change |F k x - F N x| ≤ η / 2
    rw [show F k x - F N x =
        (F k x - rationalSqIndicator (x : ℝ) / 2) -
          (F N x - rationalSqIndicator (x : ℝ) / 2) by ring]
    linarith [abs_sub (F k x - rationalSqIndicator (x : ℝ) / 2)
      (F N x - rationalSqIndicator (x : ℝ) / 2)]
  obtain ⟨N₀, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_univ
  have hC_nhds : C N₀ ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
  have hFN₀_nhds : {x : U | |F N₀ x - F N₀ x₀| < η / 4} ∈ 𝓝 x₀ := by
    have hc : ContinuousAt (fun x : U ↦ |F N₀ x - F N₀ x₀|) x₀ :=
      (((hF_cont N₀).sub (continuous_const (y := F N₀ x₀))).abs).continuousAt
    have hquarter : |F N₀ x₀ - F N₀ x₀| < η / 4 := by
      rw [sub_self, abs_zero]
      exact div_pos hη_pos (by norm_num)
    exact hc.preimage_mem_nhds (Iio_mem_nhds hquarter)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hC_nhds hFN₀_nhds)
  let δ : ℝ := min (r / 2) (min ((x₀ : ℝ) - ε₁ / 2) (ε₁ - (x₀ : ℝ)))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hr_pos) (lt_min (sub_pos.mpr x₀.2.1) (sub_pos.mpr x₀.2.2))
  have hmem_ball : ∀ y ∈ Ioo ((x₀ : ℝ) - δ) ((x₀ : ℝ) + δ),
      ∃ hyU : y ∈ U, (⟨y, hyU⟩ : U) ∈ C N₀ ∧ |F N₀ ⟨y, hyU⟩ - F N₀ x₀| < η / 4 := by
    intro y hy
    have hd1 : δ ≤ r / 2 := min_le_left _ _
    have hd2 : δ ≤ (x₀ : ℝ) - ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd3 : δ ≤ ε₁ - (x₀ : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have hyU : y ∈ U := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdist : dist (⟨y, hyU⟩ : U) x₀ < r := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, hr_pos], by linarith [hy.2, hr_pos]⟩
    exact ⟨hyU, hball hdist⟩
  -- Step 4: Sample both a rational and an irrational inside ((x₀ : ℝ) - δ, (x₀ : ℝ) + δ).
  obtain ⟨q_rat, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : (x₀ : ℝ) - δ < (x₀ : ℝ) + δ)
  obtain ⟨z_irr, hz_irr, hz_lo, hz_hi⟩ :=
    exists_irrational_btwn (by linarith : (x₀ : ℝ) - δ < (x₀ : ℝ) + δ)
  obtain ⟨hqU, hqC, hqF⟩ := hmem_ball (q_rat : ℝ) ⟨hq_lo, hq_hi⟩
  obtain ⟨hzU, hzC, hzF⟩ := hmem_ball z_irr ⟨hz_lo, hz_hi⟩
  let x_rat : U := ⟨(q_rat : ℝ), hqU⟩
  let x_irr : U := ⟨z_irr, hzU⟩
  have hlim_rat : |(q_rat : ℝ) ^ 2 / 2 - F N₀ x_rat| ≤ η / 2 := by
    have ht : Tendsto (fun k : ℕ ↦ |F k x_rat - F N₀ x_rat|) atTop
        (𝓝 |rationalSqIndicator (q_rat : ℝ) / 2 - F N₀ x_rat|) :=
      ((hlim_seq (q_rat : ℝ) (hU_sub hqU)).sub_const (F N₀ x_rat)).abs
    rw [rationalSqIndicator_ratCast q_rat] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    exact mem_iInter.mp (mem_iInter.mp hqC k) hk
  have hlim_irr : |0 - F N₀ x_irr| ≤ η / 2 := by
    have ht : Tendsto (fun k : ℕ ↦ |F k x_irr - F N₀ x_irr|) atTop
        (𝓝 |rationalSqIndicator z_irr / 2 - F N₀ x_irr|) :=
      ((hlim_seq z_irr (hU_sub hzU)).sub_const (F N₀ x_irr)).abs
    rw [rationalSqIndicator_of_irrational hz_irr, zero_div] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    exact mem_iInter.mp (mem_iInter.mp hzC k) hk
  have hq_sq_gt : 2 * η < (q_rat : ℝ) ^ 2 / 2 := by
    have hgt : ε₁ / 2 < (q_rat : ℝ) := hqU.1
    have hpos : 0 < ε₁ / 2 := half_pos hε₁.1
    dsimp [η]
    nlinarith
  rcases abs_le.mp hlim_rat with ⟨_, hr2⟩
  rcases abs_le.mp hlim_irr with ⟨hi1, _⟩
  rcases abs_lt.mp hqF with ⟨_, hqF2⟩
  rcases abs_lt.mp hzF with ⟨hzF1, _⟩
  linarith

/-- **Sharpness of $L^1$-Path Continuity in Bressan–Marson Short-Time GTV Existence**
(proved strictly under standard Lean axioms with zero megatheorems): if `IsRegularVariation` in the
initial compatibility hypothesis of `bressanMarson_gtv_shortTime_existence` is weakened to
`IsPointwiseLipschitzRV` (retaining every other system, shock, compact interior, `GeneratesGTV`, and
admissibility hypothesis, and requiring only `IsPointwiseLipschitzRV` at positive times), the
universal short-time existence statement is false. -/
theorem not_forall_shortTime_gtv_existence_of_isPointwiseLipschitzRV :
    ¬ (∀ {n N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {G U_K K K₀ : Set (Fin n → ℝ)}
        {lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
        {lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
        {kJ : Fin N → Fin n} {T₀ ε₀ : ℝ}
        {u : ℝ → ℝ → Fin n → ℝ} {uBar : ℝ → Fin n → ℝ} {xJ : ℝ → Fin N → ℝ}
        {uPlus uMinus : ℝ → Fin N → Fin n → ℝ}
        {uBarMinus₀ uBarPlus₀ : Fin N → Fin n → ℝ}
        {uBarEps : ℝ → ℝ → Fin n → ℝ} {xBarEps : ℝ → Fin N → ℝ}
        {uBarPlus uBarMinus : ℝ → Fin N → Fin n → ℝ}
        {vBar : ℝ → Fin n → ℝ} {ξBar : Fin N → ℝ},
        IsBressanMarsonHyperbolicSystem n f G U_K K lamAvg lAvg rAvg →
        IsAdmissiblePiecewiseLipschitzShockSolution f K lamAvg lAvg rAvg kJ T₀ u uBar xJ
          uPlus uMinus →
        (IsCompact K₀ ∧ K₀ ⊆ interior K ∧
          IsPointwiseLipschitzRV ε₀ uBar (xJ 0) uBarEps xBarEps ∧
          (∀ ε ∈ Icc 0 ε₀, ∀ x : ℝ, uBarEps ε x ∈ K₀) ∧
          GeneratesGTV uBar (xJ 0) uBarMinus₀ uBarPlus₀ uBarEps xBarEps vBar ξBar ∧
          Integrable vBar ∧ uBarPlus 0 = uBarPlus₀ ∧ uBarMinus 0 = uBarMinus₀ ∧
          (∀ ε ∈ Icc 0 ε₀, ∀ α : Fin N,
            Tendsto (fun x ↦ uBarEps ε x) (𝓝[>] xBarEps ε α) (𝓝 (uBarPlus ε α)) ∧
            Tendsto (fun x ↦ uBarEps ε x) (𝓝[<] xBarEps ε α) (𝓝 (uBarMinus ε α)) ∧
            IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg (kJ α)
              (lamAvg (kJ α) (uBarPlus ε α, uBarMinus ε α))
              (uBarPlus ε α) (uBarMinus ε α))) →
        (uBarPlus₀ = uPlus 0 ∧ uBarMinus₀ = uMinus 0) →
        ∃ (τ₀ ε₁ : ℝ) (uEps : ℝ → ℝ → ℝ → Fin n → ℝ) (xEps : ℝ → ℝ → Fin N → ℝ)
          (uPlusEps uMinusEps : ℝ → ℝ → Fin N → Fin n → ℝ)
          (v : ℝ → ℝ → Fin n → ℝ) (ξ : ℝ → Fin N → ℝ),
          τ₀ ∈ Ioc 0 T₀ ∧ ε₁ ∈ Ioc 0 ε₀ ∧
          (∀ ε ∈ Icc 0 ε₁,
            IsAdmissiblePiecewiseLipschitzShockSolution f K lamAvg lAvg rAvg kJ τ₀
              (fun t x ↦ uEps ε t x) (uBarEps ε) (fun t α ↦ xEps ε t α)
              (fun t α ↦ uPlusEps ε t α) (fun t α ↦ uMinusEps ε t α) ∧
            xEps ε 0 = xBarEps ε) ∧
          (∀ t ∈ Icc 0 τ₀,
            IsPointwiseLipschitzRV ε₁ (u t) (xJ t) (fun ε ↦ uEps ε t) (fun ε ↦ xEps ε t) ∧
            GeneratesGTV (u t) (xJ t) (uMinus t) (uPlus t)
              (fun ε ↦ uEps ε t) (fun ε ↦ xEps ε t) (v t) (ξ t))) := by
  intro hWeak
  obtain ⟨hRange, hP0, hM0, hTr⟩ := initialAdmissibility_burgersRationalTent
  obtain ⟨τ₀, ε₁, uEps, xEps, uPlusEps, uMinusEps, _, _, hτ₀, hε₁, hAdmEps, hRVt⟩ :=
    hWeak isBressanMarsonHyperbolicSystem_burgersSharp isAdmissibleShockSolution_burgersSharp
      ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc, burgersSharpK0_subset_interior,
        isPointwiseLipschitzRV_burgersRationalTent, hRange, generatesGTV_burgersRationalTent,
        integrable_zero _ _ _, hP0, hM0, hTr⟩
      ⟨rfl, rfl⟩
  exact not_exists_shortTime_shockEvolution_burgersRationalTent
    ⟨τ₀, ε₁, uEps, xEps, uPlusEps, uMinusEps, hτ₀.1, hε₁, hAdmEps,
      fun t ht ↦ ((isPointwiseLipschitzRV_iff.mp (hRVt t (Ioo_subset_Icc_self ht)).1).2.2.2.1 0)⟩

end BurgersRationalTentCounterexample

end PaperLib.PDE.HyperbolicGTV
