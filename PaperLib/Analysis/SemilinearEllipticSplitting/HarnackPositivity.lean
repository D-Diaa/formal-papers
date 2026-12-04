/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Connected-Domain Harnack Strict Positivity for Elliptic Supersolutions

Proves bounded $H^1(\Omega)$ product and exponential composition rules, connected-domain strict
positivity for continuous representatives of nonnegative local weak elliptic supersolutions of
$-\Delta u + c(x) u \ge 0$ in dimension $N \ge 1$ with $c_+ \in L_{\mathrm{loc}}^q(\Omega)$
($q > \max(1, N / 2)$), and its specialization to weak solutions $u \in H_0^1(\Omega)$ of
$-\Delta u + \lambda u + V(x) u = |u|^{p-2} u$ ($N \ge 2$, $p > 2$, $V \in L_{\mathrm{loc}}^q$,
$q > N / 2$).

## Proof strategy

On any open ball $B = B(x_0, R)$ with $\overline{B} \subseteq U \subseteq \Omega$, the nonnegative
weak supersolution $u$ satisfies the local supersolution inequality
$$0 \le \int_B \langle \nabla u, \nabla T \rangle + \int_B c_+(x) u T$$
for every bounded nonnegative $T \in H_0^1(B)$, where $c_+(x) := \max(c(x), 0) \in L^q(B)$.
Solving the auxiliary Dirichlet problem $-\Delta w = c_+$ in $H_0^1(B)$ yields a weak solution
$w \in H_0^1(B) \cap L^\infty(B)$ (by Stampacchia's global $L^\infty$ bound for
$q > \max(1, N/2)$). Under the exponential gauge transformation $v := e^w u|_B \in H^1(B)$,
testing against $T_1 = e^{-w} \psi$ and $T_2 = u|_B e^{-w} \psi$ for $\psi = \varphi^+$
($\varphi \in C_c^\infty(B)$) eliminates the zero-order term and yields the pure divergence-form
supersolution inequality
$$-\mathrm{div}\!\left(e^{-2w} \nabla v\right) \ge 0 \quad \text{weakly in } B,$$
with uniformly elliptic scalar coefficient $a(x) = e^{-2w(x)} I_N$. Applying Moser's weak Harnack
inequality to $v$ shows that the zero set $\{x \in U \mid u_{\mathrm{rep}}(x) = 0\}$ is open in $U$,
and preconnectedness of $U$ propagates strict positivity to all of $U$. All results are proved
under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.SemilinearEllipticSplitting.exists_w1p_mul_of_ae_abs_le`: bounded product rule
  in $H^1(\Omega)$ with weak Leibniz formula.
* `PaperLib.Analysis.SemilinearEllipticSplitting.exists_w1p_exp_of_ae_abs_le`: bounded exponential
  composition in $H^1(\Omega)$ on finite-measure domains.
* `PaperLib.Analysis.SemilinearEllipticSplitting.weakSupersol_pos_of_preconnected`:
  connected-domain strict positivity for weak elliptic supersolutions $-\Delta u + c(x) u \ge 0$
  with $c_+ \in L_{\mathrm{loc}}^q(\Omega)$, $q > \max(1, N / 2)$.
* `PaperLib.Analysis.SemilinearEllipticSplitting.weakLinearSupersol_pos_of_preconnected`:
  linear supersolution form for $c \in L_{\mathrm{loc}}^q(\Omega)$, $q > \max(1, N / 2)$.
* `PaperLib.Analysis.SemilinearEllipticSplitting.weakSchrodingerSol_pos_of_preconnected`:
  connected-domain strict positivity for continuous representatives of nonnegative weak Schrödinger
  solutions.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), no. 3, 577–591, `doi:10.1002/cpa.3160140329`.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier **15** (1965), no. 1, 189–257,
  `doi:10.5802/aif.204`.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), no. 4, 721–747, `doi:10.1002/cpa.3160200406`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.SemilinearEllipticSplitting

open _root_.MeasureTheory Metric Set TopologicalSpace Filter TauCeti
open scoped ENNReal NNReal Distributions InnerProductSpace Matrix

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Bounded Sobolev products and exponentials -/

section BoundedSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- Product of two essentially bounded `H¹(Ω)` functions lies in `H¹(Ω)` and obeys the weak
Leibniz rule. -/
theorem exists_w1p_mul_of_ae_abs_le {u v : W1p mu Omega 2} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hu : ∀ᵐ x ∂mu.restrict Omega, |W1p.value u x| ≤ C₁)
    (hv : ∀ᵐ x ∂mu.restrict Omega, |W1p.value v x| ≤ C₂) :
    ∃ w : W1p mu Omega 2,
      (W1p.value w : E → ℝ) =ᵐ[mu.restrict Omega] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      (W1p.gradient w : E → E) =ᵐ[mu.restrict Omega]
        (fun x ↦ W1p.value v x • W1p.gradient u x + W1p.value u x • W1p.gradient v x) := by
  have hval_mem : MemLp (fun x ↦ W1p.value u x * W1p.value v x) 2 (mu.restrict Omega) := by
    refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul C₂)
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hv] with x hvx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC₂, mul_comm C₂]
    exact mul_le_mul_of_nonneg_left hvx (abs_nonneg _)
  have hgrad_mem : MemLp
      (fun x ↦ W1p.value v x • W1p.gradient u x + W1p.value u x • W1p.gradient v x)
      2 (mu.restrict Omega) := by
    refine MemLp.add ?_ ?_
    · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul C₂)
        ((Lp.aestronglyMeasurable _).smul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hv] with x hvx
      rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hC₂]
      exact mul_le_mul_of_nonneg_right hvx (norm_nonneg _)
    · refine MemLp.of_le ((Lp.memLp (W1p.gradient v)).const_smul C₁)
        ((Lp.aestronglyMeasurable _).smul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hu] with x hux
      rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hC₁]
      exact mul_le_mul_of_nonneg_right hux (norm_nonneg _)
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h2inv : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := le_of_eq ENNReal.inv_two_add_inv_two
  have hD_mem (z : W1p mu Omega 2) (K : Set E) (_ : IsCompact K) (hKΩ : K ⊆ (Omega : Set E)) :
      MemLp (fun x ↦ innerSL ℝ (W1p.gradient z x)) 2 (mu.restrict K) :=
    ((Lp.memLp (W1p.gradient z)).mono_measure
      (Measure.restrict_mono hKΩ le_rfl)).continuousLinearMap_comp (innerSL ℝ)
  have hweak_raw := (W1p.hasWeakFDerivOn u).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ)
    h2ne h2ne h2ne h2ne h2inv h2inv h2inv (W1p.hasWeakFDerivOn v)
    (fun _ _ hKΩ ↦ (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hKΩ le_rfl))
    (hD_mem u)
    (fun _ _ hKΩ ↦ (Lp.memLp (W1p.value v)).mono_measure (Measure.restrict_mono hKΩ le_rfl))
    (hD_mem v)
  have hweak : HasWeakFDerivOn mu Omega (fun x ↦ W1p.value u x * W1p.value v x)
      (fun x ↦ innerSL ℝ
        (W1p.value v x • W1p.gradient u x + W1p.value u x • W1p.gradient v x)) := by
    refine hweak_raw.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    ext z
    simp only [add_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', innerSL_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  refine ⟨W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _)
    ((hweak.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv ?_), ?_, ?_⟩
  · filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [hx]
  · rw [W1p.value_mk]
    exact hval_mem.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hgrad_mem.coeFn_toLp

/-- Derivative of the globally Lipschitz `C¹` extension of `t ↦ exp (α * t) - 1`
outside `[-M, M]`. -/
private def clampedExpDeriv (α M t : ℝ) : ℝ :=
  α * Real.exp (α * max (-M) (min M t))

/-- Globally Lipschitz `C¹` function vanishing at `0` that equals `exp (α * t) - 1` on `[-M, M]`. -/
private def clampedExpSubOne (α M t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, clampedExpDeriv α M s

private theorem continuous_clampedExpDeriv (α M : ℝ) : Continuous (clampedExpDeriv α M) := by
  unfold clampedExpDeriv
  fun_prop

private theorem hasDerivAt_clampedExpSubOne (α M t : ℝ) :
    HasDerivAt (clampedExpSubOne α M) (clampedExpDeriv α M t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_clampedExpDeriv α M).intervalIntegrable 0 t)
    ((continuous_clampedExpDeriv α M).stronglyMeasurableAtFilter volume (nhds t))
    (continuous_clampedExpDeriv α M).continuousAt

private theorem contDiff_clampedExpSubOne (α M : ℝ) : ContDiff ℝ 1 (clampedExpSubOne α M) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_clampedExpSubOne α M t).differentiableAt, ?_⟩
  have hEq : deriv (clampedExpSubOne α M) = clampedExpDeriv α M :=
    funext fun t ↦ (hasDerivAt_clampedExpSubOne α M t).deriv
  rw [hEq]
  exact continuous_clampedExpDeriv α M

private theorem nnnorm_deriv_clampedExpSubOne_le {α M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    ‖deriv (clampedExpSubOne α M) t‖₊ ≤ (|α| * Real.exp (|α| * M)).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_clampedExpSubOne α M t).deriv, clampedExpDeriv, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hcl_abs : |max (-M) (min M t)| ≤ M := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmul : α * max (-M) (min M t) ≤ |α| * M :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hcl_abs (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (abs_nonneg _)

private theorem clampedExpSubOne_eq {α M t : ℝ} (hM : 0 ≤ M) (ht : |t| ≤ M) :
    clampedExpSubOne α M t = Real.exp (α * t) - 1 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ Real.exp (α * x)) (clampedExpDeriv α M s) s := by
    intro s hs
    have hsM : -M ≤ s ∧ s ≤ M := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have hcl : clampedExpDeriv α M s = α * Real.exp (α * s) := by
      simp [clampedExpDeriv, min_eq_right hsM.2, max_eq_right hsM.1]
    rw [hcl]
    have h1 := ((hasDerivAt_id s).const_mul α).exp
    simpa [mul_comm] using h1
  have hint : IntervalIntegrable (clampedExpDeriv α M) volume 0 t :=
    (continuous_clampedExpDeriv α M).intervalIntegrable 0 t
  simpa [clampedExpSubOne] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- On a domain of finite measure, `exp (α * w)` lies in `H¹(Ω)` for any essentially bounded
`w ∈ H¹(Ω)`, with weak gradient `(α * exp (α * w)) • ∇w`. -/
theorem exists_w1p_exp_of_ae_abs_le [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    (α : ℝ) {w : W1p mu Omega 2} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ x ∂mu.restrict Omega, |W1p.value w x| ≤ M) :
    ∃ e : W1p mu Omega 2,
      (W1p.value e : E → ℝ) =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp (α * W1p.value w x)) ∧
      (W1p.gradient e : E → E) =ᵐ[mu.restrict Omega]
        (fun x ↦ (α * Real.exp (α * W1p.value w x)) • W1p.gradient w x) := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hF := contDiff_clampedExpSubOne α M
  have hbd := nnnorm_deriv_clampedExpSubOne_le (α := α) hM
  have hF0 : clampedExpSubOne α M 0 = 0 := by simp [clampedExpSubOne]
  let e : W1p mu Omega 2 := W1p.contDiffComp hp hF hbd hF0 w + W1p.const 1
  refine ⟨e, ?_, ?_⟩
  · filter_upwards [W1p.value_add_const_ae (W1p.contDiffComp hp hF hbd hF0 w) 1,
      W1p.value_contDiffComp_ae hp hF hbd hF0 w, hw] with x hadd hcomp hwx
    rw [hadd, hcomp, clampedExpSubOne_eq hM hwx, sub_add_cancel]
  · rw [show W1p.gradient e = W1p.gradient (W1p.contDiffComp hp hF hbd hF0 w) from
      W1p.gradient_add_const _ 1]
    filter_upwards [W1p.gradient_contDiffComp_ae hp hF hbd hF0 w, hw] with x hgrad hwx
    have hwx' := abs_le.mp hwx
    rw [hgrad, (hasDerivAt_clampedExpSubOne α M _).deriv, clampedExpDeriv,
      min_eq_right hwx'.2, max_eq_right hwx'.1]

end BoundedSobolev

/-! ### Local supersolution inequality on a ball -/

section LocalSupersol

private theorem setIntegral_mul_extendByZeroL {N : ℕ} {Omega B : Opens ℝ^[N]}
    (hBΩ : B ≤ Omega) (T : H₀¹(B)) (g₁ g₂ : ℝ^[N] → ℝ)
    (hg : g₁ =ᵐ[volume.restrict (B : Set ℝ^[N])] g₂) :
    ∫ x in (Omega : Set ℝ^[N]), g₁ x * W1p.value (W1p0.extendByZeroL hBΩ T : H¹(Omega)) x =
      ∫ x in (B : Set ℝ^[N]), g₂ x * W1p.value (T : H¹(B)) x := by
  have hBsub : (B : Set ℝ^[N]) ⊆ (Omega : Set ℝ^[N]) := SetLike.coe_subset_coe.mpr hBΩ
  have hBmeas : MeasurableSet (B : Set ℝ^[N]) := B.isOpen.measurableSet
  have hval_ext : (W1p.value (W1p0.extendByZeroL hBΩ T : H¹(Omega)) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict Omega] (B : Set ℝ^[N]).indicator (W1p.value (T : H¹(B)) : ℝ^[N] → ℝ) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ hBmeas.nullMeasurableSet hBsub (W1p.value (T : H¹(B)))
  have h1 : ∫ x in (Omega : Set ℝ^[N]),
        g₁ x * W1p.value (W1p0.extendByZeroL hBΩ T : H¹(Omega)) x =
      ∫ x in (Omega : Set ℝ^[N]),
        (B : Set ℝ^[N]).indicator (fun x ↦ g₁ x * W1p.value (T : H¹(B)) x) x := by
    refine integral_congr_ae (hval_ext.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxB : x ∈ (B : Set ℝ^[N])
    · simp only [indicator_of_mem hxB]
    · simp only [indicator_of_notMem hxB, mul_zero]
  have h2 : ∫ x in (Omega : Set ℝ^[N]),
        (B : Set ℝ^[N]).indicator (fun x ↦ g₁ x * W1p.value (T : H¹(B)) x) x =
      ∫ x in (B : Set ℝ^[N]), g₁ x * W1p.value (T : H¹(B)) x := by
    rw [integral_indicator hBmeas, Measure.restrict_restrict_of_subset hBsub]
  have h3 : ∫ x in (B : Set ℝ^[N]), g₁ x * W1p.value (T : H¹(B)) x =
      ∫ x in (B : Set ℝ^[N]), g₂ x * W1p.value (T : H¹(B)) x :=
    integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx])
  exact (h1.trans h2).trans h3

private theorem setIntegral_inner_gradient_extendByZeroL {N : ℕ} {Omega B : Opens ℝ^[N]}
    (hBΩ : B ≤ Omega) (u : H¹(Omega)) (T : H₀¹(B)) :
    ∫ x in (Omega : Set ℝ^[N]),
        ⟪W1p.gradient u x, W1p.gradient (W1p0.extendByZeroL hBΩ T : H¹(Omega)) x⟫_ℝ =
      ∫ x in (B : Set ℝ^[N]),
        ⟪W1p.gradient (W1p.restrictL hBΩ u) x, W1p.gradient (T : H¹(B)) x⟫_ℝ := by
  have hBsub : (B : Set ℝ^[N]) ⊆ (Omega : Set ℝ^[N]) := SetLike.coe_subset_coe.mpr hBΩ
  have hBmeas : MeasurableSet (B : Set ℝ^[N]) := B.isOpen.measurableSet
  have hgrad_ext : (W1p.gradient (W1p0.extendByZeroL hBΩ T : H¹(Omega)) : ℝ^[N] → ℝ^[N])
      =ᵐ[volume.restrict Omega]
        (B : Set ℝ^[N]).indicator (W1p.gradient (T : H¹(B)) : ℝ^[N] → ℝ^[N]) := by
    rw [W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ hBmeas.nullMeasurableSet hBsub (W1p.gradient (T : H¹(B)))
  have h1 : ∫ x in (Omega : Set ℝ^[N]),
        ⟪W1p.gradient u x, W1p.gradient (W1p0.extendByZeroL hBΩ T : H¹(Omega)) x⟫_ℝ =
      ∫ x in (Omega : Set ℝ^[N]), (B : Set ℝ^[N]).indicator
        (fun x ↦ ⟪W1p.gradient u x, W1p.gradient (T : H¹(B)) x⟫_ℝ) x := by
    refine integral_congr_ae (hgrad_ext.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxB : x ∈ (B : Set ℝ^[N])
    · simp only [indicator_of_mem hxB]
    · simp only [indicator_of_notMem hxB, inner_zero_right]
  have h2 : ∫ x in (Omega : Set ℝ^[N]), (B : Set ℝ^[N]).indicator
        (fun x ↦ ⟪W1p.gradient u x, W1p.gradient (T : H¹(B)) x⟫_ℝ) x =
      ∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient u x, W1p.gradient (T : H¹(B)) x⟫_ℝ := by
    rw [integral_indicator hBmeas, Measure.restrict_restrict_of_subset hBsub]
  have h3 : ∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient u x, W1p.gradient (T : H¹(B)) x⟫_ℝ =
      ∫ x in (B : Set ℝ^[N]),
        ⟪W1p.gradient (W1p.restrictL hBΩ u) x, W1p.gradient (T : H¹(B)) x⟫_ℝ :=
    integral_congr_ae ((W1p.gradient_restrictL_ae hBΩ u).symm.mono fun x hx ↦ by
      dsimp only; rw [hx])
  exact (h1.trans h2).trans h3

/-- Restricting a local weak supersolution inequality from compactly-supported test functions on
`Ω` to bounded nonnegative test functions `T ∈ H₀¹(B)` on a ball `B ⊆ K ⊆ Ω`. -/
private theorem local_supersol_ball_of_global {N : ℕ} {Omega B : Opens ℝ^[N]}
    {K : Set ℝ^[N]} {c_pos : ℝ^[N] → ℝ} {u : H¹(Omega)} {uB : H¹(B)}
    (hBΩ : B ≤ Omega) (hBK : (B : Set ℝ^[N]) ⊆ K) (huB : uB = W1p.restrictL hBΩ u)
    (hsup : ∀ v : H₀¹(Omega),
      (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]), 0 ≤ W1p.value (v : H¹(Omega)) x) →
      (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
        |W1p.value (v : H¹(Omega)) x| ≤ C) →
      (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
        x ∉ K → W1p.value (v : H¹(Omega)) x = 0) →
      0 ≤ (∫ x in (Omega : Set ℝ^[N]),
            ⟪W1p.gradient u x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
          ∫ x in (Omega : Set ℝ^[N]),
            c_pos x * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
    {T : H₀¹(B)}
    (hT_nn : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value (T : H¹(B)) x)
    {CT : ℝ} (hCT : 0 ≤ CT)
    (hT_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value (T : H¹(B)) x| ≤ CT) :
    0 ≤ (∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient uB x, W1p.gradient (T : H¹(B)) x⟫_ℝ) +
        ∫ x in (B : Set ℝ^[N]),
          c_pos x * (W1p.value uB x * W1p.value (T : H¹(B)) x) := by
  let v : H₀¹(Omega) := W1p0.extendByZeroL hBΩ T
  have hBsub : (B : Set ℝ^[N]) ⊆ (Omega : Set ℝ^[N]) := SetLike.coe_subset_coe.mpr hBΩ
  have hBmeas : MeasurableSet (B : Set ℝ^[N]) := B.isOpen.measurableSet
  have hval_ext : (W1p.value (v : H¹(Omega)) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict (Omega : Set ℝ^[N])]
        (B : Set ℝ^[N]).indicator (W1p.value (T : H¹(B)) : ℝ^[N] → ℝ) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ hBmeas.nullMeasurableSet hBsub (W1p.value (T : H¹(B)))
  have hv_nn : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
      0 ≤ W1p.value (v : H¹(Omega)) x := by
    have hT_vol : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
        x ∈ (B : Set ℝ^[N]) → 0 ≤ W1p.value (T : H¹(B)) x :=
      ae_restrict_of_ae ((ae_restrict_iff' hBmeas).mp hT_nn)
    filter_upwards [hval_ext, hT_vol] with x hx hBx
    rw [hx]
    by_cases hmem : x ∈ (B : Set ℝ^[N])
    · simpa [indicator_of_mem hmem] using hBx hmem
    · simp [indicator_of_notMem hmem]
  have hv_bd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
      |W1p.value (v : H¹(Omega)) x| ≤ C := by
    refine ⟨CT, ?_⟩
    have hT_vol : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
        x ∈ (B : Set ℝ^[N]) → |W1p.value (T : H¹(B)) x| ≤ CT :=
      ae_restrict_of_ae ((ae_restrict_iff' hBmeas).mp hT_bd)
    filter_upwards [hval_ext, hT_vol] with x hx hBx
    rw [hx]
    by_cases hmem : x ∈ (B : Set ℝ^[N])
    · simpa [indicator_of_mem hmem] using hBx hmem
    · simpa [indicator_of_notMem hmem] using hCT
  have hv_supp : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
      x ∉ K → W1p.value (v : H¹(Omega)) x = 0 := by
    filter_upwards [hval_ext] with x hx hxK
    rw [hx, indicator_of_notMem fun hxB ↦ hxK (hBK hxB)]
  have hu_val_ae : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])]
      W1p.value uB := by
    rw [huB]
    exact (W1p.value_restrictL_ae hBΩ u).symm
  have h1 :
      ∫ x in (Omega : Set ℝ^[N]),
          ⟪W1p.gradient u x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ =
        ∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient uB x, W1p.gradient (T : H¹(B)) x⟫_ℝ := by
    rw [huB]
    exact setIntegral_inner_gradient_extendByZeroL hBΩ u T
  have h2_raw := setIntegral_mul_extendByZeroL hBΩ T
    (fun x ↦ c_pos x * W1p.value u x) (fun x ↦ c_pos x * W1p.value uB x)
    (hu_val_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 :
      ∫ x in (Omega : Set ℝ^[N]), c_pos x * (W1p.value u x * W1p.value (v : H¹(Omega)) x) =
        ∫ x in (B : Set ℝ^[N]), c_pos x * (W1p.value uB x * W1p.value (T : H¹(B)) x) := by
    simpa only [mul_assoc] using h2_raw
  have hsup_v := hsup v hv_nn hv_bd hv_supp
  rwa [h1, h2] at hsup_v

end LocalSupersol

/-! ### Exponential gauge reduction and Moser weak Harnack local vanishing -/

section GaugeAndHarnack

/-- Testing the exponential-gauge energy form `a_eff(v, ψ)` against the positive part `ψ = φ⁺` of
a smooth test function `φ ∈ C_c^∞(B)`. -/
private theorem gauge_energyFormH1_posPart_test_nonneg {N : ℕ} {B : Opens ℝ^[N]}
    {uB wH e_neg v : H¹(B)} {c_pos : ℝ^[N] → ℝ} {Mu Mw : ℝ}
    (hMu : 0 ≤ Mu)
    (huB_nn : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value uB x)
    (huB_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value uB x| ≤ Mu)
    (he_neg_val : (W1p.value e_neg : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])]
      fun x ↦ Real.exp (-W1p.value wH x))
    (he_neg_grad : (W1p.gradient e_neg : ℝ^[N] → ℝ^[N]) =ᵐ[volume.restrict (B : Set ℝ^[N])]
      fun x ↦ (-Real.exp (-W1p.value wH x)) • W1p.gradient wH x)
    (he_neg_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value e_neg x| ≤ Real.exp Mw)
    (hv_grad : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      W1p.gradient v x =
        W1p.value uB x • (Real.exp (W1p.value wH x) • W1p.gradient wH x) +
        Real.exp (W1p.value wH x) • W1p.gradient uB x)
    {a_eff : ℝ^[N] → Matrix (Fin N) (Fin N) ℝ}
    (ha_eff : PDE.UniformlyEllipticOn (B : Set ℝ^[N]) a_eff
      (Real.exp (-2 * Mw)) (Real.exp (2 * Mw)))
    (ha_eff_meas : AEStronglyMeasurable a_eff (volume.restrict (B : Set ℝ^[N])))
    (ha_eff_ae : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      a_eff x = Real.exp (-2 * W1p.value wH x) • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hu_sup : ∀ T : H₀¹(B),
      (∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value (T : H¹(B)) x) →
      ∀ CT : ℝ, 0 ≤ CT →
      (∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value (T : H¹(B)) x| ≤ CT) →
      0 ≤ (∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient uB x, W1p.gradient (T : H¹(B)) x⟫_ℝ) +
          ∫ x in (B : Set ℝ^[N]), c_pos x * (W1p.value uB x * W1p.value (T : H¹(B)) x))
    (hw_sol : ∀ T : H₀¹(B),
      ∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient wH x, W1p.gradient (T : H¹(B)) x⟫_ℝ =
        ∫ x in (B : Set ℝ^[N]), c_pos x * W1p.value (T : H¹(B)) x)
    (φ : 𝓓(B, ℝ)) :
    0 ≤ PDE.energyFormH1 a_eff 0 0 v
      (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ volume B 2 φ)) := by
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let ψ : H¹(B) := W1p.posPart h2ne (W1p.ofTestFunctionₗ volume B 2 φ)
  have hψ_val : (W1p.value ψ : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])]
      fun x ↦ max (φ x) 0 := by
    have hpos := (W1p.value_posPart h2ne (W1p.ofTestFunctionₗ volume B 2 φ)) ▸
      Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume B 2 φ))
    filter_upwards [hpos, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x h1 h2
    rw [h1, h2]
  have hψ_nn : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value ψ x :=
    hψ_val.mono fun x hx ↦ by rw [hx]; exact le_max_right _ _
  obtain ⟨Cφ_raw, hCφ_raw⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn
    φ.contDiff.continuous.continuousOn
  let Cφ : ℝ := max Cφ_raw 0
  have hCφ0 : 0 ≤ Cφ := le_max_right _ _
  have hψ_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value ψ x| ≤ Cφ := by
    filter_upwards [hψ_val] with x hx
    rw [hx, abs_of_nonneg (le_max_right _ _)]
    by_cases hxK : x ∈ tsupport (φ : ℝ^[N] → ℝ)
    · have hle : |φ x| ≤ Cφ_raw := by simpa [Real.norm_eq_abs] using hCφ_raw x hxK
      exact max_le ((le_abs_self _).trans (hle.trans (le_max_left _ _))) hCφ0
    · rw [image_eq_zero_of_notMem_tsupport hxK, max_self]
      exact hCφ0
  have hψ_supp : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      x ∉ tsupport (φ : ℝ^[N] → ℝ) → W1p.value ψ x = 0 := by
    filter_upwards [hψ_val] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, max_self]
  obtain ⟨T1_val, hT1_val_raw, hT1_grad_raw⟩ :=
    exists_w1p_mul_of_ae_abs_le (Real.exp_pos Mw).le hCφ0 he_neg_bd hψ_bd
  have hT1_mem : T1_val ∈ w1p0Submodule volume B 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact h2ne φ.hasCompactSupport φ.tsupport_subset ?_
    filter_upwards [hT1_val_raw, hψ_supp] with x h1 h2 hxK
    rw [h1, h2 hxK, mul_zero]
  let T1 : H₀¹(B) := ⟨T1_val, hT1_mem⟩
  have hT1_nn : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value (T1 : H¹(B)) x := by
    filter_upwards [hT1_val_raw, he_neg_val, hψ_nn] with x h1 h2 h3
    change 0 ≤ W1p.value T1_val x
    rw [h1, h2]
    exact mul_nonneg (Real.exp_pos _).le h3
  have hT1_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      |W1p.value (T1 : H¹(B)) x| ≤ Real.exp Mw * Cφ := by
    filter_upwards [hT1_val_raw, he_neg_bd, hψ_bd] with x h1 h2 h3
    change |W1p.value T1_val x| ≤ Real.exp Mw * Cφ
    rw [h1, abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (Real.exp_pos Mw).le
  obtain ⟨T2_val, hT2_val_raw, hT2_grad_raw⟩ :=
    exists_w1p_mul_of_ae_abs_le hMu (mul_nonneg (Real.exp_pos Mw).le hCφ0) huB_bd hT1_bd
  have hT2_mem : T2_val ∈ w1p0Submodule volume B 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact h2ne φ.hasCompactSupport φ.tsupport_subset ?_
    filter_upwards [hT2_val_raw, hT1_val_raw, hψ_supp] with x h2 h1 h3 hxK
    rw [h2, h1, h3 hxK, mul_zero, mul_zero]
  let T2 : H₀¹(B) := ⟨T2_val, hT2_mem⟩
  have hsup1 := hu_sup T1 hT1_nn (Real.exp Mw * Cφ) (mul_nonneg (Real.exp_pos Mw).le hCφ0) hT1_bd
  have hc_eq :
      ∫ x in (B : Set ℝ^[N]), c_pos x * (W1p.value uB x * W1p.value (T1 : H¹(B)) x) =
        ∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient wH x, W1p.gradient T2_val x⟫_ℝ := by
    rw [hw_sol T2]
    refine integral_congr_ae (hT2_val_raw.symm.mono fun x hx ↦ ?_)
    exact congrArg (c_pos x * ·) hx
  have hsum_nn :
      0 ≤ (∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient uB x, W1p.gradient T1_val x⟫_ℝ) +
          (∫ x in (B : Set ℝ^[N]), ⟪W1p.gradient wH x, W1p.gradient T2_val x⟫_ℝ) := by
    simpa only [hc_eq] using hsup1
  have hint1 : Integrable (fun x ↦ ⟪W1p.gradient uB x, W1p.gradient T1_val x⟫_ℝ)
      (volume.restrict (B : Set ℝ^[N])) :=
    L2.integrable_inner (W1p.gradient uB) (W1p.gradient T1_val)
  have hint2 : Integrable (fun x ↦ ⟪W1p.gradient wH x, W1p.gradient T2_val x⟫_ℝ)
      (volume.restrict (B : Set ℝ^[N])) :=
    L2.integrable_inner (W1p.gradient wH) (W1p.gradient T2_val)
  have hint_rhs : Integrable
      (fun x ↦ PDE.matrixBilinearForm (a_eff x) (W1p.gradient ψ x) (W1p.gradient v x))
      (volume.restrict (B : Set ℝ^[N])) := by
    have hE := ha_eff.integrable_energyIntegrand_jetField (b := 0) (c := 0)
      (beta := 0) (gamma := 0) ha_eff_meas aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) v ψ
    simpa [PDE.energyIntegrand_apply, PDE.jetField_apply] using hE
  rw [← integral_add hint1 hint2] at hsum_nn
  change 0 ≤ PDE.energyFormH1 a_eff 0 0 v ψ
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine hsum_nn.trans (integral_mono_ae (hint1.add hint2) hint_rhs ?_)
  filter_upwards [huB_nn, hψ_nn, ha_eff_ae, he_neg_val, he_neg_grad, hv_grad,
    hT1_val_raw, hT1_grad_raw, hT2_grad_raw]
    with x hux hψx hae henv heng hgv hT1v hT1g hT2g
  let en : ℝ := Real.exp (-W1p.value wH x)
  let ew : ℝ := Real.exp (W1p.value wH x)
  have hen_pos : 0 < en := Real.exp_pos _
  have hen_ew : en * ew = 1 := by
    change Real.exp (-W1p.value wH x) * Real.exp (W1p.value wH x) = 1
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hen_sq : Real.exp (-2 * W1p.value wH x) = en * en := by
    change Real.exp (-2 * W1p.value wH x) =
      Real.exp (-W1p.value wH x) * Real.exp (-W1p.value wH x)
    rw [← Real.exp_add]
    congr 1; ring
  have hT1v' : W1p.value T1_val x = en * W1p.value ψ x := by rw [hT1v, henv]
  have hT1g' : W1p.gradient T1_val x =
      W1p.value ψ x • ((-en) • W1p.gradient wH x) + en • W1p.gradient ψ x := by
    rw [hT1g, henv, heng]
  have hT2g' : W1p.gradient T2_val x =
      (en * W1p.value ψ x) • W1p.gradient uB x +
      W1p.value uB x •
        (W1p.value ψ x • ((-en) • W1p.gradient wH x) + en • W1p.gradient ψ x) := by
    rw [hT2g, hT1v', hT1g']
  have hmat : PDE.matrixBilinearForm (a_eff x) (W1p.gradient ψ x) (W1p.gradient v x) =
      en * ⟪W1p.gradient uB x, W1p.gradient ψ x⟫_ℝ +
      (W1p.value uB x * en) * ⟪W1p.gradient wH x, W1p.gradient ψ x⟫_ℝ := by
    have hdot : (W1p.gradient ψ x).ofLp ⬝ᵥ (W1p.gradient v x).ofLp =
        ⟪W1p.gradient v x, W1p.gradient ψ x⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hae, PDE.matrixBilinearForm_smul_apply, PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
      hen_sq, hdot, hgv, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : en * en * (W1p.value uB x * (ew * ⟪W1p.gradient wH x, W1p.gradient ψ x⟫_ℝ) +
        ew * ⟪W1p.gradient uB x, W1p.gradient ψ x⟫_ℝ) =
        (en * ew) * (en * ⟪W1p.gradient uB x, W1p.gradient ψ x⟫_ℝ +
          (W1p.value uB x * en) * ⟪W1p.gradient wH x, W1p.gradient ψ x⟫_ℝ) := by ring
    rw [h1, hen_ew, one_mul]
  rw [hmat, hT1g', hT2g', inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, real_inner_comm (W1p.gradient wH x) (W1p.gradient uB x)]
  have hquad_nn : 0 ≤ W1p.value uB x * W1p.value ψ x * en *
      ⟪W1p.gradient wH x, W1p.gradient wH x⟫_ℝ :=
    mul_nonneg (mul_nonneg (mul_nonneg hux hψx) hen_pos.le) real_inner_self_nonneg
  linarith

/-- Given a nonnegative weak supersolution `v = e^w uB` for uniformly elliptic `a_eff` on
`B = ball x₀ R`, vanishing of a continuous representative `u_rep` at `x₀` forces `u_rep = 0` on
a concentric smaller ball. -/
private theorem vanish_on_subball_of_gauge_supersol {N : ℕ} (hN : 1 ≤ N)
    {x₀ : ℝ^[N]} {R Mu Mw : ℝ} (hR : 0 < R)
    {uB wH v : H¹(⟨ball x₀ R, isOpen_ball⟩)}
    {a_eff : ℝ^[N] → Matrix (Fin N) (Fin N) ℝ}
    {u_rep : ℝ^[N] → ℝ}
    (ha_eff : PDE.UniformlyEllipticOn (ball x₀ R) a_eff (Real.exp (-2 * Mw)) (Real.exp (2 * Mw)))
    (ha_eff_meas : AEStronglyMeasurable a_eff (volume.restrict (ball x₀ R)))
    (hv_sup : ∀ z : H₀¹(⟨ball x₀ R, isOpen_ball⟩),
      (∀ᵐ x ∂volume.restrict (ball x₀ R),
        0 ≤ W1p.value (z : H¹(⟨ball x₀ R, isOpen_ball⟩)) x) →
      0 ≤ PDE.energyFormH1 a_eff 0 0 v (z : H¹(⟨ball x₀ R, isOpen_ball⟩)))
    (hv_val : ∀ᵐ x ∂volume.restrict (ball x₀ R),
      W1p.value v x = Real.exp (W1p.value wH x) * W1p.value uB x)
    (hv_nn : ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 ≤ W1p.value v x)
    (hw_abs : ∀ᵐ x ∂volume.restrict (ball x₀ R), |W1p.value wH x| ≤ Mw)
    (huB_bd : ∀ᵐ x ∂volume.restrict (ball x₀ R), |W1p.value uB x| ≤ Mu)
    (huB_rep : (W1p.value uB : ℝ^[N] → ℝ) =ᵐ[volume.restrict (ball x₀ R)] u_rep)
    (hcontB : ContinuousOn u_rep (ball x₀ R))
    (hnnB : ∀ y ∈ ball x₀ R, 0 ≤ u_rep y) (hu₀ : u_rep x₀ = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ball x₀ ρ ⊆ ball x₀ R ∧ ∀ y ∈ ball x₀ ρ, u_rep y = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p₀, hp₀, _, CH, hCH, hHarnack⟩ :=
    PDE.exists_pos_ae_setAverage_rpow_rpow_inv_le_mul_value (ι := Fin N) (mu := volume)
      (lam := Real.exp (-2 * Mw)) (Lam := Real.exp (2 * Mw))
  let nR : ℝ := (Fintype.card (Fin N) : ℝ)
  have hsqrt_ge : 1 ≤ √nR := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  let r : ℝ := R / (8 * √nR)
  have hr_pos : 0 < r := div_pos hR (by positivity)
  have hball_eq : 8 * √(Fintype.card (Fin N) : ℝ) * r = R := by
    dsimp only [r, nR]
    field_simp
  have hball_sub : ball x₀ (8 * √(Fintype.card (Fin N) : ℝ) * r) ⊆ ball x₀ R := by
    rw [hball_eq]
  have h2r_sub : ball x₀ (2 * r) ⊆ ball x₀ R :=
    ball_subset_ball (by rw [← hball_eq]; nlinarith)
  have hr_sub : ball x₀ r ⊆ ball x₀ R :=
    ball_subset_ball (by rw [← hball_eq]; nlinarith)
  have hwh := hHarnack (Omega := ⟨ball x₀ R, isOpen_ball⟩) ha_eff ha_eff_meas hv_sup hv_nn hball_sub
  let Avg : ℝ := (⨍ y in ball x₀ (2 * r), W1p.value v y ^ p₀) ^ p₀⁻¹
  have havg_nn : 0 ≤ ⨍ y in ball x₀ (2 * r), W1p.value v y ^ p₀ :=
    average_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset h2r_sub hv_nn).mono fun y hy ↦
      Real.rpow_nonneg hy p₀)
  have hAvg_zero : Avg = 0 := by
    by_contra hne
    have hAvg_pos : 0 < Avg := lt_of_le_of_ne (Real.rpow_nonneg havg_nn _) (Ne.symm hne)
    let ε : ℝ := Avg / (2 * CH * Real.exp Mw)
    have hε_pos : 0 < ε := div_pos hAvg_pos (by positivity)
    have hcontAt : ContinuousAt u_rep x₀ := hcontB.continuousAt (ball_mem_nhds x₀ hR)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hcontAt ε hε_pos
    let ρ₀ : ℝ := min δ r
    have hρ₀_pos : 0 < ρ₀ := lt_min hδ_pos hr_pos
    have hρ₀_r : ball x₀ ρ₀ ⊆ ball x₀ r := ball_subset_ball (min_le_right _ _)
    have hρ₀_B : ball x₀ ρ₀ ⊆ ball x₀ R := hρ₀_r.trans hr_sub
    have : (ae (volume.restrict (ball x₀ ρ₀))).NeBot :=
      ae_neBot.mpr (by simp [(measure_ball_pos volume x₀ hρ₀_pos).ne'])
    have hev : ∀ᵐ y ∂volume.restrict (ball x₀ ρ₀),
        Avg ≤ CH * W1p.value v y ∧
        W1p.value v y = Real.exp (W1p.value wH y) * W1p.value uB y ∧
        |W1p.value wH y| ≤ Mw ∧
        W1p.value uB y = u_rep y ∧
        y ∈ ball x₀ ρ₀ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hρ₀_r hwh,
        ae_restrict_of_ae_restrict_of_subset hρ₀_B hv_val,
        ae_restrict_of_ae_restrict_of_subset hρ₀_B hw_abs,
        ae_restrict_of_ae_restrict_of_subset hρ₀_B huB_rep,
        ae_restrict_mem isOpen_ball.measurableSet] with y h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨y, hy1, hy2, hy3, hy4, hy5⟩ := hev.exists
    have hy_δ : dist y x₀ < δ := (mem_ball.mp hy5).trans_le (min_le_left _ _)
    have hu_lt : u_rep y < ε := by
      have hdist := hδ_lt hy_δ
      rw [hu₀, Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hexp_le : Real.exp (W1p.value wH y) ≤ Real.exp Mw :=
      Real.exp_le_exp.mpr (abs_le.mp hy3).2
    have hu_nn_y : 0 ≤ u_rep y := hnnB y (hρ₀_B hy5)
    have hv_lt : W1p.value v y < Real.exp Mw * ε := by
      rw [hy2, hy4]
      exact (mul_le_mul_of_nonneg_right hexp_le hu_nn_y).trans_lt
        (mul_lt_mul_of_pos_left hu_lt (Real.exp_pos Mw))
    have hcontra : Avg < Avg / 2 := by
      calc Avg ≤ CH * W1p.value v y := hy1
        _ < CH * (Real.exp Mw * ε) := mul_lt_mul_of_pos_left hv_lt hCH
        _ = Avg / 2 := by dsimp only [ε]; field_simp
    linarith
  have havg_zero : ⨍ y in ball x₀ (2 * r), W1p.value v y ^ p₀ = 0 :=
    (Real.rpow_eq_zero havg_nn (inv_ne_zero hp₀.ne')).mp hAvg_zero
  have hint_zero : ∫ y in ball x₀ (2 * r), W1p.value v y ^ p₀ = 0 := by
    have hsmul := measure_smul_setAverage (μ := volume) (s := ball x₀ (2 * r))
      (f := fun y ↦ W1p.value v y ^ p₀) measure_ball_lt_top.ne
    rw [havg_zero, smul_zero] at hsmul
    exact hsmul.symm
  have hv_rpow_int : Integrable (fun y ↦ W1p.value v y ^ p₀)
      (volume.restrict (ball x₀ (2 * r))) := by
    have : IsFiniteMeasure (volume.restrict (ball x₀ (2 * r))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine Integrable.of_bound
      ((Real.continuous_rpow_const hp₀.le).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.value v)).mono_measure
          (Measure.restrict_mono h2r_sub le_rfl)))
      ((Real.exp Mw * Mu) ^ p₀) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h2r_sub hv_nn,
      ae_restrict_of_ae_restrict_of_subset h2r_sub hv_val,
      ae_restrict_of_ae_restrict_of_subset h2r_sub hw_abs,
      ae_restrict_of_ae_restrict_of_subset h2r_sub huB_bd] with y h1 h2 h3 h4
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1 p₀)]
    refine Real.rpow_le_rpow h1 ?_ hp₀.le
    rw [h2]
    have h1' : 0 ≤ Real.exp (W1p.value wH y) * W1p.value uB y := h2 ▸ h1
    exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp h3).2) ((le_abs_self _).trans h4)
      (nonneg_of_mul_nonneg_right h1' (Real.exp_pos _)) (Real.exp_pos Mw).le
  have hv_rpow_zero_ae :
      (fun y ↦ W1p.value v y ^ p₀) =ᵐ[volume.restrict (ball x₀ (2 * r))] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_of_ae_restrict_of_subset h2r_sub hv_nn).mono fun y hy ↦
        Real.rpow_nonneg hy p₀) hv_rpow_int).mp hint_zero
  have hurep_zero_ae : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), u_rep y = 0 := by
    filter_upwards [hv_rpow_zero_ae, ae_restrict_of_ae_restrict_of_subset h2r_sub hv_nn,
      ae_restrict_of_ae_restrict_of_subset h2r_sub hv_val,
      ae_restrict_of_ae_restrict_of_subset h2r_sub huB_rep] with y h1 h2 h3 h4
    have hv0 : W1p.value v y = 0 := (Real.rpow_eq_zero h2 hp₀.ne').mp h1
    rw [h3, h4] at hv0
    exact (mul_eq_zero.mp hv0).resolve_left (Real.exp_pos _).ne'
  refine ⟨2 * r, by positivity, h2r_sub, fun y hy ↦ ?_⟩
  by_contra hne
  let W : Set ℝ^[N] := ball x₀ (2 * r) ∩ u_rep ⁻¹' {0}ᶜ
  have hWopen : IsOpen W :=
    (hcontB.mono h2r_sub).isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
  have hWpos : 0 < volume W := hWopen.measure_pos volume ⟨y, hy, hne⟩
  have hWae : ∀ᵐ z ∂volume, z ∈ ball x₀ (2 * r) → u_rep z = 0 :=
    (ae_restrict_iff' isOpen_ball.measurableSet).mp hurep_zero_ae
  have hWnull : volume W = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hWae)
    exact fun h ↦ hz.2 (h hz.1)
  exact hWpos.ne' hWnull

/-- If a nonnegative continuous representative of a local weak supersolution of
`-\Delta u + c(x) u \ge 0` (`c_+ \in L_{\mathrm{loc}}^q(\Omega)`, `q > \max(1, N / 2)`)
vanishes at `x₀ ∈ U`, then it vanishes on an open ball around `x₀`. -/
private theorem exists_ball_zero_of_zero_supersol {N : ℕ} (hN : 1 ≤ N)
    {Omega : Opens ℝ^[N]} {c : ℝ^[N] → ℝ} {q : ℝ} {u : H¹(Omega)}
    {u_rep : ℝ^[N] → ℝ} {U : Set ℝ^[N]} (hq1 : 1 < q) (hq : (N : ℝ) / 2 < q)
    (hc_loc : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp (fun x ↦ max (c x) 0) (ENNReal.ofReal q) (volume.restrict K))
    (hsup : ∀ (K : Set ℝ^[N]), IsCompact K → K ⊆ U →
      ∀ v : H₀¹(Omega),
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]), 0 ≤ W1p.value (v : H¹(Omega)) x) →
        (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
          |W1p.value (v : H¹(Omega)) x| ≤ C) →
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
          x ∉ K → W1p.value (v : H¹(Omega)) x = 0) →
        0 ≤ (∫ x in (Omega : Set ℝ^[N]),
              ⟪W1p.gradient u x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
            ∫ x in (Omega : Set ℝ^[N]),
              max (c x) 0 * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
    (hcont : ContinuousOn u_rep (Omega : Set ℝ^[N]))
    (hrep : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume.restrict (Omega : Set ℝ^[N])] u_rep)
    (hUopen : IsOpen U) (hUsub : U ⊆ (Omega : Set ℝ^[N]))
    (hnn : ∀ x ∈ U, 0 ≤ u_rep x) {x₀ : ℝ^[N]} (hx₀ : x₀ ∈ U) (hu₀ : u_rep x₀ = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ball x₀ ρ ⊆ U ∧ ∀ y ∈ ball x₀ ρ, u_rep y = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨R', hR'pos, hR'sub⟩ := Metric.isOpen_iff.mp hUopen x₀ hx₀
  let R : ℝ := R' / 2
  have hRpos : 0 < R := half_pos hR'pos
  have hclosed_sub : closedBall x₀ R ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR'pos)).trans hR'sub
  let B : Opens ℝ^[N] := ⟨ball x₀ R, isOpen_ball⟩
  have hB_closed : (B : Set ℝ^[N]) ⊆ closedBall x₀ R := ball_subset_closedBall
  have hB_U : (B : Set ℝ^[N]) ⊆ U := hB_closed.trans hclosed_sub
  have hBΩ : B ≤ Omega := hB_U.trans hUsub
  have hBfin : volume (B : Set ℝ^[N]) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (B : Set ℝ^[N])) := isFiniteMeasure_restrict.2 hBfin
  let uB : H¹(B) := W1p.restrictL hBΩ u
  have huB_rep : (W1p.value uB : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])] u_rep :=
    (W1p.value_restrictL_ae hBΩ u).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hBΩ) hrep)
  have huB_nn : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value uB x := by
    filter_upwards [huB_rep, ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
    rw [hx]
    exact hnn x (hB_U hxB)
  obtain ⟨Mu_raw, hMu_raw⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hcont.mono (hclosed_sub.trans hUsub))
  let Mu : ℝ := max Mu_raw 0
  have hMu0 : 0 ≤ Mu := le_max_right _ _
  have huB_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value uB x| ≤ Mu := by
    filter_upwards [huB_rep, ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
    rw [hx]
    have hle : |u_rep x| ≤ Mu_raw := by
      simpa [Real.norm_eq_abs] using hMu_raw x (hB_closed hxB)
    exact hle.trans (le_max_left _ _)
  -- Step 1: Solve `-Δw = c_+` on `B` and bound `|w| ≤ Mw` via Stampacchia's `L^∞` estimate.
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let rExp : ℝ≥0 := q.toNNReal
  have hrExp_coe : (rExp : ℝ) = q := Real.coe_toNNReal q hq0.le
  have hr1 : (1 : ℝ≥0) < rExp := by exact_mod_cast (hrExp_coe.symm ▸ hq1)
  have hrn_half : (Fintype.card (Fin N) : ℝ) < 2 * (rExp : ℝ) := by
    simp only [Fintype.card_fin, hrExp_coe]
    linarith
  have hrn_dir : (Fintype.card (Fin N) : ℝ) * (2 - (rExp : ℝ)) < 2 * (rExp : ℝ) := by
    simp only [Fintype.card_fin, hrExp_coe]
    by_cases hq2 : q ≤ 2 <;> nlinarith
  let c_pos : ℝ^[N] → ℝ := fun x ↦ max (c x) 0
  have hc_memLp : MemLp c_pos (rExp : ℝ≥0∞) (volume.restrict (B : Set ℝ^[N])) :=
    (hc_loc (closedBall x₀ R) (isCompact_closedBall x₀ R)
      (hclosed_sub.trans hUsub)).mono_measure (Measure.restrict_mono hB_closed le_rfl)
  have ha1 : PDE.UniformlyEllipticOn (B : Set ℝ^[N]) (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 1 1 :=
    PDE.uniformlyEllipticOn_const_one_one _
  obtain ⟨w, hw_sol, -⟩ :=
    ha1.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp (mu := volume) (c := 0)
      (gamma := 0) aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hBfin hr1 hrn_dir hc_memLp
  obtain ⟨Cw, hCw_pos, hCw_bd⟩ :=
    PDE.exists_ae_abs_value_le_mul_div_mul_rpow (ι := Fin N) (mu := volume) hr1 hrn_half
  let Mw : ℝ :=
    Cw * (eLpNorm c_pos (rExp : ℝ≥0∞) (volume.restrict (B : Set ℝ^[N]))).toReal / 1 *
      volume.real (B : Set ℝ^[N]) ^ (2 / (Fintype.card (Fin N) : ℝ) - (rExp : ℝ)⁻¹)
  have hMw0 : 0 ≤ Mw := mul_nonneg
    (div_nonneg (mul_nonneg hCw_pos.le ENNReal.toReal_nonneg) zero_le_one)
    (Real.rpow_nonneg measureReal_nonneg _)
  let wH : H¹(B) := (w : H¹(B))
  have hw_abs : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value wH x| ≤ Mw :=
    hCw_bd (Omega := B) (a := fun _ ↦ 1) (c := 0) (lam := 1) (Lam := 1) (gamma := 0)
      (f := c_pos) (u := w) hBfin ha1 aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hc_memLp hw_sol
  -- Step 2: Exponential gauge `v = e^w * uB` and uniformly elliptic scalar matrix `a_eff`.
  obtain ⟨e_pos, he_pos_val, he_pos_grad⟩ := exists_w1p_exp_of_ae_abs_le (1 : ℝ) hMw0 hw_abs
  obtain ⟨e_neg, he_neg_val_raw, he_neg_grad_raw⟩ :=
    exists_w1p_exp_of_ae_abs_le (-1 : ℝ) hMw0 hw_abs
  have he_neg_val : (W1p.value e_neg : ℝ^[N] → ℝ) =ᵐ[volume.restrict (B : Set ℝ^[N])]
      fun x ↦ Real.exp (-W1p.value wH x) :=
    he_neg_val_raw.mono fun x hx ↦ by simpa [neg_one_mul] using hx
  have he_neg_grad : (W1p.gradient e_neg : ℝ^[N] → ℝ^[N]) =ᵐ[volume.restrict (B : Set ℝ^[N])]
      fun x ↦ (-Real.exp (-W1p.value wH x)) • W1p.gradient wH x :=
    he_neg_grad_raw.mono fun x hx ↦ by simpa [neg_one_mul] using hx
  have he_pos_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value e_pos x| ≤ Real.exp Mw := by
    filter_upwards [he_pos_val, hw_abs] with x hval hwx
    rw [hval, one_mul, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp hwx).2
  have he_neg_bd : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), |W1p.value e_neg x| ≤ Real.exp Mw := by
    filter_upwards [he_neg_val, hw_abs] with x hval hwx
    rw [hval, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hwx).1])
  obtain ⟨v, hv_val_raw, hv_grad_raw⟩ :=
    exists_w1p_mul_of_ae_abs_le (Real.exp_pos Mw).le hMu0 he_pos_bd huB_bd
  have hv_val : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      W1p.value v x = Real.exp (W1p.value wH x) * W1p.value uB x := by
    filter_upwards [hv_val_raw, he_pos_val] with x h1 h2
    rw [h1, h2, one_mul]
  have hv_grad : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      W1p.gradient v x =
        W1p.value uB x • (Real.exp (W1p.value wH x) • W1p.gradient wH x) +
        Real.exp (W1p.value wH x) • W1p.gradient uB x := by
    filter_upwards [hv_grad_raw, he_pos_val, he_pos_grad] with x h1 h2 h3
    rw [h1, h2, h3, one_mul, one_mul]
  have hv_nn : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value v x :=
    (hv_val.and huB_nn).mono fun x ⟨h1, h2⟩ ↦ by rw [h1]; exact mul_nonneg (Real.exp_pos _).le h2
  let w_cl : ℝ^[N] → ℝ := fun x ↦ max (-Mw) (min Mw (W1p.value wH x))
  let a_eff : ℝ^[N] → Matrix (Fin N) (Fin N) ℝ :=
    fun x ↦ Real.exp (-2 * w_cl x) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have ha_eff : PDE.UniformlyEllipticOn (B : Set ℝ^[N]) a_eff
      (Real.exp (-2 * Mw)) (Real.exp (2 * Mw)) := by
    refine PDE.uniformlyEllipticOn_smul_one (B : Set ℝ^[N]) (fun x ↦ Real.exp (-2 * w_cl x))
      (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) ?_
    intro x _
    have hcl_lo : -Mw ≤ w_cl x := le_max_left _ _
    have hcl_hi : w_cl x ≤ Mw := max_le (by linarith) (min_le_left _ _)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have ha_eff_meas : AEStronglyMeasurable a_eff (volume.restrict (B : Set ℝ^[N])) := by
    have hcont_mat : Continuous (fun t : ℝ ↦
        Real.exp (-2 * max (-Mw) (min Mw t)) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      fun_prop
    exact hcont_mat.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.value wH))
  have ha_eff_ae : ∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]),
      a_eff x = Real.exp (-2 * W1p.value wH x) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    filter_upwards [hw_abs] with x hwx
    have hwx' := abs_le.mp hwx
    have hwcl : w_cl x = W1p.value wH x := by
      simp [w_cl, min_eq_right hwx'.2, max_eq_right hwx'.1]
    simp [a_eff, hwcl]
  -- Step 3: Density closure from `φ⁺` (`φ ∈ C_c^∞(B)`) to all nonnegative `z ∈ H₀¹(B)`.
  have hv_supersol : ∀ z : H₀¹(B),
      (∀ᵐ x ∂volume.restrict (B : Set ℝ^[N]), 0 ≤ W1p.value (z : H¹(B)) x) →
      0 ≤ PDE.energyFormH1 a_eff 0 0 v (z : H¹(B)) := by
    have h2ne : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hcoeff := PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := B)
      (a := a_eff) (b := 0) (c := 0) (beta := 0) (gamma := 0) ha_eff.upper_nonneg ha_eff_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ ha_eff.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    have hclosed : IsClosed
        {z : H¹(B) | 0 ≤ PDE.energyFormH1 a_eff 0 0 v (W1p.posPart h2ne z)} := by
      simp only [← PDE.energyFormH1L_apply hcoeff]
      exact isClosed_le continuous_const
        ((PDE.energyFormH1L hcoeff v).continuous.comp (W1p.continuous_posPart h2ne))
    have htest : ∀ φ : 𝓓(B, ℝ),
        0 ≤ PDE.energyFormH1 a_eff 0 0 v
          (W1p.posPart h2ne (W1p.ofTestFunctionₗ volume B 2 φ)) :=
      gauge_energyFormH1_posPart_test_nonneg hMu0 huB_nn huB_bd he_neg_val he_neg_grad
        he_neg_bd hv_grad ha_eff ha_eff_meas ha_eff_ae
        (fun T hT_nn CT hCT hT_bd ↦
          local_supersol_ball_of_global hBΩ hB_closed rfl
            (hsup (closedBall x₀ R) (isCompact_closedBall x₀ R) hclosed_sub) hT_nn hCT hT_bd)
        (fun T ↦ by
          have h := hw_sol T
          rwa [PDE.energyFormH1_one_zero_zero_eq_inner, W1p.inner_gradient_eq_setIntegral] at h)
    intro z hz
    have hmem := w1p0Submodule_subset_of_isClosed hclosed htest z.2
    rwa [mem_ofPred_eq, W1p.posPart_eq_self_of_ae_nonneg h2ne hz] at hmem
  -- Step 4: Moser weak Harnack yields vanishing on a concentric ball around `x₀`.
  obtain ⟨ρ, hρ_pos, hρ_sub, hρ_zero⟩ :=
    vanish_on_subball_of_gauge_supersol hN hRpos ha_eff ha_eff_meas hv_supersol
      hv_val hv_nn hw_abs huB_bd huB_rep (hcont.mono (hB_U.trans hUsub))
      (fun y hy ↦ hnn y (hB_U hy)) hu₀
  exact ⟨ρ, hρ_pos, hρ_sub.trans hB_U, hρ_zero⟩

end GaugeAndHarnack

/-! ### Connected-domain Harnack strict positivity -/

/-- Connected-domain strict positivity for continuous representatives of nonnegative local weak
supersolutions $u \in H^1(\Omega)$ of $-\Delta u + c_+(x) u \ge 0$ in dimension $N \ge 1$ when
$c_+ \in L_{\mathrm{loc}}^q(\Omega)$ with $q > \max(1, N / 2)$. -/
theorem weakSupersol_pos_of_preconnected {N : ℕ} (hN : 1 ≤ N)
    (Omega : Opens ℝ^[N]) {c : ℝ^[N] → ℝ} {q : ℝ} (u : H¹(Omega))
    (u_rep : ℝ^[N] → ℝ) (U : Set ℝ^[N]) (hq1 : 1 < q) (hq : (N : ℝ) / 2 < q)
    (hc_loc : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp (fun x ↦ max (c x) 0) (ENNReal.ofReal q) (volume.restrict K))
    (hsup : ∀ (K : Set ℝ^[N]), IsCompact K → K ⊆ U →
      ∀ v : H₀¹(Omega),
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]), 0 ≤ W1p.value (v : H¹(Omega)) x) →
        (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
          |W1p.value (v : H¹(Omega)) x| ≤ C) →
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
          x ∉ K → W1p.value (v : H¹(Omega)) x = 0) →
        0 ≤ (∫ x in (Omega : Set ℝ^[N]),
              ⟪W1p.gradient u x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
            ∫ x in (Omega : Set ℝ^[N]),
              max (c x) 0 * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
    (hcont : ContinuousOn u_rep (Omega : Set ℝ^[N]))
    (hrep : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume.restrict (Omega : Set ℝ^[N])] u_rep)
    (hUopen : IsOpen U) (hUpre : IsPreconnected U) (hUsub : U ⊆ (Omega : Set ℝ^[N]))
    (hnn : ∀ x ∈ U, 0 ≤ u_rep x) (hpos : ∃ x₀ ∈ U, 0 < u_rep x₀) :
    ∀ x ∈ U, 0 < u_rep x := by
  let P : Set ℝ^[N] := U ∩ u_rep ⁻¹' Ioi 0
  let Z : Set ℝ^[N] := {x ∈ U | u_rep x = 0}
  have hPopen : IsOpen P := (hcont.mono hUsub).isOpen_inter_preimage hUopen isOpen_Ioi
  have hZopen : IsOpen Z := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ρ, hρ, hρsub, hρzero⟩ :=
      exists_ball_zero_of_zero_supersol hN hq1 hq hc_loc hsup hcont hrep
        hUopen hUsub hnn hx.1 hx.2
    exact ⟨ρ, hρ, fun y hy ↦ ⟨hρsub hy, hρzero y hy⟩⟩
  have hdisj : Disjoint P Z :=
    Set.disjoint_left.mpr fun _ hP hZ ↦ (ne_of_gt hP.2) hZ.2
  have hsub_union : U ⊆ P ∪ Z := fun x hx ↦ by
    rcases lt_or_eq_of_le (hnn x hx) with hgt | heq
    · exact Or.inl ⟨hx, hgt⟩
    · exact Or.inr ⟨hx, heq.symm⟩
  have hUP : (U ∩ P).Nonempty := by
    obtain ⟨x₀, hx₀U, hx₀pos⟩ := hpos
    exact ⟨x₀, hx₀U, hx₀U, hx₀pos⟩
  have hUsubP : U ⊆ P := hUpre.subset_left_of_subset_union hPopen hZopen hdisj hsub_union hUP
  exact fun x hx ↦ (hUsubP hx).2

/-- Connected-domain strict positivity for continuous representatives of nonnegative local weak
linear elliptic supersolutions $u \in H^1(\Omega)$ of $-\Delta u + c(x) u \ge 0$ in dimension
$N \ge 1$ when $c \in L_{\mathrm{loc}}^q(\Omega)$ with $q > \max(1, N / 2)$. -/
theorem weakLinearSupersol_pos_of_preconnected {N : ℕ} (hN : 1 ≤ N)
    (Omega : Opens ℝ^[N]) {c : ℝ^[N] → ℝ} {q : ℝ} (u : H¹(Omega))
    (u_rep : ℝ^[N] → ℝ) (U : Set ℝ^[N]) (hq1 : 1 < q) (hq : (N : ℝ) / 2 < q)
    (hc_loc : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp c (ENNReal.ofReal q) (volume.restrict K))
    (hsup : ∀ (K : Set ℝ^[N]), IsCompact K → K ⊆ U →
      ∀ v : H₀¹(Omega),
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]), 0 ≤ W1p.value (v : H¹(Omega)) x) →
        (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
          |W1p.value (v : H¹(Omega)) x| ≤ C) →
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
          x ∉ K → W1p.value (v : H¹(Omega)) x = 0) →
        0 ≤ (∫ x in (Omega : Set ℝ^[N]),
              ⟪W1p.gradient u x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
            ∫ x in (Omega : Set ℝ^[N]),
              c x * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
    (hcont : ContinuousOn u_rep (Omega : Set ℝ^[N]))
    (hrep : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume.restrict (Omega : Set ℝ^[N])] u_rep)
    (hUopen : IsOpen U) (hUpre : IsPreconnected U) (hUsub : U ⊆ (Omega : Set ℝ^[N]))
    (hnn : ∀ x ∈ U, 0 ≤ u_rep x) (hpos : ∃ x₀ ∈ U, 0 < u_rep x₀) :
    ∀ x ∈ U, 0 < u_rep x := by
  refine weakSupersol_pos_of_preconnected hN Omega (c := c) u u_rep U hq1 hq ?_ ?_
    hcont hrep hUopen hUpre hUsub hnn hpos
  · intro K hK hKΩ
    have hcK := hc_loc K hK hKΩ
    refine MemLp.of_le hcK (hcK.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · intro K hK hKU v hv_nn ⟨C, hv_bd⟩ hv_supp
    have hKΩ : K ⊆ (Omega : Set ℝ^[N]) := hKU.trans hUsub
    have hKmeas : MeasurableSet K := hK.measurableSet
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    have hc_intK : Integrable c (volume.restrict K) :=
      (hc_loc K hK hKΩ).integrable (by simpa using ENNReal.ofReal_le_ofReal hq1.le)
    obtain ⟨Mu_raw, hMu_raw⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKΩ)
    let Mu : ℝ := max Mu_raw 0
    let C0 : ℝ := max C 0
    have hMu0 : 0 ≤ Mu := le_max_right _ _
    have huv_K_bd : ∀ᵐ x ∂volume.restrict K,
        |W1p.value u x * W1p.value (v : H¹(Omega)) x| ≤ Mu * C0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ hrep,
        ae_restrict_of_ae_restrict_of_subset hKΩ hv_bd, ae_restrict_mem hKmeas]
        with x hrx hbx hxK
      rw [abs_mul, hrx]
      have h1 : |u_rep x| ≤ Mu := by
        have hle : |u_rep x| ≤ Mu_raw := by simpa [Real.norm_eq_abs] using hMu_raw x hxK
        exact hle.trans (le_max_left _ _)
      exact mul_le_mul h1 (hbx.trans (le_max_left _ _)) (abs_nonneg _) hMu0
    have huv_K_meas : AEStronglyMeasurable
        (fun x ↦ W1p.value u x * W1p.value (v : H¹(Omega)) x) (volume.restrict K) :=
      ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
        (Measure.restrict_mono hKΩ le_rfl)).mul
        ((Lp.aestronglyMeasurable (W1p.value (v : H¹(Omega)))).mono_measure
          (Measure.restrict_mono hKΩ le_rfl))
    have hcuv_K : Integrable
        (fun x ↦ c x * (W1p.value u x * W1p.value (v : H¹(Omega)) x)) (volume.restrict K) := by
      refine (hc_intK.norm.const_mul (Mu * C0)).mono'
        (hc_intK.aestronglyMeasurable.mul huv_K_meas) ?_
      filter_upwards [huv_K_bd] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (Mu * C0)]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hcpos_intK : Integrable (fun x ↦ max (c x) 0) (volume.restrict K) := by
      refine hc_intK.norm.mono' (hc_intK.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hcpos_uv_K : Integrable
        (fun x ↦ max (c x) 0 * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
        (volume.restrict K) := by
      refine (hcpos_intK.norm.const_mul (Mu * C0)).mono'
        (hcpos_intK.aestronglyMeasurable.mul huv_K_meas) ?_
      filter_upwards [huv_K_bd] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (Mu * C0)]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hind_int : ∀ {F : ℝ^[N] → ℝ}, Integrable F (volume.restrict K) →
        (∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]), x ∉ K → F x = 0) →
        Integrable F (volume.restrict (Omega : Set ℝ^[N])) := by
      intro F hFK hF0
      have h_ind : Integrable (K.indicator F) (volume.restrict (Omega : Set ℝ^[N])) := by
        rw [integrable_indicator_iff hKmeas]
        change Integrable F ((volume.restrict (Omega : Set ℝ^[N])).restrict K)
        rwa [Measure.restrict_restrict_of_subset hKΩ]
      refine h_ind.congr ?_
      filter_upwards [hF0] with x hx0
      by_cases hxK : x ∈ K
      · simp [indicator_of_mem hxK]
      · simp [indicator_of_notMem hxK, hx0 hxK]
    have hcuv_Ω : Integrable
        (fun x ↦ c x * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
        (volume.restrict (Omega : Set ℝ^[N])) :=
      hind_int hcuv_K (hv_supp.mono fun x hx0 hxK ↦ by rw [hx0 hxK, mul_zero, mul_zero])
    have hcpos_uv_Ω : Integrable
        (fun x ↦ max (c x) 0 * (W1p.value u x * W1p.value (v : H¹(Omega)) x))
        (volume.restrict (Omega : Set ℝ^[N])) :=
      hind_int hcpos_uv_K (hv_supp.mono fun x hx0 hxK ↦ by rw [hx0 hxK, mul_zero, mul_zero])
    have huv_nn : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
        0 ≤ W1p.value u x * W1p.value (v : H¹(Omega)) x := by
      filter_upwards [hrep, hv_nn, hv_supp] with x hrx hvn hv0
      by_cases hxK : x ∈ K
      · rw [hrx]
        exact mul_nonneg (hnn x (hKU hxK)) hvn
      · rw [hv0 hxK, mul_zero]
    have hint_le :
        (∫ x in (Omega : Set ℝ^[N]), c x * (W1p.value u x * W1p.value (v : H¹(Omega)) x)) ≤
          ∫ x in (Omega : Set ℝ^[N]),
            max (c x) 0 * (W1p.value u x * W1p.value (v : H¹(Omega)) x) :=
      integral_mono_ae hcuv_Ω hcpos_uv_Ω
        (huv_nn.mono fun x hx ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    have hsup0 := hsup K hK hKU v hv_nn ⟨C, hv_bd⟩ hv_supp
    linarith

/-- Connected-domain strict positivity for continuous representatives of nonnegative weak solutions
of $-\Delta u + \lambda u + V(x) u = |u|^{p-2} u$ in dimension $N \ge 2$ when
$V \in L_{\mathrm{loc}}^q(\Omega)$ with $q > N / 2$. -/
theorem weakSchrodingerSol_pos_of_preconnected {N : ℕ} (hN : 2 ≤ N)
    (Omega : Opens ℝ^[N]) {p : ℝ} (lam : ℝ) {V : ℝ^[N] → ℝ} {q : ℝ} (u : H₀¹(Omega))
    (u_rep : ℝ^[N] → ℝ) (U : Set ℝ^[N]) (_hp : 2 < p) (hq : (N : ℝ) / 2 < q)
    (hVloc : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp V (ENNReal.ofReal q) (volume.restrict K))
    (hsol : IsWeakSchrodingerSol Omega p lam V u)
    (hcont : ContinuousOn u_rep (Omega : Set ℝ^[N]))
    (hrep : (W1p.value (u : H¹(Omega)) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict (Omega : Set ℝ^[N])] u_rep)
    (hUopen : IsOpen U) (hUpre : IsPreconnected U) (hUsub : U ⊆ (Omega : Set ℝ^[N]))
    (hnn : ∀ x ∈ U, 0 ≤ u_rep x) (hpos : ∃ x₀ ∈ U, 0 < u_rep x₀) :
    ∀ x ∈ U, 0 < u_rep x := by
  have hN1 : 1 ≤ N := by omega
  have hq1 : 1 < q := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine weakLinearSupersol_pos_of_preconnected hN1 Omega (c := fun x ↦ lam + V x)
    (u : H¹(Omega)) u_rep U hq1 hq ?_ ?_ hcont hrep hUopen hUpre hUsub hnn hpos
  · intro K hK hKΩ
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact (memLp_const lam).add (hVloc K hK hKΩ)
  · intro K _ hKU v hv_nn _ hv_supp
    have heq := hsol.integral_eq v
    have hrhs_nn : 0 ≤ ∫ x in (Omega : Set ℝ^[N]),
        |W1p.value (u : H¹(Omega)) x| ^ (p - 2) *
          W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hrep, hv_nn, hv_supp] with x hrx hvn hv0
      by_cases hxK : x ∈ K
      · have hux : 0 ≤ W1p.value (u : H¹(Omega)) x := hrx ▸ hnn x (hKU hxK)
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hux) hvn
      · simp [hv0 hxK]
    have huv_int : Integrable
        (fun x ↦ W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict (Omega : Set ℝ^[N])) := by
      refine (L2.integrable_inner (W1p.value (u : H¹(Omega)))
        (W1p.value (v : H¹(Omega)))).congr (Eventually.of_forall fun x ↦ ?_)
      simp [mul_comm]
    have hVuv_int : Integrable
        (fun x ↦ V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict (Omega : Set ℝ^[N])) := (isWeakSchrodingerSol_iff.mp hsol v).1
    have hpot_eq :
        lam * (∫ x in (Omega : Set ℝ^[N]),
            W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
          (∫ x in (Omega : Set ℝ^[N]),
            V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) =
          ∫ x in (Omega : Set ℝ^[N]),
            (lam + V x) * (W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) := by
      rw [← integral_const_mul, ← integral_add (huv_int.const_mul lam) hVuv_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      ring
    linarith

end PaperLib.Analysis.SemilinearEllipticSplitting
