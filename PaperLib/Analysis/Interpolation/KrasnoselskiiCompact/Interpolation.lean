/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.Interpolation.KrasnoselskiiCompact.AveragingProjection

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Krasnosel'skii's Interpolation Theorem for Compact Operators on $L^p$ Spaces

This module formalizes Krasnosel'skii's interpolation theorem for compact linear operators
between $L^p$ spaces over arbitrary and $\sigma$-finite measure spaces, together with Riesz--Thorin
interpolation on finite-measure simple functions, simultaneous simple-function approximation, the
$L^{p_0}$--$L^2$ specialization, and the application to Hilbert--Schmidt integral operators.
Concrete positive and endpoint-sharpness witnesses are provided in
`PaperLib.Analysis.Interpolation.KrasnoselskiiCompact.Examples`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Interpolation.rieszThorinScalarConst`: the Riesz--Thorin scalar constant $c_{\mathbb{C}}
  = 1$, $c_{\mathbb{R}} = 2$.

## Main results

* `PaperLib.Interpolation.rieszThorin_finMeasSimpleFunc`: Riesz--Thorin inequality on
  finite-measure simple functions over $\mathbb{R}$ and $\mathbb{C}$.
* `PaperLib.Interpolation.exists_tendsto_finMeasSimpleFunc`: simultaneous approximation in
  $L^{r_1} \cap L^{r_2}$ by finite-measure simple functions.
* `PaperLib.Interpolation.isCompactOperator_of_compatible_compact`: Krasnosel'skii's
  interpolation theorem for compatible operators.
* `PaperLib.Interpolation.existsUnique_compactOperator_krasnoselskii`: existence, uniqueness,
  Riesz--Thorin norm bound, compactness, and $L^{p_i} \cap L^p$ agreement of the interpolated
  operator.
* `PaperLib.Interpolation.existsUnique_compactOperator_krasnoselskii_L2_Lp`: specialization to
  operators bounded on $L^{p_0}(\mu)$ and compact on $L^2(\mu)$.
* `PaperLib.Interpolation.existsUnique_compactOperator_hilbertSchmidt_Lp`: compactness on
  intermediate $L^p(\mu)$ spaces for $L^{p_0}$-bounded Hilbert--Schmidt integral operators.

## References

* M. A. Krasnosel'skii, *On a theorem of M. Riesz*, Dokl. Akad. Nauk SSSR **131** (1960), 246–248.
* M. A. Krasnosel'skii, P. P. Zabreiko, E. I. Pustyl'nik, and P. E. Sobolevskii, *Integral
  Operators in Spaces of Summable Functions*, Noordhoff, Leiden, 1976, Theorem 3.10,
  `doi:10.1007/978-94-010-1542-4`.
* J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, Berlin–Heidelberg, 1976,
  `doi:10.1007/978-3-642-66451-9`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, New York, 2014,
  `doi:10.1007/978-1-4939-1194-3`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.Interpolation

section RieszThorinAndApprox

/-- The Riesz--Thorin scalar constant $c_{\mathbb{K}}$, equal to $2$ when $\mathbb{K} = \mathbb{R}$
and $1$ when $\mathbb{K} = \mathbb{C}$. -/
def rieszThorinScalarConst (𝕜 : Type*) [RCLike 𝕜] : ℝ≥0 :=
  if (RCLike.I : 𝕜) = 0 then 2 else 1

@[simp]
theorem rieszThorinScalarConst_real : rieszThorinScalarConst ℝ = 2 := by
  simp [rieszThorinScalarConst]

@[simp]
theorem rieszThorinScalarConst_complex : rieszThorinScalarConst ℂ = 1 := by
  simp [rieszThorinScalarConst]

private lemma eLpNorm_comp_linearIsometry {γ E F : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (g : γ →ₘ[ρ] E) (r : ℝ≥0∞) :
    eLpNorm (AEEqFun.comp (e : E → F) e.continuous g : γ → F) r ρ =
      eLpNorm (g : γ → E) r ρ := by
  refine eLpNorm_congr_eNorm_ae (AEEqFun.aestronglyMeasurable _)
    (AEEqFun.aestronglyMeasurable _) ?_
  filter_upwards [AEEqFun.coeFn_comp (e : E → F) e.continuous g] with y hy
  rw [hy, Function.comp_apply, eNorm_eq_iff_norm_eq]
  exact e.norm_map _

/-- **Riesz--Thorin interpolation on finite-measure simple functions** over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$: if $U_0 \colon \mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K}) \to
L^0(Y, \nu; \mathbb{K})$ satisfies $\lVert U_0(s) \rVert_{L^{q_i}(\nu)} \le M_i \lVert s
\rVert_{L^{p_i}(\mu)}$ for $i \in \{0, 1\}$, then $U_0(s) \in L^q(\nu; \mathbb{K})$ and
$\lVert U_0(s) \rVert_{L^q(\nu)} \le c_{\mathbb{K}} M_0^{1-\theta} M_1^\theta \lVert s
\rVert_{L^p(\mu)}$ for all $s \in \mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$. -/
theorem rieszThorin_finMeasSimpleFunc {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_cond : q ≠ ∞ ∨ SigmaFinite ν)
    (U₀ : finMeasSimpleFunc α 𝕜 μ →ₗ[𝕜] (β →ₘ[ν] 𝕜)) {M₀ M₁ : ℝ≥0}
    (hM₀ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      eLpNorm (U₀ s : β → 𝕜) q₀ ν ≤ M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ)
    (hM₁ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      eLpNorm (U₀ s : β → 𝕜) q₁ ν ≤ M₁ * eLpNorm (s.1 : α → 𝕜) p₁ μ)
    (s : finMeasSimpleFunc α 𝕜 μ) :
    MemLp (U₀ s : β → 𝕜) q ν ∧
      eLpNorm (U₀ s : β → 𝕜) q ν ≤
        ↑(rieszThorinScalarConst 𝕜 * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (s.1 : α → 𝕜) p μ := by
  have hmemq : MemLp (U₀ s : β → 𝕜) q ν := by
    have hq₀_ne : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
    have hq₁_ne : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
    have hmem0 : MemLp (U₀ s : β → 𝕜) q₀ ν :=
      (hM₀ s).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (memLp_of_mem_finMeasSimpleFunc s.2 p₀).eLpNorm_lt_top)
    have hmem1 : MemLp (U₀ s : β → 𝕜) q₁ ν :=
      (hM₁ s).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (memLp_of_mem_finMeasSimpleFunc s.2 p₁).eLpNorm_lt_top)
    rcases Set.mem_uIcc.1 (TauCeti.mem_uIcc_of_inv_eq ⟨hθ.1.le, hθ.2.le⟩ hq) with h | h
    · exact hmem0.of_le_of_le hmem1 hq₀_ne h.1 h.2
    · exact hmem1.of_le_of_le hmem0 hq₁_ne h.1 h.2
  refine ⟨hmemq, ?_⟩
  let A : Set α := {x : α | s.1 x ≠ 0}
  have hA : MeasurableSet A := (s.1.measurableSet_fiber 0).compl
  let res : SimpleFunc α 𝕜 →ₗ[𝕜] finMeasSimpleFunc α 𝕜 μ :=
    { toFun := fun g ↦
        ⟨SimpleFunc.piecewise A hA g (SimpleFunc.const α 0), by
          rw [mem_finMeasSimpleFunc_iff]
          refine (measure_mono fun x hx ↦ ?_).trans_lt
            ((mem_finMeasSimpleFunc_iff (μ := μ) s.1).1 s.2)
          by_contra hnot
          have hx0 : SimpleFunc.piecewise A hA g (SimpleFunc.const α 0) x = 0 := by
            have hxA : x ∉ A := hnot
            simp [SimpleFunc.piecewise_apply, hxA]
          exact hx hx0⟩
      map_add' := fun g₁ g₂ ↦ by
        refine Subtype.ext (SimpleFunc.ext fun x ↦ ?_)
        by_cases hx : x ∈ A <;> simp [SimpleFunc.piecewise_apply, hx]
      map_smul' := fun c g ↦ by
        refine Subtype.ext (SimpleFunc.ext fun x ↦ ?_)
        by_cases hx : x ∈ A <;> simp [SimpleFunc.piecewise_apply, hx] }
  have hres_s : res s.1 = s := by
    refine Subtype.ext (SimpleFunc.ext fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp [res, SimpleFunc.piecewise_apply, hx]
    · have hs0 : s.1 x = 0 := by simpa [A] using hx
      simp [res, SimpleFunc.piecewise_apply, hx, hs0]
  have hres_norm : ∀ (r : ℝ≥0∞) (g : SimpleFunc α 𝕜),
      eLpNorm ((res g).1 : α → 𝕜) r μ ≤ eLpNorm (g : α → 𝕜) r μ := by
    intro r g
    refine eLpNorm_mono_eNorm (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp [res, SimpleFunc.piecewise_apply, hx]
    · simp [res, SimpleFunc.piecewise_apply, hx]
  let U : SimpleFunc α 𝕜 →ₗ[𝕜] (β →ₘ[ν] 𝕜) := U₀.comp res
  have hUs : U s.1 = U₀ s := by simp [U, hres_s]
  have hU₀ : ∀ g : SimpleFunc α 𝕜, eLpNorm (U g : β → 𝕜) q₀ ν ≤ M₀ * eLpNorm (g : α → 𝕜) p₀ μ :=
    fun g ↦ (hM₀ (res g)).trans (by gcongr; exact hres_norm p₀ g)
  have hU₁ : ∀ g : SimpleFunc α 𝕜, eLpNorm (U g : β → 𝕜) q₁ ν ≤ M₁ * eLpNorm (g : α → 𝕜) p₁ μ :=
    fun g ↦ (hM₁ (res g)).trans (by gcongr; exact hres_norm p₁ g)
  have apply_rt : ∀ (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)) {N₀ N₁ : ℝ≥0},
      (∀ f, eLpNorm (T f : β → ℂ) q₀ ν ≤ N₀ * eLpNorm (f : α → ℂ) p₀ μ) →
      (∀ f, eLpNorm (T f : β → ℂ) q₁ ν ≤ N₁ * eLpNorm (f : α → ℂ) p₁ μ) →
      ∀ f, eLpNorm (T f : β → ℂ) q ν ≤ ↑(N₀ ^ (1 - θ) * N₁ ^ θ) * eLpNorm (f : α → ℂ) p μ := by
    intro T N₀ N₁ hT₀ hT₁ f
    rcases hq_cond with hq_top | _
    · exact TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top hq₀ hq₁ hθ hp hq hq_top hT₀
        hT₁ f
    · exact TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hθ hp hq hT₀ hT₁ f
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · have hc : rieszThorinScalarConst 𝕜 = 2 := by simp [rieszThorinScalarConst, hI]
    rw [hc]
    let e : 𝕜 ≃ₗᵢ[ℝ] ℝ := RCLike.realLinearIsometryEquiv hI
    let ι : 𝕜 →ₗᵢ[ℝ] ℂ := Complex.ofRealLI.comp e.toLinearIsometry
    let reMap : SimpleFunc α ℂ →ₗ[ℝ] SimpleFunc α 𝕜 :=
      { toFun := fun f ↦ f.map fun z ↦ e.symm z.re
        map_add' := fun f₁ f₂ ↦ SimpleFunc.ext fun x ↦ by simp
        map_smul' := fun a f ↦ SimpleFunc.ext fun x ↦ by
          change e.symm ((a • f x).re) = a • e.symm (f x).re
          rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero, ← smul_eq_mul, e.symm.map_smul] }
    let imMap : SimpleFunc α ℂ →ₗ[ℝ] SimpleFunc α 𝕜 :=
      { toFun := fun f ↦ f.map fun z ↦ e.symm z.im
        map_add' := fun f₁ f₂ ↦ SimpleFunc.ext fun x ↦ by simp
        map_smul' := fun a f ↦ SimpleFunc.ext fun x ↦ by
          change e.symm ((a • f x).im) = a • e.symm (f x).im
          rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            add_zero, ← smul_eq_mul, e.symm.map_smul] }
    have hreI : ∀ f : SimpleFunc α ℂ, reMap ((Complex.I : ℂ) • f) = -imMap f := fun f ↦
      SimpleFunc.ext fun x ↦ by simp [reMap, imMap]
    have himI : ∀ f : SimpleFunc α ℂ, imMap ((Complex.I : ℂ) • f) = reMap f := fun f ↦
      SimpleFunc.ext fun x ↦ by simp [reMap, imMap]
    let liftAEEq : (β →ₘ[ν] 𝕜) →ₗ[ℝ] (β →ₘ[ν] ℂ) :=
      { toFun := fun g ↦ AEEqFun.comp (ι : 𝕜 → ℂ) ι.continuous g
        map_add' := fun g₁ g₂ ↦ AEEqFun.ext <| by
          filter_upwards [AEEqFun.coeFn_comp (ι : 𝕜 → ℂ) ι.continuous (g₁ + g₂),
            AEEqFun.coeFn_add g₁ g₂, AEEqFun.coeFn_comp (ι : 𝕜 → ℂ) ι.continuous g₁,
            AEEqFun.coeFn_comp (ι : 𝕜 → ℂ) ι.continuous g₂,
            AEEqFun.coeFn_add (AEEqFun.comp (ι : 𝕜 → ℂ) ι.continuous g₁)
              (AEEqFun.comp (ι : 𝕜 → ℂ) ι.continuous g₂)] with y h₁ hadd h₂ h₃ h₄
          rw [h₁, Function.comp_apply, hadd, Pi.add_apply, map_add, h₄, Pi.add_apply, h₂, h₃]
          rfl
        map_smul' := fun a g ↦ AEEqFun.ext <| by
          filter_upwards [AEEqFun.coeFn_comp (ι : 𝕜 → ℂ) ι.continuous (a • g),
            AEEqFun.coeFn_smul a g, AEEqFun.coeFn_comp (ι : 𝕜 → ℂ) ι.continuous g,
            AEEqFun.coeFn_smul a (AEEqFun.comp (ι : 𝕜 → ℂ) ι.continuous g)] with y h₁ hsmul h₂ h₃
          rw [RingHom.id_apply, h₁, Function.comp_apply, hsmul, Pi.smul_apply, map_smul, h₃,
            Pi.smul_apply, h₂]
          rfl }
    let Ur : SimpleFunc α 𝕜 →ₗ[ℝ] (β →ₘ[ν] 𝕜) := U.restrictScalars ℝ
    let U_C : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
      { toFun := fun f ↦ liftAEEq (Ur (reMap f)) + Complex.I • liftAEEq (Ur (imMap f))
        map_add' := fun f₁ f₂ ↦ by
          simp only [map_add, smul_add]
          abel
        map_smul' := fun c f ↦ by
          have hcf : c • f = (c.re : ℝ) • f + (c.im : ℝ) • ((Complex.I : ℂ) • f) := by
            ext x
            simp only [FunLike.coe_smul, FunLike.coe_add, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Complex.real_smul]
            nth_rw 1 [← Complex.re_add_im c]
            ring
          have hI_map : liftAEEq (Ur (reMap ((Complex.I : ℂ) • f))) +
              Complex.I • liftAEEq (Ur (imMap ((Complex.I : ℂ) • f))) =
              Complex.I • (liftAEEq (Ur (reMap f)) + Complex.I • liftAEEq (Ur (imMap f))) := by
            rw [hreI, himI]
            simp only [map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
            abel
          have hsmul_r : ∀ (a : ℝ) (g : β →ₘ[ν] ℂ), (a : ℝ) • g = (a : ℂ) • g := fun _ _ ↦ rfl
          calc
            liftAEEq (Ur (reMap (c • f))) + Complex.I • liftAEEq (Ur (imMap (c • f)))
                = liftAEEq (Ur (reMap ((c.re : ℝ) • f + (c.im : ℝ) • ((Complex.I : ℂ) • f)))) +
                    Complex.I • liftAEEq (Ur (imMap ((c.re : ℝ) • f +
                      (c.im : ℝ) • ((Complex.I : ℂ) • f)))) := by rw [hcf]
            _ = ((c.re : ℂ) • (liftAEEq (Ur (reMap f)) + Complex.I • liftAEEq (Ur (imMap f)))) +
                  (c.im : ℂ) • (liftAEEq (Ur (reMap ((Complex.I : ℂ) • f))) +
                    Complex.I • liftAEEq (Ur (imMap ((Complex.I : ℂ) • f)))) := by
                  simp only [map_add, map_smul, smul_add, hsmul_r]
                  rw [smul_comm (c.im : ℂ) Complex.I, smul_comm (c.re : ℂ) Complex.I]
                  abel
            _ = (c.re : ℂ) • (liftAEEq (Ur (reMap f)) + Complex.I • liftAEEq (Ur (imMap f))) +
                  ((c.im : ℂ) * Complex.I) •
                    (liftAEEq (Ur (reMap f)) + Complex.I • liftAEEq (Ur (imMap f))) := by
                  rw [hI_map, smul_smul]
            _ = c • (liftAEEq (Ur (reMap f)) + Complex.I • liftAEEq (Ur (imMap f))) := by
                  rw [← add_smul, Complex.re_add_im] }
    have hre_le : ∀ (r : ℝ≥0∞) (f : SimpleFunc α ℂ),
        eLpNorm (reMap f : α → 𝕜) r μ ≤ eLpNorm (f : α → ℂ) r μ := fun r f ↦
      eLpNorm_mono (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable fun x ↦ by
        change ‖e.symm (f x).re‖ ≤ ‖f x‖
        rw [e.symm.norm_map, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm (f x)
    have him_le : ∀ (r : ℝ≥0∞) (f : SimpleFunc α ℂ),
        eLpNorm (imMap f : α → 𝕜) r μ ≤ eLpNorm (f : α → ℂ) r μ := fun r f ↦
      eLpNorm_mono (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable fun x ↦ by
        change ‖e.symm (f x).im‖ ≤ ‖f x‖
        rw [e.symm.norm_map, Real.norm_eq_abs]
        exact Complex.abs_im_le_norm (f x)
    have hbd_step : ∀ {r₁ r₂ : ℝ≥0∞} {M : ℝ≥0}, 1 ≤ r₂ →
        (∀ g, eLpNorm (U g : β → 𝕜) r₂ ν ≤ M * eLpNorm (g : α → 𝕜) r₁ μ) →
        ∀ f, eLpNorm (U_C f : β → ℂ) r₂ ν ≤ ↑(2 * M) * eLpNorm (f : α → ℂ) r₁ μ := by
      intro r₁ r₂ M hr₂ hM f
      have hae_add : (U_C f : β → ℂ) =ᵐ[ν]
          ((liftAEEq (Ur (reMap f)) : β → ℂ) +
            ((Complex.I • liftAEEq (Ur (imMap f)) : β →ₘ[ν] ℂ) : β → ℂ)) :=
        AEEqFun.coeFn_add _ _
      have hae_I_enorm : ∀ᵐ y ∂ν,
          ‖((Complex.I • liftAEEq (Ur (imMap f)) : β →ₘ[ν] ℂ) : β → ℂ) y‖ₑ =
            ‖(liftAEEq (Ur (imMap f)) : β → ℂ) y‖ₑ := by
        filter_upwards [AEEqFun.coeFn_smul Complex.I (liftAEEq (Ur (imMap f)))] with y hy
        rw [hy, Pi.smul_apply, eNorm_smul,
          (eNorm_eq_iff_norm_eq.2 (by simp) : ‖(Complex.I : ℂ)‖ₑ = ‖(1 : ℂ)‖ₑ), eNorm_one, one_mul]
      calc
        eLpNorm (U_C f : β → ℂ) r₂ ν
            = eLpNorm ((liftAEEq (Ur (reMap f)) : β → ℂ) +
                ((Complex.I • liftAEEq (Ur (imMap f)) : β →ₘ[ν] ℂ) : β → ℂ)) r₂ ν :=
              eLpNorm_congr_ae hae_add
        _ ≤ eLpNorm (liftAEEq (Ur (reMap f)) : β → ℂ) r₂ ν +
              eLpNorm ((Complex.I • liftAEEq (Ur (imMap f)) : β →ₘ[ν] ℂ) : β → ℂ) r₂ ν :=
              eLpNorm_add_le hr₂
        _ = eLpNorm (U (reMap f) : β → 𝕜) r₂ ν + eLpNorm (U (imMap f) : β → 𝕜) r₂ ν := by
              congr 1
              · exact eLpNorm_comp_linearIsometry ι _ _
              · rw [eLpNorm_congr_eNorm_ae (AEEqFun.aestronglyMeasurable _)
                  (AEEqFun.aestronglyMeasurable _) hae_I_enorm]
                exact eLpNorm_comp_linearIsometry ι _ _
        _ ≤ M * eLpNorm (reMap f : α → 𝕜) r₁ μ + M * eLpNorm (imMap f : α → 𝕜) r₁ μ :=
              add_le_add (hM _) (hM _)
        _ ≤ M * eLpNorm (f : α → ℂ) r₁ μ + M * eLpNorm (f : α → ℂ) r₁ μ := by
              gcongr <;> [exact hre_le r₁ f; exact him_le r₁ f]
        _ = ↑(2 * M) * eLpNorm (f : α → ℂ) r₁ μ := by
              rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring
    have hrt := apply_rt U_C (hbd_step hq₀ hU₀) (hbd_step hq₁ hU₁) (s.1.map ι)
    have hcoeff : (2 * M₀) ^ (1 - θ) * (2 * M₁) ^ θ = 2 * M₀ ^ (1 - θ) * M₁ ^ θ := by
      rw [NNReal.mul_rpow, NNReal.mul_rpow]
      calc
        2 ^ (1 - θ) * M₀ ^ (1 - θ) * (2 ^ θ * M₁ ^ θ)
            = (2 ^ (1 - θ) * 2 ^ θ) * M₀ ^ (1 - θ) * M₁ ^ θ := by ring
        _ = 2 ^ ((1 - θ) + θ) * M₀ ^ (1 - θ) * M₁ ^ θ := by
              rw [← NNReal.rpow_add two_ne_zero]
        _ = 2 * M₀ ^ (1 - θ) * M₁ ^ θ := by simp
    have hre_s : reMap (s.1.map ι) = s.1 := SimpleFunc.ext fun x ↦ by
      change e.symm (ι (s.1 x)).re = s.1 x
      simp only [ι, e, LinearIsometry.coe_comp, Function.comp_apply, Complex.ofRealLI_apply,
        Complex.ofReal_re, RCLike.realLinearIsometryEquiv_symm_apply]
      nth_rw 2 [← RCLike.re_add_im (s.1 x)]
      simp [hI]
    have him_s : imMap (s.1.map ι) = 0 := SimpleFunc.ext fun x ↦ by
      change e.symm (ι (s.1 x)).im = 0
      simp [ι]
    have hUC_s : U_C (s.1.map ι) = liftAEEq (U₀ s) := by
      simp [U_C, Ur, hre_s, him_s, hUs]
    have hs_norm :
        eLpNorm ((s.1.map ι : SimpleFunc α ℂ) : α → ℂ) p μ = eLpNorm (s.1 : α → 𝕜) p μ :=
      eLpNorm_congr_eNorm_ae (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable
        (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable <| Eventually.of_forall fun x ↦ by
          simp only [SimpleFunc.coe_map, Function.comp_apply, eNorm_eq_iff_norm_eq]
          exact ι.norm_map _
    calc
      eLpNorm (U₀ s : β → 𝕜) q ν
          = eLpNorm (U_C (s.1.map ι) : β → ℂ) q ν := by
            rw [hUC_s]
            exact (eLpNorm_comp_linearIsometry ι _ _).symm
      _ ≤ ↑((2 * M₀) ^ (1 - θ) * (2 * M₁) ^ θ) *
            eLpNorm ((s.1.map ι : SimpleFunc α ℂ) : α → ℂ) p μ := hrt
      _ = ↑(2 * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (s.1 : α → 𝕜) p μ := by
            rw [hcoeff, hs_norm]
  · have hI0 : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ by simp [h0] at hI
    have hc : rieszThorinScalarConst 𝕜 = 1 := by simp [rieszThorinScalarConst, hI0]
    rw [hc, one_mul]
    have hII : (RCLike.I : 𝕜) * RCLike.I = -1 := (RCLike.I_mul_I_ax (K := 𝕜)).resolve_left hI0
    let toC : 𝕜 ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun x ↦ ⟨RCLike.re x, RCLike.im x⟩
        invFun := fun z ↦ (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
        left_inv := fun x ↦ RCLike.re_add_im x
        right_inv := fun z ↦ Complex.ext (by simp) (by simp [hI])
        map_add' := fun x y ↦ by apply Complex.ext <;> simp
        map_smul' := fun a x ↦ by
          apply Complex.ext
          · simp [RCLike.smul_re]
          · simp [RCLike.smul_im]
        norm_map' := fun x ↦ by
          have hsq : ‖(⟨RCLike.re x, RCLike.im x⟩ : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← RCLike.normSq_eq_def',
              RCLike.normSq_apply]
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
    have hofC_def : ∀ z : ℂ, toC.symm z = (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I := fun _ ↦ rfl
    have hofC_add : ∀ z₁ z₂ : ℂ, toC.symm (z₁ + z₂) = toC.symm z₁ + toC.symm z₂ :=
      map_add toC.symm
    have hofC_mul : ∀ z₁ z₂ : ℂ, toC.symm (z₁ * z₂) = toC.symm z₁ * toC.symm z₂ := fun z₁ z₂ ↦ by
      rw [hofC_def, hofC_def, hofC_def]
      simp only [Complex.mul_re, Complex.mul_im, RCLike.ofReal_sub, RCLike.ofReal_mul,
        RCLike.ofReal_add]
      calc
        ((z₁.re : 𝕜) * z₂.re - z₁.im * z₂.im) +
            ((z₁.re : 𝕜) * z₂.im + z₁.im * z₂.re) * RCLike.I
            = (z₁.re : 𝕜) * z₂.re + (z₁.re : 𝕜) * (z₂.im * RCLike.I) +
                (z₁.im : 𝕜) * RCLike.I * z₂.re +
                (z₁.im : 𝕜) * z₂.im * (RCLike.I * RCLike.I) := by
              rw [hII]; ring
        _ = _ := by ring
    let U_C : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
      { toFun := fun f ↦ AEEqFun.comp (toC : 𝕜 → ℂ) toC.continuous (U (f.map toC.symm))
        map_add' := fun f₁ f₂ ↦ AEEqFun.ext <| by
          have hf : (f₁ + f₂).map toC.symm = f₁.map toC.symm + f₂.map toC.symm :=
            SimpleFunc.ext fun x ↦ hofC_add (f₁ x) (f₂ x)
          rw [hf, map_add]
          filter_upwards [AEEqFun.coeFn_comp (toC : 𝕜 → ℂ) toC.continuous _,
            AEEqFun.coeFn_add (U (f₁.map toC.symm)) (U (f₂.map toC.symm)),
            AEEqFun.coeFn_comp (toC : 𝕜 → ℂ) toC.continuous (U (f₁.map toC.symm)),
            AEEqFun.coeFn_comp (toC : 𝕜 → ℂ) toC.continuous (U (f₂.map toC.symm)),
            AEEqFun.coeFn_add (AEEqFun.comp (toC : 𝕜 → ℂ) toC.continuous (U (f₁.map toC.symm)))
              (AEEqFun.comp (toC : 𝕜 → ℂ) toC.continuous (U (f₂.map toC.symm)))]
            with y h₁ hadd h₂ h₃ h₄
          rw [h₁, Function.comp_apply, hadd, Pi.add_apply, map_add, h₄, Pi.add_apply, h₂, h₃]
          rfl
        map_smul' := fun c f ↦ AEEqFun.ext <| by
          have hf : (c • f).map toC.symm = toC.symm c • f.map toC.symm :=
            SimpleFunc.ext fun x ↦ hofC_mul c (f x)
          rw [hf, map_smul]
          have htoC_mul : ∀ x : 𝕜, toC (toC.symm c * x) = c * toC x := fun x ↦ by
            conv_lhs => rw [← toC.symm_apply_apply x, ← hofC_mul]
            exact toC.apply_symm_apply _
          filter_upwards [AEEqFun.coeFn_comp (toC : 𝕜 → ℂ) toC.continuous _,
            AEEqFun.coeFn_smul (toC.symm c) (U (f.map toC.symm)),
            AEEqFun.coeFn_comp (toC : 𝕜 → ℂ) toC.continuous (U (f.map toC.symm)),
            AEEqFun.coeFn_smul c (AEEqFun.comp (toC : 𝕜 → ℂ) toC.continuous (U (f.map toC.symm)))]
            with y h₁ hsmul h₂ h₃
          rw [RingHom.id_apply, h₁, Function.comp_apply, hsmul, Pi.smul_apply, smul_eq_mul,
            htoC_mul, h₃, Pi.smul_apply, smul_eq_mul, h₂]
          rfl }
    have hbd_step : ∀ {r₁ r₂ : ℝ≥0∞} {M : ℝ≥0},
        (∀ g, eLpNorm (U g : β → 𝕜) r₂ ν ≤ M * eLpNorm (g : α → 𝕜) r₁ μ) →
        ∀ f, eLpNorm (U_C f : β → ℂ) r₂ ν ≤ M * eLpNorm (f : α → ℂ) r₁ μ := by
      intro r₁ r₂ M hM f
      have hf_norm : eLpNorm ((f.map toC.symm : SimpleFunc α 𝕜) : α → 𝕜) r₁ μ =
          eLpNorm (f : α → ℂ) r₁ μ :=
        eLpNorm_congr_eNorm_ae (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable
          (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable <| Eventually.of_forall fun x ↦ by
            simp only [SimpleFunc.coe_map, Function.comp_apply, eNorm_eq_iff_norm_eq]
            exact toC.symm.norm_map _
      calc
        eLpNorm (U_C f : β → ℂ) r₂ ν
            = eLpNorm (U (f.map toC.symm) : β → 𝕜) r₂ ν :=
              eLpNorm_comp_linearIsometry toC.toLinearIsometry _ _
        _ ≤ M * eLpNorm ((f.map toC.symm : SimpleFunc α 𝕜) : α → 𝕜) r₁ μ := hM _
        _ = M * eLpNorm (f : α → ℂ) r₁ μ := by rw [hf_norm]
    have hrt := apply_rt U_C (hbd_step hU₀) (hbd_step hU₁) (s.1.map toC)
    have hmap_s : (s.1.map toC).map toC.symm = s.1 := SimpleFunc.ext fun x ↦ toC.symm_apply_apply _
    have hs_norm :
        eLpNorm ((s.1.map toC : SimpleFunc α ℂ) : α → ℂ) p μ = eLpNorm (s.1 : α → 𝕜) p μ :=
      eLpNorm_congr_eNorm_ae (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable
        (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable <| Eventually.of_forall fun x ↦ by
          simp only [SimpleFunc.coe_map, Function.comp_apply, eNorm_eq_iff_norm_eq]
          exact toC.norm_map _
    calc
      eLpNorm (U₀ s : β → 𝕜) q ν
          = eLpNorm (U_C (s.1.map toC) : β → ℂ) q ν := by
            simp only [U_C, hmap_s, hUs, LinearMap.coe_mk, AddHom.coe_mk]
            exact (eLpNorm_comp_linearIsometry toC.toLinearIsometry _ _).symm
      _ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm ((s.1.map toC : SimpleFunc α ℂ) : α → ℂ) p μ := hrt
      _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (s.1 : α → 𝕜) p μ := by rw [hs_norm]

/-- **Simultaneous simple-function approximation** in $L^{r_1}(\mu; \mathbb{K}) \cap
L^{r_2}(\mu; \mathbb{K})$: for finite $r_1, r_2 \in [1, \infty)$, every $f \in L^{r_1}(\mu) \cap
L^{r_2}(\mu)$ is the simultaneous limit in both $L^{r_1}(\mu)$ and $L^{r_2}(\mu)$ of a sequence in
$\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$. -/
theorem exists_tendsto_finMeasSimpleFunc {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr₁ : r₁ ≠ ∞) (hr₂ : r₂ ≠ ∞)
    {f : α → 𝕜} (hf₁ : MemLp f r₁ μ) (hf₂ : MemLp f r₂ μ) :
    ∃ s : ℕ → finMeasSimpleFunc α 𝕜 μ,
      Tendsto (fun n ↦ finMeasSimpleFuncToLp α 𝕜 μ r₁ (s n)) atTop (𝓝 (hf₁.toLp f)) ∧
        Tendsto (fun n ↦ finMeasSimpleFuncToLp α 𝕜 μ r₂ (s n)) atTop (𝓝 (hf₂.toLp f)) := by
  let _ : MeasurableSpace 𝕜 := borel 𝕜
  have : BorelSpace 𝕜 := ⟨rfl⟩
  let f' := hf₁.aestronglyMeasurable.mk f
  have hae : f =ᵐ[μ] f' := hf₁.aestronglyMeasurable.ae_eq_mk
  have hf₁' : MemLp f' r₁ μ := hf₁.ae_eq hae
  have hf₂' : MemLp f' r₂ μ := hf₂.ae_eq hae
  have f'meas : Measurable f' := hf₁.aestronglyMeasurable.measurable_mk
  have : TopologicalSpace.SeparableSpace (Set.range f' ∪ {0} : Set 𝕜) :=
    StronglyMeasurable.separableSpace_range_union_singleton
      hf₁.aestronglyMeasurable.stronglyMeasurable_mk
  let s_raw : ℕ → SimpleFunc α 𝕜 :=
    fun n ↦ SimpleFunc.approxOn f' f'meas (Set.range f' ∪ {0}) 0 (by simp) n
  have hs_mem : ∀ n, s_raw n ∈ finMeasSimpleFunc α 𝕜 μ := fun n ↦
    mem_finMeasSimpleFunc_of_memLp (Fact.out : 1 ≤ r₁) hr₁
      (SimpleFunc.memLp_approxOn_range f'meas hf₁' n)
  let s : ℕ → finMeasSimpleFunc α 𝕜 μ := fun n ↦ ⟨s_raw n, hs_mem n⟩
  have hconv : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) (hf' : MemLp f' r μ)
      (hf : MemLp f r μ),
      Tendsto (fun n ↦ finMeasSimpleFuncToLp α 𝕜 μ r (s n)) atTop (𝓝 (hf.toLp f)) := by
    intro r _ hr hf' hf
    have htoLp_eq : hf'.toLp f' = hf.toLp f := by
      apply Lp.ext
      filter_upwards [hf'.coeFn_toLp, hf.coeFn_toLp, hae] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    have hmem_eq : ∀ n, finMeasSimpleFuncToLp α 𝕜 μ r (s n) =
        (SimpleFunc.memLp_approxOn_range f'meas hf' n).toLp (s_raw n) := fun n ↦ by
      apply Lp.ext
      filter_upwards [coeFn_finMeasSimpleFuncToLp μ r (s n),
        (SimpleFunc.memLp_approxOn_range f'meas hf' n).coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂]
    simpa only [hmem_eq, htoLp_eq] using SimpleFunc.tendsto_approxOn_range_Lp hr f'meas hf'
  exact ⟨s, hconv r₁ hr₁ hf₁' hf₁, hconv r₂ hr₂ hf₂' hf₂⟩

end RieszThorinAndApprox

section KrasnoselskiiMain

private lemma rieszThorinScalarConst_le_two (𝕜 : Type*) [RCLike 𝕜] :
    rieszThorinScalarConst 𝕜 ≤ 2 := by
  by_cases h : (RCLike.I : 𝕜) = 0 <;> simp [rieszThorinScalarConst, h]

private lemma eLpNorm_lp_eq_ofReal_norm {γ E : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [NormedAddCommGroup E] {r : ℝ≥0∞} (g : Lp E r ρ) :
    eLpNorm (g : γ → E) r ρ = ENNReal.ofReal ‖g‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]

private lemma norm_lp_le_of_eLpNorm_le {γ E : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [NormedAddCommGroup E] {r : ℝ≥0∞} (g : Lp E r ρ) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm (g : γ → E) r ρ ≤ ENNReal.ofReal C) :
    ‖g‖ ≤ C := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- **Krasnosel'skii's interpolation theorem (compatible operators)**: if $T_1 \colon L^{p_1}(\mu)
\to L^{q_1}(\nu)$ is compact ($1 \le q_1 < \infty$), $T_p \colon L^p(\mu) \to L^q(\nu)$ is
bounded ($p < \infty$) and agrees $\nu$-a.e. with $T_1$ on $\mathrm{Simp}_{\mathrm{fin}}$, and
$\lVert T_1([s]_{L^{p_1}}) \rVert_{L^{q_0}(\nu)} \le M_0 \lVert s \rVert_{L^{p_0}(\mu)}$ on
$\mathrm{Simp}_{\mathrm{fin}}$, then $T_p$ is compact. -/
theorem isCompactOperator_of_compatible_compact {α β 𝕜 : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [RCLike 𝕜]
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (_hp₀ : 1 ≤ p₀) [Fact (1 ≤ p₁)] (hq₀ : 1 ≤ q₀)
    [Fact (1 ≤ q₁)] [Fact (1 ≤ p)] [Fact (1 ≤ q)] {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hp_top : p ≠ ∞) (hq₁_top : q₁ ≠ ∞)
    (T₁ : Lp 𝕜 p₁ μ →L[𝕜] Lp 𝕜 q₁ ν) (hT₁ : IsCompactOperator T₁)
    (T_p : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν)
    (hcompat : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      (T_p (finMeasSimpleFuncToLp α 𝕜 μ p s) : β → 𝕜) =ᵐ[ν]
        (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜))
    {M₀ : ℝ≥0}
    (hM₀ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      MemLp (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) q₀ ν ∧
        eLpNorm (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) q₀ ν ≤
          ↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ) :
    IsCompactOperator T_p := by
  have hq_top : q ≠ ∞ := by
    rw [ne_eq, TauCeti.eq_top_iff_of_inv_eq hθ hq]
    exact fun ⟨_, h⟩ ↦ hq₁_top h
  suffices hmem : T_p ∈ {f : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν | IsCompactOperator f} from hmem
  rw [← (isClosed_setOfPred_isCompactOperator (𝕜₁ := 𝕜) (𝕜₂ := 𝕜) (σ₁₂ := RingHom.id 𝕜)
    (M₁ := Lp 𝕜 p μ) (M₂ := Lp 𝕜 q ν)).closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  by_cases hM₀_zero : M₀ = 0
  · refine ⟨0, isCompactOperator_zero, ?_⟩
    have hTp_zero : T_p = 0 := ContinuousLinearMap.ext fun f ↦ by
      refine (denseRange_finMeasSimpleFuncToLp (𝕜 := 𝕜) μ hp_top).induction_on f
        (isClosed_eq T_p.continuous continuous_const) fun s ↦ ?_
      have h0 : eLpNorm (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) q₀ ν = 0 := by
        have hle := (hM₀ s).2
        simp only [hM₀_zero, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hle
        exact hle
      have hae0 : (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) =ᵐ[ν] 0 :=
        (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq₀).ne').1 h0
      apply Lp.ext
      rw [zero_apply]
      filter_upwards [hcompat s, hae0, Lp.coeFn_zero 𝕜 q ν] with y hy₁ hy₂ hy₃
      rw [hy₁, hy₂, Pi.zero_apply, hy₃]
      rfl
    simpa [hTp_zero, dist_self] using hδ
  · have hM₀_pos : (0 : ℝ) < M₀ :=
      lt_of_le_of_ne M₀.coe_nonneg (Ne.symm (by exact_mod_cast hM₀_zero))
    set ε : ℝ := (δ / (4 * ((2 * (M₀ : ℝ)) ^ (1 - θ)))) ^ (1 / θ)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    let εnn : ℝ≥0 := ⟨ε, hε_pos.le⟩
    obtain ⟨P, hP⟩ := exists_posFinMeasPartition_opNorm_sub_comp_le hq₁_top T₁ hT₁ hε_pos
    let U_P : finMeasSimpleFunc α 𝕜 μ →ₗ[𝕜] (β →ₘ[ν] 𝕜) :=
      { toFun := fun s ↦
          ((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
            (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s)) : Lp 𝕜 q₁ ν).1
        map_add' := fun s₁ s₂ ↦ by simp only [map_add]; rfl
        map_smul' := fun c s ↦ by simp only [map_smul]; rfl }
    have hUP_q₀ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
        eLpNorm (U_P s : β → 𝕜) q₀ ν ≤ ↑(2 * M₀) * eLpNorm (s.1 : α → 𝕜) p₀ μ := by
      intro s
      have : Fact (1 ≤ q₀) := ⟨hq₀⟩
      let g₀ : Lp 𝕜 q₀ ν := (hM₀ s).1.toLp (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜)
      have hg₀_ae : (g₀ : β → 𝕜) =ᵐ[ν] (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) :=
        (hM₀ s).1.coeFn_toLp
      have hU_ae : (U_P s : β → 𝕜) =ᵐ[ν]
          ((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₀ ν) - avgProj (𝕜 := 𝕜) P q₀) g₀ : β → 𝕜) := by
        have h_eq : (U_P s : β → 𝕜) =
            ((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
              (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s)) : β → 𝕜) := rfl
        rw [h_eq]
        filter_upwards [Lp.coeFn_sub (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s))
            (avgProj (𝕜 := 𝕜) P q₁ (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s))),
          Lp.coeFn_sub g₀ (avgProj (𝕜 := 𝕜) P q₀ g₀),
          hg₀_ae, coeFn_avgProj_ae_eq P hg₀_ae.symm] with y hy₁ hy₂ hy₃ hy₄
        change ((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
            (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s)) : β → 𝕜) y = _ at hy₁ ⊢
        rw [sub_apply, ContinuousLinearMap.id_apply] at hy₁ ⊢
        rw [hy₁, Pi.sub_apply, sub_apply, ContinuousLinearMap.id_apply, hy₂, Pi.sub_apply, hy₃,
          hy₄]
      calc
        eLpNorm (U_P s : β → 𝕜) q₀ ν
            = eLpNorm ((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₀ ν) - avgProj (𝕜 := 𝕜) P q₀) g₀ :
                β → 𝕜) q₀ ν := eLpNorm_congr_ae hU_ae
        _ = ENNReal.ofReal ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₀ ν) - avgProj (𝕜 := 𝕜) P q₀) g₀‖ :=
              eLpNorm_lp_eq_ofReal_norm _
        _ ≤ ENNReal.ofReal (2 * ‖g₀‖) :=
              ENNReal.ofReal_le_ofReal (norm_id_sub_avgProj_apply_le P q₀ g₀)
        _ = 2 * eLpNorm (g₀ : β → 𝕜) q₀ ν := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, eLpNorm_lp_eq_ofReal_norm]
        _ = 2 * eLpNorm (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) q₀ ν := by
              rw [eLpNorm_congr_ae hg₀_ae]
        _ ≤ 2 * (↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ) := by gcongr; exact (hM₀ s).2
        _ = ↑(2 * M₀) * eLpNorm (s.1 : α → 𝕜) p₀ μ := by
              rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
    have hUP_q₁ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
        eLpNorm (U_P s : β → 𝕜) q₁ ν ≤ ↑εnn * eLpNorm (s.1 : α → 𝕜) p₁ μ := by
      intro s
      have h_eq : (U_P s : β → 𝕜) =
          (((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁).comp T₁)
            (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) := rfl
      rw [h_eq, eLpNorm_lp_eq_ofReal_norm]
      calc
        ENNReal.ofReal
            ‖((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁).comp T₁)
              (finMeasSimpleFuncToLp α 𝕜 μ p₁ s)‖
            ≤ ENNReal.ofReal (ε * ‖finMeasSimpleFuncToLp α 𝕜 μ p₁ s‖) := by
              refine ENNReal.ofReal_le_ofReal ?_
              exact ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
        _ = ↑εnn * eLpNorm (s.1 : α → 𝕜) p₁ μ := by
              rw [ENNReal.ofReal_mul hε_pos.le, norm_finMeasSimpleFuncToLp_eq_eLpNorm,
                ENNReal.ofReal_toReal (memLp_of_mem_finMeasSimpleFunc s.2 p₁).eLpNorm_ne_top,
                ENNReal.ofReal_eq_coe_nnreal hε_pos.le]
              rfl
    have hrt_const :
        (rieszThorinScalarConst 𝕜 : ℝ) * ((2 * M₀ : ℝ≥0) : ℝ) ^ (1 - θ) * (εnn : ℝ) ^ θ ≤
          δ / 2 := by
      have hc : (rieszThorinScalarConst 𝕜 : ℝ) ≤ 2 := by
        exact_mod_cast rieszThorinScalarConst_le_two 𝕜
      have hpow_eps : ε ^ θ = δ / (4 * ((2 * (M₀ : ℝ)) ^ (1 - θ))) := by
        dsimp only [ε]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.1.ne', Real.rpow_one]
      have hpos_m : 0 < (2 * (M₀ : ℝ)) ^ (1 - θ) := by positivity
      calc
        (rieszThorinScalarConst 𝕜 : ℝ) * ((2 * M₀ : ℝ≥0) : ℝ) ^ (1 - θ) * (εnn : ℝ) ^ θ
            = (rieszThorinScalarConst 𝕜 : ℝ) * (2 * (M₀ : ℝ)) ^ (1 - θ) * ε ^ θ := by
              rw [show (εnn : ℝ) = ε from rfl]; norm_cast
        _ ≤ 2 * ((2 * (M₀ : ℝ)) ^ (1 - θ)) * ε ^ θ := by gcongr
        _ = 2 * ((2 * (M₀ : ℝ)) ^ (1 - θ)) * (δ / (4 * ((2 * (M₀ : ℝ)) ^ (1 - θ)))) := by
              rw [hpow_eps]
        _ = δ / 2 := by field_simp [hpos_m.ne']; ring
    let K_δ : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν := (avgProj (𝕜 := 𝕜) P q).comp T_p
    have hK_compact : IsCompactOperator K_δ := (isCompactOperator_avgProj P q).comp_clm T_p
    have hdiff_s : ∀ s : finMeasSimpleFunc α 𝕜 μ,
        ‖(T_p - K_δ) (finMeasSimpleFuncToLp α 𝕜 μ p s)‖ ≤
          (δ / 2) * ‖finMeasSimpleFuncToLp α 𝕜 μ p s‖ := by
      intro s
      have hrt := (rieszThorin_finMeasSimpleFunc hq₀ Fact.out hθ hp hq (Or.inl hq_top) U_P
        hUP_q₀ hUP_q₁ s).2
      have h_ae : ((T_p - K_δ) (finMeasSimpleFuncToLp α 𝕜 μ p s) : β → 𝕜) =ᵐ[ν]
          (U_P s : β → 𝕜) := by
        have h_avg := coeFn_avgProj_ae_eq P (hcompat s)
        filter_upwards [Lp.coeFn_sub (T_p (finMeasSimpleFuncToLp α 𝕜 μ p s))
            (K_δ (finMeasSimpleFuncToLp α 𝕜 μ p s)),
          Lp.coeFn_sub (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s))
            (avgProj (𝕜 := 𝕜) P q₁ (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s))),
          hcompat s, h_avg] with y hy₁ hy₂ hy₃ hy₄
        change ((T_p - K_δ) (finMeasSimpleFuncToLp α 𝕜 μ p s) : β → 𝕜) y = _ at hy₁ ⊢
        rw [sub_apply] at hy₁ ⊢
        change _ = ((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
            (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s)) : β → 𝕜) y
        rw [sub_apply, ContinuousLinearMap.id_apply, hy₁, Pi.sub_apply, hy₂, Pi.sub_apply, hy₃]
        simp only [K_δ, ContinuousLinearMap.comp_apply, hy₄]
      refine norm_lp_le_of_eLpNorm_le _ (by positivity) ?_
      rw [eLpNorm_congr_ae h_ae]
      refine hrt.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow,
        NNReal.coe_rpow]
      have hnorm_eq : ENNReal.ofReal (‖finMeasSimpleFuncToLp α 𝕜 μ p s‖) =
          eLpNorm (s.1 : α → 𝕜) p μ := by
        rw [norm_finMeasSimpleFuncToLp_eq_eLpNorm,
          ENNReal.ofReal_toReal (memLp_of_mem_finMeasSimpleFunc s.2 p).eLpNorm_ne_top]
      rw [← hnorm_eq, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrt_const (norm_nonneg _))
    have hdiff_all : ∀ f : Lp 𝕜 p μ, ‖(T_p - K_δ) f‖ ≤ (δ / 2) * ‖f‖ := fun f ↦
      (denseRange_finMeasSimpleFuncToLp (𝕜 := 𝕜) μ hp_top).induction_on f
        (isClosed_le (T_p - K_δ).continuous.norm (continuous_const.mul continuous_norm)) hdiff_s
    have hnorm_lt : ‖T_p - K_δ‖ < δ :=
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hdiff_all).trans_lt (by linarith)
    exact ⟨K_δ, hK_compact, by simpa [dist_eq_norm] using hnorm_lt⟩

private lemma ae_eq_of_tendsto_of_compat {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {r r' q q' : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ r')] [Fact (1 ≤ q)] [Fact (1 ≤ q')] (hr : r ≠ ∞) (hr' : r' ≠ ∞)
    (A : Lp 𝕜 r μ →L[𝕜] Lp 𝕜 q ν) (B : Lp 𝕜 r' μ →L[𝕜] Lp 𝕜 q' ν)
    (hcompat : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      (A (finMeasSimpleFuncToLp α 𝕜 μ r s) : β → 𝕜) =ᵐ[ν]
        (B (finMeasSimpleFuncToLp α 𝕜 μ r' s) : β → 𝕜))
    {f : α → 𝕜} (hf : MemLp f r μ) (hf' : MemLp f r' μ) :
    (A (hf.toLp f) : β → 𝕜) =ᵐ[ν] (B (hf'.toLp f) : β → 𝕜) := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_tendsto_finMeasSimpleFunc hr hr' hf hf'
  have hconvA : Tendsto (fun n ↦ A (finMeasSimpleFuncToLp α 𝕜 μ r (s n))) atTop
      (𝓝 (A (hf.toLp f))) := (A.continuous.tendsto _).comp hs₁
  have hconvB : Tendsto (fun n ↦ B (finMeasSimpleFuncToLp α 𝕜 μ r' (s n))) atTop
      (𝓝 (B (hf'.toLp f))) := (B.continuous.tendsto _).comp hs₂
  have hmA : TendstoInMeasure ν (fun n ↦ (A (finMeasSimpleFuncToLp α 𝕜 μ r (s n)) : β → 𝕜))
      atTop (A (hf.toLp f) : β → 𝕜) := tendstoInMeasure_of_tendsto_Lp hconvA
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmA.exists_seq_tendsto_ae
  have hmB : TendstoInMeasure ν
      (fun k ↦ (B (finMeasSimpleFuncToLp α 𝕜 μ r' (s (φ k))) : β → 𝕜))
      atTop (B (hf'.toLp f) : β → 𝕜) :=
    tendstoInMeasure_of_tendsto_Lp (hconvB.comp hφ_mono.tendsto_atTop)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmB.exists_seq_tendsto_ae
  filter_upwards [hφ_ae, hψ_ae, ae_all_iff.2 fun k ↦ hcompat (s (φ (ψ k)))] with y hyA hyB h_eq
  have hyA' : Tendsto (fun k ↦ (A (finMeasSimpleFuncToLp α 𝕜 μ r (s (φ (ψ k)))) : β → 𝕜) y)
      atTop (𝓝 ((A (hf.toLp f) : β → 𝕜) y)) := hyA.comp hψ_mono.tendsto_atTop
  have hyA'' : Tendsto (fun k ↦ (B (finMeasSimpleFuncToLp α 𝕜 μ r' (s (φ (ψ k)))) : β → 𝕜) y)
      atTop (𝓝 ((A (hf.toLp f) : β → 𝕜) y)) := by
    refine hyA'.congr fun k ↦ h_eq k
  exact tendsto_nhds_unique hyA'' hyB

/-- **Krasnosel'skii's interpolation theorem (existence, uniqueness, norm bound, compactness, and
endpoint agreement)**: under the exponent hypotheses of `isCompactOperator_of_compatible_compact`,
there exists a unique bounded $\mathbb{K}$-linear operator $T_p \colon L^p(\mu) \to L^q(\nu)$
agreeing $\nu$-a.e. with $T_1$ on $\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$, satisfying
$\lVert T_p \rVert \le c_{\mathbb{K}} M_0^{1-\theta} \lVert T_1 \rVert^\theta$, compactness, and
agreement with $T_1$ on $L^{p_1} \cap L^p$ (and with any compatible bounded $T_0$ on
$L^{p_0} \cap L^p$). -/
theorem existsUnique_compactOperator_krasnoselskii {α β 𝕜 : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [RCLike 𝕜]
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hp₀ : 1 ≤ p₀) [Fact (1 ≤ p₁)] (hq₀ : 1 ≤ q₀)
    [Fact (1 ≤ q₁)] [Fact (1 ≤ p)] [Fact (1 ≤ q)] {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hp_top : p ≠ ∞) (hq₁_top : q₁ ≠ ∞)
    (T₁ : Lp 𝕜 p₁ μ →L[𝕜] Lp 𝕜 q₁ ν) (hT₁ : IsCompactOperator T₁)
    {M₀ : ℝ≥0}
    (hM₀ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      MemLp (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) q₀ ν ∧
        eLpNorm (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) q₀ ν ≤
          ↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ) :
    ∃ T_p : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν,
      (∀ s : finMeasSimpleFunc α 𝕜 μ,
        (T_p (finMeasSimpleFuncToLp α 𝕜 μ p s) : β → 𝕜) =ᵐ[ν]
          (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜)) ∧
      (∀ S : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν,
        (∀ s : finMeasSimpleFunc α 𝕜 μ,
          (S (finMeasSimpleFuncToLp α 𝕜 μ p s) : β → 𝕜) =ᵐ[ν]
            (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜)) →
        S = T_p) ∧
      ‖T_p‖ ≤ (rieszThorinScalarConst 𝕜 : ℝ) * (M₀ : ℝ) ^ (1 - θ) * ‖T₁‖ ^ θ ∧
      IsCompactOperator T_p ∧
      (p₁ ≠ ∞ → ∀ (f : α → 𝕜) (hf₁ : MemLp f p₁ μ) (hfp : MemLp f p μ),
        (T_p (hfp.toLp f) : β → 𝕜) =ᵐ[ν] (T₁ (hf₁.toLp f) : β → 𝕜)) ∧
      (p₀ ≠ ∞ → ∀ [Fact (1 ≤ p₀)] [Fact (1 ≤ q₀)] (T₀ : Lp 𝕜 p₀ μ →L[𝕜] Lp 𝕜 q₀ ν),
        (∀ s : finMeasSimpleFunc α 𝕜 μ,
          (T₀ (finMeasSimpleFuncToLp α 𝕜 μ p₀ s) : β → 𝕜) =ᵐ[ν]
            (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜)) →
        ∀ (f : α → 𝕜) (hf₀ : MemLp f p₀ μ) (hfp : MemLp f p μ),
          (T_p (hfp.toLp f) : β → 𝕜) =ᵐ[ν] (T₀ (hf₀.toLp f) : β → 𝕜)) := by
  have hq_top : q ≠ ∞ := by
    rw [ne_eq, TauCeti.eq_top_iff_of_inv_eq hθ hq]
    exact fun ⟨_, h⟩ ↦ hq₁_top h
  let U₀ : finMeasSimpleFunc α 𝕜 μ →ₗ[𝕜] (β →ₘ[ν] 𝕜) :=
    { toFun := fun s ↦ (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : Lp 𝕜 q₁ ν).1
      map_add' := fun s₁ s₂ ↦ by simp only [map_add]; rfl
      map_smul' := fun c s ↦ by simp only [map_smul]; rfl }
  let M₁nn : ℝ≥0 := ⟨‖T₁‖, norm_nonneg _⟩
  have hU₀_bd : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      eLpNorm (U₀ s : β → 𝕜) q₀ ν ≤ ↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ := fun s ↦ (hM₀ s).2
  have hU₁_bd : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      eLpNorm (U₀ s : β → 𝕜) q₁ ν ≤ ↑M₁nn * eLpNorm (s.1 : α → 𝕜) p₁ μ := by
    intro s
    have h_eq : (U₀ s : β → 𝕜) = (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) := rfl
    rw [h_eq, eLpNorm_lp_eq_ofReal_norm]
    calc
      ENNReal.ofReal ‖T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s)‖
          ≤ ENNReal.ofReal (‖T₁‖ * ‖finMeasSimpleFuncToLp α 𝕜 μ p₁ s‖) :=
            ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm T₁ _)
      _ = ↑M₁nn * eLpNorm (s.1 : α → 𝕜) p₁ μ := by
            rw [ENNReal.ofReal_mul (norm_nonneg T₁), norm_finMeasSimpleFuncToLp_eq_eLpNorm,
              ENNReal.ofReal_toReal (memLp_of_mem_finMeasSimpleFunc s.2 p₁).eLpNorm_ne_top]
            have hM₁_eq : ENNReal.ofReal ‖T₁‖ = (M₁nn : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]; rfl
            rw [hM₁_eq]
  have hrs : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      MemLp (U₀ s : β → 𝕜) q ν ∧
        eLpNorm (U₀ s : β → 𝕜) q ν ≤
          ↑(rieszThorinScalarConst 𝕜 * M₀ ^ (1 - θ) * M₁nn ^ θ) * eLpNorm (s.1 : α → 𝕜) p μ :=
    fun s ↦ rieszThorin_finMeasSimpleFunc hq₀ Fact.out hθ hp hq (Or.inl hq_top) U₀ hU₀_bd hU₁_bd s
  let L : finMeasSimpleFunc α 𝕜 μ →ₗ[𝕜] Lp 𝕜 q ν :=
    { toFun := fun s ↦ (hrs s).1.toLp (U₀ s : β → 𝕜)
      map_add' := fun s₁ s₂ ↦ by
        apply Lp.ext
        filter_upwards [(hrs (s₁ + s₂)).1.coeFn_toLp, (hrs s₁).1.coeFn_toLp,
          (hrs s₂).1.coeFn_toLp,
          Lp.coeFn_add ((hrs s₁).1.toLp (U₀ s₁ : β → 𝕜)) ((hrs s₂).1.toLp (U₀ s₂ : β → 𝕜)),
          AEEqFun.coeFn_add (U₀ s₁) (U₀ s₂)] with y h₁₂ h₁ h₂ hadd hU
        rw [h₁₂, map_add, hU, Pi.add_apply, hadd, Pi.add_apply, h₁, h₂]
      map_smul' := fun c s ↦ by
        apply Lp.ext
        filter_upwards [(hrs (c • s)).1.coeFn_toLp, (hrs s).1.coeFn_toLp,
          Lp.coeFn_smul c ((hrs s).1.toLp (U₀ s : β → 𝕜)),
          AEEqFun.coeFn_smul c (U₀ s)] with y hcs hs hsmul hU
        rw [RingHom.id_apply, hcs, map_smul, hU, Pi.smul_apply, hsmul, Pi.smul_apply, hs] }
  set C : ℝ := (rieszThorinScalarConst 𝕜 : ℝ) * (M₀ : ℝ) ^ (1 - θ) * ‖T₁‖ ^ θ
  have hC_nonneg : 0 ≤ C := by positivity
  have hL_norm : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      ‖L s‖ ≤ C * ‖finMeasSimpleFuncToLp α 𝕜 μ p s‖ := by
    intro s
    refine norm_lp_le_of_eLpNorm_le _ (by positivity) ?_
    have hL_ae : (L s : β → 𝕜) =ᵐ[ν] (U₀ s : β → 𝕜) := (hrs s).1.coeFn_toLp
    rw [eLpNorm_congr_ae hL_ae]
    refine (hrs s).2.trans ?_
    have hC_eq : ↑(rieszThorinScalarConst 𝕜 * M₀ ^ (1 - θ) * M₁nn ^ θ) = ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    have hnorm_eq :
        ENNReal.ofReal ‖finMeasSimpleFuncToLp α 𝕜 μ p s‖ = eLpNorm (s.1 : α → 𝕜) p μ := by
      rw [norm_finMeasSimpleFuncToLp_eq_eLpNorm,
        ENNReal.ofReal_toReal (memLp_of_mem_finMeasSimpleFunc s.2 p).eLpNorm_ne_top]
    rw [hC_eq, ← hnorm_eq, ← ENNReal.ofReal_mul hC_nonneg]
  have hdense := denseRange_finMeasSimpleFuncToLp (𝕜 := 𝕜) μ hp_top
  let e := finMeasSimpleFuncToLp α 𝕜 μ p
  let T_p : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν := L.extendOfNorm e
  have hcompat_Tp : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      (T_p (e s) : β → 𝕜) =ᵐ[ν] (T₁ (finMeasSimpleFuncToLp α 𝕜 μ p₁ s) : β → 𝕜) := fun s ↦ by
    rw [LinearMap.extendOfNorm_eq hdense ⟨C, hL_norm⟩ s]
    exact (hrs s).1.coeFn_toLp
  refine ⟨T_p, hcompat_Tp, ?_, LinearMap.opNorm_extendOfNorm_le hdense hC_nonneg hL_norm,
    isCompactOperator_of_compatible_compact hp₀ hq₀ hθ hp hq hp_top hq₁_top T₁ hT₁ T_p hcompat_Tp
      hM₀, ?_, ?_⟩
  · intro S hS
    refine (LinearMap.extendOfNorm_unique hdense C hL_norm S ?_).symm
    ext s
    filter_upwards [hS s, (hrs s).1.coeFn_toLp] with y hy₁ hy₂
    exact hy₁.trans hy₂.symm
  · intro hp₁_top f hf₁ hfp
    exact ae_eq_of_tendsto_of_compat hp_top hp₁_top T_p T₁ hcompat_Tp hfp hf₁
  · intro hp₀_top _ _ T₀ hT₀ f hf₀ hfp
    refine ae_eq_of_tendsto_of_compat hp_top hp₀_top T_p T₀ ?_ hfp hf₀
    intro s
    exact (hcompat_Tp s).trans (hT₀ s).symm

/-- **Krasnosel'skii's interpolation theorem on $L^{p_0}(\mu)$ and $L^2(\mu)$**: if $T_0 \colon
L^{p_0}(\mu) \to L^{p_0}(\mu)$ is bounded, $T_1 \colon L^2(\mu) \to L^2(\mu)$ is compact, and
$T_0$ agrees $\mu$-a.e. with $T_1$ on $\mathrm{Simp}_{\mathrm{fin}}$, then for every $p \in (1,
\infty)$ strictly between $p_0$ and $2$, $T_1$ extends uniquely to a compact operator $T_p \colon
L^p(\mu) \to L^p(\mu)$. -/
theorem existsUnique_compactOperator_krasnoselskii_L2_Lp {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) [Fact (1 ≤ p₀)]
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) (hbetw : p₀ < p ∧ p < 2 ∨ 2 < p ∧ p < p₀)
    (T₀ : Lp 𝕜 p₀ μ →L[𝕜] Lp 𝕜 p₀ μ) (T₁ : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
    (hT₁ : IsCompactOperator T₁)
    (hcompat : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      (T₀ (finMeasSimpleFuncToLp α 𝕜 μ p₀ s) : α → 𝕜) =ᵐ[μ]
        (T₁ (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜)) :
    let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    ∃ T_p : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ,
      (∀ (f : α → 𝕜) (hf₂ : MemLp f 2 μ) (hfp : MemLp f p μ),
        (T_p (hfp.toLp f) : α → 𝕜) =ᵐ[μ] (T₁ (hf₂.toLp f) : α → 𝕜)) ∧
      IsCompactOperator T_p ∧
      (∀ S : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ,
        (∀ s : finMeasSimpleFunc α 𝕜 μ,
          (S (finMeasSimpleFuncToLp α 𝕜 μ p s) : α → 𝕜) =ᵐ[μ]
            (T₁ (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜)) →
        S = T_p ∧ IsCompactOperator S) := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have ⟨θ, hθ, hp⟩ : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rcases hbetw with h | h
    · exact TauCeti.exists_inv_eq_of_mem_Ioo (zero_lt_one.trans_le hp₀).ne' h
    · obtain ⟨η, hη, hη_eq⟩ := TauCeti.exists_inv_eq_of_mem_Ioo (by norm_num) h
      refine ⟨1 - η, ⟨sub_pos.2 hη.2, sub_lt_self 1 hη.1⟩, ?_⟩
      simpa [sub_sub_cancel, add_comm] using hη_eq
  let M₀ : ℝ≥0 := ⟨‖T₀‖, norm_nonneg _⟩
  have hM₀ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      MemLp (T₁ (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜) p₀ μ ∧
        eLpNorm (T₁ (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜) p₀ μ ≤
          ↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ := by
    intro s
    have hmem : MemLp (T₁ (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜) p₀ μ :=
      (Lp.memLp (T₀ (finMeasSimpleFuncToLp α 𝕜 μ p₀ s))).ae_eq (hcompat s)
    refine ⟨hmem, ?_⟩
    rw [← eLpNorm_congr_ae (hcompat s), eLpNorm_lp_eq_ofReal_norm]
    calc
      ENNReal.ofReal ‖T₀ (finMeasSimpleFuncToLp α 𝕜 μ p₀ s)‖
          ≤ ENNReal.ofReal (‖T₀‖ * ‖finMeasSimpleFuncToLp α 𝕜 μ p₀ s‖) :=
            ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm T₀ _)
      _ = ↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ := by
            rw [ENNReal.ofReal_mul (norm_nonneg T₀), norm_finMeasSimpleFuncToLp_eq_eLpNorm,
              ENNReal.ofReal_toReal (memLp_of_mem_finMeasSimpleFunc s.2 p₀).eLpNorm_ne_top]
            have hM₀_eq : ENNReal.ofReal ‖T₀‖ = (M₀ : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]; rfl
            rw [hM₀_eq]
  obtain ⟨T_p, _, huniq, _, hcomp, h_agree, _⟩ :=
    existsUnique_compactOperator_krasnoselskii hp₀ hp₀ hθ hp hp hp_top (by norm_num) T₁ hT₁ hM₀
  refine ⟨T_p, fun f hf₂ hfp ↦ h_agree (by norm_num) f hf₂ hfp, hcomp, fun S hS ↦ ?_⟩
  exact ⟨huniq S hS, isCompactOperator_of_compatible_compact hp₀ hp₀ hθ hp hp hp_top (by norm_num)
    T₁ hT₁ S hS hM₀⟩

/-- **Compactness of $L^{p_0}$-bounded Hilbert--Schmidt integral operators on $L^p$**: on a
$\sigma$-finite measure space $(X, \mu)$, if $K \in L^2(\mu \otimes \mu)$ induces $\mathcal{T}_K$
bounded from $\mathrm{Simp}_{\mathrm{fin}}$ in $L^{p_0}(\mu)$ for some $p_0 \in [1, \infty]$, then
for every $p \in (1, \infty)$ strictly between $p_0$ and $2$, $\mathcal{T}_K$ extends uniquely to
a compact operator on $L^p(\mu)$. -/
theorem existsUnique_compactOperator_hilbertSchmidt_Lp {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [RCLike 𝕜] (K : Lp 𝕜 2 (μ.prod μ))
    {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) {M₀ : ℝ≥0}
    (hM₀ : ∀ s : finMeasSimpleFunc α 𝕜 μ,
      MemLp (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜) p₀ μ ∧
        eLpNorm (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜) p₀ μ ≤
          ↑M₀ * eLpNorm (s.1 : α → 𝕜) p₀ μ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) (hbetw : p₀ < p ∧ p < 2 ∨ 2 < p ∧ p < p₀) :
    let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    ∃ T_p : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ,
      (∀ (f : α → 𝕜) (hf₂ : MemLp f 2 μ) (hfp : MemLp f p μ),
        (T_p (hfp.toLp f) : α → 𝕜) =ᵐ[μ] (hilbertSchmidtIntegralCLM K (hf₂.toLp f) : α → 𝕜)) ∧
      (∀ S : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ,
        (∀ s : finMeasSimpleFunc α 𝕜 μ,
          (S (finMeasSimpleFuncToLp α 𝕜 μ p s) : α → 𝕜) =ᵐ[μ]
            (hilbertSchmidtIntegralCLM K (finMeasSimpleFuncToLp α 𝕜 μ 2 s) : α → 𝕜)) →
        S = T_p) ∧
      IsCompactOperator T_p := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have ⟨θ, hθ, hp⟩ : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rcases hbetw with h | h
    · exact TauCeti.exists_inv_eq_of_mem_Ioo (zero_lt_one.trans_le hp₀).ne' h
    · obtain ⟨η, hη, hη_eq⟩ := TauCeti.exists_inv_eq_of_mem_Ioo (by norm_num) h
      refine ⟨1 - η, ⟨sub_pos.2 hη.2, sub_lt_self 1 hη.1⟩, ?_⟩
      simpa [sub_sub_cancel, add_comm] using hη_eq
  obtain ⟨T_p, _, huniq, _, hcomp, h_agree, _⟩ :=
    existsUnique_compactOperator_krasnoselskii hp₀ hp₀ hθ hp hp hp_top (by norm_num)
      (hilbertSchmidtIntegralCLM K) (isCompactOperator_hilbertSchmidtIntegralCLM K) hM₀
  exact ⟨T_p, fun f hf₂ hfp ↦ h_agree (by norm_num) f hf₂ hfp, huniq, hcomp⟩

end KrasnoselskiiMain

end PaperLib.Interpolation
