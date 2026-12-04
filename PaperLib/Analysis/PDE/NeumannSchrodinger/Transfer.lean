/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.NeumannSchrodinger.Resolvent
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Neumann Schrödinger SISO/MIMO Transfer Functions and Lippmann–Schwinger Identities

Defines the SISO scalar and MIMO matrix transfer functions $F(\lambda) = \langle G, R_q(\lambda) G
\rangle$ for the complex Neumann Schrödinger operator `neumannSchrodingerOp`, proves analyticity,
frequency derivatives, Hermitian conjugation symmetry, real-axis difference-quotient limits, real
matrix symmetry and positive definiteness below the spectral shift, and derives both the SISO and
MIMO Lippmann–Schwinger integral formulas and their real-frequency derivative identities.

## Main declarations

- `TauCeti.PDE.sisoTransfer`, `TauCeti.PDE.mimoTransfer`: SISO and MIMO frequency-domain transfer
  functions.
- `TauCeti.PDE.analyticAt_sisoTransfer`, `TauCeti.PDE.hasDerivAt_sisoTransfer`,
  `TauCeti.PDE.analyticAt_mimoTransfer_apply`, `TauCeti.PDE.hasDerivAt_mimoTransfer_apply`:
  complex analyticity and derivatives on `-resolventSet(A_q)`.
- `TauCeti.PDE.sisoTransfer_star`, `TauCeti.PDE.tendsto_sisoTransfer_sub_star_div_of_real`,
  `TauCeti.PDE.tendsto_sisoTransfer_im_div_im_of_real`: conjugation symmetry and real-axis
  difference-quotient limits.
- `TauCeti.PDE.mimoTransfer_transpose`, `TauCeti.PDE.mimoTransfer_star`,
  `TauCeti.PDE.linearIndependent_complex_of_real_star`, `TauCeti.PDE.mimoTransfer_posDef_of_real`:
  real-source matrix transpose symmetry and positive definiteness.
- `TauCeti.PDE.sisoTransfer_sub_sisoTransfer`,
  `TauCeti.PDE.sisoTransfer_zero_sub_sisoTransfer_eq_integral`,
  `TauCeti.PDE.sisoTransfer_zero_sub_sisoTransfer_eq_bilinear_integral`,
  `TauCeti.PDE.mimoTransfer_zero_sub_mimoTransfer_eq_integral`,
  `TauCeti.PDE.mimoTransfer_zero_sub_mimoTransfer_eq_bilinear_integral`:
  SISO and MIMO Lippmann–Schwinger integral formulas.
- `TauCeti.PDE.hasDerivAt_sisoTransfer_zero_sub_of_real`,
  `TauCeti.PDE.deriv_sisoTransfer_zero_sub_eq_integral`,
  `TauCeti.PDE.deriv_sisoTransfer_zero_sub_eq_bilinear_integral`,
  `TauCeti.PDE.hasDerivAt_mimoTransfer_zero_sub_of_real`,
  `TauCeti.PDE.deriv_mimoTransfer_zero_sub_eq_integral`,
  `TauCeti.PDE.deriv_mimoTransfer_zero_sub_eq_bilinear_integral`:
  real-frequency derivative Lippmann–Schwinger integral identities.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace LinearPMap Matrix Topology

namespace TauCeti.PDE

section LpHelpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (Ω : Opens E)

private def innerEvalCLM (g₁ g₂ : Lp ℂ 2 (μ.restrict Ω)) :
    (Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict Ω)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟪g₁, T g₂⟫_ℂ
      map_add' := fun T₁ T₂ ↦ by simp only [FunLike.coe_add, Pi.add_apply, inner_add_right]
      map_smul' := fun c T ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
          RingHom.id_apply, smul_eq_mul] }
    (‖g₁‖ * ‖g₂‖) fun T ↦ by
      have h := norm_inner_le_norm (𝕜 := ℂ) g₁ (T g₂)
      have hT := ContinuousLinearMap.le_opNorm T g₂
      exact h.trans (calc ‖g₁‖ * ‖T g₂‖ ≤ ‖g₁‖ * (‖T‖ * ‖g₂‖) := by gcongr
        _ = ‖g₁‖ * ‖g₂‖ * ‖T‖ := by ring)

/-- Upgrade real linear independence of real-valued (`star G i = G i`) `L²` sources to complex
linear independence. -/
theorem linearIndependent_complex_of_real_star {K : ℕ} {G : Fin K → Lp ℂ 2 (μ.restrict Ω)}
    (hG : ∀ i, star (G i) = G i) (hlin : LinearIndependent ℝ G) : LinearIndependent ℂ G := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc
  have hc_star : ∑ i, star (c i) • G i = 0 := by
    have h := congrArg star hc
    simpa only [star_zero, star_sum, star_smul, hG] using h
  have hre_term : ∀ i, ((c i).re : ℝ) • G i = (2⁻¹ : ℝ) • (c i • G i + star (c i) • G i) := by
    intro i
    rw [← add_smul, ← smul_assoc, ← algebraMap_smul ℂ ((c i).re : ℝ) (G i)]
    congr 1
    apply Complex.ext <;> simp; ring
  have him_term : ∀ i, ((c i).im : ℝ) • G i =
      (-(2⁻¹ : ℝ)) • (Complex.I • (c i • G i - star (c i) • G i)) := by
    intro i
    rw [← sub_smul, smul_smul, ← smul_assoc, ← algebraMap_smul ℂ ((c i).im : ℝ) (G i)]
    congr 1
    apply Complex.ext <;> simp; ring
  have hre : ∑ i, (c i).re • G i = 0 := by
    have hadd := congrArg (fun u : Lp ℂ 2 (μ.restrict Ω) ↦ (2⁻¹ : ℝ) • u)
      (congrArg₂ (· + ·) hc hc_star)
    simp only [add_zero, smul_zero, ← Finset.sum_add_distrib, Finset.smul_sum] at hadd
    refine (Finset.sum_congr rfl fun i _ ↦ hre_term i).trans hadd
  have him : ∑ i, (c i).im • G i = 0 := by
    have hsub := congrArg (fun u : Lp ℂ 2 (μ.restrict Ω) ↦ (-(2⁻¹ : ℝ)) • (Complex.I • u))
      (congrArg₂ (· - ·) hc hc_star)
    simp only [sub_zero, smul_zero, ← Finset.sum_sub_distrib, Finset.smul_sum] at hsub
    refine (Finset.sum_congr rfl fun i _ ↦ him_term i).trans hsub
  intro i
  exact Complex.ext (hlin (fun j ↦ (c j).re) hre i) (hlin (fun j ↦ (c j).im) him i)

private def realInnerBilin :
    Lp ℂ 2 (μ.restrict Ω) →L[ℝ] Lp ℂ 2 (μ.restrict Ω) →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℂ
          map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, ← algebraMap_smul ℂ r v, inner_smul_right,
              Complex.real_smul]
            rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp [inner_add_left]
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          ← algebraMap_smul ℂ r u, inner_smul_left, Complex.real_smul]
        simp }
    1 (fun u v ↦ by
      simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_inner_le_norm u v)

end LpHelpers

section TransferAndLippmannSchwinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- SISO frequency-domain transfer function `F(λ) = ⟪g, (A_q + λ I)⁻¹ g⟫`. -/
@[expose] def sisoTransfer (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) (lam : ℂ) : ℂ :=
  ⟪g, neumannSchrodingerResolvent μ Ω q hq lam g⟫_ℂ

/-- Definitional expansion of `sisoTransfer`. -/
theorem sisoTransfer_def (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) (lam : ℂ) :
    sisoTransfer μ Ω q hq g lam = ⟪g, neumannSchrodingerResolvent μ Ω q hq lam g⟫_ℂ := rfl

/-- MIMO matrix frequency-domain transfer function `F(λ)_{ij} = ⟪g_i, (A_q + λ I)⁻¹ g_j⟫`. -/
@[expose] def mimoTransfer {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) (lam : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ ⟪G i, neumannSchrodingerResolvent μ Ω q hq lam (G j)⟫_ℂ

/-- Definitional expansion of `mimoTransfer`. -/
theorem mimoTransfer_def {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) (lam : ℂ) :
    mimoTransfer μ Ω q hq G lam =
      Matrix.of fun i j ↦ ⟪G i, neumannSchrodingerResolvent μ Ω q hq lam (G j)⟫_ℂ := rfl

@[simp, grind =]
theorem mimoTransfer_apply {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) (lam : ℂ) (i j : Fin K) :
    mimoTransfer μ Ω q hq G lam i j =
      ⟪G i, neumannSchrodingerResolvent μ Ω q hq lam (G j)⟫_ℂ := rfl

private lemma hasDerivAt_inner_resolvent (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g₁ g₂ : Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    HasDerivAt (fun z ↦ ⟪g₁, neumannSchrodingerResolvent μ Ω q hq z g₂⟫_ℂ)
      (-⟪g₁, (neumannSchrodingerResolvent μ Ω q hq lam ∘L
        neumannSchrodingerResolvent μ Ω q hq lam) g₂⟫_ℂ) lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hR := (hasDerivAt_neumannSchrodingerResolvent μ Ω q hq hlam).tendsto_slope
  have hcont : ContinuousAt
      (fun T : Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict Ω) ↦ ⟪g₁, T g₂⟫_ℂ)
      (-(neumannSchrodingerResolvent μ Ω q hq lam ∘L
        neumannSchrodingerResolvent μ Ω q hq lam)) :=
    (continuous_const.inner (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (μ.restrict Ω)) g₂).continuous)
      |>.continuousAt
  have hlim := hcont.tendsto.comp hR
  simp only [Function.comp_def, neg_apply, inner_neg_right] at hlim
  refine hlim.congr fun z ↦ ?_
  simp only [slope_def_module, smul_eq_mul, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, inner_smul_right, inner_sub_right]

/-- Complex analyticity of the scalar transfer function `F(λ)` on `-resolventSet(A_q)`. -/
theorem analyticAt_sisoTransfer (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    AnalyticAt ℂ (sisoTransfer μ Ω q hq g) lam := by
  have hR := analyticAt_neumannSchrodingerResolvent μ Ω q hq hlam
  exact ((innerEvalCLM μ Ω g g).analyticAt _).comp hR

/-- Complex derivative `dF/dλ(λ) = -⟪g, R_q(λ)² g⟫`. -/
theorem hasDerivAt_sisoTransfer (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    HasDerivAt (sisoTransfer μ Ω q hq g)
      (-⟪g, (neumannSchrodingerResolvent μ Ω q hq lam ∘L
        neumannSchrodingerResolvent μ Ω q hq lam) g⟫_ℂ) lam :=
  hasDerivAt_inner_resolvent μ Ω q hq g g hlam

/-- Entrywise complex analyticity of `mimoTransfer`. -/
theorem analyticAt_mimoTransfer_apply {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    AnalyticAt ℂ (fun z ↦ mimoTransfer μ Ω q hq G z i j) lam := by
  have hR := analyticAt_neumannSchrodingerResolvent μ Ω q hq hlam
  exact ((innerEvalCLM μ Ω (G i) (G j)).analyticAt _).comp hR

/-- Entrywise complex derivative of `mimoTransfer`. -/
theorem hasDerivAt_mimoTransfer_apply {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    HasDerivAt (fun z ↦ mimoTransfer μ Ω q hq G z i j)
      (-⟪G i, (neumannSchrodingerResolvent μ Ω q hq lam ∘L
        neumannSchrodingerResolvent μ Ω q hq lam) (G j)⟫_ℂ) lam :=
  hasDerivAt_inner_resolvent μ Ω q hq (G i) (G j) hlam

/-- Conjugation symmetry `F(conj λ) = conj (F(λ))` for real-valued source `g`. -/
theorem sisoTransfer_star (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {g : Lp ℂ 2 (μ.restrict Ω)} (hg : star g = g) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    sisoTransfer μ Ω q hq g (star lam) = star (sisoTransfer μ Ω q hq g lam) := by
  rw [sisoTransfer_def, sisoTransfer_def]
  conv_lhs => rw [← hg, neumannSchrodingerResolvent_star μ Ω q hq hlam g,
    inner_star_star_lp μ Ω g (neumannSchrodingerResolvent μ Ω q hq lam g)]
  simp only [Complex.star_def, inner_conj_symm]

/-- At real resolvent points `λ`, a real-valued source `g` produces a real scalar `F(λ)`. -/
theorem sisoTransfer_im_eq_zero (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {g : Lp ℂ 2 (μ.restrict Ω)} (hg : star g = g) {lam : ℂ} (him : lam.im = 0)
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    (sisoTransfer μ Ω q hq g lam).im = 0 := by
  have hst := sisoTransfer_star μ Ω q hq hg hlam
  have hsl : star lam = lam := Complex.ext rfl (by simp [him])
  rw [hsl] at hst
  have him' := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him'
  linarith

private lemma norm_sub_conj_segment_lt {z : ℂ} {x : ℝ} {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : ‖z - (x : ℂ)‖ < r) :
    ‖star z + (t : ℂ) * (z - star z) - (x : ℂ)‖ < r := by
  have hseg : star z + (t : ℂ) * (z - star z) - (x : ℂ) =
      (1 - t : ℝ) • (star z - (x : ℂ)) + t • (z - (x : ℂ)) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hstar_norm : ‖star z - (x : ℂ)‖ = ‖z - (x : ℂ)‖ := by
    rw [show star z - (x : ℂ) = star (z - (x : ℂ)) by
      rw [star_sub, Complex.star_def, Complex.conj_ofReal], norm_star]
  calc ‖star z + (t : ℂ) * (z - star z) - (x : ℂ)‖
      = ‖(1 - t : ℝ) • (star z - (x : ℂ)) + t • (z - (x : ℂ))‖ := by rw [hseg]
    _ ≤ ‖(1 - t : ℝ) • (star z - (x : ℂ))‖ + ‖t • (z - (x : ℂ))‖ := norm_add_le _ _
    _ = (1 - t) * ‖z - (x : ℂ)‖ + t * ‖z - (x : ℂ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1, hstar_norm]
    _ = ‖z - (x : ℂ)‖ := by ring
    _ < r := hz

/-- Real-axis limiting relation: as non-real `z → x` (`x ∈ ℝ`),
`(F(z) - F(conj z)) / (z - conj z) → F'(x)`. -/
theorem tendsto_sisoTransfer_sub_star_div_of_real (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (hres : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    Tendsto
      (fun z : ℂ ↦ (sisoTransfer μ Ω q hq g z - sisoTransfer μ Ω q hq g (star z)) /
        (z - star z))
      (𝓝[≠] (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (deriv (sisoTransfer μ Ω q hq g) (x : ℂ))) := by
  let F := sisoTransfer μ Ω q hq g
  have hopen : IsOpen {z : ℂ | -z ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet} :=
    (neumannSchrodingerOp μ Ω q hq).isOpen_resolventSet.preimage continuous_neg
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen (x : ℂ) hres
  have hdiff : ∀ z ∈ ball (x : ℂ) δ, z.im ≠ 0 →
      (F z - F (star z)) / (z - star z) =
        ∫ t in (0 : ℝ)..1, deriv F (star z + (t : ℂ) * (z - star z)) := by
    intro z hz hzim
    let γ : ℝ → ℂ := fun t ↦ star z + (t : ℂ) * (z - star z)
    have hγball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (x : ℂ) δ := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      exact norm_sub_conj_segment_lt ht hz
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (F ∘ γ) (deriv F (γ t) * (z - star z)) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hF : AnalyticAt ℂ F (γ t) :=
        analyticAt_sisoTransfer μ Ω q hq g (hδball (hγball t ht))
      have hγ : HasDerivAt γ (1 * (z - star z)) t :=
        ((Complex.ofRealCLM.hasDerivAt.mul_const (z - star z)).const_add (star z))
      simpa [one_mul] using (hF.differentiableAt.hasDerivAt.comp t hγ)
    have hcont : ContinuousOn (fun t : ℝ ↦ deriv F (γ t) * (z - star z)) (uIcc 0 1) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hF : AnalyticAt ℂ F (γ t) :=
        analyticAt_sisoTransfer μ Ω q hq g (hδball (hγball t ht))
      have hc : ContinuousAt (deriv F) (γ t) := hF.deriv.continuousAt
      have hγc : ContinuousAt γ t :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact (hc.comp hγc).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [Function.comp_def, γ, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one,
      one_mul, add_sub_cancel] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    have hne : z - star z ≠ 0 := fun h ↦ hzim <| by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him
      linarith
    exact (eq_div_of_mul_eq hne hftc).symm
  have hxA : AnalyticAt ℂ F (x : ℂ) := analyticAt_sisoTransfer μ Ω q hq g hres
  have hxCont : ContinuousAt (deriv F) (x : ℂ) := hxA.deriv.continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hrpos, hrball⟩ := Metric.continuousAt_iff.mp hxCont (ε / 2) (half_pos hε)
  let η : ℝ := min δ r
  have hη : 0 < η := lt_min hδpos hrpos
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨ball (x : ℂ) η ∩ {z : ℂ | z.im ≠ 0},
    Filter.inter_mem_inf (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hη)) Subset.rfl,
    fun z ⟨hzη, hzim⟩ ↦ ?_⟩
  have hzδ : z ∈ ball (x : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hzη
  have hzr : z ∈ ball (x : ℂ) r := Metric.ball_subset_ball (min_le_right _ _) hzη
  rw [hdiff z hzδ hzim, dist_eq_norm]
  let γ : ℝ → ℂ := fun t ↦ star z + (t : ℂ) * (z - star z)
  have hbound : ∀ t ∈ uIcc (0 : ℝ) 1, ‖deriv F (γ t) - deriv F (x : ℂ)‖ ≤ ε / 2 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [← dist_eq_norm]
    refine (hrball ?_).le
    rw [mem_ball, dist_eq_norm] at hzr
    rw [dist_eq_norm]
    exact norm_sub_conj_segment_lt ht hzr
  have hcont_g : ContinuousOn (fun t : ℝ ↦ deriv F (γ t)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hγt : γ t ∈ ball (x : ℂ) δ := by
      rw [mem_ball, dist_eq_norm] at hzδ ⊢
      exact norm_sub_conj_segment_lt ht hzδ
    have hc := (analyticAt_sisoTransfer μ Ω q hq g (hδball hγt)).deriv.continuousAt
    have hγc : ContinuousAt γ t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact (hc.comp hγc).continuousWithinAt
  have hsub_int : (∫ t in (0 : ℝ)..1, deriv F (γ t)) - deriv F (x : ℂ) =
      ∫ t in (0 : ℝ)..1, (deriv F (γ t) - deriv F (x : ℂ)) := by
    rw [intervalIntegral.integral_sub hcont_g.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub_int]
  have hle : ‖∫ t in (0 : ℝ)..1, (deriv F (γ t) - deriv F (x : ℂ))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun t ht ↦ hbound t (uIoc_subset_uIcc ht))
  calc ‖∫ t in (0 : ℝ)..1, (deriv F (γ t) - deriv F (x : ℂ))‖
      ≤ (ε / 2) * |(1 : ℝ) - 0| := hle
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-- Imaginary-part limit `Im F(z) / Im z → Re F'(x)` as `z → x` (`x ∈ ℝ`, `Im z ≠ 0`) when
`g` is real-valued (`star g = g`). -/
theorem tendsto_sisoTransfer_im_div_im_of_real (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {g : Lp ℂ 2 (μ.restrict Ω)} (hg : star g = g) {x : ℝ}
    (hres : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    Tendsto
      (fun z : ℂ ↦ (sisoTransfer μ Ω q hq g z).im / z.im)
      (𝓝[≠] (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (deriv (sisoTransfer μ Ω q hq g) (x : ℂ)).re) := by
  have hlim := (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sisoTransfer_sub_star_div_of_real μ Ω q hq g hres))
  have hopen : IsOpen {z : ℂ | -z ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet} :=
    (neumannSchrodingerOp μ Ω q hq).isOpen_resolventSet.preimage continuous_neg
  refine hlim.congr' ?_
  filter_upwards [Filter.inter_mem_inf
    (nhdsWithin_le_nhds (hopen.mem_nhds hres)) (Filter.mem_principal.mpr fun _ h ↦ h)]
    with z ⟨hz, _⟩
  simp only [Function.comp_def, sisoTransfer_star μ Ω q hq hg hz]
  have hnum : sisoTransfer μ Ω q hq g z - star (sisoTransfer μ Ω q hq g z) =
      Complex.I * (2 * (sisoTransfer μ Ω q hq g z).im) := by
    apply Complex.ext <;> simp; ring
  have hden : z - star z = Complex.I * (2 * z.im) := by
    apply Complex.ext <;> simp; ring
  rw [hnum, hden, mul_div_mul_left _ _ Complex.I_ne_zero]
  norm_cast
  rw [mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- Transpose symmetry of `mimoTransfer` for real-valued source columns `∀ i, star (G i) = G i`. -/
theorem mimoTransfer_transpose {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {G : Fin K → Lp ℂ 2 (μ.restrict Ω)} (hG : ∀ i, star (G i) = G i) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    (mimoTransfer μ Ω q hq G lam)ᵀ = mimoTransfer μ Ω q hq G lam := by
  ext i j
  rw [Matrix.transpose_apply, mimoTransfer_apply, mimoTransfer_apply]
  calc ⟪G j, neumannSchrodingerResolvent μ Ω q hq lam (G i)⟫_ℂ
      = ⟪(neumannSchrodingerResolvent μ Ω q hq lam).adjoint (G j), G i⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪neumannSchrodingerResolvent μ Ω q hq (star lam) (G j), G i⟫_ℂ := by
        rw [adjoint_neumannSchrodingerResolvent μ Ω q hq hlam]
    _ = ⟪star (G i), star (neumannSchrodingerResolvent μ Ω q hq (star lam) (G j))⟫_ℂ :=
        (inner_star_star_lp μ Ω _ _).symm
    _ = ⟪G i, neumannSchrodingerResolvent μ Ω q hq lam (G j)⟫_ℂ := by
        rw [hG i, ← neumannSchrodingerResolvent_star μ Ω q hq
          (neg_star_mem_resolventSet μ Ω q hq hlam) (G j), star_star, hG j]

/-- Conjugation symmetry of `mimoTransfer` for real-valued source columns. -/
theorem mimoTransfer_star {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {G : Fin K → Lp ℂ 2 (μ.restrict Ω)} (hG : ∀ i, star (G i) = G i) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    mimoTransfer μ Ω q hq G (star lam) = (mimoTransfer μ Ω q hq G lam).map star := by
  ext i j
  rw [Matrix.map_apply, mimoTransfer_apply, mimoTransfer_apply]
  conv_lhs =>
    rw [← hG i, ← hG j, neumannSchrodingerResolvent_star μ Ω q hq hlam (G j),
      inner_star_star_lp μ Ω (G i) (neumannSchrodingerResolvent μ Ω q hq lam (G j))]
  simp only [Complex.star_def, inner_conj_symm]

/-- At real frequencies `-q₀ < x` below the spectral shift, real linearly independent sources
yield a Hermitian positive definite MIMO transfer matrix `F(x)`. -/
theorem mimoTransfer_posDef_of_real {K : ℕ} (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {q₀ : ℝ} (hq₀ : (neumannSchrodingerOp μ Ω q hq).HasLowerBound q₀) {x : ℝ} (hx : -q₀ < x)
    {G : Fin K → Lp ℂ 2 (μ.restrict Ω)} (hG : ∀ i, star (G i) = G i)
    (hlin : LinearIndependent ℂ G) :
    (mimoTransfer μ Ω q hq G (x : ℂ)).PosDef := by
  have hres : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet :=
    neg_mem_resolventSet_of_hasLowerBound μ Ω hq hq₀ (by simpa using hx)
  have hHerm : (mimoTransfer μ Ω q hq G (x : ℂ)).IsHermitian := by
    ext i j
    have ht := congr_fun (congr_fun (mimoTransfer_transpose μ Ω q hq hG hres) j) i
    have hs := congr_fun (congr_fun (mimoTransfer_star μ Ω q hq hG hres) j) i
    have hxs : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [hxs, Matrix.map_apply] at hs
    rw [Matrix.transpose_apply] at ht
    rw [Matrix.conjTranspose_apply, ← hs, ht]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  rw [RCLike.pos_iff]
  refine ⟨?_, hHerm.im_star_dotProduct_mulVec_self z⟩
  let u : Lp ℂ 2 (μ.restrict Ω) := ∑ j : Fin K, z j • G j
  have hu : u ≠ 0 := fun hu0 ↦ hz (funext fun i ↦ Fintype.linearIndependent_iff.mp hlin z hu0 i)
  let w : (neumannSchrodingerOp μ Ω q hq).domain :=
    ⟨neumannSchrodingerResolvent μ Ω q hq (x : ℂ) u,
      neumannSchrodingerResolvent_mem_domain μ Ω q hq hres u⟩
  have hw0 : (w : Lp ℂ 2 (μ.restrict Ω)) ≠ 0 := fun hwz ↦ hu <| by
    refine neumannSchrodingerResolvent_injective μ Ω q hq hres ?_
    change (w : Lp ℂ 2 (μ.restrict Ω)) = neumannSchrodingerResolvent μ Ω q hq (x : ℂ) 0
    rw [hwz, map_zero]
  have hdot : star z ⬝ᵥ mimoTransfer μ Ω q hq G (x : ℂ) *ᵥ z =
      ⟪u, (w : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ := by
    simp only [u, w, dotProduct, Matrix.mulVec, mimoTransfer_apply, Pi.star_apply,
      Complex.star_def, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm (z _)]
  have hinner : ⟪u, (w : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ =
      ⟪neumannSchrodingerOp μ Ω q hq w, (w : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ +
        (x : ℂ) * ⟪(w : Lp ℂ 2 (μ.restrict Ω)), (w : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ := by
    have heq := apply_neumannSchrodingerResolvent_add_smul μ Ω q hq hres u
    change neumannSchrodingerOp μ Ω q hq w + (x : ℂ) • (w : Lp ℂ 2 (μ.restrict Ω)) = u at heq
    rw [← heq, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have hS := (isSelfAdjoint_neumannSchrodingerOp μ Ω q hq).isFormalAdjoint w w
  have hbound : q₀ * ‖(w : Lp ℂ 2 (μ.restrict Ω))‖ ^ 2 ≤
      (⟪neumannSchrodingerOp μ Ω q hq w, (w : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ).re := by
    rw [hS]
    simpa [RCLike.re_to_complex] using hq₀ w
  have hnorm : (⟪(w : Lp ℂ 2 (μ.restrict Ω)), (w : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ).re =
      ‖(w : Lp ℂ 2 (μ.restrict Ω))‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (w : Lp ℂ 2 (μ.restrict Ω))).symm
  rw [RCLike.re_to_complex, hdot, hinner, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hnorm]
  have hwpos : 0 < ‖(w : Lp ℂ 2 (μ.restrict Ω))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  nlinarith

/-- Operator Lippmann–Schwinger identity between arbitrary potentials `q₁, q₂`:
`F_{q₁}(λ) - F_{q₂}(λ) = ⟪R_{q₁}(conj λ) g, M_{q₂ - q₁} R_{q₂}(λ) g⟫`. -/
theorem sisoTransfer_sub_sisoTransfer (q₁ q₂ : E → ℝ)
    (hq₁ : MemLp q₁ ∞ (μ.restrict Ω)) (hq₂ : MemLp q₂ ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (h₁ : -lam ∈ (neumannSchrodingerOp μ Ω q₁ hq₁).resolventSet)
    (h₂ : -lam ∈ (neumannSchrodingerOp μ Ω q₂ hq₂).resolventSet) :
    sisoTransfer μ Ω q₁ hq₁ g lam - sisoTransfer μ Ω q₂ hq₂ g lam =
      ⟪neumannSchrodingerResolvent μ Ω q₁ hq₁ (star lam) g,
        complexPotentialMulL2 μ Ω (q₂ - q₁) (hq₂.sub hq₁)
          (neumannSchrodingerResolvent μ Ω q₂ hq₂ lam g)⟫_ℂ := by
  rw [sisoTransfer_def, sisoTransfer_def, ← inner_sub_right, ← sub_apply,
    neumannSchrodingerResolvent_sub_potential μ Ω q₁ q₂ hq₁ hq₂ h₁ h₂,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← adjoint_neumannSchrodingerResolvent μ Ω q₁ hq₁ h₁,
    ContinuousLinearMap.adjoint_inner_left]

/-- Operator Lippmann–Schwinger identity `F₀(λ) - F_q(λ) = ⟪R_q(conj λ) g, M_q R₀(λ) g⟫`. -/
theorem sisoTransfer_zero_sub_sisoTransfer_left (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (h₀ : -lam ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g lam - sisoTransfer μ Ω q hq g lam =
      ⟪neumannSchrodingerResolvent μ Ω q hq (star lam) g,
        complexPotentialMulL2 μ Ω q hq
          (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g)⟫_ℂ := by
  have h := sisoTransfer_sub_sisoTransfer μ Ω q (0 : E → ℝ) hq MemLp.zero g hq_res h₀
  rw [← neg_sub (sisoTransfer μ Ω q hq g lam) (sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g lam),
    h, ← inner_neg_right]
  congr 2
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_neg (complexPotentialMulL2 μ Ω (0 - q) (MemLp.zero.sub hq)
      (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g)),
    complexPotentialMulL2_apply_ae μ Ω (MemLp.zero.sub hq)
      (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g),
    complexPotentialMulL2_apply_ae μ Ω hq
      (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g)] with x hn h1 h2
  rw [hn, Pi.neg_apply, h1, h2]
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, Complex.ofReal_neg, neg_mul, neg_neg]

/-- Integral Lippmann–Schwinger formula for `F₀(λ) - F_q(λ)` (Hermitian form with
`conj u₀(·, conj λ)`). -/
theorem sisoTransfer_zero_sub_sisoTransfer_eq_integral (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (h₀ : -lam ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g lam - sisoTransfer μ Ω q hq g lam =
      ∫ x in (Ω : Set E),
        conj (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (star lam) g x) *
          (q x : ℂ) * neumannSchrodingerResolvent μ Ω q hq lam g x ∂μ := by
  have h := sisoTransfer_sub_sisoTransfer μ Ω (0 : E → ℝ) q MemLp.zero hq g h₀ hq_res
  rw [h, inner_complexPotentialMulL2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- Bilinear integral Lippmann–Schwinger formula when the source `g` is real-valued
(`star g = g`): `F₀(λ) - F_q(λ) = ∫_Ω u₀(x, λ) q(x) u_q(x, λ) dx`. -/
theorem sisoTransfer_zero_sub_sisoTransfer_eq_bilinear_integral (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {g : Lp ℂ 2 (μ.restrict Ω)} (hg : star g = g) {lam : ℂ}
    (h₀ : -lam ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g lam - sisoTransfer μ Ω q hq g lam =
      ∫ x in (Ω : Set E),
        neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g x *
          (q x : ℂ) * neumannSchrodingerResolvent μ Ω q hq lam g x ∂μ := by
  rw [sisoTransfer_zero_sub_sisoTransfer_eq_integral μ Ω q hq g h₀ hq_res]
  refine integral_congr_ae ?_
  have hst : neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (star lam) g =
      star (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g) := by
    conv_lhs => rw [← hg]
    exact neumannSchrodingerResolvent_star μ Ω (0 : E → ℝ) MemLp.zero h₀ g
  rw [hst]
  filter_upwards [Lp.coeFn_star (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam g)]
    with x hx
  rw [hx, Pi.star_apply]
  simp only [Complex.star_def, Complex.conj_conj]

/-- Entrywise MIMO Lippmann–Schwinger integral formula. -/
theorem mimoTransfer_zero_sub_mimoTransfer_eq_integral {K : ℕ} (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) {lam : ℂ}
    (h₀ : -lam ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    mimoTransfer μ Ω (0 : E → ℝ) MemLp.zero G lam i j - mimoTransfer μ Ω q hq G lam i j =
      ∫ x in (Ω : Set E),
        conj (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (star lam) (G i) x) *
          (q x : ℂ) * neumannSchrodingerResolvent μ Ω q hq lam (G j) x ∂μ := by
  rw [mimoTransfer_apply, mimoTransfer_apply, ← inner_sub_right, ← sub_apply,
    neumannSchrodingerResolvent_sub_potential μ Ω (0 : E → ℝ) q MemLp.zero hq h₀ hq_res,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero h₀,
    inner_complexPotentialMulL2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- Entrywise real-source MIMO Lippmann–Schwinger bilinear integral formula. -/
theorem mimoTransfer_zero_sub_mimoTransfer_eq_bilinear_integral {K : ℕ} (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {G : Fin K → Lp ℂ 2 (μ.restrict Ω)}
    (hG : ∀ k, star (G k) = G k) {lam : ℂ}
    (h₀ : -lam ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    mimoTransfer μ Ω (0 : E → ℝ) MemLp.zero G lam i j - mimoTransfer μ Ω q hq G lam i j =
      ∫ x in (Ω : Set E),
        neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam (G i) x *
          (q x : ℂ) * neumannSchrodingerResolvent μ Ω q hq lam (G j) x ∂μ := by
  rw [mimoTransfer_zero_sub_mimoTransfer_eq_integral μ Ω q hq G h₀ hq_res i j]
  refine integral_congr_ae ?_
  have hst : neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (star lam) (G i) =
      star (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam (G i)) := by
    conv_lhs => rw [← hG i]
    exact neumannSchrodingerResolvent_star μ Ω (0 : E → ℝ) MemLp.zero h₀ (G i)
  rw [hst]
  filter_upwards [Lp.coeFn_star (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam (G i))]
    with x hx
  rw [hx, Pi.star_apply]
  simp only [Complex.star_def, Complex.conj_conj]

/-- Real-variable frequency derivative of the transfer entry difference
`t ↦ ⟪g₁, R₀(t) g₂⟫ - ⟪g₁, R_q(t) g₂⟫` at `x ∈ ℝ`. -/
theorem hasDerivAt_inner_zero_sub_of_real (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g₁ g₂ : Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    HasDerivAt
      (fun t : ℝ ↦
        ⟪g₁, neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (t : ℂ) g₂⟫_ℂ -
          ⟪g₁, neumannSchrodingerResolvent μ Ω q hq (t : ℂ) g₂⟫_ℂ)
      (⟪-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
          (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g₁)),
          complexPotentialMulL2 μ Ω q hq (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g₂)⟫_ℂ +
        ⟪neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g₁,
          complexPotentialMulL2 μ Ω q hq
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g₂)))⟫_ℂ) x := by
  let R₀ := neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero
  let Rq := neumannSchrodingerResolvent μ Ω q hq
  let Mq := complexPotentialMulL2 μ Ω q hq
  have hR₀C : HasDerivAt (fun z : ℂ ↦ R₀ z g₁) (-(R₀ (x : ℂ) (R₀ (x : ℂ) g₁))) (x : ℂ) := by
    have h := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (μ.restrict Ω)) g₁).hasFDerivAt.comp_hasDerivAt
      (x : ℂ) (hasDerivAt_neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero h₀)
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, neg_apply,
      ContinuousLinearMap.comp_apply] using h
  have hRqC :
      HasDerivAt (fun z : ℂ ↦ Mq (Rq z g₂)) (Mq (-(Rq (x : ℂ) (Rq (x : ℂ) g₂)))) (x : ℂ) := by
    have h1 := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (μ.restrict Ω)) g₂).hasFDerivAt.comp_hasDerivAt
      (x : ℂ) (hasDerivAt_neumannSchrodingerResolvent μ Ω q hq hq_res)
    have h2 := Mq.hasFDerivAt.comp_hasDerivAt (x : ℂ) h1
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, neg_apply,
      ContinuousLinearMap.comp_apply] using h2
  have hR₀R : HasDerivAt (fun t : ℝ ↦ R₀ (t : ℂ) g₁) (-(R₀ (x : ℂ) (R₀ (x : ℂ) g₁))) x := by
    have h := (hR₀C.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
    change HasDerivAt (fun t : ℝ ↦ R₀ (t : ℂ) g₁)
      (((1 : ℝ) : ℂ) • (-(R₀ (x : ℂ) (R₀ (x : ℂ) g₁)))) x at h
    rwa [Complex.ofReal_one, one_smul] at h
  have hRqR : HasDerivAt (fun t : ℝ ↦ Mq (Rq (t : ℂ) g₂))
      (Mq (-(Rq (x : ℂ) (Rq (x : ℂ) g₂)))) x := by
    have h := (hRqC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
    change HasDerivAt (fun t : ℝ ↦ Mq (Rq (t : ℂ) g₂))
      (((1 : ℝ) : ℂ) • Mq (-(Rq (x : ℂ) (Rq (x : ℂ) g₂)))) x at h
    rwa [Complex.ofReal_one, one_smul] at h
  let B := realInnerBilin μ Ω
  have hB1 : HasDerivAt (fun t : ℝ ↦ B (R₀ (t : ℂ) g₁))
      (B (-(R₀ (x : ℂ) (R₀ (x : ℂ) g₁)))) x :=
    B.hasFDerivAt.comp_hasDerivAt x hR₀R
  have hprod : HasDerivAt (fun t : ℝ ↦ B (R₀ (t : ℂ) g₁) (Mq (Rq (t : ℂ) g₂)))
      (B (-(R₀ (x : ℂ) (R₀ (x : ℂ) g₁))) (Mq (Rq (x : ℂ) g₂)) +
        B (R₀ (x : ℂ) g₁) (Mq (-(Rq (x : ℂ) (Rq (x : ℂ) g₂))))) x :=
    hB1.clm_apply hRqR
  have hev₀ : ∀ᶠ t : ℝ in 𝓝 x,
      -((t : ℂ)) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet :=
    (Complex.continuous_ofReal.continuousAt.neg).preimage_mem_nhds
      ((neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).isOpen_resolventSet.mem_nhds h₀)
  have hevq : ∀ᶠ t : ℝ in 𝓝 x, -((t : ℂ)) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet :=
    (Complex.continuous_ofReal.continuousAt.neg).preimage_mem_nhds
      ((neumannSchrodingerOp μ Ω q hq).isOpen_resolventSet.mem_nhds hq_res)
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hev₀, hevq] with t ht₀ htq
  have hst : (star (t : ℂ)) = (t : ℂ) := by simp
  have hls : ⟪g₁, R₀ (t : ℂ) g₂⟫_ℂ - ⟪g₁, Rq (t : ℂ) g₂⟫_ℂ =
      ⟪R₀ (star (t : ℂ)) g₁,
        complexPotentialMulL2 μ Ω (q - 0) (hq.sub MemLp.zero) (Rq (t : ℂ) g₂)⟫_ℂ := by
    rw [← inner_sub_right, ← sub_apply,
      neumannSchrodingerResolvent_sub_potential μ Ω (0 : E → ℝ) q MemLp.zero hq ht₀ htq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero ht₀]
  rw [hst] at hls
  change ⟪g₁, R₀ (t : ℂ) g₂⟫_ℂ - ⟪g₁, Rq (t : ℂ) g₂⟫_ℂ = ⟪R₀ (t : ℂ) g₁, Mq (Rq (t : ℂ) g₂)⟫_ℂ
  rw [hls]
  congr 1
  refine Lp.ext ?_
  filter_upwards [complexPotentialMulL2_apply_ae μ Ω (hq.sub MemLp.zero) (Rq (t : ℂ) g₂),
    complexPotentialMulL2_apply_ae μ Ω hq (Rq (t : ℂ) g₂)] with y h1 h2
  rw [h1, h2]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]

private lemma deriv_inner_zero_sub_eq_integral (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g₁ g₂ : Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    deriv (fun t : ℝ ↦
        ⟪g₁, neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (t : ℂ) g₂⟫_ℂ -
          ⟪g₁, neumannSchrodingerResolvent μ Ω q hq (t : ℂ) g₂⟫_ℂ) x =
      ∫ y in (Ω : Set E),
        (conj (-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
            (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g₁) y)) *
            neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g₂ y +
          conj (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g₁ y) *
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g₂) y))) *
          (q y : ℂ) ∂μ := by
  let R₀ := neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero
  let Rq := neumannSchrodingerResolvent μ Ω q hq
  let u₀ := R₀ (x : ℂ) g₁
  let u₀' := -(R₀ (x : ℂ) u₀)
  let uq := Rq (x : ℂ) g₂
  let uq' := -(Rq (x : ℂ) uq)
  let Mq := complexPotentialMulL2 μ Ω q hq
  rw [(hasDerivAt_inner_zero_sub_of_real μ Ω q hq g₁ g₂ h₀ hq_res).deriv,
    inner_complexPotentialMulL2 μ Ω hq u₀' uq,
    inner_complexPotentialMulL2 μ Ω hq u₀ uq']
  have hint1 : Integrable (fun y ↦ conj (u₀' y) * (q y : ℂ) * uq y) (μ.restrict Ω) := by
    refine (L2.integrable_inner (𝕜 := ℂ) u₀' (Mq uq)).congr ?_
    filter_upwards [complexPotentialMulL2_apply_ae μ Ω hq uq] with y hy
    rw [RCLike.inner_apply, hy]; ring
  have hint2 : Integrable (fun y ↦ conj (u₀ y) * (q y : ℂ) * uq' y) (μ.restrict Ω) := by
    refine (L2.integrable_inner (𝕜 := ℂ) u₀ (Mq uq')).congr ?_
    filter_upwards [complexPotentialMulL2_apply_ae μ Ω hq uq'] with y hy
    rw [RCLike.inner_apply, hy]; ring
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (R₀ (x : ℂ) u₀), Lp.coeFn_neg (Rq (x : ℂ) uq)] with y hy₀ hyq
  have hu₀ : u₀' y = -(R₀ (x : ℂ) u₀ y) := hy₀
  have huq : uq' y = -(Rq (x : ℂ) uq y) := hyq
  rw [hu₀, huq]
  ring

private lemma deriv_inner_zero_sub_eq_bilinear_integral (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {g₁ : Lp ℂ 2 (μ.restrict Ω)} (hg₁ : star g₁ = g₁) (g₂ : Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    deriv (fun t : ℝ ↦
        ⟪g₁, neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (t : ℂ) g₂⟫_ℂ -
          ⟪g₁, neumannSchrodingerResolvent μ Ω q hq (t : ℂ) g₂⟫_ℂ) x =
      ∫ y in (Ω : Set E),
        ((-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
            (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g₁) y)) *
            neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g₂ y +
          neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g₁ y *
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g₂) y))) *
          (q y : ℂ) ∂μ := by
  let R₀ := neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero
  rw [deriv_inner_zero_sub_eq_integral μ Ω q hq g₁ g₂ h₀ hq_res]
  refine integral_congr_ae ?_
  have hxstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have hst1 : R₀ (x : ℂ) g₁ = star (R₀ (x : ℂ) g₁) := by
    have h := neumannSchrodingerResolvent_star μ Ω (0 : E → ℝ) MemLp.zero h₀ g₁
    rw [hxstar, hg₁] at h
    exact h
  have hst2 : R₀ (x : ℂ) (R₀ (x : ℂ) g₁) = star (R₀ (x : ℂ) (R₀ (x : ℂ) g₁)) := by
    have h := neumannSchrodingerResolvent_star μ Ω (0 : E → ℝ) MemLp.zero h₀ (R₀ (x : ℂ) g₁)
    rw [hxstar, ← hst1] at h
    exact h
  have hae1 : ∀ᵐ y ∂μ.restrict Ω,
      R₀ (x : ℂ) g₁ y = star (R₀ (x : ℂ) g₁ y) := by
    filter_upwards [Lp.coeFn_star (R₀ (x : ℂ) g₁)] with y hy
    rw [← hst1] at hy
    exact hy
  have hae2 : ∀ᵐ y ∂μ.restrict Ω,
      R₀ (x : ℂ) (R₀ (x : ℂ) g₁) y = star (R₀ (x : ℂ) (R₀ (x : ℂ) g₁) y) := by
    filter_upwards [Lp.coeFn_star (R₀ (x : ℂ) (R₀ (x : ℂ) g₁))] with y hy
    rw [← hst2] at hy
    exact hy
  filter_upwards [hae1, hae2] with y hy1 hy2
  have hc1 : conj (R₀ (x : ℂ) g₁ y) = R₀ (x : ℂ) g₁ y := by
    simpa [Complex.star_def] using hy1.symm
  have hc2 : conj (R₀ (x : ℂ) (R₀ (x : ℂ) g₁) y) = R₀ (x : ℂ) (R₀ (x : ℂ) g₁) y := by
    simpa [Complex.star_def] using hy2.symm
  rw [map_neg, hc1, hc2]

/-- Real-variable derivative of the SISO Lippmann–Schwinger difference at a real frequency `x`:
`(F₀ - F)'(x) = ⟪u₀'(x), q u(x)⟫ + ⟪u₀(x), q u'(x)⟫`. -/
theorem hasDerivAt_sisoTransfer_zero_sub_of_real (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    HasDerivAt
      (fun t : ℝ ↦
        sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g (t : ℂ) - sisoTransfer μ Ω q hq g (t : ℂ))
      (⟪-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
          (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g)),
          complexPotentialMulL2 μ Ω q hq (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g)⟫_ℂ +
        ⟪neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g,
          complexPotentialMulL2 μ Ω q hq
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g)))⟫_ℂ) x :=
  hasDerivAt_inner_zero_sub_of_real μ Ω q hq g g h₀ hq_res

/-- Integral representation of the frequency derivative `(F₀ - F)'(x)` at a real frequency `x`
as `∫_Ω (conj (u₀'(x)) u_q(x) + conj (u₀(x)) u_q'(x)) q`. -/
theorem deriv_sisoTransfer_zero_sub_eq_integral (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (g : Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    deriv (fun t : ℝ ↦
        sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g (t : ℂ) - sisoTransfer μ Ω q hq g (t : ℂ)) x =
      ∫ y in (Ω : Set E),
        (conj (-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
            (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g) y)) *
            neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g y +
          conj (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g y) *
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g) y))) *
          (q y : ℂ) ∂μ :=
  deriv_inner_zero_sub_eq_integral μ Ω q hq g g h₀ hq_res

/-- Bilinear integral representation of `(F₀ - F)'(x)` at a real frequency `x` for a real-valued
source `g` (`star g = g`). -/
theorem deriv_sisoTransfer_zero_sub_eq_bilinear_integral (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {g : Lp ℂ 2 (μ.restrict Ω)} (hg : star g = g) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    deriv (fun t : ℝ ↦
        sisoTransfer μ Ω (0 : E → ℝ) MemLp.zero g (t : ℂ) - sisoTransfer μ Ω q hq g (t : ℂ)) x =
      ∫ y in (Ω : Set E),
        ((-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
            (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g) y)) *
            neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g y +
          neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) g y *
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) g) y))) *
          (q y : ℂ) ∂μ :=
  deriv_inner_zero_sub_eq_bilinear_integral μ Ω q hq hg g h₀ hq_res

/-- Entrywise real-variable derivative of the MIMO Lippmann–Schwinger difference `(F₀ - F)(t)`
at a real frequency `x`. -/
theorem hasDerivAt_mimoTransfer_zero_sub_of_real {K : ℕ} (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    HasDerivAt
      (fun t : ℝ ↦
        mimoTransfer μ Ω (0 : E → ℝ) MemLp.zero G (t : ℂ) i j -
          mimoTransfer μ Ω q hq G (t : ℂ) i j)
      (⟪-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
          (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) (G i))),
          complexPotentialMulL2 μ Ω q hq (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) (G j))⟫_ℂ +
        ⟪neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) (G i),
          complexPotentialMulL2 μ Ω q hq
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) (G j))))⟫_ℂ) x :=
  hasDerivAt_inner_zero_sub_of_real μ Ω q hq (G i) (G j) h₀ hq_res

/-- Entrywise integral representation of the MIMO frequency derivative `(F₀ - F)'(x)` at a real
frequency `x`. -/
theorem deriv_mimoTransfer_zero_sub_eq_integral {K : ℕ} (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) (G : Fin K → Lp ℂ 2 (μ.restrict Ω)) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    deriv (fun t : ℝ ↦
        mimoTransfer μ Ω (0 : E → ℝ) MemLp.zero G (t : ℂ) i j -
          mimoTransfer μ Ω q hq G (t : ℂ) i j) x =
      ∫ y in (Ω : Set E),
        (conj (-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
            (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) (G i)) y)) *
            neumannSchrodingerResolvent μ Ω q hq (x : ℂ) (G j) y +
          conj (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) (G i) y) *
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) (G j)) y))) *
          (q y : ℂ) ∂μ :=
  deriv_inner_zero_sub_eq_integral μ Ω q hq (G i) (G j) h₀ hq_res

/-- Entrywise bilinear integral representation of the MIMO frequency derivative `(F₀ - F)'(x)`
at a real frequency `x` for real-valued source columns `∀ k, star (G k) = G k`. -/
theorem deriv_mimoTransfer_zero_sub_eq_bilinear_integral {K : ℕ} (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {G : Fin K → Lp ℂ 2 (μ.restrict Ω)}
    (hG : ∀ k, star (G k) = G k) {x : ℝ}
    (h₀ : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero).resolventSet)
    (hq_res : -(x : ℂ) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (i j : Fin K) :
    deriv (fun t : ℝ ↦
        mimoTransfer μ Ω (0 : E → ℝ) MemLp.zero G (t : ℂ) i j -
          mimoTransfer μ Ω q hq G (t : ℂ) i j) x =
      ∫ y in (Ω : Set E),
        ((-(neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ)
            (neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) (G i)) y)) *
            neumannSchrodingerResolvent μ Ω q hq (x : ℂ) (G j) y +
          neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero (x : ℂ) (G i) y *
            (-(neumannSchrodingerResolvent μ Ω q hq (x : ℂ)
              (neumannSchrodingerResolvent μ Ω q hq (x : ℂ) (G j)) y))) *
          (q y : ℂ) ∂μ :=
  deriv_inner_zero_sub_eq_bilinear_integral μ Ω q hq (hG i) (G j) h₀ hq_res

end TransferAndLippmannSchwinger

end TauCeti.PDE
