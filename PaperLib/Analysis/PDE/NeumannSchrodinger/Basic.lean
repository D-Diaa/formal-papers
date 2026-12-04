/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Neumann Schrödinger Operators with Bounded Measurable Potentials

Constructs the self-adjoint complex Neumann Schrödinger operator
$A_q = -\Delta_N + M_q$ on $L^2(\Omega; \mathbb{C})$ for an arbitrary open subset
$\Omega \subseteq E$ of a finite-dimensional real inner product space and a bounded measurable
real-valued potential $q \in L^\infty(\Omega; \mathbb{R})$ (not necessarily positive), together
with its variational sesquilinear form, Kato–Rellich self-adjointness, semiboundedness, and
resolvent-set containment.

## Main declarations

- `MagneticSchrodinger.ComplexW12.denseRange_toLp`: `ComplexW12.toLp` has dense range in
  $L^2(\Omega; \mathbb{C})$ for every open set $\Omega$.
- `MagneticSchrodinger.ComplexW12.complexGradientForm`: closed Hermitian nonnegative gradient
  sesquilinear form $\langle \nabla u, \nabla v \rangle$ on `ComplexW12 μ Ω`.
- `TauCeti.PDE.complexPotentialMulL2`: self-adjoint bounded multiplication operator $f \mapsto q f$
  on $L^2(\Omega; \mathbb{C})$ for $q \in L^\infty(\Omega; \mathbb{R})$.
- `TauCeti.PDE.neumannSchrodingerForm`: sesquilinear Schrödinger form
  $\langle \nabla u, \nabla v \rangle + \langle u, q v \rangle$ on `ComplexW12 μ Ω`.
- `TauCeti.PDE.neumannLaplacian`, `TauCeti.PDE.neumannSchrodingerOp`: self-adjoint Neumann
  Laplacian and Neumann Schrödinger operator on $L^2(\Omega; \mathbb{C})$ via Kato–Rellich, with
  domain characterization, lower bounds, and open right half-plane / off-real resolvent set.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace MagneticSchrodinger.ComplexW12

section ComplexSobolevExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem norm_ofRealLpL_le (a : Lp ℝ 2 (μ.restrict Ω)) :
    ‖Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) a‖ ≤ ‖a‖ := by
  have h : ‖Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) a‖ ≤ (1 : ℝ) * ‖a‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL a] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real, one_mul]
  simpa using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem norm_ofRealLp_add_I_le (a b : Lp ℝ 2 (μ.restrict Ω)) :
    ‖Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) a +
        Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) b‖ ≤ ‖a‖ + ‖b‖ := by
  have hre : ‖Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) a‖ ≤ ‖a‖ := norm_ofRealLpL_le a
  have him : ‖Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) b‖ ≤ ‖b‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_ofRealLpL_le b
  exact (norm_add_le _ _).trans (add_le_add hre him)

omit [FiniteDimensional ℝ E] in
private theorem toLp_ofPair (u v : TauCeti.W1p μ Ω 2) :
    toLp (ofPair u v) = Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value u) +
      Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value v) := by
  refine Lp.ext ?_
  filter_upwards [toLp_apply_ae (ofPair u v),
    Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value u))
      (Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value v)),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value v)),
    Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value u),
    Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value v)] with x h0 ha hs hr hi
  rw [h0, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]
  simp [Complex.ofRealCLM_apply]

/-- For every open set `Ω`, the `L²` embedding `ComplexW12.toLp` has dense range in
`Lp ℂ 2 (μ.restrict Ω)`. -/
theorem denseRange_toLp : DenseRange (toLp (μ := μ) (Ω := Ω)) := by
  rw [Metric.denseRange_iff]
  intro f r hr
  let fre : Lp ℝ 2 (μ.restrict Ω) := Complex.reCLM.compLpL 2 (μ.restrict Ω) f
  let fim : Lp ℝ 2 (μ.restrict Ω) := Complex.imCLM.compLpL 2 (μ.restrict Ω) f
  have hdecomp : f = Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fre +
      Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fim := Lp.ext <| by
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fre)
        (Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fim),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fim),
      Complex.ofRealCLM.coeFn_compLpL fre, Complex.ofRealCLM.coeFn_compLpL fim,
      Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with x ha hs hr1 hi1 hr2 hi2
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr1, hi1, hr2, hi2]
    simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I]; exact (Complex.re_add_im (f x)).symm
  have hd := TauCeti.W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω)
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hd fre (r / 2) (half_pos hr)
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp hd fim (r / 2) (half_pos hr)
  refine ⟨ofPair (u : TauCeti.W1p μ Ω 2) (v : TauCeti.W1p μ Ω 2), ?_⟩
  have hu' : ‖fre - TauCeti.W1p.value (u : TauCeti.W1p μ Ω 2)‖ < r / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev, TauCeti.W1p0.valueL_apply] using hu
  have hv' : ‖fim - TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)‖ < r / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev, TauCeti.W1p0.valueL_apply] using hv
  rw [dist_eq_norm, toLp_ofPair, hdecomp]
  have hsub : Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fre +
        Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) fim -
        (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value u.1) +
          Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (TauCeti.W1p.value v.1)) =
      Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (fre - TauCeti.W1p.value u.1) +
        Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) (fim - TauCeti.W1p.value v.1) := by
    simp only [map_sub, smul_sub]; abel
  rw [hsub]
  refine (norm_ofRealLp_add_I_le _ _).trans_lt ?_
  linarith [hu', hv']

end ComplexSobolevExtension

section ComplexGradientForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- The canonical gradient sesquilinear form `⟨∇u, ∇v⟩ = ⟪u, v⟫_{W^{1,2}} - ⟪toLp u, toLp v⟫_{L²}`
on `ComplexW12 μ Ω`, conjugate-linear in the first slot and linear in the second. -/
@[expose] def complexGradientForm : ComplexW12 μ Ω →L⋆[ℂ] ComplexW12 μ Ω →L[ℂ] ℂ :=
  ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℂ (ComplexW12 μ Ω)) -
    (ContinuousLinearMap.toSesqForm (toLp (μ := μ) (Ω := Ω))).comp (toLp (μ := μ) (Ω := Ω))

/-- Definitional expansion of `complexGradientForm`. -/
theorem complexGradientForm_def :
    complexGradientForm μ Ω =
      ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℂ (ComplexW12 μ Ω)) -
        (ContinuousLinearMap.toSesqForm (toLp (μ := μ) (Ω := Ω))).comp (toLp (μ := μ) (Ω := Ω)) :=
  rfl

@[simp, grind =]
theorem complexGradientForm_apply (u v : ComplexW12 μ Ω) :
    complexGradientForm μ Ω u v = ⟪u, v⟫_ℂ - ⟪toLp u, toLp v⟫_ℂ := by
  simp only [complexGradientForm_def, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, ContinuousLinearMap.id_apply]

private theorem inner_w1p_eq_add (x y : TauCeti.W1p μ Ω 2) :
    ⟪x, y⟫_ℝ = ⟪TauCeti.W1p.value x, TauCeti.W1p.value y⟫_ℝ +
      ⟪TauCeti.W1p.gradient x, TauCeti.W1p.gradient y⟫_ℝ := by
  have h1 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (x + y)
  have h2 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq x
  have h3 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq y
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
    ← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply] at h1
  rw [norm_add_sq_real] at h1
  rw [norm_add_sq_real, norm_add_sq_real] at h1
  linarith

private theorem inner_toLp_eq (u v : ComplexW12 μ Ω) :
    ⟪toLp u, toLp v⟫_ℂ =
      ⟨⟪TauCeti.W1p.value u.re, TauCeti.W1p.value v.re⟫_ℝ +
          ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value v.im⟫_ℝ,
        ⟪TauCeti.W1p.value u.re, TauCeti.W1p.value v.im⟫_ℝ -
          ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value v.re⟫_ℝ⟩ := by
  have hf : Integrable (fun x ↦ ⟪toLp u x, toLp v x⟫_ℂ) (μ.restrict Ω) :=
    L2.integrable_inner (𝕜 := ℂ) (toLp u) (toLp v)
  have hint (a b : Lp ℝ 2 (μ.restrict Ω)) :
      Integrable (fun x ↦ a x * b x) (μ.restrict Ω) :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  have hdot (a b : Lp ℝ 2 (μ.restrict Ω)) :
      ∫ x, a x * b x ∂(μ.restrict Ω) = ⟪a, b⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change a x * b x = ⟪a x, b x⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [L2.inner_def]
  apply Complex.ext
  · have hre : (∫ x in (Ω : Set E), ⟪toLp u x, toLp v x⟫_ℂ ∂μ).re =
        ∫ x in (Ω : Set E), (⟪toLp u x, toLp v x⟫_ℂ).re ∂μ := by
      simpa [RCLike.re_to_complex] using (integral_re hf).symm
    have heq : (fun x ↦ (⟪toLp u x, toLp v x⟫_ℂ).re) =ᵐ[μ.restrict Ω]
        fun x ↦ TauCeti.W1p.value u.re x * TauCeti.W1p.value v.re x +
          TauCeti.W1p.value u.im x * TauCeti.W1p.value v.im x := by
      filter_upwards [toLp_apply_ae u, toLp_apply_ae v] with x hu hv
      rw [hu, hv, rePart_apply, imPart_apply, RCLike.inner_apply]
      simp [Complex.mul_re]; ring
    rw [hre, integral_congr_ae heq, integral_add (hint _ _) (hint _ _), hdot, hdot]
  · have him : (∫ x in (Ω : Set E), ⟪toLp u x, toLp v x⟫_ℂ ∂μ).im =
        ∫ x in (Ω : Set E), (⟪toLp u x, toLp v x⟫_ℂ).im ∂μ := by
      simpa [RCLike.im_to_complex] using (integral_im hf).symm
    have heq : (fun x ↦ (⟪toLp u x, toLp v x⟫_ℂ).im) =ᵐ[μ.restrict Ω]
        fun x ↦ TauCeti.W1p.value u.re x * TauCeti.W1p.value v.im x -
          TauCeti.W1p.value u.im x * TauCeti.W1p.value v.re x := by
      filter_upwards [toLp_apply_ae u, toLp_apply_ae v] with x hu hv
      rw [hu, hv, rePart_apply, imPart_apply, RCLike.inner_apply]
      simp [Complex.mul_im]; ring
    rw [him, integral_congr_ae heq, integral_sub (hint _ _) (hint _ _), hdot, hdot]

/-- Explicit real and imaginary inner-product representation of `complexGradientForm` in terms of
`reGrad` and `imGrad`. -/
theorem complexGradientForm_eq_grad_inner (u v : ComplexW12 μ Ω) :
    complexGradientForm μ Ω u v =
      ⟨⟪reGrad u, reGrad v⟫_ℝ + ⟪imGrad u, imGrad v⟫_ℝ,
        ⟪reGrad u, imGrad v⟫_ℝ - ⟪imGrad u, reGrad v⟫_ℝ⟩ := by
  rw [complexGradientForm_apply, inner_toLp_eq]
  apply Complex.ext
  · simp only [Complex.sub_re, re_inner, inner_w1p_eq_add, reGrad_apply, imGrad_apply]; ring
  · simp only [Complex.sub_im, im_inner, inner_w1p_eq_add, reGrad_apply, imGrad_apply]; ring

/-- Hermiticity of `complexGradientForm`. -/
theorem complexGradientForm_herm (u v : ComplexW12 μ Ω) :
    conj (complexGradientForm μ Ω u v) = complexGradientForm μ Ω v u := by
  simp only [complexGradientForm_apply, map_sub, inner_conj_symm]

/-- Nonnegativity of `complexGradientForm`: `(complexGradientForm μ Ω u u).re = ‖∇u‖² ≥ 0`. -/
theorem complexGradientForm_nonneg (u : ComplexW12 μ Ω) :
    0 ≤ (complexGradientForm μ Ω u u).re := by
  rw [complexGradientForm_eq_grad_inner]
  simp only [real_inner_self_eq_norm_sq]
  positivity

/-- Coercive shift identity: `complexGradientForm u u + ‖toLp u‖² = ‖u‖²`. -/
theorem complexGradientForm_shift (u : ComplexW12 μ Ω) :
    1 * ‖u‖ ^ 2 ≤ (complexGradientForm μ Ω u u).re + ‖toLp u‖ ^ 2 := by
  have hu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have hv : (⟪toLp u, toLp u⟫_ℂ).re = ‖toLp u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (toLp u)).symm
  rw [complexGradientForm_apply, Complex.sub_re, hu, hv]
  linarith

end ComplexGradientForm

end MagneticSchrodinger.ComplexW12

namespace TauCeti.PDE

open MagneticSchrodinger

section PotentialMul

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (Ω : Opens E)

private lemma memLp_complexPotential_mul {q : E → ℝ}
    (hq : MemLp q ∞ (μ.restrict Ω)) (f : Lp ℂ 2 (μ.restrict Ω)) :
    MemLp (fun x ↦ (q x : ℂ) * f x) 2 (μ.restrict Ω) := by
  set C : ℝ := (eLpNorm q ∞ (μ.restrict Ω)).toReal
  have hfin : eLpNorm q ∞ (μ.restrict Ω) ≠ ∞ := hq.eLpNorm_lt_top.ne
  have hae : ∀ᵐ x ∂μ.restrict Ω, ‖(q x : ℂ) * f x‖ ≤ C * ‖f x‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := q) (μ := μ.restrict Ω)] with x hx
    rw [norm_mul, Complex.norm_real]
    have hqx : ‖q x‖ ≤ C := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
        ofReal_norm, eLpNorm_exponent_top hq.aestronglyMeasurable]
      exact hx
    exact mul_le_mul_of_nonneg_right hqx (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x ↦ (q x : ℂ) * f x) (μ.restrict Ω) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hq.aestronglyMeasurable)).mul
      (Lp.aestronglyMeasurable f)
  exact ((Lp.memLp f).norm.const_mul C).mono' hmeas hae

/-- Bounded complex-linear multiplication operator `f ↦ (q ·) * f` on `Lp ℂ 2 (μ.restrict Ω)`
for an essentially bounded real potential `q ∈ L^∞(Ω; ℝ)`. -/
def complexPotentialMulL2 (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_complexPotential_mul μ Ω hq f).toLp (fun x ↦ (q x : ℂ) * f x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_complexPotential_mul μ Ω hq (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_complexPotential_mul μ Ω hq f).toLp _)
            ((memLp_complexPotential_mul μ Ω hq g).toLp _),
          (memLp_complexPotential_mul μ Ω hq f).coeFn_toLp,
          (memLp_complexPotential_mul μ Ω hq g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_complexPotential_mul μ Ω hq (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_complexPotential_mul μ Ω hq f).toLp _),
          (memLp_complexPotential_mul μ Ω hq f).coeFn_toLp,
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    (eLpNorm q ∞ (μ.restrict Ω)).toReal fun f ↦ by
      have hfin : eLpNorm q ∞ (μ.restrict Ω) ≠ ∞ := hq.eLpNorm_lt_top.ne
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_complexPotential_mul μ Ω hq f).coeFn_toLp,
        ae_le_eLpNormEssSup (f := q) (μ := μ.restrict Ω)] with x hx hqx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul, Complex.norm_real]
      have hle : ‖q x‖ ≤ (eLpNorm q ∞ (μ.restrict Ω)).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
          ofReal_norm, eLpNorm_exponent_top hq.aestronglyMeasurable]
        exact hqx
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Almost-everywhere evaluation of `complexPotentialMulL2`. -/
theorem complexPotentialMulL2_apply_ae {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω))
    (f : Lp ℂ 2 (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω, complexPotentialMulL2 μ Ω q hq f x = (q x : ℂ) * f x :=
  (memLp_complexPotential_mul μ Ω hq f).coeFn_toLp

/-- Operator-norm bound `‖M_q‖ ≤ ‖q‖_{L^∞}`. -/
theorem norm_complexPotentialMulL2_le {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω)) :
    ‖complexPotentialMulL2 μ Ω q hq‖ ≤ (eLpNorm q ∞ (μ.restrict Ω)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Integral representation of the inner product `⟪u, M_q v⟫_{L²(Ω; ℂ)}`. -/
theorem inner_complexPotentialMulL2 {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω))
    (u v : Lp ℂ 2 (μ.restrict Ω)) :
    ⟪u, complexPotentialMulL2 μ Ω q hq v⟫_ℂ =
      ∫ x in (Ω : Set E), conj (u x) * (q x : ℂ) * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [complexPotentialMulL2_apply_ae μ Ω hq v] with x hx
  rw [RCLike.inner_apply, hx]; ring

/-- Symmetry of `complexPotentialMulL2` on `L²(Ω; ℂ)` for real-valued `q`. -/
theorem isSymmetric_complexPotentialMulL2 {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω)) :
    (complexPotentialMulL2 μ Ω q hq :
      Lp ℂ 2 (μ.restrict Ω) →ₗ[ℂ] Lp ℂ 2 (μ.restrict Ω)).IsSymmetric := fun u v ↦ by
  rw [ContinuousLinearMap.coe_coe, inner_complexPotentialMulL2, ← inner_conj_symm,
    inner_complexPotentialMulL2, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- Self-adjointness of `complexPotentialMulL2`. -/
theorem isSelfAdjoint_complexPotentialMulL2 {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω)) :
    IsSelfAdjoint (complexPotentialMulL2 μ Ω q hq) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_complexPotentialMulL2 μ Ω hq)

/-- Zero potential induces the zero multiplication operator on `L²(Ω; ℂ)`. -/
@[simp]
theorem complexPotentialMulL2_zero :
    complexPotentialMulL2 μ Ω (0 : E → ℝ) MemLp.zero = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [complexPotentialMulL2_apply_ae μ Ω (MemLp.zero : MemLp (0 : E → ℝ) ∞ _) f,
    Lp.coeFn_zero ℂ 2 (μ.restrict Ω)] with x hx hz
  rw [zero_apply, hx, hz]
  change ((0 : ℝ) : ℂ) * f x = 0
  simp

/-- Potential multiplication is linear with respect to subtracting bounded potentials. -/
theorem complexPotentialMulL2_sub {q₁ q₂ : E → ℝ}
    (hq₁ : MemLp q₁ ∞ (μ.restrict Ω)) (hq₂ : MemLp q₂ ∞ (μ.restrict Ω)) :
    complexPotentialMulL2 μ Ω (q₁ - q₂) (hq₁.sub hq₂) =
      complexPotentialMulL2 μ Ω q₁ hq₁ - complexPotentialMulL2 μ Ω q₂ hq₂ := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [complexPotentialMulL2_apply_ae μ Ω (hq₁.sub hq₂) f,
    Lp.coeFn_sub (complexPotentialMulL2 μ Ω q₁ hq₁ f) (complexPotentialMulL2 μ Ω q₂ hq₂ f),
    complexPotentialMulL2_apply_ae μ Ω hq₁ f,
    complexPotentialMulL2_apply_ae μ Ω hq₂ f] with x h1 h2 h3 h4
  rw [sub_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, Complex.ofReal_sub]; ring

/-- Essential lower-bound transfer: if `q₀ ≤ q` a.e. on `Ω`, then `q₀ ‖f‖² ≤ Re ⟪f, M_q f⟫`. -/
theorem mul_norm_sq_le_re_inner_complexPotentialMulL2 {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω))
    {q₀ : ℝ} (hq₀ : ∀ᵐ x ∂μ.restrict Ω, q₀ ≤ q x) (f : Lp ℂ 2 (μ.restrict Ω)) :
    q₀ * ‖f‖ ^ 2 ≤ (⟪f, complexPotentialMulL2 μ Ω q hq f⟫_ℂ).re := by
  have hpt : ∀ x, complexPotentialMulL2 μ Ω q hq f x = (q x : ℂ) * f x →
      (⟪f x, complexPotentialMulL2 μ Ω q hq f x⟫_ℂ).re = q x * ‖f x‖ ^ 2 := fun x hx ↦ by
    rw [RCLike.inner_apply, hx]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hint1 : Integrable (fun x ↦ q₀ * ‖f x‖ ^ 2) (μ.restrict Ω) :=
    (Lp.memLp f).norm.integrable_sq.const_mul q₀
  have hint2 : Integrable (fun x ↦ q x * ‖f x‖ ^ 2) (μ.restrict Ω) := by
    have h := (L2.integrable_inner (𝕜 := ℂ) f (complexPotentialMulL2 μ Ω q hq f)).re
    refine h.congr ?_
    filter_upwards [complexPotentialMulL2_apply_ae μ Ω hq f] with x hx
    simpa [RCLike.re_to_complex] using hpt x hx
  have heq : (⟪f, complexPotentialMulL2 μ Ω q hq f⟫_ℂ).re =
      ∫ x in (Ω : Set E), q x * ‖f x‖ ^ 2 ∂μ := by
    have hir : (∫ x in (Ω : Set E), ⟪f x, complexPotentialMulL2 μ Ω q hq f x⟫_ℂ ∂μ).re =
        ∫ x in (Ω : Set E), (⟪f x, complexPotentialMulL2 μ Ω q hq f x⟫_ℂ).re ∂μ := by
      simpa [RCLike.re_to_complex] using
        (integral_re (L2.integrable_inner (𝕜 := ℂ) f (complexPotentialMulL2 μ Ω q hq f))).symm
    rw [L2.inner_def, hir]
    refine integral_congr_ae ?_
    filter_upwards [complexPotentialMulL2_apply_ae μ Ω hq f] with x hx
    exact hpt x hx
  rw [heq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_mono_ae hint1 hint2 (hq₀.mono fun x hx ↦ ?_)
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end PotentialMul

section PotentialAndForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- The sesquilinear Neumann Schrödinger form
`⟪∇u, ∇v⟫_{L²} + ⟪u, q v⟫_{L²}` on `ComplexW12 μ Ω`, conjugate-linear in `u` and linear in `v`.
-/
@[expose] def neumannSchrodingerForm (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    ComplexW12 μ Ω →L⋆[ℂ] ComplexW12 μ Ω →L[ℂ] ℂ :=
  ComplexW12.complexGradientForm μ Ω +
    (innerSL ℂ (E := Lp ℂ 2 (μ.restrict Ω))).bilinearComp ComplexW12.toLp
      ((complexPotentialMulL2 μ Ω q hq).comp ComplexW12.toLp)

/-- Definitional expansion of `neumannSchrodingerForm`. -/
theorem neumannSchrodingerForm_def (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    neumannSchrodingerForm μ Ω q hq =
      ComplexW12.complexGradientForm μ Ω +
        (innerSL ℂ (E := Lp ℂ 2 (μ.restrict Ω))).bilinearComp ComplexW12.toLp
          ((complexPotentialMulL2 μ Ω q hq).comp ComplexW12.toLp) := rfl

@[simp, grind =]
theorem neumannSchrodingerForm_apply (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u v : ComplexW12 μ Ω) :
    neumannSchrodingerForm μ Ω q hq u v =
      ComplexW12.complexGradientForm μ Ω u v +
        ⟪ComplexW12.toLp u, complexPotentialMulL2 μ Ω q hq (ComplexW12.toLp v)⟫_ℂ := by
  simp only [neumannSchrodingerForm_def, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Hermiticity of `neumannSchrodingerForm`. -/
theorem neumannSchrodingerForm_herm (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u v : ComplexW12 μ Ω) :
    conj (neumannSchrodingerForm μ Ω q hq u v) = neumannSchrodingerForm μ Ω q hq v u := by
  simp only [neumannSchrodingerForm_apply, map_add, ComplexW12.complexGradientForm_herm,
    inner_conj_symm]
  congr 1
  simpa using (isSymmetric_complexPotentialMulL2 μ Ω hq (ComplexW12.toLp v) (ComplexW12.toLp u))

end PotentialAndForm

section NeumannOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- The self-adjoint Neumann Laplacian `-Δ_N` on `L²(Ω; ℂ)`, constructed as the Kato form
operator of `complexGradientForm`. -/
def neumannLaplacian : Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  MagneticSchrodinger.formOperator ComplexW12.toLp (ComplexW12.complexGradientForm μ Ω)
    ComplexW12.toLp_injective ComplexW12.denseRange_toLp

/-- Self-adjointness of the complex Neumann Laplacian `neumannLaplacian`. -/
theorem isSelfAdjoint_neumannLaplacian : IsSelfAdjoint (neumannLaplacian μ Ω) :=
  MagneticSchrodinger.isSelfAdjoint_formOperator ComplexW12.toLp_injective
    ComplexW12.denseRange_toLp (ComplexW12.complexGradientForm_herm μ Ω)
    (ComplexW12.complexGradientForm_nonneg μ Ω)
    ⟨1, one_pos, ComplexW12.complexGradientForm_shift μ Ω⟩

/-- Nonnegativity of `neumannLaplacian`. -/
theorem neumannLaplacian_nonneg : (neumannLaplacian μ Ω).IsNonnegative :=
  MagneticSchrodinger.formOperator_nonneg ComplexW12.toLp_injective ComplexW12.denseRange_toLp
    (ComplexW12.complexGradientForm_nonneg μ Ω)

/-- The self-adjoint complex Neumann Schrödinger operator `A_q = -Δ_N + M_q` on `L²(Ω; ℂ)`
for a bounded measurable real-valued potential `q ∈ L^∞(Ω; ℝ)`. -/
@[expose] def neumannSchrodingerOp (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  neumannLaplacian μ Ω +
    ((complexPotentialMulL2 μ Ω q hq :
      Lp ℂ 2 (μ.restrict Ω) →ₗ[ℂ] Lp ℂ 2 (μ.restrict Ω)).toPMap ⊤)

/-- Definitional expansion of `neumannSchrodingerOp`. -/
theorem neumannSchrodingerOp_def (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    neumannSchrodingerOp μ Ω q hq =
      neumannLaplacian μ Ω +
        ((complexPotentialMulL2 μ Ω q hq :
          Lp ℂ 2 (μ.restrict Ω) →ₗ[ℂ] Lp ℂ 2 (μ.restrict Ω)).toPMap ⊤) := rfl

/-- Domain of `neumannSchrodingerOp` equals the domain of `neumannLaplacian`. -/
@[simp]
theorem neumannSchrodingerOp_domain (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    (neumannSchrodingerOp μ Ω q hq).domain = (neumannLaplacian μ Ω).domain := by
  rw [neumannSchrodingerOp_def, LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq]

/-- Application of `neumannSchrodingerOp` via `neumannLaplacian` and `complexPotentialMulL2`. -/
theorem neumannSchrodingerOp_apply_eq (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u : (neumannSchrodingerOp μ Ω q hq).domain) :
    neumannSchrodingerOp μ Ω q hq u =
      neumannLaplacian μ Ω ⟨(u : Lp ℂ 2 (μ.restrict Ω)),
          (Submodule.mem_inf.mp u.2).1⟩ +
        complexPotentialMulL2 μ Ω q hq (u : Lp ℂ 2 (μ.restrict Ω)) := rfl

/-- Zero potential recovers `neumannLaplacian` from `neumannSchrodingerOp`. -/
@[simp]
theorem neumannSchrodingerOp_zero :
    neumannSchrodingerOp μ Ω (0 : E → ℝ) MemLp.zero = neumannLaplacian μ Ω := by
  refine LinearPMap.ext (neumannSchrodingerOp_domain μ Ω (0 : E → ℝ) MemLp.zero)
    fun x hx hx' ↦ ?_
  rw [neumannSchrodingerOp_apply_eq]
  change neumannLaplacian μ Ω ⟨x, (Submodule.mem_inf.mp hx).1⟩ +
      complexPotentialMulL2 μ Ω (0 : E → ℝ) MemLp.zero x =
    neumannLaplacian μ Ω ⟨x, hx'⟩
  simp only [complexPotentialMulL2_zero, zero_apply, add_zero]

/-- Kato–Rellich self-adjointness of `neumannSchrodingerOp` for any `q ∈ L^∞(Ω; ℝ)`. -/
theorem isSelfAdjoint_neumannSchrodingerOp (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    IsSelfAdjoint (neumannSchrodingerOp μ Ω q hq) := by
  let M := complexPotentialMulL2 μ Ω q hq
  have hM_sym : ((M : Lp ℂ 2 (μ.restrict Ω) →ₗ[ℂ] Lp ℂ 2 (μ.restrict Ω)).toPMap ⊤).IsFormalAdjoint
      ((M : Lp ℂ 2 (μ.restrict Ω) →ₗ[ℂ] Lp ℂ 2 (μ.restrict Ω)).toPMap ⊤) := fun u v ↦
    isSymmetric_complexPotentialMulL2 μ Ω hq (u : Lp ℂ 2 (μ.restrict Ω))
      (v : Lp ℂ 2 (μ.restrict Ω))
  exact (isSelfAdjoint_neumannLaplacian μ Ω).add_of_isRelativelyBounded hM_sym
    (M.isRelativelyBounded_toPMap le_top) zero_lt_one

/-- Lower bound `A_q ≥ q₀ I` whenever `q₀ ≤ q` a.e. on `Ω`. -/
theorem neumannSchrodingerOp_hasLowerBound_of_ae {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω))
    {q₀ : ℝ} (hq₀ : ∀ᵐ x ∂μ.restrict Ω, q₀ ≤ q x) :
    (neumannSchrodingerOp μ Ω q hq).HasLowerBound q₀ := fun u ↦ by
  have hu0 : (u : Lp ℂ 2 (μ.restrict Ω)) ∈ (neumannLaplacian μ Ω).domain :=
    (Submodule.mem_inf.mp u.2).1
  rw [neumannSchrodingerOp_apply_eq, inner_add_right, map_add]
  have hA0 : 0 ≤ (⟪(u : Lp ℂ 2 (μ.restrict Ω)),
      neumannLaplacian μ Ω ⟨(u : Lp ℂ 2 (μ.restrict Ω)), hu0⟩⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using
      (neumannLaplacian_nonneg μ Ω).re_inner_nonneg ⟨(u : Lp ℂ 2 (μ.restrict Ω)), hu0⟩
  have hM := mul_norm_sq_le_re_inner_complexPotentialMulL2 μ Ω hq hq₀ (u : Lp ℂ 2 (μ.restrict Ω))
  simp only [RCLike.re_to_complex]
  linarith

/-- Automatic lower bound `A_q ≥ -‖q‖_{L^∞} I` for every `q ∈ L^∞(Ω; ℝ)`. -/
theorem neumannSchrodingerOp_hasLowerBound (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) :
    (neumannSchrodingerOp μ Ω q hq).HasLowerBound (-(eLpNorm q ∞ (μ.restrict Ω)).toReal) := by
  refine neumannSchrodingerOp_hasLowerBound_of_ae μ Ω hq ?_
  have hfin : eLpNorm q ∞ (μ.restrict Ω) ≠ ∞ := hq.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := q) (μ := μ.restrict Ω)] with x hx
  have hle : ‖q x‖ ≤ (eLpNorm q ∞ (μ.restrict Ω)).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      ofReal_norm, eLpNorm_exponent_top hq.aestronglyMeasurable]
    exact hx
  linarith [(neg_abs_le (q x)), Real.norm_eq_abs (q x)]

/-- Domain difference formula `(A_{q₁} - A_{q₂}) u = M_{q₁ - q₂} u` on the common operator
domain. -/
theorem neumannSchrodingerOp_sub_apply {q₁ q₂ : E → ℝ}
    (hq₁ : MemLp q₁ ∞ (μ.restrict Ω)) (hq₂ : MemLp q₂ ∞ (μ.restrict Ω))
    (u₁ : (neumannSchrodingerOp μ Ω q₁ hq₁).domain)
    (u₂ : (neumannSchrodingerOp μ Ω q₂ hq₂).domain)
    (hu : (u₁ : Lp ℂ 2 (μ.restrict Ω)) = (u₂ : Lp ℂ 2 (μ.restrict Ω))) :
    neumannSchrodingerOp μ Ω q₁ hq₁ u₁ - neumannSchrodingerOp μ Ω q₂ hq₂ u₂ =
      complexPotentialMulL2 μ Ω (q₁ - q₂) (hq₁.sub hq₂) (u₁ : Lp ℂ 2 (μ.restrict Ω)) := by
  have hlap :
      neumannLaplacian μ Ω ⟨(u₁ : Lp ℂ 2 (μ.restrict Ω)), (Submodule.mem_inf.mp u₁.2).1⟩ =
        neumannLaplacian μ Ω ⟨(u₂ : Lp ℂ 2 (μ.restrict Ω)), (Submodule.mem_inf.mp u₂.2).1⟩ := by
    congr 1; exact Subtype.ext hu
  rw [neumannSchrodingerOp_apply_eq, neumannSchrodingerOp_apply_eq, hlap,
    add_sub_add_left_eq_sub, complexPotentialMulL2_sub, sub_apply, ← hu]

/-- Variational characterization of the domain of `neumannSchrodingerOp`. -/
theorem mem_neumannSchrodingerOp_domain_iff (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u : Lp ℂ 2 (μ.restrict Ω)) :
    u ∈ (neumannSchrodingerOp μ Ω q hq).domain ↔
      ∃ x : ComplexW12 μ Ω, ComplexW12.toLp x = u ∧
        ∃ f : Lp ℂ 2 (μ.restrict Ω),
          ∀ v : ComplexW12 μ Ω, neumannSchrodingerForm μ Ω q hq v x = ⟪ComplexW12.toLp v, f⟫_ℂ := by
  rw [neumannSchrodingerOp_domain, neumannLaplacian,
    MagneticSchrodinger.mem_formOperator_domain_iff]
  constructor
  · rintro ⟨x, rfl, f₀, hf₀⟩
    refine ⟨x, rfl, f₀ + complexPotentialMulL2 μ Ω q hq (ComplexW12.toLp x), fun v ↦ ?_⟩
    rw [neumannSchrodingerForm_apply, hf₀ v, inner_add_right]
  · rintro ⟨x, rfl, f, hf⟩
    refine ⟨x, rfl, f - complexPotentialMulL2 μ Ω q hq (ComplexW12.toLp x), fun v ↦ ?_⟩
    have h := hf v
    rw [neumannSchrodingerForm_apply] at h
    rw [inner_sub_right]; exact eq_sub_of_add_eq h

/-- Weak variational pairing identity for `neumannSchrodingerOp`: if `toLp x = u`, then
`⟪toLp v, A_q u⟫ = neumannSchrodingerForm q hq v x` for all `v : ComplexW12 μ Ω`. -/
theorem inner_neumannSchrodingerOp_apply (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u : (neumannSchrodingerOp μ Ω q hq).domain) {x : ComplexW12 μ Ω}
    (hx : ComplexW12.toLp x = (u : Lp ℂ 2 (μ.restrict Ω))) (v : ComplexW12 μ Ω) :
    ⟪ComplexW12.toLp v, neumannSchrodingerOp μ Ω q hq u⟫_ℂ =
      neumannSchrodingerForm μ Ω q hq v x := by
  rw [neumannSchrodingerOp_apply_eq, inner_add_right, neumannSchrodingerForm_apply, hx]
  congr 1
  exact MagneticSchrodinger.inner_formOperator_apply ComplexW12.toLp_injective
    ComplexW12.denseRange_toLp ⟨(u : Lp ℂ 2 (μ.restrict Ω)), (Submodule.mem_inf.mp u.2).1⟩
    hx v

/-- Every nonreal shift `-λ` (`λ.im ≠ 0`) lies in the resolvent set of `neumannSchrodingerOp`. -/
theorem neg_mem_resolventSet_of_im_ne_zero (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (him : lam.im ≠ 0) :
    -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet :=
  (isSelfAdjoint_neumannSchrodingerOp μ Ω q hq).mem_resolventSet_of_im_ne_zero (by simpa using him)

/-- Every parameter `λ` with `-q₀ < λ.re` places `-λ` in the resolvent set of `A_q`, whenever
`A_q` has lower bound `q₀`. -/
theorem neg_mem_resolventSet_of_hasLowerBound {q : E → ℝ} (hq : MemLp q ∞ (μ.restrict Ω))
    {q₀ : ℝ} (hq₀ : (neumannSchrodingerOp μ Ω q hq).HasLowerBound q₀) {lam : ℂ}
    (hlam : -q₀ < lam.re) :
    -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet := by
  have hS := isSelfAdjoint_neumannSchrodingerOp μ Ω q hq
  refine hS.mem_resolventSet_of_norm_le (c := lam.re + q₀) (by linarith) fun x ↦ ?_
  have hre_sq : (lam.re + q₀) * ‖(x : Lp ℂ 2 (μ.restrict Ω))‖ ≤
      ‖((-lam.re : ℝ) : ℂ) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ := by
    have hmul := hq₀.mul_norm_le_norm_sub_smul (-lam.re) x
    rw [norm_sub_rev] at hmul
    simpa [sub_neg_eq_add, add_comm] using hmul
  have hshift := hS.isFormalAdjoint.norm_smul_sub_sq (-lam) x
  have hsub :
      ‖((-lam.re : ℝ) : ℂ) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ ≤
        ‖(-lam) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change _ ≤ ‖(-lam) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ ^ 2
    rw [hshift]
    have hre : (RCLike.re (-lam) : ℝ) = -lam.re := rfl
    rw [hre]
    have him : 0 ≤ RCLike.im (-lam) ^ 2 * ‖(x : Lp ℂ 2 (μ.restrict Ω))‖ ^ 2 := by positivity
    exact le_add_of_nonneg_left him
  exact hre_sq.trans hsub

end NeumannOperator

end TauCeti.PDE
