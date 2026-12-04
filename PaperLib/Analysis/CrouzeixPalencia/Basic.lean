module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Double-Layer Kernels, Smooth Convex Boundaries, and Riesz--Dunford Calculus

This module develops the foundational objects for the Crouzeix--Palencia spectral-set theorem:
uniform norms `Complex.uniformNormOn`, inward tangent half-planes `Complex.tangentHalfPlane`, the
scalar double-layer kernel `Complex.doubleLayerKernel`, bounded domains with smooth convex boundary
`Complex.SmoothConvexBoundary` (including interior mass `= 2` and the unit-disk instance), the
Riesz--Dunford holomorphic functional calculus `ContinuousLinearMap.evalOnOpen`, and the operator,
domain, and universal Crouzeix constants.

## Main declarations

- `Complex.uniformNormOn`, `Complex.uniformNormOn_closure_eq_frontier`.
- `Complex.tangentHalfPlane`, `Complex.doubleLayerKernel`, `Complex.SmoothConvexBoundary`,
  `Complex.SmoothConvexBoundary.mem_iff_forall_mem_tangentHalfPlane`,
  `Complex.SmoothConvexBoundary.integral_doubleLayerKernel_eq_two`,
  `Complex.SmoothConvexBoundary.cauchyTransform`, `Complex.SmoothConvexBoundary.ball`.
- `ContinuousLinearMap.evalOnOpen`, `ContinuousLinearMap.operatorCrouzeixConst`,
  `Complex.domainCrouzeixConst`, `Complex.universalCrouzeixConst`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Complex

section SupNorm

/-- Supremum norm $\sup_{z \in S} \|f(z)\|$ of a normed-space-valued function on `S : Set ℂ`. -/
noncomputable def uniformNormOn {E : Type*} [SeminormedAddCommGroup E] (f : ℂ → E)
    (S : Set ℂ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' S)

/-- Definitional expansion of `Complex.uniformNormOn`. -/
theorem uniformNormOn_def {E : Type*} [SeminormedAddCommGroup E] (f : ℂ → E) (S : Set ℂ) :
    uniformNormOn f S = sSup ((fun z ↦ ‖f z‖) '' S) := rfl

/-- Nonnegativity of `uniformNormOn f S`. -/
theorem uniformNormOn_nonneg {E : Type*} [SeminormedAddCommGroup E] (f : ℂ → E) (S : Set ℂ) :
    0 ≤ uniformNormOn f S :=
  Real.sSup_nonneg fun _ ⟨z, _, h⟩ ↦ h ▸ norm_nonneg (f z)

@[simp, grind =]
theorem uniformNormOn_empty {E : Type*} [SeminormedAddCommGroup E] (f : ℂ → E) :
    uniformNormOn f ∅ = 0 := by
  simp [uniformNormOn_def]

/-- Pointwise norm bound `‖f z‖ ≤ uniformNormOn f S` under `BddAbove`. -/
theorem norm_le_uniformNormOn_of_bddAbove {E : Type*} [SeminormedAddCommGroup E] {f : ℂ → E}
    {S : Set ℂ} (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' S)) {z : ℂ} (hz : z ∈ S) :
    ‖f z‖ ≤ uniformNormOn f S :=
  le_csSup hbdd (Set.mem_image_of_mem (fun w ↦ ‖f w‖) hz)

private theorem bddAbove_norm_image_of_isCompact {E : Type*} [SeminormedAddCommGroup E] {f : ℂ → E}
    {S : Set ℂ} (hS : IsCompact S) (hf : ContinuousOn f S) :
    BddAbove ((fun z ↦ ‖f z‖) '' S) :=
  (hS.image_of_continuousOn hf.norm).bddAbove

/-- Pointwise norm bound `‖f z‖ ≤ uniformNormOn f S` for continuous `f` on compact `S`. -/
theorem norm_le_uniformNormOn_of_isCompact {E : Type*} [SeminormedAddCommGroup E] {f : ℂ → E}
    {S : Set ℂ} (hS : IsCompact S) (hf : ContinuousOn f S) {z : ℂ} (hz : z ∈ S) :
    ‖f z‖ ≤ uniformNormOn f S :=
  norm_le_uniformNormOn_of_bddAbove (bddAbove_norm_image_of_isCompact hS hf) hz

/-- Upper bound criterion for `uniformNormOn f S` from a uniform pointwise bound. -/
theorem uniformNormOn_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E] {f : ℂ → E}
    {S : Set ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ S, ‖f z‖ ≤ M) :
    uniformNormOn f S ≤ M := by
  rw [uniformNormOn_def]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hM
  · exact csSup_le (hne.image _) fun _ ⟨z, hz, heq⟩ ↦ heq ▸ h z hz

/-- Monotonicity of `uniformNormOn` with respect to set inclusion. -/
theorem uniformNormOn_mono {E : Type*} [SeminormedAddCommGroup E] {f : ℂ → E} {S T : Set ℂ}
    (hST : S ⊆ T) (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' T)) :
    uniformNormOn f S ≤ uniformNormOn f T := by
  refine uniformNormOn_le_of_forall_le (uniformNormOn_nonneg f T) fun z hz ↦ ?_
  exact norm_le_uniformNormOn_of_bddAbove hbdd (hST hz)

/-- Supremum norm of a constant function on a nonempty set. -/
theorem uniformNormOn_const {E : Type*} [SeminormedAddCommGroup E] (c : E) {S : Set ℂ}
    (hS : S.Nonempty) :
    uniformNormOn (fun _ ↦ c) S = ‖c‖ := by
  apply le_antisymm
  · exact uniformNormOn_le_of_forall_le (norm_nonneg c) fun _ _ ↦ le_rfl
  · obtain ⟨z, hz⟩ := hS
    exact norm_le_uniformNormOn_of_bddAbove ⟨‖c‖, fun _ ⟨_, _, h⟩ ↦ h.symm.le⟩ hz

/-- Maximum modulus identity on bounded domains: for `DiffContOnCl ℂ f Ω`, the supremum norm on
`closure Ω` equals the supremum norm on `frontier Ω`. -/
theorem uniformNormOn_closure_eq_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hbdd : Bornology.IsBounded Ω) (hf : DiffContOnCl ℂ f Ω) :
    uniformNormOn f (closure Ω) = uniformNormOn f (frontier Ω) := by
  have hK_cl : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hK_fr : IsCompact (frontier Ω) :=
    hK_cl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply le_antisymm
  · refine uniformNormOn_le_of_forall_le (uniformNormOn_nonneg f (frontier Ω)) fun z hz ↦ ?_
    refine norm_le_of_forall_mem_frontier_norm_le hbdd hf (fun w hw ↦ ?_) hz
    exact norm_le_uniformNormOn_of_isCompact hK_fr (hf.continuousOn.mono frontier_subset_closure) hw
  · exact uniformNormOn_mono frontier_subset_closure
      (bddAbove_norm_image_of_isCompact hK_cl hf.continuousOn)

end SupNorm

section DoubleLayerKernel

/-- Open tangent half-plane $\Pi_\sigma = \{z \in \mathbb{C} :
\mathrm{Re}(\nu(\overline{\sigma} - \overline{z})) > 0\}$ at `σ` with normal `ν`. -/
def tangentHalfPlane (σ ν : ℂ) : Set ℂ :=
  {z : ℂ | 0 < (ν * star (σ - z)).re}

/-- Definitional expansion of `Complex.tangentHalfPlane`. -/
theorem tangentHalfPlane_def (σ ν : ℂ) :
    tangentHalfPlane σ ν = {z : ℂ | 0 < (ν * star (σ - z)).re} := rfl

@[simp, grind =]
theorem mem_tangentHalfPlane_iff {σ ν z : ℂ} :
    z ∈ tangentHalfPlane σ ν ↔ 0 < (ν * star (σ - z)).re := Iff.rfl

/-- A boundary point `σ` never belongs to its own open tangent half-plane `tangentHalfPlane σ ν`. -/
theorem self_notMem_tangentHalfPlane (σ ν : ℂ) : σ ∉ tangentHalfPlane σ ν := by
  simp [tangentHalfPlane_def]

/-- The open tangent half-plane `tangentHalfPlane σ ν` is convex. -/
theorem convex_tangentHalfPlane (σ ν : ℂ) : Convex ℝ (tangentHalfPlane σ ν) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_tangentHalfPlane_iff] at hz₁ hz₂ ⊢
  have hlin : star (σ - (a • z₁ + b • z₂)) = a • star (σ - z₁) + b • star (σ - z₂) := by
    calc star (σ - (a • z₁ + b • z₂))
        = star ((a : ℂ) * (σ - z₁) + (b : ℂ) * (σ - z₂)) := by
          congr 1
          have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          simp only [Complex.real_smul]
          linear_combination σ * habc.symm
      _ = a • star (σ - z₁) + b • star (σ - z₂) := by
          simp [Complex.real_smul]
  rw [hlin, mul_add, add_re]
  have h1 : (ν * (a • star (σ - z₁))).re = a * (ν * star (σ - z₁)).re := by
    simp [Complex.real_smul]; ring
  have h2 : (ν * (b • star (σ - z₂))).re = b * (ν * star (σ - z₂)).re := by
    simp [Complex.real_smul]; ring
  rw [h1, h2]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; linarith
  · have hb_nonneg : 0 ≤ b * (ν * star (σ - z₂)).re := mul_nonneg hb hz₂.le
    linarith [mul_pos ha_pos hz₁]

/-- Real double-layer potential kernel
$\mu(\sigma, z) = \frac{1}{\pi} \frac{\mathrm{Re}(\nu(\overline{\sigma} - \overline{z}))}
{|\sigma - z|^2}$. -/
noncomputable def doubleLayerKernel (σ ν z : ℂ) : ℝ :=
  (1 / Real.pi) * ((ν * star (σ - z)).re / ‖σ - z‖ ^ 2)

/-- Definitional expansion of `Complex.doubleLayerKernel`. -/
theorem doubleLayerKernel_def (σ ν z : ℂ) :
    doubleLayerKernel σ ν z = (1 / Real.pi) * ((ν * star (σ - z)).re / ‖σ - z‖ ^ 2) := rfl

@[simp, grind =]
theorem doubleLayerKernel_self (σ ν : ℂ) : doubleLayerKernel σ ν σ = 0 := by
  simp [doubleLayerKernel_def]

private lemma ofReal_norm_sq_eq_mul_star (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
  calc (‖w‖ : ℂ) ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = (normSq w : ℂ) := by rw [normSq_eq_norm_sq]
    _ = w * star w := by rw [normSq_eq_conj_mul_self, mul_comm, star_def]

/-- Complex rational identity $\mu(\sigma, z) = \frac{1}{2\pi}\bigl(\frac{\nu}{\sigma - z} +
\frac{\overline{\nu}}{\overline{\sigma} - \overline{z}}\bigr)$. -/
theorem coe_doubleLayerKernel (σ ν z : ℂ) :
    (doubleLayerKernel σ ν z : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * (ν / (σ - z) + star ν / (star σ - star z)) := by
  by_cases h : σ = z
  · subst h; simp
  · have hsub : σ - z ≠ 0 := sub_ne_zero.mpr h
    have hnorm : (‖σ - z‖ : ℂ) ^ 2 = (σ - z) * star (σ - z) := ofReal_norm_sq_eq_mul_star (σ - z)
    have hdiv1 : ν / (σ - z) = (ν * star (σ - z)) / ((‖σ - z‖ : ℂ) ^ 2) := by
      rw [hnorm, mul_div_mul_right _ _ (star_ne_zero.mpr hsub)]
    have hdiv2 : star ν / (star σ - star z) = star (ν * star (σ - z)) / ((‖σ - z‖ : ℂ) ^ 2) := by
      calc star ν / (star σ - star z)
          = star ν / star (σ - z) := by rw [star_sub]
        _ = (star ν * (σ - z)) / (star (σ - z) * (σ - z)) := (mul_div_mul_right _ _ hsub).symm
        _ = star (ν * star (σ - z)) / ((‖σ - z‖ : ℂ) ^ 2) := by
            rw [hnorm, mul_comm (σ - z) (star (σ - z)), star_mul, star_star,
              mul_comm (star ν) (σ - z)]
    rw [hdiv1, hdiv2, ← add_div]
    have hadd : ν * star (σ - z) + star (ν * star (σ - z)) =
        2 * ((ν * star (σ - z)).re : ℂ) := by
      rw [star_def, add_conj]; push_cast; ring
    rw [hadd, doubleLayerKernel_def]
    push_cast
    ring

/-- Off the boundary point `σ`, the tangent half-plane `tangentHalfPlane σ ν` coincides with
`{z ≠ σ | 0 < doubleLayerKernel σ ν z}`. -/
theorem tangentHalfPlane_eq_setOf_doubleLayerKernel_pos (σ ν : ℂ) :
    tangentHalfPlane σ ν = {z : ℂ | z ≠ σ ∧ 0 < doubleLayerKernel σ ν z} := by
  ext z
  rw [mem_tangentHalfPlane_iff, Set.mem_ofPred, doubleLayerKernel_def]
  constructor
  · intro hz
    have hne : z ≠ σ := by rintro rfl; simp at hz
    have hnorm : 0 < ‖σ - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    exact ⟨hne, mul_pos (one_div_pos.mpr Real.pi_pos) (div_pos hz hnorm)⟩
  · rintro ⟨hne, hpos⟩
    have hnorm : 0 < ‖σ - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    have hdiv : 0 < (ν * star (σ - z)).re / ‖σ - z‖ ^ 2 :=
      pos_of_mul_pos_right hpos (one_div_nonneg.mpr Real.pi_pos.le)
    exact (div_pos_iff_of_pos_right hnorm).mp hdiv

/-- Imaginary-part identity linking the Cauchy kernel $\frac{i \nu}{\sigma - z}$ to
$\pi \mu(\sigma, z)$. -/
theorem im_I_mul_div_sub_eq_pi_mul_doubleLayerKernel {σ ν z : ℂ} :
    ((Complex.I * ν) / (σ - z)).im = Real.pi * doubleLayerKernel σ ν z := by
  by_cases h : σ = z
  · subst h; simp
  · have hsub : σ - z ≠ 0 := sub_ne_zero.mpr h
    have hnorm : ((‖σ - z‖ ^ 2 : ℝ) : ℂ) = (σ - z) * star (σ - z) := by
      simpa using ofReal_norm_sq_eq_mul_star (σ - z)
    have hdiv : (Complex.I * ν) / (σ - z) =
        (Complex.I * (ν * star (σ - z))) / ((‖σ - z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm, ← mul_assoc, mul_div_mul_right _ _ (star_ne_zero.mpr hsub)]
    rw [hdiv, div_ofReal_im, Complex.I_mul_im, doubleLayerKernel_def]
    field_simp [Real.pi_ne_zero]

/-- Real-part identity $\mathrm{Re}\bigl(\frac{1}{2\pi i} \frac{i \nu}{\sigma - z}\bigr) =
\frac{1}{2} \mu(\sigma, z)$. -/
theorem re_two_pi_I_inv_mul_I_mul_div_sub (σ ν z : ℂ) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Complex.I * ν) / (σ - z))).re =
      (1 / 2 : ℝ) * doubleLayerKernel σ ν z := by
  have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Complex.I * ν) / (σ - z)) =
      -(Complex.I * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Complex.I * ν) / (σ - z)))) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  rw [h1, neg_re, Complex.I_mul_re, neg_neg, mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, im_I_mul_div_sub_eq_pi_mul_doubleLayerKernel]
  field_simp [Real.pi_ne_zero]

/-- Local continuous branch of $\arg(\sigma(t) - z)$ satisfying
$\mu(\sigma(s), z) = \frac{1}{\pi} \frac{d}{ds}\arg(\sigma(s) - z)$. -/
theorem exists_localArg_hasDerivAt_doubleLayerKernel {σ : ℝ → ℂ} {s : ℝ} {z : ℂ}
    (hσ : DifferentiableAt ℝ σ s) (hne : σ s ≠ z) :
    ∃ θ : ℝ → ℝ,
      (∀ᶠ t in 𝓝 s, Complex.exp ((θ t : ℂ) * Complex.I) = (σ t - z) / ‖σ t - z‖) ∧
      HasDerivAt θ (Real.pi * doubleLayerKernel (σ s) (deriv σ s / Complex.I) z) s := by
  let w₀ : ℂ := σ s - z
  have hw₀ : w₀ ≠ 0 := sub_ne_zero.mpr hne
  let θ : ℝ → ℝ := fun t ↦ w₀.arg + ((σ t - z) * star w₀).arg
  have hpos : (0 : ℝ) < ((σ s - z) * star w₀).re := by
    change 0 < (w₀ * star w₀).re
    rw [star_def, mul_conj, ofReal_re]
    exact normSq_pos.mpr hw₀
  have hslit_s : (σ s - z) * star w₀ ∈ Complex.slitPlane := Or.inl hpos
  refine ⟨θ, ?_, ?_⟩
  · have hcont : ContinuousAt (fun t ↦ (σ t - z) * star w₀) s :=
      (hσ.continuousAt.sub continuousAt_const).mul continuousAt_const
    filter_upwards [hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hslit_s)] with t ht
    have hzt : σ t - z ≠ 0 := fun hz0 ↦ by simp [hz0] at ht
    have hexp1 : (‖w₀‖ : ℂ) * Complex.exp ((w₀.arg : ℂ) * Complex.I) = w₀ :=
      Complex.norm_mul_exp_arg_mul_I w₀
    have hexp2 : (‖(σ t - z) * star w₀‖ : ℂ) *
        Complex.exp ((((σ t - z) * star w₀).arg : ℂ) * Complex.I) = (σ t - z) * star w₀ :=
      Complex.norm_mul_exp_arg_mul_I _
    dsimp only [θ]
    push_cast
    rw [add_mul, Complex.exp_add]
    have hnorm_w₀ : (‖w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀)
    have hnorm_t : (‖σ t - z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzt)
    have hprod : w₀ * star w₀ = (‖w₀‖ : ℂ) ^ 2 := (ofReal_norm_sq_eq_mul_star w₀).symm
    have e1 : Complex.exp ((w₀.arg : ℂ) * Complex.I) = w₀ / ‖w₀‖ :=
      (eq_div_iff hnorm_w₀).mpr (by rw [mul_comm]; exact hexp1)
    have e2 : Complex.exp ((((σ t - z) * star w₀).arg : ℂ) * Complex.I) =
        ((σ t - z) * star w₀) / ((‖σ t - z‖ : ℂ) * ‖w₀‖) := by
      refine (eq_div_iff (mul_ne_zero hnorm_t hnorm_w₀)).mpr ?_
      have hstar_norm : (‖(σ t - z) * star w₀‖ : ℂ) = (‖σ t - z‖ : ℂ) * ‖w₀‖ := by
        rw [norm_mul, norm_star, Complex.ofReal_mul]
      rw [mul_comm, ← hstar_norm]
      exact hexp2
    calc Complex.exp ((w₀.arg : ℂ) * Complex.I) *
          Complex.exp ((((σ t - z) * star w₀).arg : ℂ) * Complex.I)
        = (w₀ / ‖w₀‖) * (((σ t - z) * star w₀) / ((‖σ t - z‖ : ℂ) * ‖w₀‖)) := by rw [e1, e2]
      _ = ((σ t - z) * (w₀ * star w₀)) / ((‖σ t - z‖ : ℂ) * (‖w₀‖ : ℂ) ^ 2) := by ring
      _ = (σ t - z) / ‖σ t - z‖ := by
          rw [hprod, mul_div_mul_right _ _ (pow_ne_zero 2 hnorm_w₀)]
  · have hd_sub : HasDerivAt (fun t ↦ (σ t - z) * star w₀) (deriv σ s * star w₀) s :=
      (hσ.hasDerivAt.sub_const z).mul_const (star w₀)
    have hd_log : HasDerivAt (fun t ↦ Complex.log ((σ t - z) * star w₀))
        ((deriv σ s * star w₀) / ((σ s - z) * star w₀)) s :=
      hd_sub.clog_real hslit_s
    have hd_im : HasDerivAt (fun t ↦ (Complex.log ((σ t - z) * star w₀)).im)
        (((deriv σ s * star w₀) / ((σ s - z) * star w₀)).im) s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd_log
    have hθ_eq : θ = fun t ↦ w₀.arg + (Complex.log ((σ t - z) * star w₀)).im := by
      ext t; simp [θ, Complex.log_im]
    rw [hθ_eq]
    have hd_θ := hd_im.const_add w₀.arg
    convert hd_θ using 1
    have hcancel : (deriv σ s * star w₀) / ((σ s - z) * star w₀) = deriv σ s / (σ s - z) :=
      mul_div_mul_right _ _ (star_ne_zero.mpr hw₀)
    have hderiv_I : deriv σ s = Complex.I * (deriv σ s / Complex.I) := by
      field_simp [Complex.I_ne_zero]
    rw [hcancel, ← im_I_mul_div_sub_eq_pi_mul_doubleLayerKernel, ← hderiv_I]

end DoubleLayerKernel

section SmoothConvexBoundary

/-- Counterclockwise unit-speed $C^2$ boundary parameterization of a nonempty, open, bounded,
convex domain $\Omega \subset \mathbb{C}$. -/
structure SmoothConvexBoundary (Ω : Set ℂ) where
  /-- Total arclength $L > 0$ of $\partial \Omega$. -/
  arcLength : ℝ
  /-- Positivity of the boundary length $L$. -/
  arcLength_pos : 0 < arcLength
  /-- Counterclockwise arclength parameterization $\sigma : \mathbb{R} \to \mathbb{C}$. -/
  param : ℝ → ℂ
  /-- $C^2$ regularity of $\sigma$. -/
  contDiff_param : ContDiff ℝ 2 param
  /-- $L$-periodicity of $\sigma$. -/
  periodic_param : Function.Periodic param arcLength
  /-- Unit-speed arclength condition $|\sigma'(s)| = 1$. -/
  norm_deriv_param : ∀ s : ℝ, ‖deriv param s‖ = 1
  /-- Injectivity on one fundamental period $[0, L)$. -/
  injOn_param : Set.InjOn param (Set.Ico 0 arcLength)
  /-- Openness of $\Omega$. -/
  isOpen_domain : IsOpen Ω
  /-- Boundedness of $\Omega$. -/
  isBounded_domain : Bornology.IsBounded Ω
  /-- Nonemptiness of $\Omega$. -/
  nonempty_domain : Ω.Nonempty
  /-- Convexity of $\Omega$. -/
  convex_domain : Convex ℝ Ω
  /-- Identification $\partial \Omega = \mathrm{range}(\sigma)$. -/
  frontier_eq_range : frontier Ω = Set.range param
  /-- Every interior point $z \in \Omega$ lies strictly in the inward tangent half-plane at every
  boundary point. -/
  inner_outwardNormal_pos :
    ∀ z ∈ Ω, ∀ s : ℝ, 0 < ((deriv param s / Complex.I) * star (param s - z)).re
  /-- Counterclockwise winding identity $\int_0^L \frac{\sigma'(s)}{\sigma(s) - z}\,ds = 2\pi i$
  for all $z \in \Omega$. -/
  winding_integral_eq :
    ∀ z ∈ Ω, ∫ s in (0 : ℝ)..arcLength, (param s - z)⁻¹ * deriv param s =
      2 * (Real.pi : ℂ) * Complex.I

namespace SmoothConvexBoundary

variable {Ω : Set ℂ} (B : SmoothConvexBoundary Ω)

/-- Outward unit normal $\nu(\sigma(s)) = \sigma'(s) / i$. -/
noncomputable def outwardNormal (s : ℝ) : ℂ :=
  deriv B.param s / Complex.I

/-- Definitional expansion of `SmoothConvexBoundary.outwardNormal`. -/
theorem outwardNormal_def (s : ℝ) : B.outwardNormal s = deriv B.param s / Complex.I := rfl

@[simp, grind =]
theorem norm_outwardNormal (s : ℝ) : ‖B.outwardNormal s‖ = 1 := by
  rw [outwardNormal_def, norm_div, B.norm_deriv_param s, Complex.norm_I, div_one]

/-- Unit-speed tangent identity `deriv B.param s = I * B.outwardNormal s`. -/
theorem deriv_param_eq_I_mul_outwardNormal (s : ℝ) :
    deriv B.param s = Complex.I * B.outwardNormal s := by
  rw [outwardNormal_def]; field_simp [Complex.I_ne_zero]

/-- Continuity of the boundary parameterization `B.param`. -/
theorem continuous_param : Continuous B.param :=
  B.contDiff_param.continuous

/-- Continuity of the tangent vector `deriv B.param`. -/
theorem continuous_deriv_param : Continuous (deriv B.param) :=
  B.contDiff_param.continuous_deriv (by decide)

/-- Continuity of the unit outward normal `B.outwardNormal`. -/
theorem continuous_outwardNormal : Continuous B.outwardNormal :=
  B.continuous_deriv_param.div_const Complex.I

/-- Every boundary point `B.param s` belongs to `frontier Ω`. -/
theorem param_mem_frontier (s : ℝ) : B.param s ∈ frontier Ω := by
  rw [B.frontier_eq_range]; exact ⟨s, rfl⟩

/-- Every boundary point `B.param s` belongs to `closure Ω`. -/
theorem param_mem_closure (s : ℝ) : B.param s ∈ closure Ω :=
  frontier_subset_closure (B.param_mem_frontier s)

/-- No boundary point `B.param s` belongs to the open domain `Ω`. -/
theorem param_notMem_domain (s : ℝ) : B.param s ∉ Ω := by
  have hfr := B.param_mem_frontier s
  rw [B.isOpen_domain.frontier_eq] at hfr
  exact hfr.2

/-- Every interior point `z ∈ Ω` is distinct from every boundary point `B.param s`. -/
theorem param_ne_of_mem {z : ℂ} (hz : z ∈ Ω) (s : ℝ) : B.param s ≠ z :=
  fun h ↦ B.param_notMem_domain s (h ▸ hz)

/-- Every interior point `z ∈ Ω` lies in every boundary tangent half-plane. -/
theorem mem_tangentHalfPlane_of_mem {z : ℂ} (hz : z ∈ Ω) (s : ℝ) :
    z ∈ tangentHalfPlane (B.param s) (B.outwardNormal s) :=
  B.inner_outwardNormal_pos z hz s

/-- Every `z ∈ closure Ω` has nonnegative outward-normal projection at every boundary point. -/
theorem inner_outwardNormal_nonneg_of_mem_closure {z : ℂ} (hz : z ∈ closure Ω) (s : ℝ) :
    0 ≤ (B.outwardNormal s * star (B.param s - z)).re := by
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  have hcont : Continuous fun w : ℂ ↦ (B.outwardNormal s * star (B.param s - w)).re :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_star.comp
      (continuous_const.sub continuous_id)))
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hu_lim)
    (Eventually.of_forall fun n ↦ (B.inner_outwardNormal_pos (u n) (hu_mem n) s).le)

/-- Sharp tangent-half-plane characterization of interior membership: $z \in \Omega$ if and only if
$z \in \Pi_{\sigma(s)}$ for all $s \in \mathbb{R}$. -/
theorem mem_iff_forall_mem_tangentHalfPlane {z : ℂ} :
    z ∈ Ω ↔ ∀ s : ℝ, z ∈ tangentHalfPlane (B.param s) (B.outwardNormal s) := by
  refine ⟨fun hz s ↦ B.mem_tangentHalfPlane_of_mem hz s, fun hz ↦ ?_⟩
  by_contra hz_not
  obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
  let seg : ℝ → ℂ := fun t ↦ (1 - t) • z₀ + t • z
  have hseg_cont : Continuous seg := by fun_prop
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∈ closure Ω}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [seg] using subset_closure hz₀⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_closure.preimage hseg_cont)
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_not_Ω : seg t₀ ∉ Ω := by
    intro h_in
    by_cases ht1 : t₀ = 1
    · rw [ht1] at h_in
      simp only [seg, sub_self, zero_smul, one_smul, zero_add] at h_in
      exact hz_not h_in
    · have ht_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 ht1
      have hopen_pre : IsOpen (seg ⁻¹' Ω) := B.isOpen_domain.preimage hseg_cont
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre t₀ h_in
      let t₁ : ℝ := min 1 (t₀ + δ / 2)
      have ht₁_gt : t₀ < t₁ := lt_min ht_lt (by linarith)
      have ht₁_dist : dist t₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        have hle : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
        linarith
      have ht₁_S : t₁ ∈ S :=
        ⟨⟨ht₀_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩,
          subset_closure (hball ht₁_dist)⟩
      exact (le_csSup hS_bdd ht₁_S).not_gt ht₁_gt
  have hfr : seg t₀ ∈ frontier Ω := by
    rw [B.isOpen_domain.frontier_eq]
    exact ⟨ht₀_mem.2, ht₀_not_Ω⟩
  rw [B.frontier_eq_range] at hfr
  obtain ⟨s₀, hs₀⟩ := hfr
  have hseg_hp : seg t₀ ∈ tangentHalfPlane (B.param s₀) (B.outwardNormal s₀) :=
    convex_tangentHalfPlane _ _ (B.mem_tangentHalfPlane_of_mem hz₀ s₀) (hz s₀)
      (sub_nonneg.mpr ht₀_mem.1.2) ht₀_mem.1.1 (sub_add_cancel 1 t₀)
  rw [← hs₀] at hseg_hp
  exact self_notMem_tangentHalfPlane _ _ hseg_hp

/-- Strict positivity of the scalar double-layer kernel `doubleLayerKernel` on `Ω`. -/
theorem doubleLayerKernel_pos_of_mem {z : ℂ} (hz : z ∈ Ω) (s : ℝ) :
    0 < doubleLayerKernel (B.param s) (B.outwardNormal s) z := by
  have h := B.mem_tangentHalfPlane_of_mem hz s
  rw [tangentHalfPlane_eq_setOf_doubleLayerKernel_pos] at h
  exact h.2

/-- Nonnegativity of the scalar double-layer kernel `doubleLayerKernel` on `closure Ω`. -/
theorem doubleLayerKernel_nonneg_of_mem_closure {z : ℂ} (hz : z ∈ closure Ω) (s : ℝ) :
    0 ≤ doubleLayerKernel (B.param s) (B.outwardNormal s) z := by
  rw [doubleLayerKernel_def]
  exact mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le)
    (div_nonneg (B.inner_outwardNormal_nonneg_of_mem_closure hz s) (sq_nonneg _))

/-- Interior double-layer mass identity $\int_0^L \mu(\sigma(s), z)\,ds = 2$ for all $z \in
\Omega$. -/
theorem integral_doubleLayerKernel_eq_two {z : ℂ} (hz : z ∈ Ω) :
    ∫ s in (0 : ℝ)..B.arcLength, doubleLayerKernel (B.param s) (B.outwardNormal s) z = 2 := by
  have hcont_inv : ContinuousOn (fun s ↦ (B.param s - z)⁻¹ * deriv B.param s)
      (uIcc 0 B.arcLength) := by
    refine ContinuousOn.mul ?_ B.continuous_deriv_param.continuousOn
    exact (B.continuous_param.continuousOn.sub continuousOn_const).inv₀
      fun s _ ↦ sub_ne_zero.mpr (B.param_ne_of_mem hz s)
  have hint_c : IntervalIntegrable
      (fun s ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((B.param s - z)⁻¹ * deriv B.param s))
      volume 0 B.arcLength :=
    hcont_inv.intervalIntegrable.const_mul _
  have hwind : ∫ s in (0 : ℝ)..B.arcLength,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((B.param s - z)⁻¹ * deriv B.param s) = 1 := by
    rw [intervalIntegral.integral_const_mul, B.winding_integral_eq z hz,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  have hre := congrArg Complex.re hwind
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c] at hre
  simp only [Complex.reCLM_apply, one_re] at hre
  have hcongr : ∀ s : ℝ,
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((B.param s - z)⁻¹ * deriv B.param s)).re =
        (1 / 2 : ℝ) * doubleLayerKernel (B.param s) (B.outwardNormal s) z := by
    intro s
    rw [B.deriv_param_eq_I_mul_outwardNormal s, mul_comm (B.param s - z)⁻¹, ← div_eq_mul_inv]
    exact re_two_pi_I_inv_mul_I_mul_div_sub (B.param s) (B.outwardNormal s) z
  simp_rw [hcongr] at hre
  rw [intervalIntegral.integral_const_mul] at hre
  linarith

/-- Boundary Cauchy transform $C(\varphi, z) = \frac{1}{2\pi i} \int_0^L \varphi(\sigma(s))
\frac{\sigma'(s)}{\sigma(s) - z}\,ds$. -/
noncomputable def cauchyTransform (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ s in (0 : ℝ)..B.arcLength, φ (B.param s) * ((B.param s - z)⁻¹ * deriv B.param s)

/-- Definitional expansion of `SmoothConvexBoundary.cauchyTransform`. -/
theorem cauchyTransform_def (φ : ℂ → ℂ) (z : ℂ) :
    B.cauchyTransform φ z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ s in (0 : ℝ)..B.arcLength, φ (B.param s) * ((B.param s - z)⁻¹ * deriv B.param s) :=
  rfl

/-- Counterclockwise arclength parameterization of the circle `sphere c R`. -/
noncomputable def diskParam (c : ℂ) (R s : ℝ) : ℂ :=
  c + (R : ℂ) * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))

theorem diskParam_def (c : ℂ) (R s : ℝ) :
    diskParam c R s = c + (R : ℂ) * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := rfl

/-- Complex derivative of the arclength disk parameterization `diskParam`. -/
theorem hasDerivAt_diskParam (c : ℂ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (diskParam c R) (Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))) s := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const R⁻¹
  have hd0 : HasDerivAt (fun t : ℝ ↦ ((t / R : ℝ) : ℂ)) ((R⁻¹ : ℝ) : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
  have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t / R : ℝ) : ℂ))
      (Complex.I * ((R⁻¹ : ℝ) : ℂ)) s :=
    hd0.const_mul Complex.I
  have hd2 : HasDerivAt (diskParam c R)
      ((R : ℂ) * (Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) *
        (Complex.I * ((R⁻¹ : ℝ) : ℂ)))) s := by
    change HasDerivAt (fun t ↦ c + (R : ℂ) * Complex.exp (Complex.I * ((t / R : ℝ) : ℂ))) _ s
    exact ((hd1.cexp).const_mul (R : ℂ)).const_add c
  refine hd2.congr_deriv ?_
  push_cast
  field_simp [hR0]

/-- Explicit derivative formula for `diskParam c R`. -/
theorem deriv_diskParam (c : ℂ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    deriv (diskParam c R) s = Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) :=
  (hasDerivAt_diskParam c hR s).deriv

/-- The range of `diskParam c R` equals `frontier (Metric.ball c R)` for `0 < R`. -/
theorem diskParam_frontier_eq (c : ℂ) {R : ℝ} (hR : 0 < R) :
    frontier (Metric.ball c R) = Set.range (diskParam c R) := by
  rw [frontier_ball c hR.ne']
  ext z
  rw [mem_sphere_iff_norm, mem_range]
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  constructor
  · intro hz
    let w : ℂ := (z - c) / R
    have hw_norm : ‖w‖ = 1 := by
      simp [w, hz, abs_of_pos hR, hR.ne']
    let θ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
    refine ⟨R * θ, ?_⟩
    dsimp only [diskParam]
    have hdiv : R * θ / R = θ := mul_div_cancel_left₀ θ hR.ne'
    rw [hdiv]
    have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) = w := by
      dsimp only [θ]
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      split_ifs with harg
      · exact h
      · push_cast
        rw [mul_add, Complex.exp_add,
          show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
        exact h
    rw [hexp_θ]
    dsimp only [w]
    field_simp [hR0]; ring
  · rintro ⟨s, rfl⟩
    dsimp only [diskParam]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Canonical `SmoothConvexBoundary` structure on any open disk `Metric.ball c R` (`0 < R`). -/
noncomputable def ball (c : ℂ) {R : ℝ} (hR : 0 < R) : SmoothConvexBoundary (Metric.ball c R) where
  arcLength := 2 * Real.pi * R
  arcLength_pos := by positivity
  param := diskParam c R
  contDiff_param := by
    change ContDiff ℝ 2 (fun s : ℝ ↦ c + (R : ℂ) * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)))
    refine contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp ?_))
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const R))
  periodic_param s := by
    dsimp only [diskParam]
    congr 2
    have hdiv : (s + 2 * Real.pi * R) / R = s / R + 2 * Real.pi := by
      field_simp [hR.ne']
    rw [hdiv]
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  norm_deriv_param s := by
    rw [deriv_diskParam c hR s, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
  injOn_param s₁ hs₁ s₂ hs₂ heq := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp : Complex.exp (Complex.I * ((s₁ / R : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((s₂ / R : ℝ) : ℂ)) :=
      mul_left_cancel₀ hR0 (add_left_cancel heq)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    rw [Set.mem_Ico] at hs₁ hs₂
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at him
    have h2pi : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_cast
    rw [h2pi] at him
    have hs_eq : s₁ = s₂ + (k : ℝ) * (2 * Real.pi * R) := by
      have hmul := congrArg (· * R) him
      rw [div_mul_cancel₀ _ hR.ne', add_mul, div_mul_cancel₀ _ hR.ne'] at hmul
      linarith
    have hlen : 0 < 2 * Real.pi * R := by positivity
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hklt | hkgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
        have hprod : (k : ℝ) * (2 * Real.pi * R) ≤ -(2 * Real.pi * R) := by nlinarith
        linarith [hs₁.1, hs₂.2]
      · have hge : (1 : ℝ) ≤ k := by exact_mod_cast hkgt
        have hprod : 2 * Real.pi * R ≤ (k : ℝ) * (2 * Real.pi * R) := by nlinarith
        linarith [hs₁.2, hs₂.1]
    subst hk0; simpa using hs_eq
  isOpen_domain := Metric.isOpen_ball
  isBounded_domain := Metric.isBounded_ball
  nonempty_domain := Metric.nonempty_ball.mpr hR
  convex_domain := convex_ball c R
  frontier_eq_range := diskParam_frontier_eq c hR
  inner_outwardNormal_pos z hz s := by
    rw [mem_ball_iff_norm] at hz
    rw [deriv_diskParam c hR s, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    let u : ℂ := Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    change 0 < (u * star ((c + (R : ℂ) * u) - z)).re
    have hsplit : (c + (R : ℂ) * u) - z = (R : ℂ) * u - (z - c) := by ring
    rw [hsplit, star_sub, mul_sub, sub_re]
    have h1 : (u * star ((R : ℂ) * u)).re = R := by
      have huu : u * star u = 1 := by
        rw [Complex.star_def, mul_comm, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
      have hmul : u * star ((R : ℂ) * u) = (R : ℂ) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← mul_assoc,
          huu, one_mul]
      rw [hmul, Complex.ofReal_re]
    have h2 : (u * star (z - c)).re ≤ ‖u * star (z - c)‖ := Complex.re_le_norm _
    rw [norm_mul, hu_norm, one_mul, norm_star] at h2
    linarith
  winding_integral_eq z hz := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    simp_rw [deriv_diskParam c hR]
    have hsub := intervalIntegral.integral_comp_mul_right
      (fun θ : ℝ ↦ ((c + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - z)⁻¹ *
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) * (R : ℂ))
      (inv_ne_zero hR.ne') (a := 0) (b := 2 * Real.pi * R)
    simp only [zero_mul] at hsub
    have h2pi : 2 * Real.pi * R * R⁻¹ = 2 * Real.pi := by field_simp [hR.ne']
    rw [h2pi] at hsub
    have hlhs : (∫ s in (0 : ℝ)..(2 * Real.pi * R),
        (diskParam c R s - z)⁻¹ * (Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)))) =
      R⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi * R),
        ((c + (R : ℂ) * Complex.exp (Complex.I * ((s * R⁻¹ : ℝ) : ℂ)) - z)⁻¹ *
          (Complex.I * Complex.exp (Complex.I * ((s * R⁻¹ : ℝ) : ℂ)))) * (R : ℂ) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [diskParam]
      rw [Complex.real_smul, ← div_eq_mul_inv]
      push_cast
      field_simp [hR0]
    rw [hlhs, hsub, smul_smul, inv_inv, inv_mul_cancel₀ hR.ne', one_smul]
    have hcirc : (∮ w in C(c, R), (w - z)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I :=
      circleIntegral.integral_sub_inv_of_mem_ball hz
    rw [circleIntegral] at hcirc
    rw [← hcirc]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [circleMap, deriv_circleMap]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    rw [hexp, smul_eq_mul]
    ring

@[simp]
theorem param_ball (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (ball c hR).param = diskParam c R := rfl

end SmoothConvexBoundary

end SmoothConvexBoundary

end Complex

namespace ContinuousLinearMap

section FunctionalCalculusAndConstants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unital algebra evaluation $f(A) \in B(H)$ of a holomorphic function `f` on an open set
$\Omega \supseteq \overline{W(A)}$. -/
noncomputable def evalOnOpen (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω) : H →L[ℂ] H :=
  TauCeti.holomorphicCalculusOn A ⟨Ω, hΩ⟩
    (A.spectrum_subset_closure_numericalRange.trans hA)
    (TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ f hf)

/-- Definitional expansion of `ContinuousLinearMap.evalOnOpen`. -/
theorem evalOnOpen_def (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω) :
    A.evalOnOpen hΩ hA f hf =
      TauCeti.holomorphicCalculusOn A ⟨Ω, hΩ⟩
        (A.spectrum_subset_closure_numericalRange.trans hA)
        (TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ f hf) := rfl

@[simp, grind =]
theorem evalOnOpen_one (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) :
    A.evalOnOpen hΩ hA (fun _ ↦ 1) (differentiableOn_const 1) = 1 := by
  rw [evalOnOpen_def]
  have h1 : TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ (fun _ ↦ (1 : ℂ)) (differentiableOn_const 1) =
      1 := by apply Subtype.ext; ext z; simp [TauCeti.HolomorphicFunctions.of_apply]
  rw [h1, map_one]

/-- Holomorphic functional calculus sends a constant function to a scalar multiple of `1`. -/
theorem evalOnOpen_const (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) (c : ℂ) :
    A.evalOnOpen hΩ hA (fun _ ↦ c) (differentiableOn_const c) = c • 1 := by
  rw [evalOnOpen_def]
  have hc : TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ (fun _ ↦ c) (differentiableOn_const c) =
      algebraMap ℂ _ c := by apply Subtype.ext; ext z; simp [TauCeti.HolomorphicFunctions.of_apply]
  rw [hc, AlgHom.commutes, Algebra.smul_def, mul_one]

/-- Additivity of holomorphic domain functional calculus `evalOnOpen`. -/
theorem evalOnOpen_add (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) :
    A.evalOnOpen hΩ hA (fun z ↦ f z + g z) (hf.add hg) =
      A.evalOnOpen hΩ hA f hf + A.evalOnOpen hΩ hA g hg := by
  rw [evalOnOpen_def, evalOnOpen_def, evalOnOpen_def]
  have hadd : TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ (fun z ↦ f z + g z) (hf.add hg) =
      TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ f hf +
        TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ g hg := by
    apply Subtype.ext; ext z; simp [TauCeti.HolomorphicFunctions.of_apply]
  rw [hadd, map_add]

/-- Subtraction law for holomorphic domain functional calculus `evalOnOpen`. -/
theorem evalOnOpen_sub (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) :
    A.evalOnOpen hΩ hA (fun z ↦ f z - g z) (hf.sub hg) =
      A.evalOnOpen hΩ hA f hf - A.evalOnOpen hΩ hA g hg := by
  rw [evalOnOpen_def, evalOnOpen_def, evalOnOpen_def]
  have hsub : TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ (fun z ↦ f z - g z) (hf.sub hg) =
      TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ f hf -
        TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ g hg := by
    apply Subtype.ext; ext z; simp [TauCeti.HolomorphicFunctions.of_apply]
  rw [hsub, map_sub]

/-- Multiplicativity of holomorphic domain functional calculus `evalOnOpen`. -/
theorem evalOnOpen_mul (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) :
    A.evalOnOpen hΩ hA (fun z ↦ f z * g z) (hf.mul hg) =
      A.evalOnOpen hΩ hA f hf * A.evalOnOpen hΩ hA g hg := by
  rw [evalOnOpen_def, evalOnOpen_def, evalOnOpen_def]
  have hmul : TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ (fun z ↦ f z * g z) (hf.mul hg) =
      TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ f hf *
        TauCeti.HolomorphicFunctions.of ⟨Ω, hΩ⟩ g hg := by
    apply Subtype.ext; ext z; simp [TauCeti.HolomorphicFunctions.of_apply]
  rw [hmul, map_mul]

/-- Scalar linearity of holomorphic domain functional calculus `evalOnOpen`. -/
theorem evalOnOpen_smul (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) (c : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    A.evalOnOpen hΩ hA (fun z ↦ c * f z) (hf.const_mul c) =
      c • A.evalOnOpen hΩ hA f hf := by
  rw [evalOnOpen_mul A hΩ hA (differentiableOn_const c) hf, evalOnOpen_const, smul_one_mul]

/-- Compatibility of `evalOnOpen` with `Polynomial.aeval A p`. -/
theorem evalOnOpen_polynomial (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) (p : Polynomial ℂ) :
    A.evalOnOpen hΩ hA (fun z ↦ p.eval z) p.differentiable.differentiableOn =
      Polynomial.aeval A p := by
  rw [evalOnOpen_def]
  exact TauCeti.holomorphicCalculusOn_polynomial A ⟨Ω, hΩ⟩
    (A.spectrum_subset_closure_numericalRange.trans hA) p

@[simp, grind =]
theorem evalOnOpen_id (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) :
    A.evalOnOpen hΩ hA id differentiableOn_id = A := by
  have hid : (id : ℂ → ℂ) = fun z ↦ (Polynomial.X : Polynomial ℂ).eval z := by ext z; simp
  simpa [hid] using evalOnOpen_polynomial A hΩ hA Polynomial.X

/-- Fixed-operator Crouzeix constant
$C(\Omega, A) = \sup\{\|f(A)\| : f \in \mathcal{A}(\Omega),\; \|f\|_\infty = 1\}$. -/
noncomputable def operatorCrouzeixConst (Ω : Set ℂ) (hΩ : IsOpen Ω) (A : H →L[ℂ] H)
    (hA : closure A.numericalRange ⊆ Ω) : ℝ :=
  sSup {r : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
    Complex.uniformNormOn f (closure Ω) = 1 ∧ r = ‖A.evalOnOpen hΩ hA f hf.differentiableOn‖}

/-- Definitional expansion of `ContinuousLinearMap.operatorCrouzeixConst`. -/
theorem operatorCrouzeixConst_def (Ω : Set ℂ) (hΩ : IsOpen Ω) (A : H →L[ℂ] H)
    (hA : closure A.numericalRange ⊆ Ω) :
    A.operatorCrouzeixConst Ω hΩ hA =
      sSup {r : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
        Complex.uniformNormOn f (closure Ω) = 1 ∧ r = ‖A.evalOnOpen hΩ hA f hf.differentiableOn‖} :=
  rfl

/-- Fixed-operator sectorial Crouzeix constant
$C_{\Omega, S}(A) = \sup\{\|f(A)\| : f \in \mathcal{A}(\Omega, S),\; \|f\|_\infty = 1\}$. -/
noncomputable def sectorCrouzeixConst (Ω S : Set ℂ) (hΩ : IsOpen Ω) (A : H →L[ℂ] H)
    (hA : closure A.numericalRange ⊆ Ω) : ℝ :=
  sSup {r : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
    MapsTo f Ω S ∧ Complex.uniformNormOn f (closure Ω) = 1 ∧
      r = ‖A.evalOnOpen hΩ hA f hf.differentiableOn‖}

/-- Definitional expansion of `ContinuousLinearMap.sectorCrouzeixConst`. -/
theorem sectorCrouzeixConst_def (Ω S : Set ℂ) (hΩ : IsOpen Ω) (A : H →L[ℂ] H)
    (hA : closure A.numericalRange ⊆ Ω) :
    A.sectorCrouzeixConst Ω S hΩ hA =
      sSup {r : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
        MapsTo f Ω S ∧ Complex.uniformNormOn f (closure Ω) = 1 ∧
          r = ‖A.evalOnOpen hΩ hA f hf.differentiableOn‖} :=
  rfl

end FunctionalCalculusAndConstants

end ContinuousLinearMap

namespace Complex

/-- Domain Crouzeix constant $C_\Omega = \sup_{\overline{W(A)} \subset \Omega} C(\Omega, A)$ across
all complex Hilbert spaces in universe `u`. -/
noncomputable def domainCrouzeixConst.{u} (Ω : Set ℂ) (hΩ : IsOpen Ω) : ℝ :=
  sSup {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (A : H →L[ℂ] H) (hA : closure A.numericalRange ⊆ Ω),
    r = A.operatorCrouzeixConst Ω hΩ hA}

/-- Definitional expansion of `Complex.domainCrouzeixConst`. -/
theorem domainCrouzeixConst_def.{u} (Ω : Set ℂ) (hΩ : IsOpen Ω) :
    domainCrouzeixConst.{u} Ω hΩ =
      sSup {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (A : H →L[ℂ] H) (hA : closure A.numericalRange ⊆ Ω),
        r = A.operatorCrouzeixConst Ω hΩ hA} :=
  rfl

/-- Universal Crouzeix constant $\mathcal{Q} = \sup_{\Omega} C_\Omega$ over all smooth bounded
convex domains $\Omega \subset \mathbb{C}$. -/
noncomputable def universalCrouzeixConst.{u} : ℝ :=
  sSup {r : ℝ | ∃ (Ω : Set ℂ) (B : SmoothConvexBoundary Ω),
    r = domainCrouzeixConst.{u} Ω B.isOpen_domain}

/-- Definitional expansion of `Complex.universalCrouzeixConst`. -/
theorem universalCrouzeixConst_def.{u} :
    universalCrouzeixConst.{u} =
      sSup {r : ℝ | ∃ (Ω : Set ℂ) (B : SmoothConvexBoundary Ω),
        r = domainCrouzeixConst.{u} Ω B.isOpen_domain} :=
  rfl

end Complex
