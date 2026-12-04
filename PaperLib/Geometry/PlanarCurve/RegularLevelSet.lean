/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.MeasureTheory.Function.AreaFormula.Curve

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Regular Level Sets of `C²` Planar Functions

For a `C²` function `f : ℂ → ℝ` on a bounded open set `M ⊆ ℂ` extending continuously to `closure M`
and vanishing on `frontier M`, every nonzero regular value `c` has compact level set
`M ∩ f ⁻¹' {c}` decomposing into finitely many pairwise disjoint `C²` periodic simple closed
integral curves of the Hamiltonian tangent field `z ↦ I * gradient f z`.

Combining Hopf's *Umlaufsatz*, the curvature–Hessian identity for regular level curves, and the
one-dimensional area formula yields a lower bound on the `1`-dimensional Hausdorff integral of
`|⟪Hess f (unitTan f), unitTan f⟫| / ‖∇ f‖` over `M ∩ f ⁻¹' {c}` in terms of `2π` times the number
of connected components. Moreover, non-connectedness of a regular level set persists on an open
interval of nearby values.

## Main declarations

* `Geometry.hamField`: the Hamiltonian tangent field `I * gradient f z` on `ℂ`.
* `Geometry.unitTan`: the unit tangent field `(‖gradient f z‖⁻¹ : ℝ) • hamField f z`.
* `Geometry.contDiffOn_hamField`: `hamField f` is `C¹` on an open set where `f` is `C²`.
* `Geometry.abs_angleDeriv_deriv_eq_hessian`: curvature–Hessian identity for any `C²` regular curve
  locally contained in a level set of `f`.
* `Geometry.angleDeriv_deriv_eq_hessian_of_hamField` and
  `Geometry.abs_angleDeriv_deriv_eq_hessian_of_hamField`: signed and unsigned curvature–Hessian
  identities along an integral curve of `hamField f`.
* `Geometry.abs_angleDeriv_deriv_le_hessian_norm`: operator-norm curvature bound.
* `Geometry.isCompact_inter_preimage_singleton`: compactness of `M ∩ f ⁻¹' {c}` for `c ≠ 0`.
* `Geometry.exists_regularLevelSet_decomp`: decomposition of a compact regular level set into
  finitely many pairwise disjoint `C²` periodic simple closed Hamiltonian orbits.
* `Geometry.numCurves_eq_natCard_connectedComponents`: the curve count equals the number of
  connected components of `M ∩ f ⁻¹' {c}`.
* `Geometry.sum_lintegral_abs_angleDeriv_eq_lintegral_levelSet`: area-formula equality between the
  total absolute turning integral along the orbits and the `1`-dimensional Hausdorff integral of
  `|⟪Hess f (unitTan f), unitTan f⟫| / ‖∇ f‖`.
* `Geometry.two_pi_mul_card_le_lintegral_levelSet`: `2π` times the component count is bounded by
  the curvature Hausdorff integral over `M ∩ f ⁻¹' {c}`.
* `Geometry.two_pi_mul_card_le_lintegral_hessian_norm`: operator-norm form of the component bound.
* `Geometry.eventually_two_le_connectedComponents_of_not_isPreconnected`: local persistence of
  having at least two connected components near a regular value.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Function Complex TauCeti
open scoped Topology ContDiff NNReal ENNReal InnerProductSpace

namespace Geometry

/-! ### Part 1: Planar gradient and Hamiltonian tangent field on `ℂ` -/

/-- The Hamiltonian tangent field `I * ∇f(z)` of a real-valued function `f : ℂ → ℝ`, obtained by
rotating the real gradient counterclockwise by `π / 2`. -/
def hamField (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  Complex.I * gradient f z

theorem hamField_def (f : ℂ → ℝ) (z : ℂ) : hamField f z = Complex.I * gradient f z := by rfl

@[grind =]
theorem hamField_apply (f : ℂ → ℝ) (z : ℂ) : hamField f z = Complex.I * gradient f z := by rfl

@[simp, grind =]
theorem norm_hamField (f : ℂ → ℝ) (z : ℂ) : ‖hamField f z‖ = ‖gradient f z‖ := by
  rw [hamField_apply, norm_mul, Complex.norm_I, one_mul]

@[grind =]
theorem inner_gradient_hamField (f : ℂ → ℝ) (z : ℂ) :
    ⟪gradient f z, hamField f z⟫_ℝ = 0 := by
  rw [hamField_apply, Complex.inner]
  simp only [mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self]

@[simp]
theorem fderiv_apply_hamField {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z (hamField f z) = 0 := by
  rw [hf.hasGradientAt.fderiv_apply, inner_gradient_hamField]

/-- The unit Hamiltonian tangent vector `(‖∇f(z)‖⁻¹ : ℝ) • hamField f z` on `ℂ`. -/
def unitTan (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (‖gradient f z‖⁻¹ : ℝ) • hamField f z

theorem unitTan_def (f : ℂ → ℝ) (z : ℂ) :
    unitTan f z = (‖gradient f z‖⁻¹ : ℝ) • hamField f z := by rfl

@[grind =]
theorem unitTan_apply (f : ℂ → ℝ) (z : ℂ) :
    unitTan f z = (‖gradient f z‖⁻¹ : ℝ) • hamField f z := by rfl

@[simp]
theorem norm_unitTan {f : ℂ → ℝ} {z : ℂ} (hg : gradient f z ≠ 0) :
    ‖unitTan f z‖ = 1 := by
  rw [unitTan_apply, norm_smul, norm_hamField, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

@[grind =]
theorem inner_gradient_unitTan (f : ℂ → ℝ) (z : ℂ) :
    ⟪gradient f z, unitTan f z⟫_ℝ = 0 := by
  rw [unitTan_apply, real_inner_smul_right, inner_gradient_hamField, mul_zero]

/-- If `f : ℂ → ℝ` is `C²` on an open set `M`, then `hamField f` is `C¹` on `M`. -/
theorem contDiffOn_hamField {M : Set ℂ} {f : ℂ → ℝ} (hM : IsOpen M) (hf : ContDiffOn ℝ 2 f M) :
    ContDiffOn ℝ 1 (hamField f) M := by
  intro z hz
  have hf_at : ContDiffAt ℝ 2 f z := hf.contDiffAt (hM.mem_nhds hz)
  have hg_at : ContDiffAt ℝ 1 (gradient f) z := hf_at.gradient_right (by norm_num)
  have hham : hamField f = fun w ↦ Complex.I * gradient f w := funext (hamField_apply f)
  rw [hham]
  exact (contDiffAt_const.mul hg_at).contDiffWithinAt

/-! ### Part 2: Curvature–Hessian identity for planar regular level curves -/

private theorem im_conj_mul_eq_inner (u v : ℂ) :
    ((starRingEnd ℂ u) * v).im = ⟪Complex.I * u, v⟫_ℝ := by
  rw [Complex.inner]
  simp only [map_mul, Complex.conj_I, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

private theorem inner_I_mul_I_mul (u v : ℂ) :
    ⟪Complex.I * u, Complex.I * v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [Complex.inner, Complex.inner]
  simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

private theorem real_smul_of_inner_eq_zero {u v : ℂ} (hu : u ≠ 0) (horth : ⟪u, v⟫_ℝ = 0) :
    v = (⟪Complex.I * u, v⟫_ℝ / ‖u‖ ^ 2) • (Complex.I * u) := by
  have hnorm2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [Complex.inner] at horth
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at horth
  rw [Complex.inner]
  apply Complex.ext <;>
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, map_mul, Complex.conj_I,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] <;>
    field_simp [hnorm_ne]
  · linear_combination v.re * hnorm2 + u.re * horth
  · linear_combination v.im * hnorm2 + u.im * horth

/-- **Curvature–Hessian identity for regular level curves**: if `γ : ℝ → ℂ` is `C²` at `t` with
nonvanishing velocity and locally lies in a level set of a `C²` function `f` on an open set `M`
with `gradient f (γ t) ≠ 0`, then the absolute angular velocity of `deriv γ` is
`|⟪Hess f(γ t) w, w⟫| / ‖∇f(γ t)‖ * ‖γ'(t)‖` where `w = ‖γ'(t)‖⁻¹ • γ'(t)`. -/
theorem abs_angleDeriv_deriv_eq_hessian {M : Set ℂ} {f : ℂ → ℝ} {γ : ℝ → ℂ} {t c : ℝ}
    (hM : IsOpen M) (hf : ContDiffOn ℝ 2 f M) (hγM : γ t ∈ M)
    (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 t] fun _ ↦ c)
    (hγ : ContDiffAt ℝ 2 γ t) (hγ' : deriv γ t ≠ 0) (hg : gradient f (γ t) ≠ 0) :
    |TauCeti.angleDeriv (deriv γ) t| =
      |⟪TauCeti.hessianOperator f (γ t) ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t),
          (‖deriv γ t‖⁻¹ : ℝ) • deriv γ t⟫_ℝ| / ‖gradient f (γ t)‖ * ‖deriv γ t‖ := by
  have hγ1 : ContDiffAt ℝ 1 γ t := hγ.of_le (by norm_num)
  have hdγ1 : ContDiffAt ℝ 1 (deriv γ) t := hγ.derivWithin (by norm_num)
  have hγ_diff_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s :=
    (hγ1.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt one_ne_zero
  have hf_at : ContDiffAt ℝ 2 f (γ t) := hf.contDiffAt (hM.mem_nhds hγM)
  have hf_diff_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (γ s) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hM.mem_nhds hγM)] with s hs
    exact (hf.contDiffAt (hM.mem_nhds hs)).differentiableAt (by norm_num)
  have horth_ev : (fun s ↦ ⟪gradient f (γ s), deriv γ s⟫_ℝ) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [hlevel.eventuallyEq_nhds, hf_diff_ev, hγ_diff_ev] with s hs hfs hγs
    have hcomp : HasDerivAt (fun u ↦ f (γ u)) (fderiv ℝ f (γ s) (deriv γ s)) s :=
      hfs.hasFDerivAt.comp_hasDerivAt s hγs.hasDerivAt
    rw [inner_gradient_left]
    exact hcomp.unique ((hasDerivAt_const s c).congr_of_eventuallyEq hs)
  have hgrad_d : HasDerivAt (fun s ↦ gradient f (γ s))
      (TauCeti.hessianOperator f (γ t) (deriv γ t)) t :=
    hf_at.hasDerivAt_gradient_comp (hγ1.differentiableAt one_ne_zero).hasDerivAt
  have hinner_d := hgrad_d.inner ℝ (hdγ1.differentiableAt one_ne_zero).hasDerivAt
  have hsum0 : ⟪TauCeti.hessianOperator f (γ t) (deriv γ t), deriv γ t⟫_ℝ +
      ⟪gradient f (γ t), deriv (deriv γ) t⟫_ℝ = 0 := by
    have h0 := hinner_d.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq horth_ev)
    linarith [real_inner_comm (deriv γ t) (TauCeti.hessianOperator f (γ t) (deriv γ t))]
  set g₀ := gradient f (γ t)
  set v := deriv γ t
  set a := ⟪Complex.I * g₀, v⟫_ℝ / ‖g₀‖ ^ 2
  have hv_eq : v = a • (Complex.I * g₀) := real_smul_of_inner_eq_zero hg horth_ev.self_of_nhds
  have hnorm_v : ‖v‖ = |a| * ‖g₀‖ := by
    rw [hv_eq, norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
  have ha_ne : a ≠ 0 := fun ha0 ↦ hγ' (by rw [hv_eq, ha0, zero_smul])
  have hnum : ((starRingEnd ℂ v) * deriv (deriv γ) t).im = -a * ⟪g₀, deriv (deriv γ) t⟫_ℝ := by
    rw [im_conj_mul_eq_inner, hv_eq]
    have hsmul : Complex.I * (a • (Complex.I * g₀)) = (-a) • g₀ := by
      rw [Complex.real_smul, Complex.real_smul]
      calc Complex.I * ((a : ℂ) * (Complex.I * g₀))
          = (a : ℂ) * ((Complex.I * Complex.I) * g₀) := by ring
        _ = ((-a : ℝ) : ℂ) * g₀ := by rw [Complex.I_mul_I]; push_cast; ring
    rw [hsmul, real_inner_smul_left]
  have hg_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hγ'
  have hang : TauCeti.angleDeriv (deriv γ) t =
      (a * ⟪TauCeti.hessianOperator f (γ t) v, v⟫_ℝ) / ‖v‖ ^ 2 := by
    rw [TauCeti.angleDeriv_apply, hnum]
    have hgd : ⟪g₀, deriv (deriv γ) t⟫_ℝ = -⟪TauCeti.hessianOperator f (γ t) v, v⟫_ℝ := by
      linarith
    rw [hgd]; ring
  rw [hang, abs_div, abs_mul, abs_pow, abs_of_pos hv_pos]
  have hbilin : ⟪TauCeti.hessianOperator f (γ t) ((‖v‖⁻¹ : ℝ) • v), (‖v‖⁻¹ : ℝ) • v⟫_ℝ =
      ‖v‖⁻¹ * ‖v‖⁻¹ * ⟪TauCeti.hessianOperator f (γ t) v, v⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hbilin, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), hnorm_v]
  have ha_pos : 0 < |a| := abs_pos.mpr ha_ne
  field_simp [ha_pos.ne', hg_pos.ne']

/-- **Signed curvature–Hessian identity for Hamiltonian orbits**: along an integral curve `γ` of
`hamField f` in an open set `M` where `f` is `C²` and `gradient f (γ t) ≠ 0`,
`angleDeriv (deriv γ) t = ⟪Hess f(γ t) (unitTan f (γ t)), unitTan f (γ t)⟫`. -/
theorem angleDeriv_deriv_eq_hessian_of_hamField {M : Set ℂ} {f : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hM : IsOpen M) (hf : ContDiffOn ℝ 2 f M) (hγM : γ t ∈ M)
    (hγ_diff : DifferentiableAt ℝ γ t)
    (hham : deriv γ =ᶠ[𝓝 t] fun s ↦ hamField f (γ s))
    (hg : gradient f (γ t) ≠ 0) :
    TauCeti.angleDeriv (deriv γ) t =
      ⟪TauCeti.hessianOperator f (γ t) (unitTan f (γ t)), unitTan f (γ t)⟫_ℝ := by
  have hf_at : ContDiffAt ℝ 2 f (γ t) := hf.contDiffAt (hM.mem_nhds hγM)
  have hdγ_t : deriv γ t = hamField f (γ t) := hham.self_of_nhds
  have hgrad_d : HasDerivAt (fun s ↦ gradient f (γ s))
      (TauCeti.hessianOperator f (γ t) (hamField f (γ t))) t := by
    have h := hf_at.hasDerivAt_gradient_comp hγ_diff.hasDerivAt
    rwa [hdγ_t] at h
  have hham_d : HasDerivAt (fun s ↦ hamField f (γ s))
      (Complex.I * TauCeti.hessianOperator f (γ t) (hamField f (γ t))) t := by
    have hfun : (fun s ↦ hamField f (γ s)) = fun s ↦ Complex.I * gradient f (γ s) :=
      funext fun s ↦ hamField_apply f (γ s)
    rw [hfun]
    exact hgrad_d.const_mul Complex.I
  have hdd_t : deriv (deriv γ) t =
      Complex.I * TauCeti.hessianOperator f (γ t) (hamField f (γ t)) :=
    (hham_d.congr_of_eventuallyEq hham).deriv
  have hg_pos : 0 < ‖gradient f (γ t)‖ := norm_pos_iff.mpr hg
  rw [TauCeti.angleDeriv_apply, hdγ_t, hdd_t, norm_hamField, im_conj_mul_eq_inner,
    inner_I_mul_I_mul, real_inner_comm, unitTan_apply, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  field_simp [hg_pos.ne']

/-- Unsigned curvature–Hessian identity along an integral curve of `hamField f`. -/
theorem abs_angleDeriv_deriv_eq_hessian_of_hamField {M : Set ℂ} {f : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hM : IsOpen M) (hf : ContDiffOn ℝ 2 f M) (hγM : γ t ∈ M)
    (hγ_diff : DifferentiableAt ℝ γ t)
    (hham : deriv γ =ᶠ[𝓝 t] fun s ↦ hamField f (γ s))
    (hg : gradient f (γ t) ≠ 0) :
    |TauCeti.angleDeriv (deriv γ) t| =
      |⟪TauCeti.hessianOperator f (γ t) (unitTan f (γ t)), unitTan f (γ t)⟫_ℝ| /
        ‖gradient f (γ t)‖ * ‖deriv γ t‖ := by
  rw [angleDeriv_deriv_eq_hessian_of_hamField hM hf hγM hγ_diff hham hg,
    hham.self_of_nhds, norm_hamField, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]

/-- Operator-norm upper bound on `|angleDeriv (deriv γ) t|` along a regular level curve. -/
theorem abs_angleDeriv_deriv_le_hessian_norm {M : Set ℂ} {f : ℂ → ℝ} {γ : ℝ → ℂ} {t c : ℝ}
    (hM : IsOpen M) (hf : ContDiffOn ℝ 2 f M) (hγM : γ t ∈ M)
    (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 t] fun _ ↦ c)
    (hγ : ContDiffAt ℝ 2 γ t) (hγ' : deriv γ t ≠ 0) (hg : gradient f (γ t) ≠ 0) :
    |TauCeti.angleDeriv (deriv γ) t| ≤
      ‖TauCeti.hessianOperator f (γ t)‖ / ‖gradient f (γ t)‖ * ‖deriv γ t‖ := by
  rw [abs_angleDeriv_deriv_eq_hessian hM hf hγM hlevel hγ hγ' hg]
  set w := (‖deriv γ t‖⁻¹ : ℝ) • deriv γ t
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hγ')),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hγ')]
  have hbound : |⟪TauCeti.hessianOperator f (γ t) w, w⟫_ℝ| ≤ ‖TauCeti.hessianOperator f (γ t)‖ := by
    calc |⟪TauCeti.hessianOperator f (γ t) w, w⟫_ℝ|
        ≤ ‖TauCeti.hessianOperator f (γ t) w‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖TauCeti.hessianOperator f (γ t)‖ * ‖w‖) * ‖w‖ := by
          gcongr; exact (TauCeti.hessianOperator f (γ t)).le_opNorm w
      _ = ‖TauCeti.hessianOperator f (γ t)‖ := by rw [hw_norm]; ring
  gcongr

/-! ### Part 3: Compact regular level-set decomposition -/

/-- If `M ⊆ ℂ` is open and bounded, `f` is continuous on `closure M` and vanishes on `frontier M`,
then for any `c ≠ 0` the level set `M ∩ f ⁻¹' {c}` equals `closure M ∩ f ⁻¹' {c}` and is
compact. -/
theorem isCompact_inter_preimage_singleton {M : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M)
    (hf_cont : ContinuousOn f (closure M)) (hf_bdry : Set.EqOn f 0 (frontier M)) (hc : c ≠ 0) :
    M ∩ f ⁻¹' {c} = closure M ∩ f ⁻¹' {c} ∧ IsCompact (M ∩ f ⁻¹' {c}) := by
  have heq : M ∩ f ⁻¹' {c} = closure M ∩ f ⁻¹' {c} := by
    refine Subset.antisymm (inter_subset_inter_left _ subset_closure) ?_
    rintro z ⟨hz_cl, hfz⟩
    refine ⟨?_, hfz⟩
    by_contra hzM
    exact hc (hfz.symm.trans (hf_bdry ⟨hz_cl, by rwa [hM_open.interior_eq]⟩))
  have hclosed : IsClosed (closure M ∩ f ⁻¹' {c}) :=
    hf_cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_singleton (x := c))
  exact ⟨heq, by
    rw [heq]
    exact hM_bdd.isCompact_closure.of_isClosed_subset hclosed inter_subset_left⟩

private theorem exists_distinct_orbit_reps {N : ℕ} {P : Fin N → Set ℂ}
    (hdisj : ∀ i j, P i = P j ∨ Disjoint (P i) (P j)) :
    ∃ (m : ℕ) (idx : Fin m → Fin N),
      Pairwise (fun i j ↦ Disjoint (P (idx i)) (P (idx j))) ∧
      (⋃ j : Fin m, P (idx j)) = ⋃ i : Fin N, P i := by
  induction N with
  | zero => exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  | succ N ih =>
    obtain ⟨m, idx, hpair, hunion⟩ :=
      ih (P := fun i : Fin N ↦ P i.castSucc) (fun i j ↦ hdisj i.castSucc j.castSucc)
    by_cases hmem : ∃ j : Fin m, P (idx j).castSucc = P (Fin.last N)
    · obtain ⟨j₀, hj₀⟩ := hmem
      refine ⟨m, fun j ↦ (idx j).castSucc, hpair, ?_⟩
      ext z; simp only [mem_iUnion]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨(idx j).castSucc, hj⟩, fun ⟨i, hi⟩ ↦ ?_⟩
      refine Fin.lastCases (fun hlast ↦ ⟨j₀, by rwa [hj₀]⟩) (fun k hk ↦ ?_) i hi
      exact mem_iUnion.mp (hunion ▸ mem_iUnion.mpr ⟨k, hk⟩)
    · push Not at hmem
      refine ⟨m + 1, Fin.snoc (fun j ↦ (idx j).castSucc) (Fin.last N), ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases ?_ ?_ i hij
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun b _ ↦ ?_) j
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
            ((hdisj _ _).resolve_left (hmem b)).symm
        · intro a
          refine Fin.lastCases (fun _ ↦ ?_) (fun b hab ↦ ?_) j
          · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (hdisj _ _).resolve_left (hmem a)
          · simpa only [Fin.snoc_castSucc] using hpair (fun h ↦ hab (congrArg Fin.castSucc h))
      · ext z; simp only [mem_iUnion]
        refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨i, hi⟩ ↦ ?_⟩
        refine Fin.lastCases (fun hlast ↦ ⟨Fin.last m, by simpa only [Fin.snoc_last] using hlast⟩)
          (fun k hk ↦ ?_) i hi
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hunion ▸ mem_iUnion.mpr ⟨k, hk⟩)
        exact ⟨j.castSucc, by simpa only [Fin.snoc_castSucc] using hj⟩

private theorem continuousLinearEquiv_of_nonzero (g₀ : ℂ) (hg₀ : g₀ ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ p : ℝ × ℝ, e p = p.1 • (Complex.I * g₀) + p.2 • g₀ := by
  let fwd : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun p ↦ p.1 • (Complex.I * g₀) + p.2 • g₀
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, mul_smul] }
  let inv : ℂ →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w ↦ ((w / g₀).im, (w / g₀).re)
      map_add' := fun w₁ w₂ ↦ by simp [add_div]
      map_smul' := fun c w ↦ by ext <;> simp [Complex.real_smul, mul_div_assoc] }
  have hli : LeftInverse inv fwd := fun p ↦ by
    have hdiv : (p.1 • (Complex.I * g₀) + p.2 • g₀) / g₀ =
        (p.2 : ℂ) + (p.1 : ℂ) * Complex.I := by
      rw [Complex.real_smul, Complex.real_smul]; field_simp [hg₀]; ring
    ext
    · change ((p.1 • (Complex.I * g₀) + p.2 • g₀) / g₀).im = p.1; rw [hdiv]; simp
    · change ((p.1 • (Complex.I * g₀) + p.2 • g₀) / g₀).re = p.2; rw [hdiv]; simp
  have hri : RightInverse inv fwd := fun w ↦ by
    simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul]
    calc ((w / g₀).im : ℂ) * (Complex.I * g₀) + ((w / g₀).re : ℂ) * g₀
        = (((w / g₀).re : ℂ) + ((w / g₀).im : ℂ) * Complex.I) * g₀ := by ring
      _ = (w / g₀) * g₀ := by rw [Complex.re_add_im]
      _ = w := div_mul_cancel₀ w hg₀
  let leq : (ℝ × ℝ) ≃ₗ[ℝ] ℂ :=
    LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hri) (LinearMap.ext hli)
  exact ⟨leq.toContinuousLinearEquiv, fun _ ↦ rfl⟩

/-- Local flow-box chart around a regular point `z₀ ∈ M ∩ f ⁻¹' {c}` for a global `C¹` flow `Φ`
that agrees with `hamField f` on an open neighborhood `V ⊆ M` of `K = M ∩ f ⁻¹' {c}`. -/
private theorem exists_flowBox_of_regular {M V : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    {w : ℂ → ℂ} {L : ℝ≥0} (hL : LipschitzWith L w)
    (hM_open : IsOpen M) (hf_cd : ContDiffOn ℝ 2 f M)
    (hV_open : IsOpen V) (hK_sub_V : M ∩ f ⁻¹' {c} ⊆ V)
    (hΦ_cd1 : ContDiff ℝ 1 (fun p : ℂ × ℝ ↦ ODE.globalSolution w hL p.1 p.2))
    (hΦ_K : ∀ z ∈ M ∩ f ⁻¹' {c}, ∀ t : ℝ, ODE.globalSolution w hL z t ∈ M ∩ f ⁻¹' {c})
    (hΦ_deriv_ham : ∀ z ∈ M ∩ f ⁻¹' {c}, ∀ t : ℝ,
      HasDerivAt (ODE.globalSolution w hL z) (hamField f (ODE.globalSolution w hL z t)) t)
    (hf_const_on : ∀ (z : ℂ) {a b : ℝ},
      (∀ t ∈ Ioo a b, ODE.globalSolution w hL z t ∈ V) →
      ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
        f (ODE.globalSolution w hL z t₁) = f (ODE.globalSolution w hL z t₂))
    {z₀ : ℂ} (hz₀ : z₀ ∈ M ∩ f ⁻¹' {c}) (hg₀ : gradient f z₀ ≠ 0) :
    ∃ (ε : ℝ) (U : Set ℂ), 0 < ε ∧ IsOpen U ∧ z₀ ∈ U ∧
      U ∩ (M ∩ f ⁻¹' {c}) = ODE.globalSolution w hL z₀ '' Ioo (-ε) ε ∧
      (∀ t ∈ Ioo (-ε) ε, ODE.globalSolution w hL z₀ t = z₀ → t = 0) := by
  let Φ := ODE.globalSolution w hL
  have hΦ_zero : ∀ z, Φ z 0 = z := ODE.globalSolution_zero w hL
  set g₀ : ℂ := gradient f z₀
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Φ (z₀ + p.2 • g₀) p.1
  have hΨ_cd : ContDiff ℝ 1 Ψ :=
    hΦ_cd1.comp ((contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst)
  obtain ⟨e, he⟩ := continuousLinearEquiv_of_nonzero g₀ hg₀
  have hΨ_fd : HasFDerivAt Ψ (e : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) := by
    have hdiff : DifferentiableAt ℝ Ψ (0, 0) := hΨ_cd.differentiable one_ne_zero (0, 0)
    suffices hEq : fderiv ℝ Ψ (0, 0) = (e : (ℝ × ℝ) →L[ℝ] ℂ) by rw [← hEq]; exact hdiff.hasFDerivAt
    have h1 : fderiv ℝ Ψ (0, 0) (1, 0) = Complex.I * g₀ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, (0 : ℝ)) (0 : ℝ) :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, (0 : ℝ)))
        (0 : ℝ) hdiff.hasFDerivAt hlin
      have hdirect : HasDerivAt (fun t : ℝ ↦ Ψ (t, (0 : ℝ))) (Complex.I * g₀) (0 : ℝ) := by
        have hfun : (fun t : ℝ ↦ Ψ (t, (0 : ℝ))) = Φ z₀ := by ext t; simp [Ψ]
        rw [hfun]; simpa [hΦ_zero, hamField_apply] using hΦ_deriv_ham z₀ hz₀ 0
      exact hcomp.unique hdirect
    have h2 : fderiv ℝ Ψ (0, 0) (0, 1) = g₀ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) ((0 : ℝ), 1) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((0 : ℝ), s))
        (0 : ℝ) hdiff.hasFDerivAt hlin
      have hdirect : HasDerivAt (fun s : ℝ ↦ Ψ ((0 : ℝ), s)) g₀ (0 : ℝ) := by
        have hfun : (fun s : ℝ ↦ Ψ ((0 : ℝ), s)) = fun s ↦ z₀ + s • g₀ := by
          ext s; simp [Ψ, hΦ_zero]
        rw [hfun]; simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const g₀).const_add z₀
      exact hcomp.unique hdirect
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • ((0 : ℝ), 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, h1, h2]
    exact (he p).symm
  have hΨ_sfd : HasStrictFDerivAt Ψ (e : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) :=
    hΨ_cd.contDiffAt.hasStrictFDerivAt hΨ_fd one_ne_zero
  let eΨ := hΨ_sfd.toOpenPartialHomeomorph Ψ
  have hΨ_coe : (eΨ : ℝ × ℝ → ℂ) = Ψ := hΨ_sfd.toOpenPartialHomeomorph_coe
  let φ : ℝ → ℝ := fun s ↦ f (z₀ + s • g₀)
  have hφ_cdAt : ContDiffAt ℝ 1 φ (0 : ℝ) := by
    have hlin : ContDiffAt ℝ 1 (fun s : ℝ ↦ z₀ + s • g₀) (0 : ℝ) :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hf1 : ContDiffAt ℝ 1 f (z₀ + (0 : ℝ) • g₀) := by
      simpa using (hf_cd.contDiffAt (hM_open.mem_nhds hz₀.1)).of_le (by norm_num)
    exact hf1.comp (0 : ℝ) hlin
  have hφ_d0 : deriv φ 0 = ‖g₀‖ ^ 2 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + s • g₀) g₀ (0 : ℝ) := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const g₀).const_add z₀
    have hdiff_f : DifferentiableAt ℝ f (z₀ + (0 : ℝ) • g₀) := by
      simpa using (hf_cd.contDiffAt (hM_open.mem_nhds hz₀.1)).differentiableAt (by norm_num)
    have hc := hdiff_f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    simp only [zero_smul, add_zero] at hc
    have hc' : HasDerivAt φ (fderiv ℝ f z₀ g₀) (0 : ℝ) := hc
    rw [hc'.deriv, ← inner_gradient_left, real_inner_self_eq_norm_sq]
  have hpos_dφ : 0 < deriv φ 0 := by rw [hφ_d0]; exact sq_pos_of_pos (norm_pos_iff.mpr hg₀)
  have hcont_dφ : ContinuousAt (deriv φ) 0 := (hφ_cdAt.derivWithin (m := 0) le_rfl).continuousAt
  have hnbhd : eΨ.source ∩ (Ψ ⁻¹' V ∩
      ((fun p : ℝ × ℝ ↦ deriv φ p.2) ⁻¹' Ioi 0 ∩
        (fun p : ℝ × ℝ ↦ p.2) ⁻¹' {s | ContinuousAt φ s})) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine Filter.inter_mem (eΨ.open_source.mem_nhds hΨ_sfd.mem_toOpenPartialHomeomorph_source)
      (Filter.inter_mem ?_ (Filter.inter_mem ?_ ?_))
    · exact hΨ_cd.continuous.continuousAt.preimage_mem_nhds
        (hV_open.mem_nhds (by simpa [Ψ, hΦ_zero] using hK_sub_V hz₀))
    · exact (continuousAt_snd (p := ((0 : ℝ), (0 : ℝ)))).preimage_mem_nhds
        (hcont_dφ.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos_dφ))
    · have hca : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt φ s :=
        (hφ_cdAt.eventually (by simp)).mono fun _ hs ↦ hs.continuousAt
      exact (continuousAt_snd (p := ((0 : ℝ), (0 : ℝ)))).eventually hca
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnbhd
  set B : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (-ε) ε
  have hB_sub_ball : B ⊆ ball ((0 : ℝ), (0 : ℝ)) ε := fun p hp ↦ by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; exact hp.1,
      by rw [Real.dist_eq, sub_zero, abs_lt]; exact hp.2⟩
  have hB_src : B ⊆ eΨ.source := fun p hp ↦ (hε_sub (hB_sub_ball hp)).1
  have hB_V : ∀ p ∈ B, Ψ p ∈ V := fun p hp ↦ (hε_sub (hB_sub_ball hp)).2.1
  have hB_dφ : ∀ s ∈ Ioo (-ε) ε, 0 < deriv φ s := fun s hs ↦
    (hε_sub (hB_sub_ball (show ((0 : ℝ), s) ∈ B from ⟨⟨by linarith, by linarith⟩, hs⟩))).2.2.1
  have hB_contφ : ContinuousOn φ (Ioo (-ε) ε) := fun s hs ↦
    (hε_sub (hB_sub_ball (show ((0 : ℝ), s) ∈ B from ⟨⟨by linarith, by linarith⟩, hs⟩))).2.2.2
      |>.continuousWithinAt
  have hφ_strict : StrictMonoOn φ (Ioo (-ε) ε) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-ε) ε) hB_contφ
      (fun s hs ↦ hB_dφ s (by rwa [interior_Ioo] at hs))
  have hΨ_f : ∀ p ∈ B, f (Ψ p) = φ p.2 := fun p hp ↦ by
    have hin : ∀ t ∈ Ioo (-ε) ε, Φ (z₀ + p.2 • g₀) t ∈ V := fun t ht ↦ hB_V (t, p.2) ⟨ht, hp.2⟩
    simpa [Ψ, φ, hΦ_zero] using
      hf_const_on (z₀ + p.2 • g₀) hin p.1 hp.1 0 ⟨by linarith, by linarith⟩
  have hφ0 : φ 0 = c := by have hfz0 : f z₀ = c := hz₀.2; simp [φ, hfz0]
  set U : Set ℂ := Ψ '' B
  have hU_open : IsOpen U := by
    rw [show U = eΨ '' B by rw [hΨ_coe]]
    exact eΨ.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hB_src
  have hz₀_U : z₀ ∈ U :=
    ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by simp [Ψ, hΦ_zero]⟩
  have hΨ_inj : InjOn Ψ B := by have hinj := eΨ.injOn.mono hB_src; rwa [hΨ_coe] at hinj
  have hU_inter_K : U ∩ (M ∩ f ⁻¹' {c}) = Φ z₀ '' Ioo (-ε) ε := by
    ext w; constructor
    · rintro ⟨⟨p, hp, rfl⟩, hwK⟩
      have hfq : f (Ψ p) = c := hwK.2
      rw [hΨ_f p hp, ← hφ0] at hfq
      have hp2 : p.2 = 0 := hφ_strict.injOn hp.2 ⟨by linarith, by linarith⟩ hfq
      exact ⟨p.1, hp.1, by simp [Ψ, hp2]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨(t, 0), ⟨ht, ⟨by linarith, by linarith⟩⟩, by simp [Ψ]⟩, hΦ_K z₀ hz₀ t⟩
  refine ⟨ε, U, hε, hU_open, hz₀_U, hU_inter_K, fun t ht hret ↦ ?_⟩
  have h1 : Ψ (t, 0) = Ψ (0, 0) := by simpa [Ψ, hΦ_zero] using hret
  exact congrArg Prod.fst (hΨ_inj ⟨ht, ⟨by linarith, by linarith⟩⟩
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ h1)

/-- Pigeonhole periodicity for an autonomous global flow on a compact invariant set covered by
finitely many flow boxes. -/
private theorem exists_minimal_period_of_flowBoxes {K : Set ℂ} {w : ℂ → ℂ} {L : ℝ≥0}
    (hL : LipschitzWith L w) (hΦ_K : ∀ z ∈ K, ∀ t : ℝ, ODE.globalSolution w hL z t ∈ K)
    {N : ℕ} {xCov : Fin N → ℂ} {εCov : Fin N → ℝ} {UCov : Fin N → Set ℂ}
    (hε_pos : ∀ i, 0 < εCov i) (hUCov_cover : K ⊆ ⋃ i, UCov i)
    (hboxInterK : ∀ i, UCov i ∩ K = ODE.globalSolution w hL (xCov i) '' Ioo (-εCov i) (εCov i))
    {z : ℂ} (hz : z ∈ K) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hdisjRet : ∀ t ∈ Ioo (-ε₀) ε₀, ODE.globalSolution w hL z t = z → t = 0) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic (ODE.globalSolution w hL z) T ∧
      InjOn (ODE.globalSolution w hL z) (Ico 0 T) := by
  let Φ := ODE.globalSolution w hL
  have hΦ_zero : ∀ y, Φ y 0 = y := ODE.globalSolution_zero w hL
  have hΦ_add : ∀ y t s, Φ y (t + s) = Φ (Φ y t) s := ODE.globalSolution_add w hL
  set S : ℝ := 2 * (∑ i : Fin N, εCov i) + 1
  have hS_gt : ∀ i : Fin N, 2 * εCov i < S := fun i ↦ by
    have hle : εCov i ≤ ∑ j : Fin N, εCov j :=
      Finset.single_le_sum (fun j _ ↦ (hε_pos j).le) (Finset.mem_univ i)
    linarith
  choose idxBox hidxBox using fun k : Fin (N + 1) ↦
    mem_iUnion.mp (hUCov_cover (hΦ_K z hz ((k : ℝ) * S)))
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt idxBox (by simp)
  obtain ⟨j, k, hjk, hfj, hfk⟩ :
      ∃ j k : Fin (N + 1), j < k ∧ Φ z ((j : ℝ) * S) ∈ UCov (idxBox k₁) ∧
        Φ z ((k : ℝ) * S) ∈ UCov (idxBox k₁) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hidxBox k₁, hfeq ▸ hidxBox k₂⟩
    · exact ⟨k₂, k₁, hgt, hfeq ▸ hidxBox k₂, hidxBox k₁⟩
  set i₀ := idxBox k₁
  obtain ⟨s₁, hs₁, hxj⟩ : Φ z ((j : ℝ) * S) ∈ Φ (xCov i₀) '' Ioo (-εCov i₀) (εCov i₀) := by
    rw [← hboxInterK i₀]; exact ⟨hfj, hΦ_K z hz _⟩
  obtain ⟨s₂, hs₂, hxk⟩ : Φ z ((k : ℝ) * S) ∈ Φ (xCov i₀) '' Ioo (-εCov i₀) (εCov i₀) := by
    rw [← hboxInterK i₀]; exact ⟨hfk, hΦ_K z hz _⟩
  set t_ret : ℝ := ((k : ℝ) - (j : ℝ)) * S - (s₂ - s₁)
  have ht_ret_pos : 0 < t_ret := by
    have hkj1 : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
      have hnat : (j : ℕ) + 1 ≤ (k : ℕ) := hjk
      have hreal : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hS_pos : 0 < S := lt_trans (by linarith [hε_pos i₀]) (hS_gt i₀)
    have hmul : S ≤ ((k : ℝ) - (j : ℝ)) * S := by nlinarith
    linarith [hS_gt i₀, hs₁.1, hs₂.2]
  have hret_eq : Φ z t_ret = z := by
    have h1 : Φ (Φ (xCov i₀) s₁) (s₂ - s₁) = Φ (xCov i₀) s₂ := by rw [← hΦ_add]; congr 1; ring
    rw [hxj, hxk, ← hΦ_add] at h1
    have h2 := congrArg (fun a ↦ Φ a (-((j : ℝ) * S + (s₂ - s₁)))) h1
    rw [← hΦ_add, ← hΦ_add] at h2
    have harg1 : (j : ℝ) * S + (s₂ - s₁) + -((j : ℝ) * S + (s₂ - s₁)) = 0 := by ring
    have harg2 : (k : ℝ) * S + -((j : ℝ) * S + (s₂ - s₁)) = t_ret := by dsimp [t_ret]; ring
    rw [harg1, harg2, hΦ_zero] at h2
    exact h2.symm
  set Rset : Set ℝ := {t : ℝ | 0 < t ∧ Φ z t = z}
  have hR_ne : Rset.Nonempty := ⟨t_ret, ht_ret_pos, hret_eq⟩
  have hR_bdd : ∀ t ∈ Rset, ε₀ ≤ t := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    exact ht.1.ne' (hdisjRet t ⟨by linarith [ht.1, hε₀], hlt⟩ ht.2)
  set T : ℝ := sInf Rset
  have hT_pos : 0 < T := lt_of_lt_of_le hε₀ (le_csInf hR_ne hR_bdd)
  have hT_ret : Φ z T = z := by
    have hcl_mem : T ∈ closure Rset := csInf_mem_closure hR_ne ⟨ε₀, hR_bdd⟩
    have hcl_eq : IsClosed {t : ℝ | Φ z t = z} :=
      isClosed_eq (ODE.continuous_globalSolution_apply w hL z) continuous_const
    exact hcl_eq.closure_subset_iff.mpr (fun (_ : ℝ) (ht : _ ∈ Rset) ↦ ht.2) hcl_mem
  have hT_per : Function.Periodic (Φ z) T := fun t ↦ by rw [add_comm, hΦ_add, hT_ret]
  have hT_inj : InjOn (Φ z) (Ico 0 T) := by
    intro t₁ ht₁ t₂ ht₂ h12
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : Φ z (t₂ - t₁) = z := by
        have h := congrArg (fun a ↦ Φ a (-t₁)) h12
        rw [← hΦ_add, ← hΦ_add, add_neg_cancel, hΦ_zero] at h
        simpa [sub_eq_add_neg] using h.symm
      have hle : T ≤ t₂ - t₁ := csInf_le ⟨ε₀, hR_bdd⟩ ⟨sub_pos.mpr hlt, hdiff⟩
      linarith [ht₁.1, ht₂.2]
    · have hdiff : Φ z (t₁ - t₂) = z := by
        have h := congrArg (fun a ↦ Φ a (-t₂)) h12
        rw [← hΦ_add, ← hΦ_add, add_neg_cancel, hΦ_zero] at h
        simpa [sub_eq_add_neg] using h
      have hle : T ≤ t₁ - t₂ := csInf_le ⟨ε₀, hR_bdd⟩ ⟨sub_pos.mpr hgt, hdiff⟩
      linarith [ht₂.1, ht₁.2]
  exact ⟨T, hT_pos, hT_per, hT_inj⟩

/-- **Compact regular level-set decomposition**: for a `C²` function `f : ℂ → ℝ` on a bounded open
set `M ⊆ ℂ` extending continuously to `closure M` and vanishing on `frontier M`, every nonzero
regular level set `M ∩ f ⁻¹' {c}` is a finite disjoint union of `C²` periodic simple closed
integral curves of `hamField f`. -/
theorem exists_regularLevelSet_decomp {M : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M)
    (hf_cont : ContinuousOn f (closure M)) (hf_cd : ContDiffOn ℝ 2 f M)
    (hf_bdry : Set.EqOn f 0 (frontier M)) (hc : c ≠ 0)
    (hreg : ∀ z ∈ M, f z = c → gradient f z ≠ 0) :
    ∃ (n : ℕ) (T : Fin n → ℝ) (γ : Fin n → ℝ → ℂ),
      (∀ i, 0 < T i) ∧
      (∀ i, ContDiff ℝ 2 (γ i) ∧ Function.Periodic (γ i) (T i) ∧ InjOn (γ i) (Ico 0 (T i))) ∧
      (∀ i t, γ i t ∈ M ∧ f (γ i t) = c ∧ HasDerivAt (γ i) (hamField f (γ i t)) t) ∧
      Pairwise (fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j))) ∧
      (⋃ i, γ i '' Icc 0 (T i)) = M ∩ f ⁻¹' {c} := by
  set K : Set ℂ := M ∩ f ⁻¹' {c}
  have hK_cpt : IsCompact K :=
    (isCompact_inter_preimage_singleton hM_open hM_bdd hf_cont hf_bdry hc).2
  have hK_sub_M : K ⊆ M := inter_subset_left
  obtain ⟨w, hw_cd, hw_supp, -, -, hw_eq⟩ :=
    (contDiffOn_hamField hM_open hf_cd).exists_contDiff_eventuallyEq_on_isCompact
      hK_cpt hM_open hK_sub_M
  obtain ⟨L, hL⟩ := hw_cd.lipschitzWith_of_hasCompactSupport hw_supp (by simp)
  have hV_ex : ∀ z ∈ K, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ M ∧
      ∀ y ∈ U, w y = hamField f y := fun z hz ↦ by
    have hmem : M ∩ {y | w y = hamField f y} ∈ 𝓝 z :=
      Filter.inter_mem (hM_open.mem_nhds (hK_sub_M hz)) (hw_eq z hz)
    obtain ⟨U, hU_sub, hU_op, hzU⟩ := _root_.mem_nhds_iff.mp hmem
    exact ⟨U, hU_op, hzU, hU_sub.trans inter_subset_left, fun y hy ↦ (hU_sub hy).2⟩
  choose V_pt hV_op hV_mem hV_subM hV_eq using hV_ex
  set V : Set ℂ := ⋃ z : K, V_pt z.1 z.2
  have hV_open : IsOpen V := isOpen_iUnion fun z ↦ hV_op z.1 z.2
  have hK_sub_V : K ⊆ V := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hV_mem z hz⟩
  have hV_sub_M : V ⊆ M := iUnion_subset fun z ↦ hV_subM z.1 z.2
  have hw_on_V : ∀ z ∈ V, w z = hamField f z := fun z hz ↦ by
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz; exact hV_eq a.1 a.2 z ha
  let Φ : ℂ → ℝ → ℂ := ODE.globalSolution w hL
  have hΦ_cd1 : ContDiff ℝ 1 (fun p : ℂ × ℝ ↦ Φ p.1 p.2) := by
    have hw_cd' : ContDiff ℝ ((0 : ℕ∞) + 1) w := by simpa using hw_cd
    simpa using ODE.contDiff_globalSolution (n := (0 : ℕ∞)) w hL hw_cd'
  have hΦ_zero : ∀ z, Φ z 0 = z := ODE.globalSolution_zero w hL
  have hΦ_add : ∀ z t s, Φ z (t + s) = Φ (Φ z t) s := ODE.globalSolution_add w hL
  have hΦ_deriv : ∀ z t, HasDerivAt (Φ z) (w (Φ z t)) t := ODE.hasDerivAt_globalSolution w hL
  have hf_const_on : ∀ (z : ℂ) {a b : ℝ}, (∀ t ∈ Ioo a b, Φ z t ∈ V) →
      ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, f (Φ z t₁) = f (Φ z t₂) := by
    intro z a b hV t₁ ht₁ t₂ ht₂
    have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ f (Φ z s)) 0 t := fun t ht ↦ by
      have hdiff_f : DifferentiableAt ℝ f (Φ z t) :=
        (hf_cd.contDiffAt (hM_open.mem_nhds (hV_sub_M (hV t ht)))).differentiableAt (by norm_num)
      have hcomp := hdiff_f.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv z t)
      rwa [hw_on_V _ (hV t ht), fderiv_apply_hamField hdiff_f] at hcomp
    have hlt_eq : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, s₁ < s₂ →
        f (Φ z s₁) = f (Φ z s₂) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
      have hsub : Icc s₁ s₂ ⊆ Ioo a b := fun t ht ↦
        ⟨lt_of_lt_of_le hs₁.1 ht.1, lt_of_le_of_lt ht.2 hs₂.2⟩
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f (Φ z s)) (fun _ ↦ 0) hlt
        (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht)))
      rw [eq_comm, div_eq_zero_iff] at hslope
      linarith [hslope.resolve_right (sub_ne_zero.mpr hlt.ne')]
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact hlt_eq t₁ ht₁ t₂ ht₂ hlt
    · rfl
    · exact (hlt_eq t₂ ht₂ t₁ ht₁ hgt).symm
  have hΦ_K : ∀ z ∈ K, ∀ t : ℝ, Φ z t ∈ K := by
    intro z hz
    set A : Set ℝ := {t : ℝ | Φ z t ∈ K}
    have hA_cl : IsClosed A :=
      hK_cpt.isClosed.preimage (ODE.continuous_globalSolution_apply w hL z)
    have hA_op : IsOpen A := by
      rw [Metric.isOpen_iff]
      intro t₀ ht₀
      have hpre : Φ z ⁻¹' V ∈ 𝓝 t₀ :=
        (ODE.continuous_globalSolution_apply w hL z).continuousAt.preimage_mem_nhds
          (hV_open.mem_nhds (hK_sub_V ht₀))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have hin : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), Φ z s ∈ V := fun s hs ↦
        hδ_sub (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have ht_ioo : t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
        rw [mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨hV_sub_M (hin t ht_ioo),
        (hf_const_on z hin t ht_ioo t₀ ⟨by linarith, by linarith⟩).trans ht₀.2⟩
    have hA_eq : A = univ := (isClopen_iff.mp ⟨hA_cl, hA_op⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨0, by simp [A, hΦ_zero, hz]⟩)
    intro t; exact eq_univ_iff_forall.mp hA_eq t
  have hΦ_deriv_ham : ∀ z ∈ K, ∀ t : ℝ, HasDerivAt (Φ z) (hamField f (Φ z t)) t := by
    intro z hz t; simpa [hw_on_V _ (hK_sub_V (hΦ_K z hz t))] using hΦ_deriv z t
  choose boxEps boxU hboxEps hboxOpen hboxMem hboxInterK hboxDisjRet using fun z₀ hz₀ ↦
    exists_flowBox_of_regular hL hM_open hf_cd hV_open hK_sub_V hΦ_cd1 hΦ_K hΦ_deriv_ham
      hf_const_on hz₀ (hreg z₀ hz₀.1 hz₀.2)
  obtain ⟨finCov, hfinCov⟩ := hK_cpt.elim_finite_subcover (fun z : K ↦ boxU z.1 z.2)
    (fun z ↦ hboxOpen z.1 z.2) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hboxMem z hz⟩)
  set N : ℕ := finCov.card
  let eCov : Fin N ≃ finCov := finCov.equivFin.symm
  let xCov : Fin N → ℂ := fun i ↦ (eCov i).1.1
  have hxCov_K : ∀ i : Fin N, xCov i ∈ K := fun i ↦ (eCov i).1.2
  let εCov : Fin N → ℝ := fun i ↦ boxEps (xCov i) (hxCov_K i)
  let UCov : Fin N → Set ℂ := fun i ↦ boxU (xCov i) (hxCov_K i)
  have hUCov_cover : K ⊆ ⋃ i : Fin N, UCov i := fun z hz ↦ by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hfinCov hz)
    refine mem_iUnion.mpr ⟨finCov.equivFin ⟨a, ha⟩, ?_⟩
    simpa [UCov, xCov, eCov] using hza
  have horb_disj : ∀ i j : Fin N,
      Set.range (Φ (xCov i)) = Set.range (Φ (xCov j)) ∨
        Disjoint (Set.range (Φ (xCov i))) (Set.range (Φ (xCov j))) := by
    intro i j
    by_cases hmeet : (Set.range (Φ (xCov i)) ∩ Set.range (Φ (xCov j))).Nonempty
    · left
      obtain ⟨p, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hmeet
      have hshift : ∀ t : ℝ, Φ (xCov i) t = Φ (xCov j) (t₂ + (t - t₁)) := fun t ↦ by
        calc Φ (xCov i) t = Φ (Φ (xCov i) t₁) (t - t₁) := by rw [← hΦ_add]; congr 1; ring
          _ = Φ (Φ (xCov j) t₂) (t - t₁) := by rw [ht₁, ht₂]
          _ = Φ (xCov j) (t₂ + (t - t₁)) := (hΦ_add _ _ _).symm
      ext q; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t₂ + (t - t₁), (hshift t).symm⟩
      · rintro ⟨s, rfl⟩; exact ⟨s - t₂ + t₁, by rw [hshift]; congr 1; ring⟩
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)
  obtain ⟨n, idx, hidx_disj, hidx_union⟩ := exists_distinct_orbit_reps horb_disj
  let γ : Fin n → ℝ → ℂ := fun i ↦ Φ (xCov (idx i))
  choose T hT_pos hT_per hT_inj using fun i : Fin n ↦
    exists_minimal_period_of_flowBoxes hL hΦ_K (fun j ↦ hboxEps (xCov j) (hxCov_K j)) hUCov_cover
      (fun j ↦ hboxInterK (xCov j) (hxCov_K j)) (hxCov_K (idx i))
      (hboxEps (xCov (idx i)) (hxCov_K (idx i))) (hboxDisjRet (xCov (idx i)) (hxCov_K (idx i)))
  have hγ_cd2 : ∀ i, ContDiff ℝ 2 (γ i) := fun i ↦ by
    have hγ1 : ContDiff ℝ 1 (γ i) := hΦ_cd1.comp (contDiff_const.prodMk contDiff_id)
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hγ1.differentiable one_ne_zero, by simp, ?_⟩
    have hd_eq : deriv (γ i) = w ∘ γ i := funext fun t ↦ (hΦ_deriv (xCov (idx i)) t).deriv
    rw [hd_eq]; exact hw_cd.comp hγ1
  have hγ_img_eq_range : ∀ i, γ i '' Icc 0 (T i) = Set.range (γ i) := fun i ↦ by
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨t, rfl⟩
    have hfl : t - (⌊t / T i⌋ : ℝ) * T i ∈ Ico 0 (T i) := by
      have h1 := Int.floor_le (t / T i)
      have h2 := Int.lt_floor_add_one (t / T i)
      rw [le_div_iff₀ (hT_pos i)] at h1; rw [div_lt_iff₀ (hT_pos i)] at h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨t - (⌊t / T i⌋ : ℝ) * T i, Ico_subset_Icc_self hfl, ?_⟩
    simpa [sub_eq_add_neg, neg_mul] using (hT_per i).int_mul (-⌊t / T i⌋) t
  refine ⟨n, T, γ, hT_pos, fun i ↦ ⟨hγ_cd2 i, hT_per i, hT_inj i⟩,
    fun i t ↦ ⟨(hΦ_K _ (hxCov_K (idx i)) t).1, (hΦ_K _ (hxCov_K (idx i)) t).2,
      hΦ_deriv_ham _ (hxCov_K (idx i)) t⟩,
    fun i j hij ↦ by dsimp only; rw [hγ_img_eq_range i, hγ_img_eq_range j]; exact hidx_disj hij, ?_⟩
  simp_rw [hγ_img_eq_range]
  change (⋃ i : Fin n, Set.range (Φ (xCov (idx i)))) = K
  rw [hidx_union]
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun z hz ↦ ?_
  · rintro _ ⟨t, rfl⟩; exact hΦ_K (xCov i) (hxCov_K i) t
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hUCov_cover hz)
    obtain ⟨t, _, rfl⟩ : z ∈ Φ (xCov i) '' Ioo (-εCov i) (εCov i) := by
      rw [← hboxInterK (xCov i) (hxCov_K i)]; exact ⟨hi, hz⟩
    exact mem_iUnion.mpr ⟨i, ⟨t, rfl⟩⟩

/-! ### Part 4: Component count, curvature Hausdorff integral, and persistence -/

/-- The number of curves `n` in any decomposition of `S : Set ℂ` into pairwise disjoint continuous
images of compact intervals `[0, T i]` (`T i > 0`) equals the cardinality of
`ConnectedComponents ↥S` (which is finite). -/
theorem numCurves_eq_natCard_connectedComponents {S : Set ℂ} {n : ℕ} {T : Fin n → ℝ}
    {γ : Fin n → ℝ → ℂ} (hT : ∀ i, 0 < T i) (hcont : ∀ i, Continuous (γ i))
    (hdisj : Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j)))
    (hunion : (⋃ i, γ i '' Icc 0 (T i)) = S) :
    Finite (ConnectedComponents ↥S) ∧ n = Nat.card (ConnectedComponents ↥S) := by
  have hsub : ∀ i : Fin n, γ i '' Icc 0 (T i) ⊆ S := fun i ↦
    hunion ▸ subset_iUnion (fun j ↦ γ j '' Icc 0 (T j)) i
  let f : Fin n → ConnectedComponents ↥S := fun i ↦
    ConnectedComponents.mk ⟨γ i 0, hsub i ⟨0, left_mem_Icc.mpr (hT i).le, rfl⟩⟩
  have hconn_img : ∀ i : Fin n,
      IsConnected (((↑) : ↥S → ℂ) ⁻¹' (γ i '' Icc 0 (T i))) := fun i ↦ by
    let g : ↥(Icc 0 (T i)) → ↥S := fun t ↦ ⟨γ i t.1, hsub i ⟨t.1, t.2, rfl⟩⟩
    have hg_cont : Continuous g := ((hcont i).comp continuous_subtype_val).subtype_mk _
    have : ConnectedSpace ↥(Icc 0 (T i)) := Subtype.connectedSpace (isConnected_Icc (hT i).le)
    have heq : ((↑) : ↥S → ℂ) ⁻¹' (γ i '' Icc 0 (T i)) = g '' univ := by
      ext ⟨z, hz⟩
      simp only [mem_preimage, mem_image, mem_univ, true_and, Subtype.exists, g, Subtype.mk.injEq]
      exact ⟨fun ⟨t, ht, htz⟩ ↦ ⟨t, ht, htz⟩, fun ⟨t, ht, htz⟩ ↦ ⟨t, ht, htz⟩⟩
    rw [heq]
    exact isConnected_univ.image g hg_cont.continuousOn
  have hcl_img : ∀ i : Fin n, IsClosed (((↑) : ↥S → ℂ) ⁻¹' (γ i '' Icc 0 (T i))) := fun i ↦
    (isCompact_Icc.image (hcont i)).isClosed.preimage continuous_subtype_val
  have hop_img : ∀ i : Fin n, IsOpen (((↑) : ↥S → ℂ) ⁻¹' (γ i '' Icc 0 (T i))) := fun i ↦ by
    have hcompl : (((↑) : ↥S → ℂ) ⁻¹' (γ i '' Icc 0 (T i)))ᶜ =
        ⋃ j ∈ ({i}ᶜ : Set (Fin n)), ((↑) : ↥S → ℂ) ⁻¹' (γ j '' Icc 0 (T j)) := by
      ext ⟨z, hz⟩
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_singleton_iff]
      constructor
      · intro hni
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hunion.symm ▸ hz)
        exact ⟨j, fun hji ↦ hni (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hi
        exact Set.disjoint_left.mp (hdisj hji) hj hi
    rw [← isClosed_compl_iff, hcompl]
    exact (Set.toFinite ({i}ᶜ : Set (Fin n))).isClosed_biUnion fun j _ ↦ hcl_img j
  have hbij : Bijective f := by
    constructor
    · intro i j hij
      by_contra hne_ij
      have hcc := ConnectedComponents.coe_eq_coe'.mp hij
      have hsub_clopen : connectedComponent
          (⟨γ j 0, hsub j ⟨0, left_mem_Icc.mpr (hT j).le, rfl⟩⟩ : ↥S) ⊆
          ((↑) : ↥S → ℂ) ⁻¹' (γ j '' Icc 0 (T j)) :=
        IsClopen.connectedComponent_subset ⟨hcl_img j, hop_img j⟩
          ⟨0, left_mem_Icc.mpr (hT j).le, rfl⟩
      exact Set.disjoint_left.mp (hdisj hne_ij) ⟨0, left_mem_Icc.mpr (hT i).le, rfl⟩
        (hsub_clopen hcc)
    · intro c
      obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion.symm ▸ hz)
      refine ⟨i, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
      exact (hconn_img i).isPreconnected.subset_connectedComponent hi
        ⟨0, left_mem_Icc.mpr (hT i).le, rfl⟩
  have heq : Fin n ≃ ConnectedComponents ↥S := Equiv.ofBijective f hbij
  refine ⟨Finite.of_equiv (Fin n) heq, ?_⟩
  rw [← Nat.card_congr heq, Nat.card_fin]

private theorem lipschitzOnWith_of_contDiff_one {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContDiff ℝ 1 γ) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) := by
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hd_cont.continuousOn
  set K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hγ.differentiable one_ne_zero x)
      (fun x hx ↦ ?_) (convex_Icc a b)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC x hx).trans (le_max_left _ _)

/-- **Area-formula identity for total absolute curvature of a regular level set**: the sum of the
Lebesgue integrals of `|angleDeriv (deriv (γ i)) t|` over `[0, T i]` equals the `1`-dimensional
Hausdorff integral of `|⟪Hess f z (unitTan f z), unitTan f z⟫| / ‖∇f z‖` over `M ∩ f ⁻¹' {c}`. -/
theorem sum_lintegral_abs_angleDeriv_eq_lintegral_levelSet {M : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    {n : ℕ} {T : Fin n → ℝ} {γ : Fin n → ℝ → ℂ}
    (hM_open : IsOpen M) (hf_cd : ContDiffOn ℝ 2 f M)
    (hreg : ∀ z ∈ M, f z = c → gradient f z ≠ 0)
    (hγ_reg : ∀ i, ContDiff ℝ 2 (γ i) ∧ Function.Periodic (γ i) (T i) ∧
      InjOn (γ i) (Ico 0 (T i)))
    (hγ_ham : ∀ i t, γ i t ∈ M ∧ f (γ i t) = c ∧ HasDerivAt (γ i) (hamField f (γ i t)) t)
    (hdisj : Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j)))
    (hunion : (⋃ i, γ i '' Icc 0 (T i)) = M ∩ f ⁻¹' {c}) :
    (∑ i : Fin n, ∫⁻ t in Icc 0 (T i), ENNReal.ofReal |TauCeti.angleDeriv (deriv (γ i)) t|) =
      ∫⁻ z in M ∩ f ⁻¹' {c},
        ENNReal.ofReal (|⟪TauCeti.hessianOperator f z (unitTan f z), unitTan f z⟫_ℝ| /
          ‖gradient f z‖) ∂μHE[1] := by
  let κ : ℂ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|⟪TauCeti.hessianOperator f z (unitTan f z), unitTan f z⟫_ℝ| /
      ‖gradient f z‖)
  have hsingle : ∀ i : Fin n,
      (∫⁻ t in Icc 0 (T i), ENNReal.ofReal |TauCeti.angleDeriv (deriv (γ i)) t|) =
        ∫⁻ z in γ i '' Icc 0 (T i), κ z ∂μHE[1] := by
    intro i
    have hγ1 : ContDiff ℝ 1 (γ i) := (hγ_reg i).1.of_le (by norm_num)
    obtain ⟨K, hK⟩ := lipschitzOnWith_of_contDiff_one (a := 0) (b := T i) hγ1
    have hderiv_eq : ∀ t, deriv (γ i) t = hamField f (γ i t) := fun t ↦ (hγ_ham i t).2.2.deriv
    have hang_eq : ∀ t, |TauCeti.angleDeriv (deriv (γ i)) t| =
        ‖deriv (γ i) t‖ *
          (|⟪TauCeti.hessianOperator f (γ i t) (unitTan f (γ i t)),
              unitTan f (γ i t)⟫_ℝ| / ‖gradient f (γ i t)‖) := fun t ↦ by
      have hg : gradient f (γ i t) ≠ 0 := hreg _ (hγ_ham i t).1 (hγ_ham i t).2.1
      have hpos : 0 < ‖gradient f (γ i t)‖ := norm_pos_iff.mpr hg
      rw [angleDeriv_deriv_eq_hessian_of_hamField hM_open hf_cd (hγ_ham i t).1
        (hγ1.differentiable one_ne_zero t) (.of_forall hderiv_eq) hg,
        hderiv_eq, norm_hamField]
      field_simp [hpos.ne']
    have hmeas_g : Measurable (fun t ↦ κ (γ i t)) := by
      have hcont : Continuous (fun t ↦
          |⟪TauCeti.hessianOperator f (γ i t) (unitTan f (γ i t)), unitTan f (γ i t)⟫_ℝ| /
            ‖gradient f (γ i t)‖) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hf_at : ContDiffAt ℝ 2 f (γ i t) :=
          hf_cd.contDiffAt (hM_open.mem_nhds (hγ_ham i t).1)
        have hH_c : ContinuousAt (TauCeti.hessianOperator f) (γ i t) :=
          (hf_at.contDiffAt_hessianOperator (m := 0) (by norm_num)).continuousAt
        have hg_c : ContinuousAt (gradient f) (γ i t) :=
          (hf_at.gradient_right (m := 0) (by norm_num)).continuousAt
        have hg_ne : gradient f (γ i t) ≠ 0 := hreg _ (hγ_ham i t).1 (hγ_ham i t).2.1
        have hu_c : ContinuousAt (unitTan f) (γ i t) := by
          have hfun : unitTan f = fun z ↦ (‖gradient f z‖⁻¹ : ℝ) • (Complex.I * gradient f z) :=
            funext fun z ↦ by rw [unitTan_apply, hamField_apply]
          rw [hfun]
          exact (hg_c.norm.inv₀ (norm_ne_zero_iff.mpr hg_ne)).smul (continuousAt_const.mul hg_c)
        have hγ_c : ContinuousAt (γ i) t := hγ1.continuous.continuousAt
        exact (((hH_c.comp hγ_c).clm_apply (hu_c.comp hγ_c)).inner (hu_c.comp hγ_c)).abs.div
          (hg_c.comp hγ_c).norm (norm_ne_zero_iff.mpr hg_ne)
      exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
    have harea := hK.lintegral_enorm_deriv_mul_eq_lintegral_tsum hmeas_g
    have hlhs : (∫⁻ t in Icc 0 (T i), ENNReal.ofReal |TauCeti.angleDeriv (deriv (γ i)) t|) =
        ∫⁻ t in Icc 0 (T i), ‖deriv (γ i) t‖ₑ * κ (γ i t) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [hang_eq t, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    rw [hlhs, harea]
    have hae : (fun y : ℂ ↦ ∑' t : ↥(Icc 0 (T i) ∩ γ i ⁻¹' {y}), κ (γ i t.1)) =ᵐ[μHE[1]]
        (γ i '' Icc 0 (T i)).indicator κ := by
      have hsing : μHE[1] ({γ i 0} : Set ℂ) = 0 := by
        rw [Measure.euclideanHausdorffMeasure_one]
        have := Measure.nullSingletonClass_hausdorff ℂ (d := 1) one_pos
        exact measure_singleton (γ i 0)
      filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy_ne
      have hy_ne0 : y ≠ γ i 0 := by simpa using hy_ne
      by_cases hy : y ∈ γ i '' Icc 0 (T i)
      · rw [Set.indicator_of_mem hy]
        obtain ⟨t₀, ht₀_icc, rfl⟩ := hy
        have ht₀_ico : t₀ ∈ Ico 0 (T i) :=
          ⟨ht₀_icc.1, lt_of_le_of_ne ht₀_icc.2 fun hEq ↦
            hy_ne0 (by rw [hEq]; simpa using (hγ_reg i).2.1 0)⟩
        have huniq : ∀ t : ↥(Icc 0 (T i) ∩ γ i ⁻¹' {γ i t₀}), t = ⟨t₀, ht₀_icc, rfl⟩ := by
          rintro ⟨t, ht_icc, ht_eq⟩
          have ht_ico : t ∈ Ico 0 (T i) :=
            ⟨ht_icc.1, lt_of_le_of_ne ht_icc.2 fun hEq ↦
              hy_ne0 (by rw [← ht_eq, hEq]; simpa using (hγ_reg i).2.1 0)⟩
          exact Subtype.ext ((hγ_reg i).2.2 ht_ico ht₀_ico ht_eq)
        rw [tsum_eq_single (⟨t₀, ht₀_icc, rfl⟩ : ↥(Icc 0 (T i) ∩ γ i ⁻¹' {γ i t₀}))
          fun t ht ↦ absurd (huniq t) ht]
      · rw [Set.indicator_of_notMem hy]
        have : IsEmpty ↥(Icc 0 (T i) ∩ γ i ⁻¹' {y}) :=
          ⟨fun ⟨t, ht_icc, ht_eq⟩ ↦ hy ⟨t, ht_icc, ht_eq⟩⟩
        rw [tsum_empty]
    rw [lintegral_congr_ae hae,
      lintegral_indicator (isCompact_Icc.image hγ1.continuous).isClosed.measurableSet]
  simp_rw [hsingle]
  rw [← hunion,
    lintegral_iUnion (fun i ↦ (isCompact_Icc.image (hγ_reg i).1.continuous).isClosed.measurableSet)
      hdisj, tsum_fintype]

/-- **Component-count curvature lower bound**: for a `C²` function `f : ℂ → ℝ` on a bounded open
set `M ⊆ ℂ` extending continuously to `closure M` and vanishing on `frontier M`, at every nonzero
regular value `c`, `2π` times the number of connected components of `M ∩ f ⁻¹' {c}` is bounded
above by the `1`-dimensional Hausdorff integral of `|⟪Hess f (unitTan f), unitTan f⟫| / ‖∇f‖`. -/
theorem two_pi_mul_card_le_lintegral_levelSet {M : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M)
    (hf_cont : ContinuousOn f (closure M)) (hf_cd : ContDiffOn ℝ 2 f M)
    (hf_bdry : Set.EqOn f 0 (frontier M)) (hc : c ≠ 0)
    (hreg : ∀ z ∈ M, f z = c → gradient f z ≠ 0) :
    ENNReal.ofReal (2 * Real.pi) *
        (Nat.card (ConnectedComponents ↥(M ∩ f ⁻¹' {c})) : ℝ≥0∞) ≤
      ∫⁻ z in M ∩ f ⁻¹' {c},
        ENNReal.ofReal (|⟪TauCeti.hessianOperator f z (unitTan f z), unitTan f z⟫_ℝ| /
          ‖gradient f z‖) ∂μHE[1] := by
  obtain ⟨n, T, γ, hT, hγ_reg, hγ_ham, hdisj, hunion⟩ :=
    exists_regularLevelSet_decomp hM_open hM_bdd hf_cont hf_cd hf_bdry hc hreg
  have hcard : n = Nat.card (ConnectedComponents ↥(M ∩ f ⁻¹' {c})) :=
    (numCurves_eq_natCard_connectedComponents hT (fun i ↦ (hγ_reg i).1.continuous) hdisj hunion).2
  rw [← hcard, ← sum_lintegral_abs_angleDeriv_eq_lintegral_levelSet
    hM_open hf_cd hreg hγ_reg hγ_ham hdisj hunion]
  have hterm : ∀ i : Fin n,
      ENNReal.ofReal (2 * Real.pi) ≤
        ∫⁻ t in Icc 0 (T i), ENNReal.ofReal |TauCeti.angleDeriv (deriv (γ i)) t| := by
    intro i
    have hγ1 : ContDiff ℝ 1 (γ i) := (hγ_reg i).1.of_le (by norm_num)
    have hderiv_ne : ∀ t, deriv (γ i) t ≠ 0 := fun t ↦ by
      rw [(hγ_ham i t).2.2.deriv, hamField_apply]
      exact mul_ne_zero Complex.I_ne_zero (hreg _ (hγ_ham i t).1 (hγ_ham i t).2.1)
    have hhopf := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign
      (hT i) (hγ_reg i).1 (hγ_reg i).2.1 hderiv_ne (hγ_reg i).2.2
    have hγ_ac : AbsolutelyContinuousOnInterval (γ i) 0 (T i) := by
      obtain ⟨K, hK⟩ := lipschitzOnWith_of_contDiff_one (a := 0) (b := T i) hγ1
      rw [← uIcc_of_le (hT i).le] at hK
      exact hK.absolutelyContinuousOnInterval
    have hclosed : γ i 0 = γ i (T i) := by simpa using ((hγ_reg i).2.1 0).symm
    have hjs_abs : |(Contour.jordanSign (γ i) 0 (T i) : ℝ)| = 1 := by
      rcases hγ_ac.jordanSign_eq_one_or_neg_one (hT i) hclosed (hγ_reg i).2.2 with h1 | hn1
      · simp [h1]
      · simp [hn1]
    have hturn_abs : 2 * Real.pi = |TauCeti.turningIntegral (γ i) 0 (T i)| := by
      rw [hhopf, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), hjs_abs, mul_one]
    have hang_cont : Continuous (TauCeti.angleDeriv (deriv (γ i))) := by
      have hdγ1 : ContDiff ℝ 1 (deriv (γ i)) := (contDiff_succ_iff_deriv.mp (hγ_reg i).1).2.2
      have heq : TauCeti.angleDeriv (deriv (γ i)) = fun t ↦
          ((starRingEnd ℂ (deriv (γ i) t)) * deriv (deriv (γ i)) t).im / ‖deriv (γ i) t‖ ^ 2 :=
        funext (TauCeti.angleDeriv_apply (deriv (γ i)))
      rw [heq]
      exact (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp (hγ1.continuous_deriv le_rfl)).mul
          (hdγ1.continuous_deriv le_rfl))).div
        ((hγ1.continuous_deriv le_rfl).norm.pow 2)
        fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hderiv_ne t))
    have hle_real : 2 * Real.pi ≤ ∫ t in Icc 0 (T i), |TauCeti.angleDeriv (deriv (γ i)) t| := by
      rw [hturn_abs, TauCeti.turningIntegral_def,
        intervalIntegral.integral_of_le (hT i).le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact abs_integral_le_integral_abs
    have hint : IntegrableOn (fun t ↦ |TauCeti.angleDeriv (deriv (γ i)) t|) (Icc 0 (T i)) :=
      hang_cont.abs.continuousOn.integrableOn_compact isCompact_Icc
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle_real
  calc ENNReal.ofReal (2 * Real.pi) * (n : ℝ≥0∞)
      = ∑ _i : Fin n, ENNReal.ofReal (2 * Real.pi) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin n, ∫⁻ t in Icc 0 (T i), ENNReal.ofReal |TauCeti.angleDeriv (deriv (γ i)) t| :=
          Finset.sum_le_sum fun i _ ↦ hterm i

/-- Operator-norm form of `two_pi_mul_card_le_lintegral_levelSet`. -/
theorem two_pi_mul_card_le_lintegral_hessian_norm {M : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M)
    (hf_cont : ContinuousOn f (closure M)) (hf_cd : ContDiffOn ℝ 2 f M)
    (hf_bdry : Set.EqOn f 0 (frontier M)) (hc : c ≠ 0)
    (hreg : ∀ z ∈ M, f z = c → gradient f z ≠ 0) :
    ENNReal.ofReal (2 * Real.pi) *
        (Nat.card (ConnectedComponents ↥(M ∩ f ⁻¹' {c})) : ℝ≥0∞) ≤
      ∫⁻ z in M ∩ f ⁻¹' {c},
        ENNReal.ofReal (‖TauCeti.hessianOperator f z‖ / ‖gradient f z‖) ∂μHE[1] := by
  have hmeas : MeasurableSet (M ∩ f ⁻¹' {c}) :=
    (isCompact_inter_preimage_singleton hM_open hM_bdd hf_cont hf_bdry hc).2.isClosed.measurableSet
  refine (two_pi_mul_card_le_lintegral_levelSet hM_open hM_bdd hf_cont hf_cd hf_bdry hc hreg).trans
    (setLIntegral_mono_ae' hmeas (.of_forall fun z hz ↦ ?_))
  refine ENNReal.ofReal_le_ofReal ?_
  have hu : ‖unitTan f z‖ = 1 := norm_unitTan (hreg z hz.1 hz.2)
  have hbound : |⟪TauCeti.hessianOperator f z (unitTan f z), unitTan f z⟫_ℝ| ≤
      ‖TauCeti.hessianOperator f z‖ := by
    calc |⟪TauCeti.hessianOperator f z (unitTan f z), unitTan f z⟫_ℝ|
        ≤ ‖TauCeti.hessianOperator f z (unitTan f z)‖ * ‖unitTan f z‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ (‖TauCeti.hessianOperator f z‖ * ‖unitTan f z‖) * ‖unitTan f z‖ := by
            gcongr; exact (TauCeti.hessianOperator f z).le_opNorm _
      _ = ‖TauCeti.hessianOperator f z‖ := by rw [hu]; ring
  gcongr

/-- **Local persistence of disconnected regular level sets**: if `c₀ ≠ 0` is a regular value of `f`
on `M` with at least two connected components in `M ∩ f ⁻¹' {c₀}`, then for all `c` in a
neighborhood `(c₀ - δ, c₀ + δ)` of `c₀`, the level set `M ∩ f ⁻¹' {c}` is nonempty and not
preconnected (hence has at least two connected components whenever `ConnectedComponents` is
finite). -/
theorem eventually_two_le_connectedComponents_of_not_isPreconnected {M : Set ℂ} {f : ℂ → ℝ}
    {c₀ : ℝ} (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M)
    (hf_cont : ContinuousOn f (closure M)) (hf_cd : ContDiffOn ℝ 2 f M)
    (hf_bdry : Set.EqOn f 0 (frontier M)) (hc₀ : c₀ ≠ 0)
    (hreg : ∀ z ∈ M, f z = c₀ → gradient f z ≠ 0)
    (hcard : 2 ≤ Nat.card (ConnectedComponents ↥(M ∩ f ⁻¹' {c₀}))) :
    ∃ δ > 0, ∀ c ∈ Ioo (c₀ - δ) (c₀ + δ),
      (M ∩ f ⁻¹' {c}).Nonempty ∧ ¬ IsPreconnected (M ∩ f ⁻¹' {c}) ∧
        (Finite (ConnectedComponents ↥(M ∩ f ⁻¹' {c})) →
          2 ≤ Nat.card (ConnectedComponents ↥(M ∩ f ⁻¹' {c}))) := by
  obtain ⟨n, T, γ, hT, hγ_reg, hγ_ham, hdisj, hunion⟩ :=
    exists_regularLevelSet_decomp hM_open hM_bdd hf_cont hf_cd hf_bdry hc₀ hreg
  have hn_eq : n = Nat.card (ConnectedComponents ↥(M ∩ f ⁻¹' {c₀})) :=
    (numCurves_eq_natCard_connectedComponents hT (fun i ↦ (hγ_reg i).1.continuous) hdisj hunion).2
  have hn2 : 2 ≤ n := hn_eq ▸ hcard
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set C₀ : Set ℂ := γ i₀ '' Icc 0 (T i₀)
  set C_rest : Set ℂ := ⋃ j ∈ ({i₀}ᶜ : Set (Fin n)), γ j '' Icc 0 (T j)
  have hC₀_cl : IsClosed C₀ := (isCompact_Icc.image (hγ_reg i₀).1.continuous).isClosed
  have hCrest_cl : IsClosed C_rest :=
    (Set.toFinite _).isClosed_biUnion fun j _ ↦
      (isCompact_Icc.image (hγ_reg j).1.continuous).isClosed
  have hC_disj : Disjoint C₀ C_rest := by
    rw [Set.disjoint_iUnion₂_right]; intro j hj; exact hdisj (Ne.symm hj)
  obtain ⟨U, V, hU_op, hV_op, hC₀_sub_U, hCrest_sub_V, hUV_disj⟩ :=
    normal_separation hC₀_cl hCrest_cl hC_disj
  have hK₀_sub : M ∩ f ⁻¹' {c₀} ⊆ U ∪ V := by
    rw [← hunion]
    refine iUnion_subset fun j ↦ ?_
    by_cases hj : j = i₀
    · rw [hj]; exact hC₀_sub_U.trans subset_union_left
    · exact (subset_biUnion_of_mem (show j ∈ ({i₀}ᶜ : Set (Fin n)) from hj)).trans
        (hCrest_sub_V.trans subset_union_right)
  set F : Set ℂ := closure M \ (U ∪ V)
  have hF_cpt : IsCompact F :=
    hM_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.sdiff (hU_op.union hV_op)) sdiff_subset
  have hF_ne_c0 : ∀ z ∈ F, f z ≠ c₀ := fun z hz hfz ↦ by
    have hmem : z ∈ M ∩ f ⁻¹' {c₀} := by
      rw [(isCompact_inter_preimage_singleton hM_open hM_bdd hf_cont hf_bdry hc₀).1]
      exact ⟨hz.1, hfz⟩
    exact hz.2 (hK₀_sub hmem)
  obtain ⟨δ₁, hδ₁, hF_lb⟩ : ∃ δ₁ > 0, ∀ z ∈ F, δ₁ ≤ |f z - c₀| := by
    by_cases hFne : F.Nonempty
    · obtain ⟨z_min, hz_min, hmin⟩ := hF_cpt.exists_isMinOn hFne
        (((hf_cont.mono sdiff_subset).sub continuousOn_const).abs)
      exact ⟨|f z_min - c₀|, abs_pos.mpr (sub_ne_zero.mpr (hF_ne_c0 z_min hz_min)),
        fun _ hz ↦ hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      exact ⟨1, one_pos, fun _ hz ↦ False.elim (by rwa [hFne] at hz)⟩
  have hslice : ∀ (z : ℂ) (W : Set ℂ), z ∈ M → f z = c₀ → IsOpen W → z ∈ W →
      ∃ δ > 0, ∀ c ∈ Ioo (c₀ - δ) (c₀ + δ), ∃ w ∈ W ∩ M, f w = c := by
    intro z W hzM hfz hW_op hzW
    have hg : gradient f z ≠ 0 := hreg z hzM hfz
    let φ : ℝ → ℝ := fun s ↦ f (z + s • gradient f z)
    have hlin_c : Continuous (fun s : ℝ ↦ z + s • gradient f z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre : (fun s : ℝ ↦ z + s • gradient f z) ⁻¹' (W ∩ M) ∈ 𝓝 (0 : ℝ) :=
      hlin_c.continuousAt.preimage_mem_nhds
        ((hW_op.inter hM_open).mem_nhds (by simpa using ⟨hzW, hzM⟩))
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
    have hφ_d0 : HasDerivAt φ (‖gradient f z‖ ^ 2) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ z + s • gradient f z) (gradient f z) (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (gradient f z)).const_add z
      have hdiff : DifferentiableAt ℝ f (z + (0 : ℝ) • gradient f z) := by
        simpa using (hf_cd.contDiffAt (hM_open.mem_nhds hzM)).differentiableAt (by norm_num)
      have hc := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      simp only [zero_smul, add_zero] at hc
      have hc' : HasDerivAt φ (fderiv ℝ f z (gradient f z)) (0 : ℝ) := hc
      rwa [← inner_gradient_left, real_inner_self_eq_norm_sq] at hc'
    have hpos : 0 < ‖gradient f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hφ0 : φ 0 = c₀ := by simp [φ, hfz]
    have hpos_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < (φ s - φ 0) / s := by
      filter_upwards [hφ_d0.tendsto_slope_zero (Ioi_mem_nhds hpos)] with s hs
      simpa [slope_def_field, div_eq_inv_mul] using hs
    have hr2_mem : ball (0 : ℝ) (r / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by linarith)
    have hlt_le : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx
    have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    have hneg_b : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ ball (0 : ℝ) (r / 2) := nhdsWithin_le_nhds hr2_mem
    have hpos_b : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ ball (0 : ℝ) (r / 2) := nhdsWithin_le_nhds hr2_mem
    obtain ⟨s₁, ⟨hs₁_ball, hs₁_sl⟩, hs₁_neg⟩ :=
      ((hneg_b.and (hpos_ev.filter_mono hlt_le)).and self_mem_nhdsWithin).exists
    obtain ⟨s₂, ⟨hs₂_ball, hs₂_sl⟩, hs₂_pos⟩ :=
      ((hpos_b.and (hpos_ev.filter_mono hgt_le)).and self_mem_nhdsWithin).exists
    have hφ_lt : φ s₁ < c₀ := by
      have hneg_num : φ s₁ - φ 0 < 0 := by
        have h1 : (φ s₁ - φ 0) / s₁ * s₁ < 0 := mul_neg_of_pos_of_neg hs₁_sl hs₁_neg
        rwa [div_mul_cancel₀ _ hs₁_neg.ne] at h1
      linarith
    have hφ_gt : c₀ < φ s₂ := by
      have hpos_num : 0 < φ s₂ - φ 0 := (div_pos_iff_of_pos_right hs₂_pos).mp hs₂_sl
      linarith
    have hIcc_sub : Icc s₁ s₂ ⊆ ball (0 : ℝ) r := fun s hs ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs₁_ball hs₂_ball
      exact ⟨by linarith [hs.1, hs₁_ball.1], by linarith [hs.2, hs₂_ball.2]⟩
    have hφ_cont : ContinuousOn φ (Icc s₁ s₂) := fun s hs ↦ by
      have hfc : ContinuousAt f (z + s • gradient f z) :=
        (hf_cd.contDiffAt (hM_open.mem_nhds (hr_sub (hIcc_sub hs)).2)).continuousAt
      exact (hfc.comp (f := fun u : ℝ ↦ z + u • gradient f z)
        hlin_c.continuousAt).continuousWithinAt
    refine ⟨min (c₀ - φ s₁) (φ s₂ - c₀), lt_min (by linarith) (by linarith), fun c hc_ioo ↦ ?_⟩
    have hc_mem : c ∈ Icc (φ s₁) (φ s₂) :=
      ⟨by linarith [hc_ioo.1, min_le_left (c₀ - φ s₁) (φ s₂ - c₀)],
        by linarith [hc_ioo.2, min_le_right (c₀ - φ s₁) (φ s₂ - c₀)]⟩
    obtain ⟨s, hs_icc, hφs⟩ := intermediate_value_Icc (by linarith : s₁ ≤ s₂) hφ_cont hc_mem
    exact ⟨z + s • gradient f z, hr_sub (hIcc_sub hs_icc), hφs⟩
  obtain ⟨δ₂, hδ₂, hU_hit⟩ := hslice (γ i₀ 0) U (hγ_ham i₀ 0).1 (hγ_ham i₀ 0).2.1 hU_op
    (hC₀_sub_U ⟨0, left_mem_Icc.mpr (hT i₀).le, rfl⟩)
  obtain ⟨δ₃, hδ₃, hV_hit⟩ := hslice (γ i₁ 0) V (hγ_ham i₁ 0).1 (hγ_ham i₁ 0).2.1 hV_op
    (hCrest_sub_V (mem_biUnion (show i₁ ∈ ({i₀}ᶜ : Set (Fin n)) from hi01.symm)
      ⟨0, left_mem_Icc.mpr (hT i₁).le, rfl⟩))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun c hc_ioo ↦ ?_⟩
  have hc_lt1 : |c - c₀| < δ₁ := abs_lt.mpr
    ⟨by linarith [hc_ioo.1, min_le_left δ₁ (min δ₂ δ₃)],
      by linarith [hc_ioo.2, min_le_left δ₁ (min δ₂ δ₃)]⟩
  obtain ⟨w₁, ⟨hw₁U, hw₁M⟩, hfw₁⟩ := hU_hit c
    ⟨by linarith [hc_ioo.1, (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)],
      by linarith [hc_ioo.2, (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)]⟩
  obtain ⟨w₂, ⟨hw₂V, hw₂M⟩, hfw₂⟩ := hV_hit c
    ⟨by linarith [hc_ioo.1, (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)],
      by linarith [hc_ioo.2, (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)]⟩
  have hsub_UV : M ∩ f ⁻¹' {c} ⊆ U ∪ V := fun z ⟨hzM, hfz⟩ ↦ by
    by_contra hnot
    have hlb := hF_lb z ⟨subset_closure hzM, hnot⟩
    have : f z = c := hfz
    rw [this] at hlb; linarith
  have hnot_preconn : ¬ IsPreconnected (M ∩ f ⁻¹' {c}) := fun hpre ↦ by
    obtain ⟨w, -, hwU, hwV⟩ := hpre U V hU_op hV_op hsub_UV
      ⟨w₁, ⟨hw₁M, hfw₁⟩, hw₁U⟩ ⟨w₂, ⟨hw₂M, hfw₂⟩, hw₂V⟩
    exact Set.disjoint_left.mp hUV_disj hwU hwV
  refine ⟨⟨w₁, hw₁M, hfw₁⟩, hnot_preconn, fun hfin ↦ ?_⟩
  by_contra hlt2; push Not at hlt2
  have hsub_sing : Subsingleton (ConnectedComponents ↥(M ∩ f ⁻¹' {c})) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hconn_sp : PreconnectedSpace ↥(M ∩ f ⁻¹' {c}) := by
    refine ⟨fun s t hs ht hcov ⟨x, _, hxs⟩ ⟨y, _, hyt⟩ ↦ ?_⟩
    obtain ⟨z, _, hzs, hzt⟩ := isPreconnected_connectedComponent s t hs ht
      (fun z _ ↦ hcov (mem_univ z)) ⟨x, mem_connectedComponent, hxs⟩
      ⟨y, ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _), hyt⟩
    exact ⟨z, mem_univ z, hzs, hzt⟩
  exact hnot_preconn (isPreconnected_iff_preconnectedSpace.mpr hconn_sp)

end Geometry

end

end
