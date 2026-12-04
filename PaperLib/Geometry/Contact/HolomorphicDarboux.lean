/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.LinearAlgebra.BilinearForm.Contact
public import TauCeti.Topology.Algebra.Module.BilinearForm

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Dynamics.Flow.RestPoint
import TauCeti.LinearAlgebra.BilinearForm.Contact.NormalForm
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Holomorphic Contact Moser Lemma and Darboux Theorem

This module develops the local holomorphic theory of contact `1`-forms on finite-dimensional
complex normed spaces under standard Lean axioms (`namespace HolomorphicContact`), proving the
holomorphic contact Moser deformation lemma, the `(2m + 1)`-dimensional holomorphic contact Darboux
theorem in standard `dz - ∑ x_j dy_j` and symmetric `dz - ∑ (y_j dx_j - x_j dy_j)` coordinates, the
three-dimensional wedge criterion `(η ∧ dη)_0 ≠ 0`, and Frobenius Lie-bracket sharpness witnesses.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989, Appendix 4.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008, Section 2.5.
* C. LeBrun, *Fano manifolds, contact structures, and quaternionic geometry*, Internat. J. Math.
  6 (1995), 419--437.
-/

public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HolomorphicContact

/-! ### Holomorphic one-forms, exterior derivative, and contact condition -/

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The complex hyperplane distribution `ker α_x` of a complex `1`-form `α : V → V →L[ℂ] ℂ`. -/
def kerDistribution (α : V → V →L[ℂ] ℂ) (x : V) : Submodule ℂ V := LinearMap.ker (α x).toLinearMap

theorem kerDistribution_def (α : V → V →L[ℂ] ℂ) (x : V) :
    kerDistribution α x = LinearMap.ker (α x).toLinearMap := by rfl

@[simp, grind =] theorem mem_kerDistribution {α : V → V →L[ℂ] ℂ} {x v : V} :
    v ∈ kerDistribution α x ↔ α x v = 0 := by rfl

theorem kerDistribution_smul_of_ne_zero {α : V → V →L[ℂ] ℂ} {g : V → ℂ} {x : V} (hg : g x ≠ 0) :
    kerDistribution (fun y ↦ g y • α y) x = kerDistribution α x := by ext v; simp [hg]

/-- The complex exterior derivative `dα_x(v, w) = Dα_x(v)(w) - Dα_x(w)(v)` of `α` at `x : V`. -/
def extDerivForm (α : V → V →L[ℂ] ℂ) (x : V) : V →L[ℂ] V →L[ℂ] ℂ :=
  fderiv ℂ α x - (fderiv ℂ α x).flip

theorem extDerivForm_def (α : V → V →L[ℂ] ℂ) (x : V) :
    extDerivForm α x = fderiv ℂ α x - (fderiv ℂ α x).flip := by rfl

@[simp, grind =] theorem extDerivForm_apply (α : V → V →L[ℂ] ℂ) (x v w : V) :
    extDerivForm α x v w = fderiv ℂ α x v w - fderiv ℂ α x w v := by rfl

theorem extDerivForm_apply_self (α : V → V →L[ℂ] ℂ) (x v : V) :
    extDerivForm α x v v = 0 := sub_self _

theorem extDerivForm_swap (α : V → V →L[ℂ] ℂ) (x v w : V) :
    extDerivForm α x w v = -extDerivForm α x v w := by simp [extDerivForm_apply]

theorem isAlt_toBilinForm_extDerivForm (α : V → V →L[ℂ] ℂ) (x : V) :
    (extDerivForm α x).toBilinForm.IsAlt := fun v ↦ extDerivForm_apply_self α x v

@[simp] theorem extDerivForm_const (a : V →L[ℂ] ℂ) (x : V) : extDerivForm (fun _ ↦ a) x = 0 := by
  ext v w; simp [extDerivForm_apply]

theorem extDerivForm_add {α β : V → V →L[ℂ] ℂ} {x : V}
    (hα : DifferentiableAt ℂ α x) (hβ : DifferentiableAt ℂ β x) :
    extDerivForm (fun y ↦ α y + β y) x = extDerivForm α x + extDerivForm β x := by
  ext v w; simp only [extDerivForm_apply, (hα.hasFDerivAt.fun_add hβ.hasFDerivAt).fderiv,
    add_apply]; ring

theorem extDerivForm_const_smul (c : ℂ) (α : V → V →L[ℂ] ℂ) (x : V) :
    extDerivForm (fun y ↦ c • α y) x = c • extDerivForm α x := by
  ext v w
  have hf : fderiv ℂ (c • α) x = c • fderiv ℂ α x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℂ) (f := α) c) x
  change fderiv ℂ (c • α) x v w - fderiv ℂ (c • α) x w v = (c • extDerivForm α x) v w
  rw [hf]; simp only [extDerivForm_apply, smul_apply, smul_eq_mul]; ring

theorem extDerivForm_fun_smul {g : V → ℂ} {α : V → V →L[ℂ] ℂ} {x : V}
    (hg : DifferentiableAt ℂ g x) (hα : DifferentiableAt ℂ α x) (v w : V) :
    extDerivForm (fun y ↦ g y • α y) x v w =
      fderiv ℂ g x v * α x w - fderiv ℂ g x w * α x v + g x * extDerivForm α x v w := by
  have hf : fderiv ℂ (fun y ↦ g y • α y) x =
      g x • fderiv ℂ α x + (fderiv ℂ g x).smulRight (α x) :=
    (hg.hasFDerivAt.smul hα.hasFDerivAt).fderiv
  simp only [extDerivForm_apply, hf, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]; ring

/-- Pointwise holomorphic contact condition at `x₀`: `α x₀ ≠ 0` and `extDerivForm α x₀` is
nondegenerate on `ker (α x₀)`. -/
def IsContactFormAt (α : V → V →L[ℂ] ℂ) (x₀ : V) : Prop :=
  α x₀ ≠ 0 ∧ ∀ v ∈ LinearMap.ker (α x₀).toLinearMap,
    (∀ w ∈ LinearMap.ker (α x₀).toLinearMap, extDerivForm α x₀ v w = 0) → v = 0

theorem isContactFormAt_def (α : V → V →L[ℂ] ℂ) (x₀ : V) :
    IsContactFormAt α x₀ ↔ α x₀ ≠ 0 ∧ ∀ v ∈ LinearMap.ker (α x₀).toLinearMap,
      (∀ w ∈ LinearMap.ker (α x₀).toLinearMap, extDerivForm α x₀ v w = 0) → v = 0 := by rfl

@[simp, grind =] theorem isContactFormAt_iff {α : V → V →L[ℂ] ℂ} {x₀ : V} :
    IsContactFormAt α x₀ ↔
      α x₀ ≠ 0 ∧ ∀ v, α x₀ v = 0 → (∀ w, α x₀ w = 0 → extDerivForm α x₀ v w = 0) → v = 0 := by rfl

theorem isContactFormAt_iff_isContact {α : V → V →L[ℂ] ℂ} {x₀ : V} :
    IsContactFormAt α x₀ ↔
      Module.Dual.IsContact (α x₀).toLinearMap (extDerivForm α x₀).toBilinForm := by
  rw [Module.Dual.isContact_iff_of_isRefl (isAlt_toBilinForm_extDerivForm α x₀).isRefl,
    isContactFormAt_iff]
  exact and_congr_left fun _ ↦ not_congr ⟨fun h ↦ by rw [h]; rfl,
    fun h ↦ ContinuousLinearMap.ext (LinearMap.congr_fun h)⟩

theorem isContactFormAt_fun_smul_iff {g : V → ℂ} {α : V → V →L[ℂ] ℂ} {x₀ : V}
    (hg : DifferentiableAt ℂ g x₀) (hα : DifferentiableAt ℂ α x₀) (hg0 : g x₀ ≠ 0) :
    IsContactFormAt (fun y ↦ g y • α y) x₀ ↔ IsContactFormAt α x₀ := by
  have hcongr : Module.Dual.IsContact (g x₀ • α x₀).toLinearMap
      (extDerivForm (fun y ↦ g y • α y) x₀).toBilinForm ↔
      Module.Dual.IsContact (g x₀ • α x₀).toLinearMap (g x₀ • (extDerivForm α x₀).toBilinForm) :=
    Module.Dual.isContact_congr fun v w hv hw ↦ by
      have hv' : α x₀ v = 0 := by simpa [hg0] using hv
      have hw' : α x₀ w = 0 := by simpa [hg0] using hw
      simp [extDerivForm_fun_smul hg hα, hv', hw']
  rw [isContactFormAt_iff_isContact, isContactFormAt_iff_isContact]
  change Module.Dual.IsContact (g x₀ • α x₀).toLinearMap
    (extDerivForm (fun y ↦ g y • α y) x₀).toBilinForm ↔ _
  rw [hcongr, ContinuousLinearMap.toLinearMap_smul, Module.Dual.isContact_smul_iff hg0,
    Module.Dual.isContact_smul_bilinForm_iff hg0]

theorem IsContactFormAt.odd_finrank [FiniteDimensional ℂ V] {α : V → V →L[ℂ] ℂ} {x₀ : V}
    (hc : IsContactFormAt α x₀) : Odd (Module.finrank ℂ V) :=
  (isContactFormAt_iff_isContact.mp hc).odd_finrank (isAlt_toBilinForm_extDerivForm α x₀)

theorem contDiffOn_extDerivForm [FiniteDimensional ℂ V] {α : V → V →L[ℂ] ℂ} {W : Set V}
    (hα : DifferentiableOn ℂ α W) (hW : IsOpen W) : ContDiffOn ℂ ∞ (extDerivForm α) W := by
  have hfd : ContDiffOn ℂ ∞ (fderiv ℂ α) W :=
    ((hα.contDiffOn_of_finiteDimensional (n := ∞) hW).fderivWithin hW.uniqueDiffOn
      (m := ∞) (by simp)).congr fun y hy ↦ (fderivWithin_of_isOpen hW hy).symm
  exact contDiffOn_clm_apply.2 fun _ ↦ contDiffOn_clm_apply.2 fun _ ↦
    ((hfd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
      ((hfd.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

end Basic

/-! ### Complex symplectization operator and openness of the contact locus -/

section Symplectization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The complex symplectization operator on `ℂ × V` acting by
`((σ, Y), (s, w)) ↦ σ * a w - s * a Y + B Y w`. -/
def symplectizationCLM (a : V →L[ℂ] ℂ) (B : V →L[ℂ] V →L[ℂ] ℂ) :
    (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ V).smulRight (a.comp (ContinuousLinearMap.snd ℂ ℂ V)) -
    (a.comp (ContinuousLinearMap.snd ℂ ℂ V)).smulRight (ContinuousLinearMap.fst ℂ ℂ V) +
    ((ContinuousLinearMap.compL ℂ (ℂ × V) V ℂ).flip
      (ContinuousLinearMap.snd ℂ ℂ V)).comp (B.comp (ContinuousLinearMap.snd ℂ ℂ V))

theorem symplectizationCLM_def (a : V →L[ℂ] ℂ) (B : V →L[ℂ] V →L[ℂ] ℂ) :
    symplectizationCLM a B =
      (ContinuousLinearMap.fst ℂ ℂ V).smulRight (a.comp (ContinuousLinearMap.snd ℂ ℂ V)) -
        (a.comp (ContinuousLinearMap.snd ℂ ℂ V)).smulRight (ContinuousLinearMap.fst ℂ ℂ V) +
        ((ContinuousLinearMap.compL ℂ (ℂ × V) V ℂ).flip
          (ContinuousLinearMap.snd ℂ ℂ V)).comp (B.comp (ContinuousLinearMap.snd ℂ ℂ V)) := by rfl

@[simp, grind =] theorem symplectizationCLM_apply (a : V →L[ℂ] ℂ) (B : V →L[ℂ] V →L[ℂ] ℂ)
    (p q : ℂ × V) : symplectizationCLM a B p q = p.1 * a q.2 - q.1 * a p.2 + B p.2 q.2 := by
  simp [symplectizationCLM]; ring

theorem toBilinForm_symplectizationCLM (a : V →L[ℂ] ℂ) (B : V →L[ℂ] V →L[ℂ] ℂ) :
    (symplectizationCLM a B).toBilinForm =
      Module.Dual.symplectizationForm a.toLinearMap B.toBilinForm :=
  LinearMap.ext₂ fun p q ↦ by simp

theorem contDiffOn_symplectizationCLM [FiniteDimensional ℂ V]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : X → V →L[ℂ] ℂ} {B : X → V →L[ℂ] V →L[ℂ] ℂ} {s : Set X} {n : WithTop ℕ∞}
    (ha : ContDiffOn ℂ n a s) (hB : ContDiffOn ℂ n B s) :
    ContDiffOn ℂ n (fun x ↦ symplectizationCLM (a x) (B x)) s := by
  refine contDiffOn_clm_apply.2 fun _ ↦ contDiffOn_clm_apply.2 fun _ ↦ ?_
  simp only [symplectizationCLM_apply]
  exact ((contDiffOn_const.mul (ha.clm_apply contDiffOn_const)).sub
    (contDiffOn_const.mul (ha.clm_apply contDiffOn_const))).add
    ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

theorem IsContactFormAt.isInvertible_symplectizationCLM [FiniteDimensional ℂ V]
    {α : V → V →L[ℂ] ℂ} {x₀ : V} (hc : IsContactFormAt α x₀) :
    (symplectizationCLM (α x₀) (extDerivForm α x₀)).IsInvertible := by
  rw [ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm,
    toBilinForm_symplectizationCLM]
  exact (Module.Dual.isContact_iff_nondegenerate_symplectizationForm
    (a := (α x₀).toLinearMap) (B := (extDerivForm α x₀).toBilinForm)).mp
    (isContactFormAt_iff_isContact.mp hc)

theorem isOpen_setOf_isContactFormAt [FiniteDimensional ℂ V] {α : V → V →L[ℂ] ℂ} {W : Set V}
    (hW : IsOpen W) (hα : DifferentiableOn ℂ α W) : IsOpen {x ∈ W | IsContactFormAt α x} := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let S : V → (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ := fun x ↦ symplectizationCLM (α x) (extDerivForm α x)
  have hSc : ContinuousOn S W := (contDiffOn_symplectizationCLM (n := ∞)
    (hα.contDiffOn_of_finiteDimensional hW) (contDiffOn_extDerivForm hα hW)).continuousOn
  have heq : {x ∈ W | IsContactFormAt α x} = {x ∈ W | (S x).IsInvertible} := by
    ext x; refine and_congr_right fun _ ↦ ?_
    rw [isContactFormAt_iff_isContact, Module.Dual.isContact_iff_nondegenerate_symplectizationForm
      (a := (α x).toLinearMap) (B := (extDerivForm α x).toBilinForm),
      ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm,
      toBilinForm_symplectizationCLM]
  rw [heq, isOpen_iff_mem_nhds]; intro x hx
  exact Filter.inter_mem (hW.mem_nhds hx.1) ((hSc.continuousAt (hW.mem_nhds hx.1)).preimage_mem_nhds
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hx.2))

end Symplectization

/-! ### Holomorphic contact Moser deformation theorem -/

section Moser

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def promoteComplexCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℝ] F)
    (hI : ∀ v, L ((Complex.I : ℂ) • v) = (Complex.I : ℂ) • L v) : E →L[ℂ] F where
  toFun := L
  map_add' := L.map_add
  map_smul' z v := by
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have h1 : z • v = z.re • v + z.im • ((Complex.I : ℂ) • v) := by
      conv_lhs => rw [hz]; rw [add_smul, mul_smul]; simp
    have h2 : z • L v = z.re • L v + z.im • ((Complex.I : ℂ) • L v) := by
      conv_lhs => rw [hz]; rw [add_smul, mul_smul]; simp
    simp only [RingHom.id_apply]; rw [h1, L.map_add, L.map_smul, L.map_smul, hI, h2]
  cont := L.continuous

private theorem hasFDerivAt_complex_of_real_comm_I {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} {L : E →L[ℝ] F}
    (hf : HasFDerivAt f L x) (hI : ∀ v, L ((Complex.I : ℂ) • v) = (Complex.I : ℂ) • L v) :
    HasFDerivAt f (promoteComplexCLM L hI) x :=
  (hasFDerivAt_iff_isLittleO (𝕜 := ℂ)).mpr ((hasFDerivAt_iff_isLittleO (𝕜 := ℝ)).mp hf)

private theorem eq_cexp_integral_smul_of_hasDerivWithinAt_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {J : Set ℝ} (hJc : J.OrdConnected) {c : ℝ → ℂ} (hc : ContinuousOn c J)
    {P : ℝ → E} (hP : ∀ u ∈ J, HasDerivWithinAt P (c u • P u) J u) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) : P t = Complex.exp (∫ u in s..t, c u) • P s := by
  have hsub : uIcc s t ⊆ J := hJc.uIcc_subset hs ht
  set c' : ℝ → ℂ := fun u ↦ c (projIcc (s ⊓ t) (s ⊔ t) inf_le_sup u)
  have hc' : Continuous c' := (hc.mono hsub).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hcc' (u : ℝ) (hu : u ∈ uIcc s t) : c' u = c u := by simp only [c', projIcc_of_mem _ hu]
  set G : ℝ → ℂ := fun u ↦ ∫ τ in s..u, c' τ
  have hderiv (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt (fun u ↦ Complex.exp (-G u) • P u) 0 (uIcc s t) u := by
    refine ((hc'.integral_hasStrictDerivAt s u).hasDerivAt.neg.hasDerivWithinAt.cexp.smul
      ((hP u (hsub hu)).mono hsub)).congr_deriv ?_
    rw [hcc' u hu, smul_smul]; simp [mul_neg, add_neg_cancel]
  have hconst : Complex.exp (-G t) • P t = Complex.exp (-G s) • P s := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (fun _ _ ↦ norm_zero.le)
      (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have hGs : G s = 0 := intervalIntegral.integral_same
  have hGt : G t = ∫ u in s..t, c u := intervalIntegral.integral_congr fun u hu ↦ hcc' u hu
  rw [hGs, neg_zero, Complex.exp_zero, one_smul] at hconst
  rw [← hconst, smul_smul, ← Complex.exp_add, ← hGt, add_neg_cancel, Complex.exp_zero, one_smul]

private theorem exists_holomorphic_contactMoserField [FiniteDimensional ℂ V]
    {α₀ α₁ : V → V →L[ℂ] ℂ} {W : Set V} {x₀ : V} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (hα₀ : DifferentiableOn ℂ α₀ W) (hα₁ : DifferentiableOn ℂ α₁ W)
    (heq : α₁ x₀ = α₀ x₀) (hdeq : extDerivForm α₁ x₀ = extDerivForm α₀ x₀)
    (hc : IsContactFormAt α₁ x₀) :
    ∃ (T : Set ℝ) (U : Set V) (σ : ℝ → V → ℂ) (Y : ℝ → V → V),
      IsOpen T ∧ IsOpen U ∧ Icc 0 1 ⊆ T ∧ x₀ ∈ U ∧ U ⊆ W ∧
      (∀ t ∈ T, DifferentiableOn ℂ (Y t) U) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ Y p.1 p.2) (T ×ˢ U) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ σ p.1 p.2) (T ×ˢ U) ∧
      (∀ t ∈ T, ∀ y ∈ U, ((1 - (t : ℂ)) • α₀ y + (t : ℂ) • α₁ y) (Y t y) = 0) ∧
      (∀ t ∈ T, ∀ y ∈ U, ∀ w : V,
        ((1 - (t : ℂ)) • extDerivForm α₀ y + (t : ℂ) • extDerivForm α₁ y) (Y t y) w =
          -(α₁ y w - α₀ y w) - σ t y * (((1 - (t : ℂ)) • α₀ y + (t : ℂ) • α₁ y) w)) ∧
      (∀ t ∈ T, ∀ y ∈ U, α₁ y = α₀ y → σ t y = 0 ∧ Y t y = 0) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let : ContinuousAdd ((ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ) :=
    ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
  let : IsBoundedSMul ℝ ((ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ)
  let : ContinuousSMul ℝ ((ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ) := IsBoundedSMul.continuousSMul
  let : IsBoundedSMul ℂ ((ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ)
  have hα₀c : ContDiffOn ℂ ∞ α₀ W := hα₀.contDiffOn_of_finiteDimensional hW
  have hα₁c : ContDiffOn ℂ ∞ α₁ W := hα₁.contDiffOn_of_finiteDimensional hW
  let B₀ : V → (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ :=
    fun y ↦ symplectizationCLM (α₀ y) (extDerivForm α₀ y)
  let B₁ : V → (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ :=
    fun y ↦ symplectizationCLM (α₁ y) (extDerivForm α₁ y)
  have hB₀ : ContDiffOn ℂ ∞ B₀ W :=
    contDiffOn_symplectizationCLM hα₀c (contDiffOn_extDerivForm hα₀ hW)
  have hB₁ : ContDiffOn ℂ ∞ B₁ W :=
    contDiffOn_symplectizationCLM hα₁c (contDiffOn_extDerivForm hα₁ hW)
  let A : ℝ × V → (ℂ × V) →L[ℂ] (ℂ × V) →L[ℂ] ℂ := fun p ↦ (1 - p.1) • B₀ p.2 + p.1 • B₁ p.2
  have hAc_eq (t : ℝ) (y : V) : A (t, y) = (1 - (t : ℂ)) • B₀ y + (t : ℂ) • B₁ y := by
    dsimp only [A]; rw [sub_smul, sub_smul, one_smul, one_smul, Complex.coe_smul, Complex.coe_smul]
  let N : Set (ℝ × V) := {p | p.2 ∈ W ∧ (A p).IsInvertible}
  have hN : IsOpen N := by
    rw [isOpen_iff_mem_nhds]; intro p hp
    have hAp : ContinuousAt A p :=
      ((continuousAt_const.sub continuous_fst.continuousAt).smul
        ((hB₀.continuousOn.continuousAt (hW.mem_nhds hp.1)).comp continuous_snd.continuousAt)).add
        (continuous_fst.continuousAt.smul
          ((hB₁.continuousOn.continuousAt (hW.mem_nhds hp.1)).comp continuous_snd.continuousAt))
    exact Filter.inter_mem ((hW.preimage continuous_snd).mem_nhds hp.1)
      (hAp.preimage_mem_nhds (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hp.2))
  have hline : Icc (0 : ℝ) 1 ×ˢ {x₀} ⊆ N := by
    rintro ⟨t, y⟩ ⟨-, hy⟩; dsimp only at hy; rw [mem_singleton_iff.mp hy]
    have hBx₀ : B₀ x₀ = B₁ x₀ := by simp only [B₀, B₁, heq, hdeq]
    have hA0 : A (t, x₀) = B₁ x₀ := by simp only [A, hBx₀, ← add_smul, sub_add_cancel, one_smul]
    exact ⟨hx₀, hA0 ▸ hc.isInvertible_symplectizationCLM⟩
  obtain ⟨T, U₀, hT, hU₀, hIT, hxU₀, hTU₀⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hN hline
  let U : Set V := U₀ ∩ W
  have hU : IsOpen U := hU₀.inter hW
  have hxU : x₀ ∈ U := ⟨hxU₀ (mem_singleton x₀), hx₀⟩
  have hUW : U ⊆ W := inter_subset_right
  have hAinv : ∀ p ∈ T ×ˢ U, (A p).IsInvertible := fun p hp ↦ (hTU₀ ⟨hp.1, hp.2.1⟩).2
  let rhs : V → (ℂ × V) →L[ℂ] ℂ := fun y ↦ -(α₁ y - α₀ y).comp (ContinuousLinearMap.snd ℂ ℂ V)
  have hrhs : ContDiffOn ℂ ∞ rhs W := contDiffOn_clm_apply.2 fun q ↦ by
    simp only [rhs, neg_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_snd']
    exact ((hα₁c.clm_apply contDiffOn_const).sub (hα₀c.clm_apply contDiffOn_const)).neg
  let X : ℝ × V → ℂ × V := fun p ↦ (A p).inverse (rhs p.2)
  have hX_holo (t : ℝ) (ht : t ∈ T) : ContDiffOn ℂ ∞ (fun y ↦ X (t, y)) U := by
    have hAt : ContDiffOn ℂ ∞ (fun y ↦ A (t, y)) U :=
      (((hB₀.mono hUW).const_smul (1 - (t : ℂ))).add
        ((hB₁.mono hUW).const_smul (t : ℂ))).congr fun y _ ↦ hAc_eq t y
    have hinvt : ContDiffOn ℂ ∞ (fun y ↦ (A (t, y)).inverse) U := fun y hy ↦ by
      change ContDiffWithinAt ℂ ∞ (ContinuousLinearMap.inverse ∘ fun y ↦ A (t, y)) U y
      exact ((hAinv (t, y) ⟨ht, hy⟩).contDiffAt_map_inverse (𝕜 := ℂ) (n := ∞)).comp_contDiffWithinAt
        y (hAt y hy)
    exact hinvt.clm_apply (hrhs.mono hUW)
  have hX_real : ContDiffOn ℝ ∞ X (T ×ˢ U) := by
    have hB₀r : ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ B₀ p.2) (T ×ˢ U) :=
      (hB₀.restrict_scalars ℝ).comp contDiffOn_snd fun _ hp ↦ hUW hp.2
    have hB₁r : ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ B₁ p.2) (T ×ˢ U) :=
      (hB₁.restrict_scalars ℝ).comp contDiffOn_snd fun _ hp ↦ hUW hp.2
    have hAr : ContDiffOn ℝ ∞ A (T ×ˢ U) :=
      ((contDiffOn_const.sub contDiffOn_fst).smul hB₀r).add (contDiffOn_fst.smul hB₁r)
    have hinvr : ContDiffOn ℝ ∞ (fun p ↦ (A p).inverse) (T ×ˢ U) := fun p hp ↦
      (((hAinv p hp).contDiffAt_map_inverse (𝕜 := ℂ) (n := ∞)).restrict_scalars
        ℝ).comp_contDiffWithinAt p (hAr p hp)
    have hrhsr : ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ rhs p.2) (T ×ˢ U) :=
      (hrhs.restrict_scalars ℝ).comp contDiffOn_snd fun _ hp ↦ hUW hp.2
    exact ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := (ℂ × V) →L[ℂ] ℂ)
      (F := ℂ × V)).contDiff.restrict_scalars ℝ).comp_contDiffOn (hinvr.prodMk hrhsr)
  have hAX (t : ℝ) (ht : t ∈ T) (y : V) (hy : y ∈ U) (q : ℂ × V) :
      ((1 - (t : ℂ)) • B₀ y + (t : ℂ) • B₁ y) (X (t, y)) q = rhs y q := by
    rw [← hAc_eq t y, (((hAinv (t, y) ⟨ht, hy⟩).inverse_apply_eq (y := rhs y) (x := X (t, y))).mp
      rfl).symm]
  refine ⟨T, U, fun t y ↦ (X (t, y)).1, fun t y ↦ (X (t, y)).2, hT, hU, hIT, hxU, hUW,
    fun t ht ↦ (contDiff_snd.comp_contDiffOn (hX_holo t ht)).differentiableOn (by simp),
    contDiff_snd.comp_contDiffOn hX_real, contDiff_fst.comp_contDiffOn hX_real,
    fun t ht y hy ↦ ?_, fun t ht y hy w ↦ ?_, fun t ht y hy hαy ↦ ?_⟩
  · have h := hAX t ht y hy (1, 0)
    simp only [B₀, B₁, rhs, add_apply, smul_apply, symplectizationCLM_apply, map_zero, mul_zero,
      zero_sub, one_mul, add_zero, smul_eq_mul, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', neg_zero] at h
    simp only [add_apply, smul_apply, smul_eq_mul]; linear_combination -h
  · have h := hAX t ht y hy (0, w)
    simp only [B₀, B₁, rhs, add_apply, smul_apply, symplectizationCLM_apply, zero_mul, sub_zero,
      smul_eq_mul, neg_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_snd'] at h
    simp only [add_apply, smul_apply, smul_eq_mul]; linear_combination h
  · have hr0 : rhs y = 0 := ContinuousLinearMap.ext fun q ↦ by simp [rhs, hαy]
    have hX0 : X (t, y) = 0 := by simp [X, hr0]
    exact ⟨by simp [hX0], by simp [hX0]⟩

private theorem fderiv_comm_I_of_variational {ψ Y : ℝ → V → V} {T : Set ℝ} {U : Set V} {x : V}
    (hT : IsOpen T) (hU : IsOpen U) (hTI : Icc 0 1 ⊆ T) (hψ0 : ψ 0 = id)
    (hY_holo : ∀ t ∈ T, DifferentiableOn ℂ (Y t) U)
    (hY_real : ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ Y p.1 p.2) (T ×ˢ U))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ψ t x ∈ U ∧ HasDerivAt (fun s ↦ ψ s x) (Y t (ψ t x)) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (ψ s) x)
        ((fderiv ℝ (Y t) (ψ t x)).comp (fderiv ℝ (ψ t) x)) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : V) :
    fderiv ℝ (ψ t) x ((Complex.I : ℂ) • v) = (Complex.I : ℂ) • fderiv ℝ (ψ t) x v := by
  let J : V →L[ℝ] V := (Complex.I : ℂ) • ContinuousLinearMap.id ℝ V
  let C : ℝ → V →L[ℝ] V := fun s ↦ (fderiv ℝ (ψ s) x).comp J - J.comp (fderiv ℝ (ψ s) x)
  let C' : ℝ → V →L[ℝ] V := fun s ↦ (fderiv ℝ (Y s) (ψ s x)).comp (C s)
  have hC_deriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt C (C' s) s := by
    have hsY : DifferentiableAt ℂ (Y s) (ψ s x) :=
      (hY_holo s (hTI hs)).differentiableAt (hU.mem_nhds (hx s hs).1)
    have hJY : (fderiv ℝ (Y s) (ψ s x)).comp J = J.comp (fderiv ℝ (Y s) (ψ s x)) := by
      ext u; simp [J, (hsY.hasFDerivAt.restrictScalars ℝ).fderiv]
    let rightJ : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := (ContinuousLinearMap.compL ℝ V V V).flip J
    let leftJ : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.compL ℝ V V V J
    refine ((rightJ.hasFDerivAt.comp_hasDerivAt s (hx s hs).2.2).sub
      (leftJ.hasFDerivAt.comp_hasDerivAt s (hx s hs).2.2)).congr_deriv ?_
    ext u; have hJYu := DFunLike.congr_fun hJY (fderiv ℝ (ψ s) x u)
    simp only [C', C, rightJ, leftJ, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at hJYu ⊢
    rw [← hJYu, ← map_sub]
  let FY : ℝ × V → V := fun p ↦ Y p.1 p.2
  have hFY_fd : ContinuousOn (fderiv ℝ FY) (T ×ˢ U) :=
    ((hY_real.fderivWithin (hT.prod hU).uniqueDiffOn (m := ∞) (by simp)).congr
      fun p hp ↦ (fderivWithin_of_isOpen (hT.prod hU) hp).symm).continuousOn
  have horb_cont : ContinuousOn (fun s ↦ (s, ψ s x)) (Icc 0 1) :=
    continuousOn_id.prodMk fun s hs ↦ (hx s hs).2.1.continuousAt.continuousWithinAt
  have hnorm_cont : ContinuousOn (fun s ↦ ‖(fderiv ℝ FY (s, ψ s x)).comp
      (ContinuousLinearMap.inr ℝ ℝ V)‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn (((ContinuousLinearMap.compL ℝ V (ℝ × V) V).flip
      (ContinuousLinearMap.inr ℝ ℝ V)).continuous.comp_continuousOn
      (hFY_fd.comp horb_cont fun s hs ↦ ⟨hTI hs, (hx s hs).1⟩))
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hnorm_cont).bddAbove
  have hC0 : C 0 = 0 := by ext u; simp [C, hψ0]
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖C' s‖ ≤ K * ‖C s‖ := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hFY_at : DifferentiableAt ℝ FY (s, ψ s x) :=
      (hY_real.differentiableOn (by simp)).differentiableAt
        ((hT.prod hU).mem_nhds ⟨hTI hs', (hx s hs').1⟩)
    have hYs_eq : fderiv ℝ (Y s) (ψ s x) =
        (fderiv ℝ FY (s, ψ s x)).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
      (hFY_at.hasFDerivAt.comp (ψ s x)
        ((hasFDerivAt_const s (ψ s x)).prodMk (hasFDerivAt_id (ψ s x)))).fderiv
    calc ‖C' s‖ ≤ ‖fderiv ℝ (Y s) (ψ s x)‖ * ‖C s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * ‖C s‖ := by
        rw [hYs_eq]; exact mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hs')) (norm_nonneg _)
  have hC_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s hs ↦ (hC_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hC_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hC0 hbound t ht
  simpa [C, J, sub_eq_zero] using DFunLike.congr_fun hC_zero v

private theorem hasDerivAt_pullback_holomorphicMoser
    {α₀ α₁ : V → V →L[ℂ] ℂ} {ψ Y : ℝ → V → V} {σ : ℝ → V → ℂ} {U : Set V} {x : V} {t : ℝ}
    (hU : IsOpen U) (hmem : ψ t x ∈ U) (hα₀ : DifferentiableOn ℂ α₀ U)
    (hα₁ : DifferentiableOn ℂ α₁ U) (hYt : DifferentiableOn ℂ (Y t) U)
    (hker : ∀ y ∈ U, ((1 - (t : ℂ)) • α₀ y + (t : ℂ) • α₁ y) (Y t y) = 0)
    (hYd : ∀ w : V, ((1 - (t : ℂ)) • extDerivForm α₀ (ψ t x) +
        (t : ℂ) • extDerivForm α₁ (ψ t x)) (Y t (ψ t x)) w =
        -(α₁ (ψ t x) w - α₀ (ψ t x) w) -
          σ t (ψ t x) * (((1 - (t : ℂ)) • α₀ (ψ t x) + (t : ℂ) • α₁ (ψ t x)) w))
    (hψ : HasDerivAt (fun s ↦ ψ s x) (Y t (ψ t x)) t)
    (hDψ : HasDerivAt (fun s ↦ fderiv ℝ (ψ s) x)
      ((fderiv ℝ (Y t) (ψ t x)).comp (fderiv ℝ (ψ t) x)) t) (v : V) :
    HasDerivAt (fun s : ℝ ↦ ((1 - (s : ℂ)) • α₀ (ψ s x) + (s : ℂ) • α₁ (ψ s x))
        (fderiv ℝ (ψ s) x v))
      (-σ t (ψ t x) * (((1 - (t : ℂ)) • α₀ (ψ t x) + (t : ℂ) • α₁ (ψ t x))
        (fderiv ℝ (ψ t) x v))) t := by
  set z := ψ t x; set w := fderiv ℝ (ψ t) x v
  let αt : V → V →L[ℂ] ℂ := fun y ↦ (1 - (t : ℂ)) • α₀ y + (t : ℂ) • α₁ y
  have hz₀ : DifferentiableAt ℂ α₀ z := hα₀.differentiableAt (hU.mem_nhds hmem)
  have hz₁ : DifferentiableAt ℂ α₁ z := hα₁.differentiableAt (hU.mem_nhds hmem)
  have hYz : DifferentiableAt ℂ (Y t) z := hYt.differentiableAt (hU.mem_nhds hmem)
  have had_αt : HasFDerivAt αt ((1 - (t : ℂ)) • fderiv ℂ α₀ z + (t : ℂ) • fderiv ℂ α₁ z) z :=
    (hz₀.hasFDerivAt.const_smul (1 - (t : ℂ))).fun_add (hz₁.hasFDerivAt.const_smul (t : ℂ))
  have hα₀_orb : HasDerivAt (fun s ↦ α₀ (ψ s x)) (fderiv ℂ α₀ z (Y t z)) t := by
    change HasDerivAt (α₀ ∘ fun s ↦ ψ s x) (fderiv ℂ α₀ z (Y t z)) t
    exact (hz₀.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t hψ rfl
  have hα₁_orb : HasDerivAt (fun s ↦ α₁ (ψ s x)) (fderiv ℂ α₁ z (Y t z)) t := by
    change HasDerivAt (α₁ ∘ fun s ↦ ψ s x) (fderiv ℂ α₁ z (Y t z)) t
    exact (hz₁.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t hψ rfl
  have hα_orb : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) • α₀ (ψ s x) + (s : ℂ) • α₁ (ψ s x))
      ((α₁ z - α₀ z) + fderiv ℂ αt z (Y t z)) t := by
    have hreal : (fun s : ℝ ↦ (1 - (s : ℂ)) • α₀ (ψ s x) + (s : ℂ) • α₁ (ψ s x)) =
        fun s : ℝ ↦ (1 - s) • α₀ (ψ s x) + s • α₁ (ψ s x) := by ext s u; simp [sub_smul]
    rw [hreal]
    refine ((((hasDerivAt_id t).const_sub 1).smul hα₀_orb).add
      ((hasDerivAt_id t).smul hα₁_orb)).congr_deriv ?_
    ext u; simp only [had_αt.fderiv, add_apply, sub_apply, neg_apply, smul_apply, neg_smul,
      one_smul, sub_smul, Complex.coe_smul, id_eq, Complex.real_smul, z]; ring
  have hDψ_v : HasDerivAt (fun s ↦ fderiv ℝ (ψ s) x v) (fderiv ℂ (Y t) z w) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      (hYz.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.coe_restrictScalars', w] using
      ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt (x := fderiv ℝ (ψ t) x)).comp_hasDerivAt t hDψ
  refine ((((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := ℂ)).hasFDerivAt
    (αt z, w)).restrictScalars ℝ).comp_hasDerivAt t (hα_orb.prodMk hDψ_v)).congr_deriv ?_
  have hker_deriv : fderiv ℂ αt z w (Y t z) + αt z (fderiv ℂ (Y t) z w) = 0 := by
    have hd1 := had_αt.differentiableAt.hasFDerivAt.clm_apply hYz.hasFDerivAt
    have hd0 : HasFDerivAt (fun y ↦ αt y (Y t y)) (0 : V →L[ℂ] ℂ) z :=
      (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hmem) hker)
    simpa [add_comm] using DFunLike.congr_fun (hd1.unique hd0) w
  have hext_αt : extDerivForm αt z (Y t z) w =
      ((1 - (t : ℂ)) • extDerivForm α₀ z + (t : ℂ) • extDerivForm α₁ z) (Y t z) w := by
    simp only [extDerivForm_apply, had_αt.fderiv, add_apply, smul_apply, smul_eq_mul]; ring
  have hYd_w := hYd w; rw [← hext_αt, extDerivForm_apply] at hYd_w
  simp only [ContinuousLinearMap.coe_restrictScalars', IsBoundedBilinearMap.deriv_apply,
    add_apply, sub_apply] at hYd_w ⊢
  linear_combination hker_deriv + hYd_w

/-- **Holomorphic Contact Moser Lemma.** Holomorphic `1`-forms `α₀, α₁` agreeing with their
exterior derivatives at a contact point `x₀ ∈ W` are locally biholomorphically conformally
equivalent via a local biholomorphism `Φ` fixing `x₀`. -/
theorem exists_localBiholomorphism_pullback_eq_smul [FiniteDimensional ℂ V]
    {α₀ α₁ : V → V →L[ℂ] ℂ} {W : Set V} {x₀ : V} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (hα₀ : DifferentiableOn ℂ α₀ W) (hα₁ : DifferentiableOn ℂ α₁ W)
    (heq : α₁ x₀ = α₀ x₀) (hdeq : extDerivForm α₁ x₀ = extDerivForm α₀ x₀)
    (hc : IsContactFormAt α₁ x₀) :
    ∃ (Φ : OpenPartialHomeomorph V V) (g : V → ℂ),
      x₀ ∈ Φ.source ∧ Φ.source ⊆ W ∧ Φ.target ⊆ W ∧
      (∀ x ∈ Φ.source, α₁ x = α₀ x → Φ x = x) ∧ Φ x₀ = x₀ ∧
      DifferentiableOn ℂ Φ Φ.source ∧ DifferentiableOn ℂ Φ.symm Φ.target ∧
      DifferentiableOn ℂ g Φ.source ∧ (∀ x ∈ Φ.source, g x ≠ 0) ∧ g x₀ = 1 ∧
      (∀ x ∈ Φ.source, (α₁ (Φ x)).comp (fderiv ℂ Φ x) = g x • α₀ x) ∧
      (∀ x ∈ Φ.source,
        (kerDistribution α₀ x).map (fderiv ℂ Φ x).toLinearMap = kerDistribution α₁ (Φ x)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  obtain ⟨T, U, σ, Y, hT, hU, hTI, hxU, hUW, hY_holo, hY_real, hσ_real, hker, hYd, hY₀⟩ :=
    exists_holomorphic_contactMoserField hW hx₀ hα₀ hα₁ heq hdeq hc
  obtain ⟨ψ, ψ', hψ1, hψ', hψl, hψr, hψ0, hψfix, hev⟩ :=
    TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn (r := (⊤ : ℕ∞)) le_top
      hT hU hTI hxU hY_real fun t ht ↦ (hY₀ t ht x₀ hxU heq).2
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, α₀ x₀ v₀ ≠ 0 := by
    by_contra! hall; exact hc.1 (heq.trans (ContinuousLinearMap.ext hall))
  have hα₀_v₀_open : IsOpen {x ∈ W | α₀ x v₀ ≠ 0} := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    exact Filter.inter_mem (hW.mem_nhds hx.1)
      ((((ContinuousLinearMap.apply ℂ ℂ v₀).continuous.comp_continuousOn
        hα₀.continuousOn).continuousAt (hW.mem_nhds hx.1)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hx.2))
  obtain ⟨U₁, hU₁_sub, hU₁_open, hxU₁⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hev (Filter.inter_mem (hU.mem_nhds hxU) (hα₀_v₀_open.mem_nhds ⟨hx₀, hv₀⟩)))
  have hcomm_I (x : V) (hx : x ∈ U₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : V) :
      fderiv ℝ (ψ t) x ((Complex.I : ℂ) • v) = (Complex.I : ℂ) • fderiv ℝ (ψ t) x v :=
    fderiv_comm_I_of_variational hT hU hTI hψ0 hY_holo hY_real (hU₁_sub hx).1 ht v
  have hψ1_holo : DifferentiableOn ℂ (ψ 1) U₁ := fun x hx ↦
    (hasFDerivAt_complex_of_real_comm_I (hψ1.differentiable (by simp) x).hasFDerivAt
      (hcomm_I x hx (right_mem_Icc.2 zero_le_one))).differentiableAt.differentiableWithinAt
  let V₁ : Set V := U ∩ ψ' ⁻¹' U₁
  have hV₁_open : IsOpen V₁ := hU.inter (hU₁_open.preimage hψ'.continuous)
  let Φ : OpenPartialHomeomorph V V :=
    { toFun := ψ 1, invFun := ψ', source := U₁ ∩ (ψ 1) ⁻¹' V₁, target := V₁ ∩ ψ' ⁻¹' U₁
      map_source' := fun x hx ↦ ⟨hx.2, by simpa [hψl x] using hx.1⟩
      map_target' := fun y hy ↦ ⟨hy.2, by simpa [hψr y] using hy.1⟩
      left_inv' := fun x _ ↦ hψl x, right_inv' := fun y _ ↦ hψr y
      open_source := hU₁_open.inter (hV₁_open.preimage hψ1.continuous)
      open_target := hV₁_open.inter (hU₁_open.preimage hψ'.continuous)
      continuousOn_toFun := hψ1.continuous.continuousOn
      continuousOn_invFun := hψ'.continuous.continuousOn }
  have hx₀_src : x₀ ∈ Φ.source := by
    have hψ1_x₀ : ψ 1 x₀ = x₀ := hψfix x₀ (fun t ht ↦ (hY₀ t ht x₀ hxU heq).2) 1
    have hψ'_x₀ : ψ' x₀ = x₀ := by conv_lhs => rw [← hψ1_x₀, hψl x₀]
    exact ⟨hxU₁, by rw [mem_preimage, hψ1_x₀]; exact ⟨hxU, by simp [hψ'_x₀, hxU₁]⟩⟩
  have hsrc_W : Φ.source ⊆ W := fun x hx ↦ hUW (hU₁_sub hx.1).2.1
  have htgt_W : Φ.target ⊆ W := fun y hy ↦ hUW hy.1.1
  have hΦ_holo : DifferentiableOn ℂ Φ Φ.source := hψ1_holo.mono inter_subset_left
  have hΦsymm_holo : DifferentiableOn ℂ Φ.symm Φ.target := fun y hy ↦ by
    set x := ψ' y
    have hdψ' : HasFDerivAt ψ' (fderiv ℝ ψ' y) y := (hψ'.differentiable (by simp) y).hasFDerivAt
    have hdψ1 : HasFDerivAt (ψ 1) (fderiv ℝ (ψ 1) x) x :=
      (hψ1.differentiable (by simp) x).hasFDerivAt
    have hcomp : (fderiv ℝ (ψ 1) x).comp (fderiv ℝ ψ' y) = ContinuousLinearMap.id ℝ V :=
      (hdψ1.comp y hdψ').unique
        ((hasFDerivAt_id y).congr_of_eventuallyEq (Filter.Eventually.of_forall hψr))
    have hcomp' : (fderiv ℝ ψ' y).comp (fderiv ℝ (ψ 1) x) = ContinuousLinearMap.id ℝ V := by
      have hdψ'_x : HasFDerivAt ψ' (fderiv ℝ ψ' y) (ψ 1 x) := by rw [hψr y]; exact hdψ'
      exact (hdψ'_x.comp x hdψ1).unique
        ((hasFDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall hψl))
    have hcomm_inv (w : V) :
        fderiv ℝ ψ' y ((Complex.I : ℂ) • w) = (Complex.I : ℂ) • fderiv ℝ ψ' y w := by
      have hw : w = fderiv ℝ (ψ 1) x (fderiv ℝ ψ' y w) := (DFunLike.congr_fun hcomp w).symm
      calc fderiv ℝ ψ' y ((Complex.I : ℂ) • w)
        _ = fderiv ℝ ψ' y ((Complex.I : ℂ) • fderiv ℝ (ψ 1) x (fderiv ℝ ψ' y w)) := by rw [← hw]
        _ = fderiv ℝ ψ' y (fderiv ℝ (ψ 1) x ((Complex.I : ℂ) • fderiv ℝ ψ' y w)) := by
            rw [← hcomm_I x hy.2 (right_mem_Icc.2 zero_le_one)]
        _ = (Complex.I : ℂ) • fderiv ℝ ψ' y w := by
            simpa using DFunLike.congr_fun hcomp' ((Complex.I : ℂ) • fderiv ℝ ψ' y w)
    exact (hasFDerivAt_complex_of_real_comm_I hdψ'
      hcomm_inv).differentiableAt.differentiableWithinAt
  let g : V → ℂ := fun x ↦ Complex.exp (∫ t in (0 : ℝ)..1, -σ t (ψ t x))
  have hpull (x : V) (hx : x ∈ Φ.source) : (α₁ (Φ x)).comp (fderiv ℂ Φ x) = g x • α₀ x := by
    have hx' := (hU₁_sub hx.1).1
    have hfd_eq : (fderiv ℂ Φ x : V → V) = fderiv ℝ (ψ 1) x := by
      ext v; exact DFunLike.congr_fun
        (((hψ1_holo.differentiableAt (hU₁_open.mem_nhds hx.1)).hasFDerivAt.restrictScalars ℝ).unique
          (hψ1.differentiable (by simp) x).hasFDerivAt) v
    ext v
    let P : ℝ → ℂ := fun s ↦
      ((1 - (s : ℂ)) • α₀ (ψ s x) + (s : ℂ) • α₁ (ψ s x)) (fderiv ℝ (ψ s) x v)
    have hP_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt P (-σ t (ψ t x) • P t) (Icc 0 1) t := by
      simpa [P, smul_eq_mul] using (hasDerivAt_pullback_holomorphicMoser hU (hx' t ht).1
        (hα₀.mono hUW) (hα₁.mono hUW) (hY_holo t (hTI ht)) (hker t (hTI ht))
        (hYd t (hTI ht) _ (hx' t ht).1) (hx' t ht).2.1 (hx' t ht).2.2 v).hasDerivWithinAt
    have hσ_cont : ContinuousOn (fun t ↦ -σ t (ψ t x)) (Icc 0 1) :=
      (hσ_real.continuousOn.comp (continuousOn_id.prodMk fun t ht ↦
        (hx' t ht).2.1.continuousAt.continuousWithinAt) fun t ht ↦ ⟨hTI ht, (hx' t ht).1⟩).neg
    have hint := eq_cexp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hσ_cont hP_deriv
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hP0 : P 0 = α₀ x v := by simp [P, hψ0]
    have hP1 : P 1 = α₁ (Φ x) (fderiv ℂ Φ x v) := by
      simp only [P, Complex.ofReal_one, sub_self, one_smul, add_apply, smul_apply]
      rw [zero_smul, zero_add, ← hfd_eq]; rfl
    rw [hP0, hP1] at hint; simpa [g, smul_eq_mul] using hint
  have hg_holo : DifferentiableOn ℂ g Φ.source := by
    have hΦc : ContDiffOn ℂ ∞ Φ Φ.source := hΦ_holo.contDiffOn_of_finiteDimensional Φ.open_source
    have hfdΦ : ContDiffOn ℂ ∞ (fderiv ℂ Φ) Φ.source :=
      (hΦc.fderivWithin Φ.open_source.uniqueDiffOn (m := ∞) (by simp)).congr
        fun x hx ↦ (fderivWithin_of_isOpen Φ.open_source hx).symm
    have hnum : ContDiffOn ℂ ∞ (fun x ↦ α₁ (Φ x) (fderiv ℂ Φ x v₀)) Φ.source :=
      ((hα₁.contDiffOn_of_finiteDimensional hW).comp hΦc fun x hx ↦ htgt_W (Φ.map_source hx))
        |>.clm_apply (hfdΦ.clm_apply contDiffOn_const)
    have hden : ContDiffOn ℂ ∞ (fun x ↦ α₀ x v₀) Φ.source :=
      ((hα₀.contDiffOn_of_finiteDimensional hW).mono hsrc_W).clm_apply contDiffOn_const
    refine ((hnum.div hden fun x hx ↦ (hU₁_sub hx.1).2.2.2).differentiableOn (by simp)).congr
      fun x hx ↦ ?_
    have hv := DFunLike.congr_fun (hpull x hx) v₀
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at hv
    dsimp only [Pi.div_apply]; rw [hv, mul_div_cancel_right₀ _ (hU₁_sub hx.1).2.2.2]
  have hfix_src (x : V) (hx : x ∈ Φ.source) (hαx : α₁ x = α₀ x) : Φ x = x :=
    hψfix x (fun t ht ↦ (hY₀ t ht x (hU₁_sub hx.1).2.1 hαx).2) 1
  have hgx₀ : g x₀ = 1 := by
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1, -σ t (ψ t x₀) = 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      rw [hψfix x₀ (fun s hs ↦ (hY₀ s hs x₀ hxU heq).2) t, (hY₀ t (hTI ht) x₀ hxU heq).1, neg_zero]
    dsimp only [g]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, Complex.exp_zero]
  refine ⟨Φ, g, hx₀_src, hsrc_W, htgt_W, hfix_src, hfix_src x₀ hx₀_src heq, hΦ_holo, hΦsymm_holo,
    hg_holo, fun _ _ ↦ Complex.exp_ne_zero _, hgx₀, hpull, fun x hx ↦ ?_⟩
  have hy : Φ x ∈ Φ.target := Φ.map_source hx
  have hd1 := (hΦ_holo.differentiableAt (Φ.open_source.mem_nhds hx)).hasFDerivAt
  have hd2 := (hΦsymm_holo.differentiableAt (Φ.open_target.mem_nhds hy)).hasFDerivAt
  have hright : (fderiv ℂ Φ x).comp (fderiv ℂ Φ.symm (Φ x)) = ContinuousLinearMap.id ℂ V := by
    have hd1' : HasFDerivAt Φ (fderiv ℂ Φ x) (Φ.symm (Φ x)) := by rw [Φ.left_inv hx]; exact hd1
    exact (hd1'.comp (Φ x) hd2).unique ((hasFDerivAt_id (Φ x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Φ.open_target.mem_nhds hy) fun z hz ↦ Φ.right_inv hz))
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [mem_kerDistribution, mem_kerDistribution.mp hv] using DFunLike.congr_fun (hpull x hx) v
  · intro hw
    have hrw : fderiv ℂ Φ x (fderiv ℂ Φ.symm (Φ x) w) = w := by
      simpa using DFunLike.congr_fun hright w
    refine ⟨fderiv ℂ Φ.symm (Φ x) w, ?_, hrw⟩
    have hpv := DFunLike.congr_fun (hpull x hx) (fderiv ℂ Φ.symm (Φ x) w)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hrw,
      mem_kerDistribution.mp hw] at hpv
    exact mem_kerDistribution.mpr ((mul_eq_zero.mp hpv.symm).resolve_left (Complex.exp_ne_zero _))

end Moser

/-! ### Standard and symmetric Darboux models and general holomorphic Darboux theorem -/

section Darboux

private abbrev StdSpace (m : ℕ) := (Fin m → ℂ) × (Fin m → ℂ) × ℂ

private def projX (m : ℕ) (j : Fin m) : StdSpace m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ))

private def projY (m : ℕ) (j : Fin m) : StdSpace m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).comp
    (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ)))

private def projZ (m : ℕ) : StdSpace m →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).comp
    (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ))

/-- The standard holomorphic Darboux `1`-form `dz - ∑ j, x_j dy_j` on
`(Fin m → ℂ) × (Fin m → ℂ) × ℂ`. -/
def darbouxOneForm (m : ℕ) (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    ((Fin m → ℂ) × (Fin m → ℂ) × ℂ) →L[ℂ] ℂ :=
  projZ m - ∑ j : Fin m, p.1 j • projY m j

theorem darbouxOneForm_def (m : ℕ) (p v : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    darbouxOneForm m p v = v.2.2 - ∑ j : Fin m, p.1 j * v.2.1 j := by
  simp [darbouxOneForm, projZ, projY, sum_apply, smul_apply]

@[simp, grind =] theorem darbouxOneForm_apply (m : ℕ) (p v : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    darbouxOneForm m p v = v.2.2 - ∑ j : Fin m, p.1 j * v.2.1 j := darbouxOneForm_def m p v

private theorem hasFDerivAt_darbouxOneForm (m : ℕ) (p : StdSpace m) :
    HasFDerivAt (darbouxOneForm m) (-∑ j : Fin m, (projX m j).smulRight (projY m j)) p := by
  let L : StdSpace m →L[ℂ] StdSpace m →L[ℂ] ℂ := ∑ j : Fin m, (projX m j).smulRight (projY m j)
  have heq : darbouxOneForm m = (fun _ ↦ projZ m) - ⇑L := funext fun q ↦
    ContinuousLinearMap.ext fun w ↦ by
      simp [darbouxOneForm_apply, L, projZ, projX, projY, sum_apply]
  rw [heq]; simpa [L] using (hasFDerivAt_const (projZ m) p).sub (L.hasFDerivAt (x := p))

theorem differentiable_darbouxOneForm (m : ℕ) : Differentiable ℂ (darbouxOneForm m) :=
  fun p ↦ (hasFDerivAt_darbouxOneForm m p).differentiableAt

theorem extDerivForm_darbouxOneForm_apply (m : ℕ) (p u v : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    extDerivForm (darbouxOneForm m) p u v = ∑ j : Fin m, (v.1 j * u.2.1 j - u.1 j * v.2.1 j) := by
  simp only [extDerivForm_apply, (hasFDerivAt_darbouxOneForm m p).fderiv, neg_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, projX, projY, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isContactFormAt_darbouxOneForm (m : ℕ) (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    IsContactFormAt (darbouxOneForm m) p := by
  rw [isContactFormAt_iff]
  refine ⟨fun h ↦ by simpa using DFunLike.congr_fun h (0, 0, 1), fun u hu huw ↦ ?_⟩
  have huy (j : Fin m) : u.2.1 j = 0 := by
    have hw := huw (Pi.single j 1, 0, 0) (by simp)
    rw [extDerivForm_darbouxOneForm_apply] at hw; simpa [Pi.single_apply] using hw
  have hux (j : Fin m) : u.1 j = 0 := by
    have hw := huw (0, Pi.single j 1, p.1 j) (by simp [Pi.single_apply])
    rw [extDerivForm_darbouxOneForm_apply] at hw
    exact neg_eq_zero.mp (by simpa [Pi.single_apply] using hw)
  exact Prod.ext (funext hux) (Prod.ext (funext huy)
    (by simpa [darbouxOneForm_apply, huy] using hu))

/-- The symmetric holomorphic contact `1`-form `dz - ∑ j, (y_j dx_j - x_j dy_j)`. -/
def symmetricDarbouxForm (m : ℕ) (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    ((Fin m → ℂ) × (Fin m → ℂ) × ℂ) →L[ℂ] ℂ :=
  projZ m - ∑ j : Fin m, (p.2.1 j • projX m j - p.1 j • projY m j)

theorem symmetricDarbouxForm_def (m : ℕ) (p v : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    symmetricDarbouxForm m p v = v.2.2 - ∑ j : Fin m, (p.2.1 j * v.1 j - p.1 j * v.2.1 j) := by
  simp [symmetricDarbouxForm, projZ, projX, projY, sum_apply, sub_apply, smul_apply]

@[simp, grind =] theorem symmetricDarbouxForm_apply (m : ℕ) (p v : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    symmetricDarbouxForm m p v = v.2.2 - ∑ j : Fin m, (p.2.1 j * v.1 j - p.1 j * v.2.1 j) :=
  symmetricDarbouxForm_def m p v

/-- Global quadratic biholomorphism `(x, y, z) ↦ (-2 x, y, z - ∑ j, x_j y_j)` pulling
`darbouxOneForm m` back to `symmetricDarbouxForm m`. -/
def quadraticContactMap (m : ℕ) (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    (Fin m → ℂ) × (Fin m → ℂ) × ℂ :=
  (-(2 : ℂ) • p.1, p.2.1, p.2.2 - ∑ j : Fin m, p.1 j * p.2.1 j)

/-- Global polynomial inverse `(X, Y, Z) ↦ (-2⁻¹ X, Y, Z - 2⁻¹ ∑ j, X_j Y_j)` of
`quadraticContactMap m`. -/
def quadraticContactInv (m : ℕ) (q : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
    (Fin m → ℂ) × (Fin m → ℂ) × ℂ :=
  (-(2⁻¹ : ℂ) • q.1, q.2.1, q.2.2 - (2⁻¹ : ℂ) * ∑ j : Fin m, q.1 j * q.2.1 j)

theorem leftInverse_quadraticContactInv (m : ℕ) :
    Function.LeftInverse (quadraticContactInv m) (quadraticContactMap m) := fun ⟨x, y, z⟩ ↦ by
  refine Prod.ext (funext fun _ ↦ by simp [quadraticContactMap, quadraticContactInv])
    (Prod.ext rfl ?_)
  simp only [quadraticContactMap, quadraticContactInv, Pi.smul_apply, smul_eq_mul]
  have h : ∑ i : Fin m, -2 * x i * y i = -2 * ∑ i : Fin m, x i * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; ring

theorem rightInverse_quadraticContactInv (m : ℕ) :
    Function.RightInverse (quadraticContactInv m) (quadraticContactMap m) := fun ⟨x, y, z⟩ ↦ by
  refine Prod.ext (funext fun _ ↦ by simp [quadraticContactMap, quadraticContactInv])
    (Prod.ext rfl ?_)
  simp only [quadraticContactMap, quadraticContactInv, Pi.smul_apply, smul_eq_mul]
  have h : ∑ i : Fin m, -2⁻¹ * x i * y i = -2⁻¹ * ∑ i : Fin m, x i * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; ring

theorem pullback_darbouxOneForm_quadraticContactMap (m : ℕ) :
    Differentiable ℂ (quadraticContactMap m) ∧
      Differentiable ℂ (quadraticContactInv m) ∧
      ∀ p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ,
        (darbouxOneForm m (quadraticContactMap m p)).comp
          (fderiv ℂ (quadraticContactMap m) p) = symmetricDarbouxForm m p := by
  let fstX := ContinuousLinearMap.fst ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ)
  let fstY := (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).comp
    (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ((Fin m → ℂ) × ℂ))
  have hsum_hd (p : StdSpace m) : HasFDerivAt (fun q : StdSpace m ↦ ∑ j : Fin m, q.1 j * q.2.1 j)
      (∑ j : Fin m, (p.2.1 j • projX m j + p.1 j • projY m j)) p := by
    simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ by
      simpa [projX, projY, add_comm] using
        ((projX m j).hasFDerivAt (x := p)).fun_mul ((projY m j).hasFDerivAt (x := p))
  have hdQ (p : StdSpace m) : HasFDerivAt (quadraticContactMap m)
      ((-(2 : ℂ) • fstX).prod (fstY.prod
        (projZ m - ∑ j : Fin m, (p.2.1 j • projX m j + p.1 j • projY m j)))) p :=
    ((fstX.hasFDerivAt (x := p)).const_smul (-(2 : ℂ))).prodMk
      ((fstY.hasFDerivAt (x := p)).prodMk (((projZ m).hasFDerivAt (x := p)).fun_sub (hsum_hd p)))
  have hdInv : Differentiable ℂ (quadraticContactInv m) := fun q ↦
    ((fstX.differentiableAt (x := q)).const_smul (-(2⁻¹ : ℂ))).prodMk
      ((fstY.differentiableAt (x := q)).prodMk (((projZ m).differentiableAt (x := q)).fun_sub
        ((hsum_hd q).differentiableAt.const_smul (2⁻¹ : ℂ))))
  refine ⟨fun p ↦ (hdQ p).differentiableAt, hdInv, fun p ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [(hdQ p).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply, fstX, fstY,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply, sum_apply, add_apply,
    darbouxOneForm_apply, symmetricDarbouxForm_apply, quadraticContactMap, projZ, projX, projY,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  rw [sub_sub, ← Finset.sum_add_distrib]
  exact congrArg (v.2.2 - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Holomorphic Contact Darboux Theorem.** Every holomorphic contact `1`-form on a
`(2m + 1)`-dimensional complex normed space is locally biholomorphically conformally equivalent to
`darbouxOneForm m`. -/
theorem exists_darboux_localBiholomorphism {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {m : ℕ} (hdim : Module.finrank ℂ V = 2 * m + 1)
    {α : V → V →L[ℂ] ℂ} {W : Set V} {x₀ : V} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (hα : DifferentiableOn ℂ α W) (hc : IsContactFormAt α x₀) :
    ∃ (Φ : OpenPartialHomeomorph ((Fin m → ℂ) × (Fin m → ℂ) × ℂ) V)
      (g : (Fin m → ℂ) × (Fin m → ℂ) × ℂ → ℂ),
      0 ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ W ∧
      DifferentiableOn ℂ Φ Φ.source ∧ DifferentiableOn ℂ Φ.symm Φ.target ∧
      DifferentiableOn ℂ g Φ.source ∧ (∀ p ∈ Φ.source, g p ≠ 0) ∧ g 0 = 1 ∧
      (∀ p ∈ Φ.source, (α (Φ p)).comp (fderiv ℂ Φ p) = g p • darbouxOneForm m p) ∧
      (∀ p ∈ Φ.source,
        (kerDistribution (darbouxOneForm m) p).map (fderiv ℂ Φ p).toLinearMap =
          kerDistribution α (Φ p)) := by
  obtain ⟨n, e₀, he₀_a, he₀_B⟩ :=
    (isContactFormAt_iff_isContact.mp hc).exists_linearEquiv_eq_stdContact
      (isAlt_toBilinForm_extDerivForm α x₀)
  have hnm : n = m := by
    have hfr := e₀.finrank_eq
    rw [hdim, Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self] at hfr; omega
  subst hnm
  let negFst : StdSpace n ≃ₗ[ℂ] StdSpace n :=
    { toFun := fun p ↦ (-p.1, p.2), invFun := fun p ↦ (-p.1, p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  let L : StdSpace n ≃L[ℂ] V := (negFst.trans e₀.symm).toContinuousLinearEquiv
  have hLa (p : StdSpace n) : α x₀ (L p) = darbouxOneForm n 0 p := by
    simpa [L, negFst, e₀.apply_symm_apply (-p.1, p.2), TauCeti.stdContactCovector_apply] using
      (LinearMap.congr_fun he₀_a (L p)).symm
  have hLB (p q : StdSpace n) :
      extDerivForm α x₀ (L p) (L q) = extDerivForm (darbouxOneForm n) 0 p q := by
    have hpq := LinearMap.congr_fun (LinearMap.congr_fun he₀_B (L p)) (L q)
    have heLp : e₀ (L p) = (-p.1, p.2) := e₀.apply_symm_apply (-p.1, p.2)
    have heLq : e₀ (L q) = (-q.1, q.2) := e₀.apply_symm_apply (-q.1, q.2)
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, heLp, heLq,
      TauCeti.stdContactBilinForm_apply, ContinuousLinearMap.toBilinForm_apply, dotProduct,
      Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib] at hpq
    rw [← hpq, extDerivForm_darbouxOneForm_apply, sub_neg_eq_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let aff : StdSpace n → V := fun p ↦ L p + x₀
  let affInv : V → StdSpace n := fun y ↦ L.symm (y - x₀)
  have haff_hd (p : StdSpace n) : HasFDerivAt aff (L : StdSpace n →L[ℂ] V) p :=
    (L.toContinuousLinearMap.hasFDerivAt (x := p)).add_const x₀
  let W' : Set (StdSpace n) := aff ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (L.continuous.add continuous_const)
  have h0W' : (0 : StdSpace n) ∈ W' := by simp [W', aff, hx₀]
  let α' : StdSpace n → StdSpace n →L[ℂ] ℂ := fun p ↦ (α (aff p)).comp (L : StdSpace n →L[ℂ] V)
  let compR := (ContinuousLinearMap.compL ℂ (StdSpace n) V ℂ).flip (L : StdSpace n →L[ℂ] V)
  have hα' : DifferentiableOn ℂ α' W' := compR.differentiable.comp_differentiableOn
    (hα.comp (L.differentiable.add_const x₀).differentiableOn fun _ hp ↦ hp)
  have hα'0 : α' 0 = darbouxOneForm n 0 := ContinuousLinearMap.ext fun p ↦ by
    simpa [α', aff] using hLa p
  have hdα'0 : extDerivForm α' 0 = extDerivForm (darbouxOneForm n) 0 := by
    have hα_at : HasFDerivAt α (fderiv ℂ α x₀) (aff 0) := by
      simpa [aff] using (hα.differentiableAt (hW.mem_nhds hx₀)).hasFDerivAt
    have hfd0 : HasFDerivAt α' (compR.comp ((fderiv ℂ α x₀).comp (L : StdSpace n →L[ℂ] V))) 0 := by
      change HasFDerivAt (⇑compR ∘ (α ∘ aff)) _ 0
      exact (compR.hasFDerivAt (x := α (aff 0))).comp 0 (hα_at.comp 0 (haff_hd 0))
    exact ContinuousLinearMap.ext fun p ↦ ContinuousLinearMap.ext fun q ↦ by
      simp only [extDerivForm_apply, hfd0.fderiv, compR, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      exact hLB p q
  have hc' : IsContactFormAt α' 0 := by
    rw [isContactFormAt_iff, hα'0, hdα'0]
    exact isContactFormAt_iff.mp (isContactFormAt_darbouxOneForm n 0)
  obtain ⟨Φ₀, g, h0_src, _, htgt_W', _, hΦ₀0, hΦ₀_holo, hΦ₀symm_holo, hg_holo, hgnz, hg0,
    hpull₀, hker₀⟩ := exists_localBiholomorphism_pullback_eq_smul hW' h0W'
      (differentiable_darbouxOneForm n).differentiableOn hα' hα'0 hdα'0 hc'
  have haffInv_cont : Continuous affInv :=
    L.symm.continuous.comp (continuous_id.sub continuous_const)
  let Φ : OpenPartialHomeomorph (StdSpace n) V :=
    { toFun := fun p ↦ aff (Φ₀ p), invFun := fun y ↦ Φ₀.symm (affInv y)
      source := Φ₀.source, target := affInv ⁻¹' Φ₀.target
      map_source' := fun p hp ↦ by simp [aff, affInv, Φ₀.map_source hp]
      map_target' := fun _ hy ↦ Φ₀.map_target hy
      left_inv' := fun p hp ↦ by simp [aff, affInv, Φ₀.left_inv hp]
      right_inv' := fun y hy ↦ by rw [Φ₀.right_inv hy]; simp [aff, affInv]
      open_source := Φ₀.open_source, open_target := Φ₀.open_target.preimage haffInv_cont
      continuousOn_toFun := (L.continuous.add continuous_const).comp_continuousOn Φ₀.continuousOn
      continuousOn_invFun := Φ₀.continuousOn_symm.comp haffInv_cont.continuousOn fun _ hy ↦ hy }
  have hfdΦ (p : StdSpace n) (hp : p ∈ Φ.source) :
      fderiv ℂ Φ p = (L : StdSpace n →L[ℂ] V).comp (fderiv ℂ Φ₀ p) :=
    ((haff_hd (Φ₀ p)).comp p
      (hΦ₀_holo.differentiableAt (Φ₀.open_source.mem_nhds hp)).hasFDerivAt).fderiv
  refine ⟨Φ, g, h0_src, by simp [Φ, aff, hΦ₀0],
    fun _ hy ↦ by simpa [W', aff, affInv] using htgt_W' hy,
    (L.differentiable.add_const x₀).comp_differentiableOn hΦ₀_holo,
    hΦ₀symm_holo.comp (L.symm.differentiable.comp
      (differentiable_id.sub_const x₀)).differentiableOn fun _ hy ↦ hy,
    hg_holo, hgnz, hg0, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hfdΦ p hp, ← ContinuousLinearMap.comp_assoc]; exact hpull₀ p hp
  · rw [hfdΦ p hp]; ext w
    have hw' : w ∈ kerDistribution α (Φ p) ↔ L.symm w ∈ kerDistribution α' (Φ₀ p) := by
      simp [mem_kerDistribution, α', Φ]
    rw [hw', ← hker₀ p hp]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, by rw [← hvw]; simp⟩,
      fun ⟨u, hu, huw⟩ ↦ ⟨u, hu, by simpa using congrArg L huw⟩⟩

end Darboux

/-! ### Three-dimensional specialization and non-vacuity / sharpness witnesses -/

section ThreeDim

private abbrev E3 := EuclideanSpace ℂ (Fin 3)

/-- The three-dimensional holomorphic contact wedge scalar `(η ∧ dη)_p(e₀, e₁, e₂)` on
`EuclideanSpace ℂ (Fin 3)`. -/
def wedgeExtDerivThree
    (η : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)
    (p : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  η p (EuclideanSpace.single 0 1) *
      extDerivForm η p (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) -
    η p (EuclideanSpace.single 1 1) *
      extDerivForm η p (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) +
    η p (EuclideanSpace.single 2 1) *
      extDerivForm η p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

theorem wedgeExtDerivThree_def
    (η : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)
    (p : EuclideanSpace ℂ (Fin 3)) :
    wedgeExtDerivThree η p =
      η p (EuclideanSpace.single 0 1) *
          extDerivForm η p (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) -
        η p (EuclideanSpace.single 1 1) *
          extDerivForm η p (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) +
        η p (EuclideanSpace.single 2 1) *
          extDerivForm η p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by rfl

private theorem euclidean_three_decomp (v : E3) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp

theorem isContactFormAt_iff_wedgeExtDerivThree_ne_zero
    {η : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ}
    {p : EuclideanSpace ℂ (Fin 3)} :
    IsContactFormAt η p ↔ wedgeExtDerivThree η p ≠ 0 := by
  set e0 : E3 := EuclideanSpace.single 0 1; set e1 : E3 := EuclideanSpace.single 1 1
  set e2 : E3 := EuclideanSpace.single 2 1
  set a0 := η p e0; set a1 := η p e1; set a2 := η p e2
  set b01 := extDerivForm η p e0 e1; set b02 := extDerivForm η p e0 e2
  set b12 := extDerivForm η p e1 e2
  have ha_eval (v : E3) : η p v = a0 * v 0 + a1 * v 1 + a2 * v 2 := by
    conv_lhs => rw [euclidean_three_decomp v]
    simp only [map_add, map_smul, smul_eq_mul, a0, a1, a2, e0, e1, e2]; ring
  have hB_eval (v w : E3) : extDerivForm η p v w = b01 * (v 0 * w 1 - v 1 * w 0) +
      b02 * (v 0 * w 2 - v 2 * w 0) + b12 * (v 1 * w 2 - v 2 * w 1) := by
    conv_lhs => rw [euclidean_three_decomp v, euclidean_three_decomp w]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, extDerivForm_apply_self,
      extDerivForm_swap η p e0 e1, extDerivForm_swap η p e0 e2, extDerivForm_swap η p e1 e2,
      b01, b02, b12, e0, e1, e2]; ring
  rw [isContactFormAt_iff, wedgeExtDerivThree_def]
  change (η p ≠ 0 ∧ _) ↔ a0 * b12 - a1 * b02 + a2 * b01 ≠ 0
  constructor
  · rintro ⟨_, hnd⟩ hΔ
    by_cases hb : b01 = 0 ∧ b02 = 0 ∧ b12 = 0
    · rcases hb with ⟨hb01, hb02, hb12⟩
      have hB0 (v w : E3) : extDerivForm η p v w = 0 := by simp [hB_eval, hb01, hb02, hb12]
      by_cases ha01 : a0 = 0 ∧ a1 = 0
      · have he0 := hnd e0 (by simp [ha_eval, e0, ha01.1]) fun w _ ↦ hB0 e0 w
        exact one_ne_zero (α := ℂ) (by simpa [e0] using congrArg (· (0 : Fin 3)) he0)
      · let u : E3 := a1 • e0 - a0 • e1
        have hu0 : u = 0 := hnd u (by simp [u, ha_eval, e0, e1]; ring) fun w _ ↦ hB0 u w
        exact ha01 ⟨neg_eq_zero.mp (by simpa [u, e0, e1] using congrArg (· (1 : Fin 3)) hu0),
          by simpa [u, e0, e1] using congrArg (· (0 : Fin 3)) hu0⟩
    · let u : E3 := b12 • e0 - b02 • e1 + b01 • e2
      have hu_ker : η p u = 0 := (by simp [u, ha_eval, e0, e1, e2]; ring : η p u = _).trans hΔ
      have hu0 := hnd u hu_ker fun w _ ↦ by simp [u, hB_eval, e0, e1, e2]; ring
      exact hb ⟨by simpa [u, e0, e1, e2] using congrArg (· (2 : Fin 3)) hu0,
        neg_eq_zero.mp (by simpa [u, e0, e1, e2] using congrArg (· (1 : Fin 3)) hu0),
        by simpa [u, e0, e1, e2] using congrArg (· (0 : Fin 3)) hu0⟩
  · intro hΔ
    refine ⟨fun h0 ↦ hΔ (by simp [a0, a1, a2, h0]), fun v hv hvw ↦ ?_⟩
    rw [ha_eval] at hv
    have hw12 : b01 * a2 * v 0 - b02 * a1 * v 0 - b12 * (a1 * v 1 + a2 * v 2) = 0 :=
      (by simp [hB_eval, e1, e2]; ring : extDerivForm η p v (a2 • e1 - a1 • e2) = _).symm.trans
        (hvw _ (by simp [ha_eval, e1, e2]; ring))
    have hw02 : -b01 * a2 * v 1 - b02 * (a0 * v 0 + a2 * v 2) - b12 * a0 * v 1 = 0 :=
      (by simp [hB_eval, e0, e2]; ring : extDerivForm η p v (a2 • e0 - a0 • e2) = _).symm.trans
        (hvw _ (by simp [ha_eval, e0, e2]; ring))
    have hw01 : -b01 * (a0 * v 0 + a1 * v 1) - b02 * a1 * v 2 + b12 * a0 * v 2 = 0 :=
      (by simp [hB_eval, e0, e1]; ring : extDerivForm η p v (a1 • e0 - a0 • e1) = _).symm.trans
        (hvw _ (by simp [ha_eval, e0, e1]; ring))
    have hv0 : (a0 * b12 - a1 * b02 + a2 * b01) * v 0 = 0 := by linear_combination b12 * hv + hw12
    have hv1 : (a0 * b12 - a1 * b02 + a2 * b01) * v 1 = 0 := by linear_combination -b02 * hv - hw02
    have hv2 : (a0 * b12 - a1 * b02 + a2 * b01) * v 2 = 0 := by linear_combination b01 * hv + hw01
    rw [euclidean_three_decomp v, (mul_eq_zero.mp hv0).resolve_left hΔ,
      (mul_eq_zero.mp hv1).resolve_left hΔ, (mul_eq_zero.mp hv2).resolve_left hΔ]; simp

/-- The standard three-dimensional holomorphic Darboux `1`-form `dz - x dy`
(`v ↦ v 2 - p 0 * v 1`). -/
def darbouxThreeForm (p : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  EuclideanSpace.proj 2 - p 0 • EuclideanSpace.proj 1

theorem darbouxThreeForm_def (p v : EuclideanSpace ℂ (Fin 3)) :
    darbouxThreeForm p v = v 2 - p 0 * v 1 := by simp [darbouxThreeForm]

@[simp, grind =] theorem darbouxThreeForm_apply (p v : EuclideanSpace ℂ (Fin 3)) :
    darbouxThreeForm p v = v 2 - p 0 * v 1 := darbouxThreeForm_def p v

/-- **Three-Dimensional Holomorphic Contact Darboux Theorem** on `EuclideanSpace ℂ (Fin 3)`. -/
theorem exists_darboux_three
    {η : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ}
    {W : Set (EuclideanSpace ℂ (Fin 3))}
    (hW : IsOpen W) (h0W : 0 ∈ W) (hη : DifferentiableOn ℂ η W)
    (hwedge : wedgeExtDerivThree η 0 ≠ 0) :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3)))
      (g : EuclideanSpace ℂ (Fin 3) → ℂ),
      0 ∈ Φ.source ∧ Φ 0 = 0 ∧ Φ.target ⊆ W ∧
      DifferentiableOn ℂ Φ Φ.source ∧ DifferentiableOn ℂ Φ.symm Φ.target ∧
      DifferentiableOn ℂ g Φ.source ∧ (∀ p ∈ Φ.source, g p ≠ 0) ∧ g 0 = 1 ∧
      (∀ p ∈ Φ.source, (η (Φ p)).comp (fderiv ℂ Φ p) = g p • darbouxThreeForm p) ∧
      (∀ p ∈ Φ.source,
        fderiv ℂ Φ p '' (kerDistribution darbouxThreeForm p : Set (EuclideanSpace ℂ (Fin 3))) =
          (kerDistribution η (Φ p) : Set (EuclideanSpace ℂ (Fin 3)))) := by
  have hdim : Module.finrank ℂ E3 = 2 * 1 + 1 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨Φ₁, g₁, h0_src, hΦ₁0, htgt_W, hΦ₁_holo, hΦ₁symm_holo, hg₁_holo, hg₁nz, hg₁0, hpull₁,
    hker₁⟩ := exists_darboux_localBiholomorphism hdim hW h0W hη
      (isContactFormAt_iff_wedgeExtDerivThree_ne_zero.mpr hwedge)
  let eₗ : E3 ≃ₗ[ℂ] ((Fin 1 → ℂ) × (Fin 1 → ℂ) × ℂ) :=
    { toFun := fun p ↦ (fun _ : Fin 1 ↦ p 0, fun _ : Fin 1 ↦ p 1, p 2)
      map_add' := fun _ _ ↦ by ext <;> rfl, map_smul' := fun _ _ ↦ by ext <;> rfl
      invFun := fun q ↦ q.1 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        q.2.1 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
        q.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)
      left_inv := fun p ↦ (euclidean_three_decomp p).symm
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; simp)
        (Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; simp) (by simp)) }
  let e : E3 ≃L[ℂ] ((Fin 1 → ℂ) × (Fin 1 → ℂ) × ℂ) := eₗ.toContinuousLinearEquiv
  let Φ : OpenPartialHomeomorph E3 E3 :=
    { toFun := fun p ↦ Φ₁ (e p), invFun := fun y ↦ e.symm (Φ₁.symm y)
      source := e ⁻¹' Φ₁.source, target := Φ₁.target
      map_source' := fun _ hp ↦ Φ₁.map_source hp
      map_target' := fun _ hy ↦ by simp [Φ₁.map_target hy]
      left_inv' := fun _ hp ↦ by simp [Φ₁.left_inv hp]
      right_inv' := fun _ hy ↦ by simp [Φ₁.right_inv hy]
      open_source := Φ₁.open_source.preimage e.continuous, open_target := Φ₁.open_target
      continuousOn_toFun := Φ₁.continuousOn.comp e.continuous.continuousOn fun _ hp ↦ hp
      continuousOn_invFun := e.symm.continuous.comp_continuousOn Φ₁.continuousOn_symm }
  have hfdΦ (p : E3) (hp : p ∈ Φ.source) :
      fderiv ℂ Φ p = (fderiv ℂ Φ₁ (e p)).comp e.toContinuousLinearMap :=
    (((hΦ₁_holo.differentiableAt (Φ₁.open_source.mem_nhds hp)).hasFDerivAt).comp p
      (e.toContinuousLinearMap.hasFDerivAt (x := p))).fderiv
  have he_form (p : E3) :
      (darbouxOneForm 1 (e p)).comp e.toContinuousLinearMap = darbouxThreeForm p := by
    ext v; simp [e, eₗ, darbouxOneForm_apply, darbouxThreeForm_apply]
  refine ⟨Φ, fun p ↦ g₁ (e p), by simpa [Φ] using h0_src, by simpa [Φ] using hΦ₁0, htgt_W,
    hΦ₁_holo.comp e.differentiable.differentiableOn fun _ hp ↦ hp,
    e.symm.differentiable.comp_differentiableOn hΦ₁symm_holo,
    hg₁_holo.comp e.differentiable.differentiableOn fun _ hp ↦ hp,
    fun p hp ↦ hg₁nz (e p) hp, by simpa using hg₁0, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hΦp : Φ p = Φ₁ (e p) := rfl
    rw [hΦp, hfdΦ p hp, ← ContinuousLinearMap.comp_assoc, hpull₁ (e p) hp,
      ContinuousLinearMap.smul_comp, he_form p]
  · have hΦp : Φ p = Φ₁ (e p) := rfl
    rw [hΦp, hfdΦ p hp]; ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : e v ∈ kerDistribution (darbouxOneForm 1) (e p) :=
        mem_kerDistribution.mpr
          ((DFunLike.congr_fun (he_form p) v).trans (mem_kerDistribution.mp hv))
      change fderiv ℂ Φ₁ (e p) (e v) ∈ (kerDistribution η (Φ₁ (e p)) : Set _)
      rw [← hker₁ (e p) hp]; exact ⟨e v, hv', rfl⟩
    · intro hw
      have hw' : w ∈ (kerDistribution (darbouxOneForm 1) (e p)).map
          (fderiv ℂ Φ₁ (e p)).toLinearMap := by
        rw [hker₁ (e p) hp]; exact hw
      rcases hw' with ⟨u, hu, rfl⟩
      refine ⟨e.symm u, ?_, by simp⟩
      rw [SetLike.mem_coe, mem_kerDistribution, ← DFunLike.congr_fun (he_form p) (e.symm u)]
      simpa using mem_kerDistribution.mp hu

/-- Coordinate specialization of the three-dimensional holomorphic contact Darboux theorem on
`Fin 3 → ℂ`. -/
theorem exists_darboux_pi_three
    {η : (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℂ] ℂ} {W : Set (Fin 3 → ℂ)}
    (hW : IsOpen W) (h0W : 0 ∈ W) (hη : DifferentiableOn ℂ η W)
    (hwedge :
      η 0 (Pi.single 0 1) * extDerivForm η 0 (Pi.single 1 1) (Pi.single 2 1) -
        η 0 (Pi.single 1 1) * extDerivForm η 0 (Pi.single 0 1) (Pi.single 2 1) +
        η 0 (Pi.single 2 1) * extDerivForm η 0 (Pi.single 0 1) (Pi.single 1 1) ≠ 0) :
    ∃ (Φ : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ)) (g : (Fin 3 → ℂ) → ℂ),
      0 ∈ Φ.source ∧ Φ 0 = 0 ∧ Φ.target ⊆ W ∧
      DifferentiableOn ℂ Φ Φ.source ∧ DifferentiableOn ℂ Φ.symm Φ.target ∧
      DifferentiableOn ℂ g Φ.source ∧ (∀ p ∈ Φ.source, g p ≠ 0) ∧ g 0 = 1 ∧
      ∀ p ∈ Φ.source, ∀ v : Fin 3 → ℂ,
        η (Φ p) (fderiv ℂ Φ p v) = g p * (v 2 - p 0 * v 1) := by
  let E : E3 ≃L[ℂ] (Fin 3 → ℂ) := EuclideanSpace.equiv (Fin 3) ℂ
  let ηE : E3 → E3 →L[ℂ] ℂ := fun p ↦ (η (E p)).comp E.toContinuousLinearMap
  let compR := (ContinuousLinearMap.compL ℂ E3 (Fin 3 → ℂ) ℂ).flip E.toContinuousLinearMap
  have hηE : DifferentiableOn ℂ ηE (E ⁻¹' W) := compR.differentiable.comp_differentiableOn
    (hη.comp E.differentiable.differentiableOn fun _ hp ↦ hp)
  have h0 : HasFDerivAt η (fderiv ℂ η 0) (E 0) := by
    simpa using (hη.differentiableAt (hW.mem_nhds h0W)).hasFDerivAt
  have hfd0 : HasFDerivAt ηE (compR.comp ((fderiv ℂ η 0).comp E.toContinuousLinearMap)) 0 := by
    change HasFDerivAt (⇑compR ∘ (η ∘ ⇑E)) _ 0
    exact (compR.hasFDerivAt (x := η (E 0))).comp 0
      (h0.comp 0 (E.toContinuousLinearMap.hasFDerivAt (x := 0)))
  have hEs (i : Fin 3) : E (EuclideanSpace.single i 1) = Pi.single i 1 := by
    ext j; simp [E, PiLp.single_apply, Pi.single_apply]
  have hwE : wedgeExtDerivThree ηE 0 ≠ 0 := by
    simpa [wedgeExtDerivThree_def, ηE, extDerivForm_apply, hfd0.fderiv, compR, hEs] using hwedge
  obtain ⟨Φ₀, g₀, h0_src, hΦ₀0, htgt, hΦ₀_holo, hΦ₀symm_holo, hg₀_holo, hg₀nz, hg₀0, hpull₀, -⟩ :=
    exists_darboux_three (hW.preimage E.continuous) (by simpa using h0W) hηE hwE
  let Φ : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ) :=
    { toFun := fun p ↦ E (Φ₀ (E.symm p)), invFun := fun y ↦ E (Φ₀.symm (E.symm y))
      source := E.symm ⁻¹' Φ₀.source, target := E.symm ⁻¹' Φ₀.target
      map_source' := fun _ hp ↦ by simp [Φ₀.map_source hp]
      map_target' := fun _ hy ↦ by simp [Φ₀.map_target hy]
      left_inv' := fun _ hp ↦ by simp [Φ₀.left_inv hp]
      right_inv' := fun _ hy ↦ by simp [Φ₀.right_inv hy]
      open_source := Φ₀.open_source.preimage E.symm.continuous
      open_target := Φ₀.open_target.preimage E.symm.continuous
      continuousOn_toFun := E.continuous.comp_continuousOn
        (Φ₀.continuousOn.comp E.symm.continuous.continuousOn fun _ hp ↦ hp)
      continuousOn_invFun := E.continuous.comp_continuousOn
        (Φ₀.continuousOn_symm.comp E.symm.continuous.continuousOn fun _ hy ↦ hy) }
  refine ⟨Φ, fun p ↦ g₀ (E.symm p), by simpa [Φ] using h0_src, by simpa [Φ] using hΦ₀0,
    fun _ hy ↦ by simpa using htgt hy,
    E.differentiable.comp_differentiableOn
      (hΦ₀_holo.comp E.symm.differentiable.differentiableOn fun _ hp ↦ hp),
    E.differentiable.comp_differentiableOn
      (hΦ₀symm_holo.comp E.symm.differentiable.differentiableOn fun _ hy ↦ hy),
    hg₀_holo.comp E.symm.differentiable.differentiableOn fun _ hp ↦ hp,
    fun p hp ↦ hg₀nz (E.symm p) hp, by simpa using hg₀0, fun p hp v ↦ ?_⟩
  have hd_inner : HasFDerivAt (fun q ↦ Φ₀ (E.symm q))
      ((fderiv ℂ Φ₀ (E.symm p)).comp E.symm.toContinuousLinearMap) p :=
    ((hΦ₀_holo.differentiableAt (Φ₀.open_source.mem_nhds hp)).hasFDerivAt).comp p
      (E.symm.toContinuousLinearMap.hasFDerivAt (x := p))
  have hfd : fderiv ℂ Φ p = E.toContinuousLinearMap.comp
      ((fderiv ℂ Φ₀ (E.symm p)).comp E.symm.toContinuousLinearMap) := by
    change fderiv ℂ (⇑E ∘ fun q ↦ Φ₀ (E.symm q)) p = _
    exact ((E.toContinuousLinearMap.hasFDerivAt (x := Φ₀ (E.symm p))).comp p hd_inner).fderiv
  have hpv := DFunLike.congr_fun (hpull₀ (E.symm p) hp) (E.symm v)
  rw [hfd]; simpa [Φ, ηE, darbouxThreeForm_apply, E] using hpv

theorem wedgeExtDerivThree_darbouxThreeForm (p : EuclideanSpace ℂ (Fin 3)) :
    wedgeExtDerivThree darbouxThreeForm p = -1 := by
  let L : E3 →L[ℂ] E3 →L[ℂ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℂ] ℂ).smulRight (EuclideanSpace.proj (1 : Fin 3))
  have heq : darbouxThreeForm = (fun _ ↦ (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℂ] ℂ)) - ⇑L := rfl
  have hfd : fderiv ℂ darbouxThreeForm p = -L := by
    rw [heq]; simpa using ((hasFDerivAt_const (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℂ] ℂ) p).sub
      (L.hasFDerivAt (x := p))).fderiv
  simp [wedgeExtDerivThree_def, darbouxThreeForm_apply, extDerivForm_apply, hfd, L]

theorem isContactFormAt_darbouxThreeForm (p : EuclideanSpace ℂ (Fin 3)) :
    IsContactFormAt darbouxThreeForm p := by
  rw [isContactFormAt_iff_wedgeExtDerivThree_ne_zero, wedgeExtDerivThree_darbouxThreeForm]
  exact neg_ne_zero.mpr one_ne_zero

/-- The closed holomorphic `1`-form `dz` (`v ↦ v 2`) on `EuclideanSpace ℂ (Fin 3)`. -/
def closedThreeForm (_p : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  EuclideanSpace.proj 2

theorem closedThreeForm_def (p v : EuclideanSpace ℂ (Fin 3)) : closedThreeForm p v = v 2 := by rfl

@[simp, grind =] theorem closedThreeForm_apply (p v : EuclideanSpace ℂ (Fin 3)) :
    closedThreeForm p v = v 2 := by rfl

/-- Horizontal vector field `X₀(x, y, z) = (1, 0, 0)` in `ker darbouxThreeForm`. -/
def darbouxHorizontalZero (_p : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single 0 1

/-- Horizontal vector field `X₁(x, y, z) = (0, 1, x)` in `ker darbouxThreeForm`. -/
def darbouxHorizontalOne (p : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single 1 1 + p 0 • EuclideanSpace.single 2 1

theorem lieBracket_darbouxHorizontal_zero_one (p : EuclideanSpace ℂ (Fin 3)) :
    darbouxHorizontalZero p ∈ kerDistribution darbouxThreeForm p ∧
      darbouxHorizontalOne p ∈ kerDistribution darbouxThreeForm p ∧
      VectorField.lieBracket ℂ darbouxHorizontalZero darbouxHorizontalOne p =
        EuclideanSpace.single 2 1 ∧
      VectorField.lieBracket ℂ darbouxHorizontalZero darbouxHorizontalOne p ∉
        kerDistribution darbouxThreeForm p := by
  have hd0 : fderiv ℂ darbouxHorizontalZero p = 0 := fderiv_const_apply _
  let L₁ : E3 →L[ℂ] E3 := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℂ] ℂ).smulRight
    (EuclideanSpace.single (2 : Fin 3) (1 : ℂ))
  have hd1 : HasFDerivAt darbouxHorizontalOne L₁ p :=
    ((hasFDerivAt_const (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)) p).fun_add
      (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℂ] ℂ).hasFDerivAt (x := p)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℂ)))).congr_fderiv (zero_add L₁)
  have hbr : VectorField.lieBracket ℂ darbouxHorizontalZero darbouxHorizontalOne p =
      EuclideanSpace.single 2 1 := by
    simp [VectorField.lieBracket, hd0, hd1.fderiv, L₁, darbouxHorizontalZero]
  refine ⟨by simp [darbouxHorizontalZero], by simp [darbouxHorizontalOne], hbr, ?_⟩
  rw [hbr, mem_kerDistribution, darbouxThreeForm_apply]; simp

/-- Sharpness witness: `closedThreeForm` (`dz`) has vanishing wedge scalar, fails
`IsContactFormAt`, has involutive kernel under `VectorField.lieBracket ℂ`, and admits no local
biholomorphism on a nonempty open domain mapping `ker darbouxThreeForm` into
`ker closedThreeForm`. -/
theorem no_localBiholomorphism_darboux_to_closedThreeForm :
    (∀ p : EuclideanSpace ℂ (Fin 3), wedgeExtDerivThree closedThreeForm p = 0) ∧
      (∀ p : EuclideanSpace ℂ (Fin 3), ¬ IsContactFormAt closedThreeForm p) ∧
      (∀ (U : Set (EuclideanSpace ℂ (Fin 3))) (X Y : EuclideanSpace ℂ (Fin 3) →
          EuclideanSpace ℂ (Fin 3)),
        IsOpen U → DifferentiableOn ℂ X U → DifferentiableOn ℂ Y U →
        (∀ q ∈ U, X q ∈ kerDistribution closedThreeForm q) →
        (∀ q ∈ U, Y q ∈ kerDistribution closedThreeForm q) →
        ∀ p ∈ U, VectorField.lieBracket ℂ X Y p ∈ kerDistribution closedThreeForm p) ∧
      ¬ ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3)),
        Φ.source.Nonempty ∧ DifferentiableOn ℂ Φ Φ.source ∧
          DifferentiableOn ℂ Φ.symm Φ.target ∧
          ∀ p ∈ Φ.source, MapsTo (fderiv ℂ Φ p)
            (kerDistribution darbouxThreeForm p) (kerDistribution closedThreeForm (Φ p)) := by
  have hw0 (p : E3) : wedgeExtDerivThree closedThreeForm p = 0 := by
    have hconst : closedThreeForm = fun _ ↦ EuclideanSpace.proj 2 := rfl
    simp [wedgeExtDerivThree_def, hconst, extDerivForm_const]
  refine ⟨hw0, fun p hp ↦ (isContactFormAt_iff_wedgeExtDerivThree_ne_zero.mp hp) (hw0 p),
    fun U X Y hU hX hY hXker hYker p hp ↦ ?_, ?_⟩
  · have hdir {Z : E3 → E3} (hZ : DifferentiableOn ℂ Z U)
        (hZk : ∀ q ∈ U, Z q ∈ kerDistribution closedThreeForm q) (w : E3) :
        (fderiv ℂ Z p w) 2 = 0 := by
      have hZp : HasFDerivAt (fun q ↦ (Z q) (2 : Fin 3)) (0 : E3 →L[ℂ] ℂ) p :=
        (hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ mem_kerDistribution.mp (hZk q hq))
      have hc := (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℂ] ℂ).hasFDerivAt (x := Z p)).comp p
        (hZ.differentiableAt (hU.mem_nhds hp)).hasFDerivAt).unique hZp
      simpa using DFunLike.congr_fun hc w
    simp [mem_kerDistribution, VectorField.lieBracket, hdir hX hXker (Y p), hdir hY hYker (X p)]
  · rintro ⟨Φ, ⟨p₀, hp₀⟩, hΦ_holo, hΦsymm_holo, hmaps⟩
    let f : E3 → ℂ := fun q ↦ (Φ q) 2
    have hfc : ContDiffAt ℂ ∞ f p₀ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).contDiff.comp_contDiffOn
        (hΦ_holo.contDiffOn_of_finiteDimensional Φ.open_source)).contDiffAt
        (Φ.open_source.mem_nhds hp₀)
    have hfd_f (q : E3) (hq : q ∈ Φ.source) (v : E3) : fderiv ℂ f q v = (fderiv ℂ Φ q v) 2 :=
      DFunLike.congr_fun (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℂ] ℂ).hasFDerivAt
        (x := Φ q)).comp q
        (hΦ_holo.differentiableAt (Φ.open_source.mem_nhds hq)).hasFDerivAt).fderiv v
    have hX0_zero : (fun q ↦ fderiv ℂ f q (darbouxHorizontalZero q)) =ᶠ[𝓝 p₀] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hp₀) fun q hq ↦
        (hfd_f q hq _).trans (mem_kerDistribution.mp
          (hmaps q hq (lieBracket_darbouxHorizontal_zero_one q).1))
    have hX1_zero : (fun q ↦ fderiv ℂ f q (darbouxHorizontalOne q)) =ᶠ[𝓝 p₀] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hp₀) fun q hq ↦
        (hfd_f q hq _).trans (mem_kerDistribution.mp
          (hmaps q hq (lieBracket_darbouxHorizontal_zero_one q).2.1))
    have hX1_diff : DifferentiableAt ℂ darbouxHorizontalOne p₀ :=
      (differentiable_const (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)) p₀).fun_add
        (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℂ] ℂ).differentiableAt (x := p₀)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℂ)))
    have hbr_f := VectorField.fderiv_apply_lieBracket (V := darbouxHorizontalZero)
      (W := darbouxHorizontalOne) hfc (by simp) (differentiable_const _ p₀) hX1_diff
    rw [((hasFDerivAt_const (0 : ℂ) p₀).congr_of_eventuallyEq hX1_zero).fderiv,
      ((hasFDerivAt_const (0 : ℂ) p₀).congr_of_eventuallyEq hX0_zero).fderiv,
      (lieBracket_darbouxHorizontal_zero_one p₀).2.2.1] at hbr_f
    have he2_0 : (fderiv ℂ Φ p₀ (EuclideanSpace.single 2 1)) 2 = 0 := by
      rw [← hfd_f p₀ hp₀]; simpa using hbr_f
    have he0_0 : (fderiv ℂ Φ p₀ (EuclideanSpace.single 0 1)) 2 = 0 :=
      mem_kerDistribution.mp (hmaps p₀ hp₀ (lieBracket_darbouxHorizontal_zero_one p₀).1)
    have he1_0 : (fderiv ℂ Φ p₀ (EuclideanSpace.single 1 1)) 2 = 0 := by
      simpa [darbouxHorizontalOne, he2_0] using mem_kerDistribution.mp
        (hmaps p₀ hp₀ (lieBracket_darbouxHorizontal_zero_one p₀).2.1)
    have hall (v : E3) : (fderiv ℂ Φ p₀ v) 2 = 0 := by
      rw [euclidean_three_decomp v]; simp [he0_0, he1_0, he2_0]
    have hy := Φ.map_source hp₀
    have hd1' : HasFDerivAt Φ (fderiv ℂ Φ p₀) (Φ.symm (Φ p₀)) := by
      rw [Φ.left_inv hp₀]; exact (hΦ_holo.differentiableAt (Φ.open_source.mem_nhds hp₀)).hasFDerivAt
    have hright := (hd1'.comp (Φ p₀)
      (hΦsymm_holo.differentiableAt (Φ.open_target.mem_nhds hy)).hasFDerivAt).unique
      ((hasFDerivAt_id (Φ p₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Φ.open_target.mem_nhds hy) fun z hz ↦ Φ.right_inv hz))
    have h10 := congrArg (· 2) (DFunLike.congr_fun hright (EuclideanSpace.single 2 1))
    simp [hall] at h10

end ThreeDim

end HolomorphicContact
