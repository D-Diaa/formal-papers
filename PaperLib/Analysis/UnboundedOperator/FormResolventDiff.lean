/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Complex-Parameter Form Resolvents and Birman–Suslina Form-Resolvent Difference Theory

Complex-parameter `H →L[ℂ] V` resolvent lifts, sharp `H →L[ℂ] V` energy norm bounds, and the
complex-`ζ` Birman–Suslina form-resolvent difference identity with iterated Taylor/Neumann
expansions for Kato closed-form operators `formOperator ι q hι_inj hι_dense` on complex Hilbert
spaces `V` and `H` with continuous injective dense-range embedding `ι : V →L[ℂ] H`:

1. **Complex-Parameter Form Resolvents (`H →L[ℂ] H`, `H →L[ℂ] V`)**: `formResolventSub`, lifts
   `formResolventAtV` / `formResolventSubV`, and sharp `μ_+^{-1/2}` / coercive norm bounds.
2. **Variational Resolvent Difference & Riesz Operator**: universal inner-product difference
   identities and the Riesz representation `formDiffOp q₀ q : V →L[ℂ] V`.
3. **Birman–Suslina Difference Identity & Iterated Expansions**: under `⟪u, v⟫_V = (q₀)_{μ₊}(u, v)`,
   `formUpsilon`, `formUpsilonV`, `formResolventSubV = ι† ∘L formUpsilon`, the Birman–Suslina
   identity in both conventions, adjoint forms, `V`-lift, and `n`/1/2-step Taylor bounds.
4. **Non-Vacuity Witness** on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `MagneticSchrodinger`: `formResolventSub`, `formResolventAtV`, `formResolventSubV`,
  `apply_formResolventSubV`, `shiftedForm_formResolventSubV_self`,
  `norm_formResolventSubV_le_of_semibounded`, `norm_formResolventSubV_le_of_nonneg`,
  `norm_formResolventSubV_le_of_beta`, `norm_formResolventSubV_le_of_coercive`,
  `inner_formResolventSub_sub_eq`, `formDiffOp`, `isSelfAdjoint_formDiffOp`,
  `norm_formDiffOp_le_of_abs_re_le`, `formUpsilon`, `formUpsilonV`,
  `formResolventSubV_eq_adjoint_comp_formUpsilon`, `norm_formResolventSubV_le_inv_sqrt`,
  `formResolventSub_sub_formResolventSub_eq`, `formResolventSubV_sub_formResolventSubV_eq`,
  `formResolventSub_iterate_eq`, `formResolventSub_taylor_one_step`,
  `norm_formResolventSub_taylor_one_step_le`, `formResolventSub_taylor_two_step`,
  `norm_formResolventSub_taylor_two_step_le`, `exists_birmanSuslina_euclideanSpace_witness`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace MagneticSchrodinger

/-! ### Section 1: Complex-Parameter Form Resolvents and `H →L[ℂ] V` Energy Bounds -/

section ComplexFormResolvent

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma re_inner_self_complex' (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Subtractive form resolvent `formResolventSub ζ := -(formOperator ...).resolvent ζ`,
representing `(A_q - ζ I)⁻¹ : H →L[ℂ] H`. -/
@[expose] def formResolventSub (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (ζ : ℂ) : H →L[ℂ] H :=
  -((formOperator ι q hι_inj hι_dense).resolvent ζ)

/-- Unfolding identity for `formResolventSub`. -/
theorem formResolventSub_def (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (ζ : ℂ) :
    formResolventSub ι q hι_inj hι_dense ζ =
      -((formOperator ι q hι_inj hι_dense).resolvent ζ) := rfl

/-- Evaluation of `formResolventSub`. -/
@[simp, grind =]
theorem formResolventSub_apply (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (ζ : ℂ) (F : H) :
    formResolventSub ι q hι_inj hι_dense ζ F =
      -((formOperator ι q hι_inj hι_dense).resolvent ζ F) := rfl

/-- Operator norm identity `‖formResolventSub ζ‖ = ‖(formOperator ...).resolvent ζ‖`. -/
@[simp]
theorem norm_formResolventSub_eq (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (ζ : ℂ) :
    ‖formResolventSub ι q hι_inj hι_dense ζ‖ =
      ‖(formOperator ι q hι_inj hι_dense).resolvent ζ‖ := by rw [formResolventSub_def, norm_neg]

section SubProperties

variable {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι}

/-- `formResolventSub ζ F` lies in `dom(formOperator)` for `ζ` in the resolvent set. -/
theorem formResolventSub_mem_domain {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F : H) :
    formResolventSub ι q hι_inj hι_dense ζ F ∈ (formOperator ι q hι_inj hι_dense).domain :=
  (formOperator ι q hι_inj hι_dense).domain.neg_mem (LinearPMap.resolvent_mem_domain hζ F)

/-- Right-inverse identity `(formOperator - ζ I) (formResolventSub ζ F) = F`. -/
theorem apply_formResolventSub_sub_smul {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F : H) :
    formOperator ι q hι_inj hι_dense
        ⟨formResolventSub ι q hι_inj hι_dense ζ F, formResolventSub_mem_domain hζ F⟩ -
      ζ • formResolventSub ι q hι_inj hι_dense ζ F = F := by
  set A := formOperator ι q hι_inj hι_dense
  have hsub : (⟨formResolventSub ι q hι_inj hι_dense ζ F,
      formResolventSub_mem_domain hζ F⟩ : A.domain) =
      -⟨A.resolvent ζ F, LinearPMap.resolvent_mem_domain hζ F⟩ := Subtype.ext rfl
  rw [hsub, A.map_neg, formResolventSub_apply, smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact LinearPMap.smul_sub_apply_resolvent hζ F

/-- Action identity `formOperator (formResolventSub ζ F) = F + ζ • formResolventSub ζ F`. -/
theorem apply_formResolventSub {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (F : H) : formOperator ι q hι_inj hι_dense
        ⟨formResolventSub ι q hι_inj hι_dense ζ F, formResolventSub_mem_domain hζ F⟩ =
      F + ζ • formResolventSub ι q hι_inj hι_dense ζ F :=
  eq_add_of_sub_eq (apply_formResolventSub_sub_smul hζ F)

/-- Left-inverse identity `formResolventSub ζ (formOperator u - ζ • u) = u` on `dom(formOperator)`.
-/
theorem formResolventSub_apply_sub_smul {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (u : (formOperator ι q hι_inj hι_dense).domain) : formResolventSub ι q hι_inj hι_dense ζ
      (formOperator ι q hι_inj hι_dense u - ζ • (u : H)) = (u : H) := by
  rw [formResolventSub_apply, ← map_neg, neg_sub]; exact LinearPMap.resolvent_smul_sub_apply hζ u

/-- First resolvent identity for `formResolventSub`. -/
theorem formResolventSub_sub_formResolventSub {ζ ζ' : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ' : ζ' ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q hι_inj hι_dense ζ' =
      (ζ - ζ') • (formResolventSub ι q hι_inj hι_dense ζ ∘L
        formResolventSub ι q hι_inj hι_dense ζ') := by
  rw [formResolventSub_def, formResolventSub_def, neg_sub_neg,
    LinearPMap.resolvent_sub_resolvent hζ' hζ, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg, LinearPMap.resolvent_comm hζ' hζ]

/-- Adjoint of `formResolventSub` when `formOperator` is self-adjoint. -/
theorem adjoint_formResolventSub [CompleteSpace H] {ζ : ℂ}
    (hsa : IsSelfAdjoint (formOperator ι q hι_inj hι_dense))
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    (formResolventSub ι q hι_inj hι_dense ζ).adjoint =
      formResolventSub ι q hι_inj hι_dense (conj ζ) := by
  rw [formResolventSub_def, formResolventSub_def, map_neg, hsa.adjoint_resolvent hζ]

/-- At `-μ` with `shiftedForm ι q μ` coercive, `formResolventSub (-μ)` equals `formInv`. -/
theorem formResolventSub_neg_ofReal [CompleteSpace V] (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    {μ : ℝ} (hq_coer : (shiftedForm ι q μ).IsSesqCoercive) :
    formResolventSub ι q hι_inj hι_dense (-(μ : ℂ)) =
      formInv ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer := by
  rw [formResolventSub_def,
    resolvent_formOperator_neg_of_shiftedForm_coercive hι_inj hι_dense hq_herm hq_coer, neg_neg]

end SubProperties

section ResolventLift

variable {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι}

private lemma exists_preimage_resolvent_formOperator {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F : H) :
    ∃ x : V, ι x = (formOperator ι q hι_inj hι_dense).resolvent ζ F :=
  let ⟨x, hx, _⟩ := (mem_formOperator_domain_iff hι_inj hι_dense _).mp
    (LinearPMap.resolvent_mem_domain hζ F); ⟨x, hx⟩

private def formResolventAtVLinear (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) : H →ₗ[ℂ] V where
  toFun F := (exists_preimage_resolvent_formOperator hζ F).choose
  map_add' F₁ F₂ := hι_inj <| by
    rw [(exists_preimage_resolvent_formOperator hζ (F₁ + F₂)).choose_spec, map_add, map_add,
      (exists_preimage_resolvent_formOperator hζ F₁).choose_spec,
      (exists_preimage_resolvent_formOperator hζ F₂).choose_spec]
  map_smul' c F := hι_inj <| by
    simp only [RingHom.id_apply]
    rw [(exists_preimage_resolvent_formOperator hζ (c • F)).choose_spec, map_smul, map_smul,
      (exists_preimage_resolvent_formOperator hζ F).choose_spec]

private lemma isClosed_graph_formResolventAtVLinear {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    _root_.IsClosed ((formResolventAtVLinear ι q hι_inj hι_dense hζ).graph : Set (H × V)) := by
  have hgraph : ((formResolventAtVLinear ι q hι_inj hι_dense hζ).graph : Set (H × V)) =
      { p : H × V | ι p.2 = (formOperator ι q hι_inj hι_dense).resolvent ζ p.1 } := by
    ext p; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ hp ▸ (exists_preimage_resolvent_formOperator hζ p.1).choose_spec,
      fun hp ↦ hι_inj (hp.trans (exists_preimage_resolvent_formOperator hζ p.1).choose_spec.symm)⟩
  rw [hgraph]; exact isClosed_eq (ι.continuous.comp continuous_snd)
    (((formOperator ι q hι_inj hι_dense).resolvent ζ).continuous.comp continuous_fst)

variable [CompleteSpace V] [CompleteSpace H]

/-- Bounded `V`-valued resolvent lift `formResolventAtV : H →L[ℂ] V` of
`(formOperator ι q hι_inj hι_dense).resolvent ζ` (`(ζ I - A_q)⁻¹`), via the closed graph theorem.
-/
def formResolventAtV (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) : H →L[ℂ] V :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_formResolventAtVLinear hζ)

/-- Embedding `formResolventAtV` back to `H` recovers `(formOperator ι q ...).resolvent ζ`. -/
@[simp, grind =]
theorem map_formResolventAtV {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (F : H) : ι (formResolventAtV ι q hι_inj hι_dense hζ F) =
      (formOperator ι q hι_inj hι_dense).resolvent ζ F := by
  rw [formResolventAtV, ContinuousLinearMap.coeFn_ofIsClosedGraph]
  exact (exists_preimage_resolvent_formOperator hζ F).choose_spec

/-- Operator composition identity `ι ∘L formResolventAtV = (formOperator ...).resolvent ζ`. -/
theorem comp_formResolventAtV {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ι.comp (formResolventAtV ι q hι_inj hι_dense hζ) =
      (formOperator ι q hι_inj hι_dense).resolvent ζ := by ext F; simp

/-- Uniqueness of the `V`-valued resolvent lift along the injective embedding `ι`. -/
theorem unique_formResolventAtV {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {F : H} {x : V} (hx : ι x = (formOperator ι q hι_inj hι_dense).resolvent ζ F) :
    x = formResolventAtV ι q hι_inj hι_dense hζ F :=
  hι_inj (hx.trans (map_formResolventAtV hζ F).symm)

/-- Variational identity for `formResolventAtV`. -/
theorem apply_formResolventAtV {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (F : H) (v : V) : q v (formResolventAtV ι q hι_inj hι_dense hζ F) -
      ζ * ⟪ι v, ι (formResolventAtV ι q hι_inj hι_dense hζ F)⟫_ℂ = -⟪ι v, F⟫_ℂ := by
  have hq := inner_formOperator_apply hι_inj hι_dense
    ⟨(formOperator ι q hι_inj hι_dense).resolvent ζ F, LinearPMap.resolvent_mem_domain hζ F⟩
    (map_formResolventAtV hζ F) v
  rw [LinearPMap.apply_resolvent hζ F, inner_sub_right, inner_smul_right,
    ← map_formResolventAtV hζ F] at hq; linear_combination -hq

/-- At `-μ` with `shiftedForm ι q μ` coercive, `formResolventAtV (-μ)` equals `-formInvV`. -/
theorem formResolventAtV_neg_ofReal (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive)
    (hζ : -(μ : ℂ) ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventAtV ι q hι_inj hι_dense hζ =
      -formInvV ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer := by
  ext F; symm; refine unique_formResolventAtV hζ ?_
  rw [neg_apply, map_neg, ← formInv_apply,
    resolvent_formOperator_neg_of_shiftedForm_coercive hι_inj hι_dense hq_herm hq_coer, neg_apply]

/-- Subtractive `V`-valued resolvent lift `formResolventSubV : H →L[ℂ] V` of
`formResolventSub ζ = (A_q - ζ I)⁻¹`. -/
@[expose] def formResolventSubV (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) : H →L[ℂ] V :=
  -(formResolventAtV ι q hι_inj hι_dense hζ)

/-- Unfolding identity for `formResolventSubV`. -/
theorem formResolventSubV_def {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSubV ι q hι_inj hι_dense hζ = -(formResolventAtV ι q hι_inj hι_dense hζ) := rfl

/-- Evaluation of `formResolventSubV`. -/
@[simp, grind =]
theorem formResolventSubV_apply {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F : H) :
    formResolventSubV ι q hι_inj hι_dense hζ F = -(formResolventAtV ι q hι_inj hι_dense hζ F) := rfl

/-- Operator norm identity `‖formResolventSubV hζ‖ = ‖formResolventAtV hζ‖`. -/
@[simp]
theorem norm_formResolventSubV_eq {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ‖formResolventSubV ι q hι_inj hι_dense hζ‖ = ‖formResolventAtV ι q hι_inj hι_dense hζ‖ := by
  rw [formResolventSubV_def, norm_neg]

/-- Embedding `formResolventSubV` back to `H` recovers `formResolventSub`. -/
theorem map_formResolventSubV {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F : H) :
    ι (formResolventSubV ι q hι_inj hι_dense hζ F) = formResolventSub ι q hι_inj hι_dense ζ F := by
  rw [formResolventSubV_apply, map_neg, map_formResolventAtV, formResolventSub_apply]

/-- Operator composition identity `ι ∘L formResolventSubV = formResolventSub`. -/
theorem comp_formResolventSubV {ζ : ℂ} (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ι.comp (formResolventSubV ι q hι_inj hι_dense hζ) = formResolventSub ι q hι_inj hι_dense ζ := by
  ext F; simp

/-- Uniqueness of `formResolventSubV` along the injective embedding `ι`. -/
theorem unique_formResolventSubV {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) {F : H} {x : V}
    (hx : ι x = formResolventSub ι q hι_inj hι_dense ζ F) :
    x = formResolventSubV ι q hι_inj hι_dense hζ F :=
  hι_inj (hx.trans (map_formResolventSubV hζ F).symm)

/-- Variational identity for `formResolventSubV`. -/
theorem apply_formResolventSubV {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F : H) (v : V) :
    q v (formResolventSubV ι q hι_inj hι_dense hζ F) -
        ζ * ⟪ι v, ι (formResolventSubV ι q hι_inj hι_dense hζ F)⟫_ℂ = ⟪ι v, F⟫_ℂ := by
  have h := apply_formResolventAtV hζ F v
  rw [formResolventSubV_apply, map_neg, map_neg, inner_neg_right, mul_neg]; linear_combination -h

/-- At `-μ` with `shiftedForm ι q μ` coercive, `formResolventSubV (-μ)` equals `formInvV`. -/
theorem formResolventSubV_neg_ofReal (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive)
    (hζ : -(μ : ℂ) ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSubV ι q hι_inj hι_dense hζ =
      formInvV ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer := by
  rw [formResolventSubV_def, formResolventAtV_neg_ofReal hq_herm hq_coer hζ, neg_neg]

/-- Lifted first resolvent identity in `H →L[ℂ] V`. -/
theorem formResolventSubV_sub_formResolventSubV {ζ ζ' : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ' : ζ' ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSubV ι q hι_inj hι_dense hζ - formResolventSubV ι q hι_inj hι_dense hζ' =
      (ζ - ζ') • (formResolventSubV ι q hι_inj hι_dense hζ ∘L
        formResolventSub ι q hι_inj hι_dense ζ') := by
  ext F; refine hι_inj ?_
  rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    map_formResolventSubV, map_formResolventSubV, map_formResolventSubV]
  exact congrArg (fun M : H →L[ℂ] H ↦ M F) (formResolventSub_sub_formResolventSub hζ hζ')

/-- Lifted first resolvent identity for `formResolventAtV`. -/
theorem formResolventAtV_sub_formResolventAtV {ζ ζ' : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ' : ζ' ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventAtV ι q hι_inj hι_dense hζ - formResolventAtV ι q hι_inj hι_dense hζ' =
      (ζ' - ζ) • (formResolventAtV ι q hι_inj hι_dense hζ ∘L
        (formOperator ι q hι_inj hι_dense).resolvent ζ') := by
  ext F; refine hι_inj ?_
  rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    map_formResolventAtV, map_formResolventAtV, map_formResolventAtV]
  exact congrArg (fun M : H →L[ℂ] H ↦ M F) (LinearPMap.resolvent_sub_resolvent hζ hζ')

/-! #### Energy Identities and `H →L[ℂ] V` Operator-Norm Bounds -/

/-- Exact shifted energy identity for `formResolventAtV`. -/
theorem shiftedForm_formResolventAtV_self {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (μ : ℝ) (F : H) :
    shiftedForm ι q μ (formResolventAtV ι q hι_inj hι_dense hζ F)
        (formResolventAtV ι q hι_inj hι_dense hζ F) =
      ⟪(formOperator ι q hι_inj hι_dense).resolvent ζ F,
        (ζ + (μ : ℂ)) • (formOperator ι q hι_inj hι_dense).resolvent ζ F - F⟫_ℂ := by
  set u := formResolventAtV ι q hι_inj hι_dense hζ F
  have hq : q u u = ζ * ⟪ι u, ι u⟫_ℂ - ⟪ι u, F⟫_ℂ := by
    linear_combination apply_formResolventAtV hζ F u
  rw [shiftedForm_apply, hq, map_formResolventAtV hζ F, add_smul, inner_sub_right,
    inner_add_right, inner_smul_right, inner_smul_right]; ring

/-- Exact shifted energy identity for `formResolventSubV`. -/
theorem shiftedForm_formResolventSubV_self {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (μ : ℝ) (F : H) :
    shiftedForm ι q μ (formResolventSubV ι q hι_inj hι_dense hζ F)
        (formResolventSubV ι q hι_inj hι_dense hζ F) =
      ⟪formResolventSub ι q hι_inj hι_dense ζ F,
        F + (ζ + (μ : ℂ)) • formResolventSub ι q hι_inj hι_dense ζ F⟫_ℂ := by
  set u := formResolventSubV ι q hι_inj hι_dense hζ F
  have hq := eq_add_of_sub_eq (apply_formResolventSubV hζ F u)
  rw [shiftedForm_apply, hq, map_formResolventSubV hζ F, inner_add_right, add_smul,
    inner_add_right, inner_smul_right, inner_smul_right]; ring

omit [CompleteSpace V] [CompleteSpace H] in
private lemma norm_add_smul_resolvent_le (R : H →L[ℂ] H) (c : ℂ) (F : H) :
    ‖F + c • R F‖ ≤ (1 + ‖c‖ * ‖R‖) * ‖F‖ := (norm_add_le _ _).trans <| by
  rw [norm_smul]
  calc ‖F‖ + ‖c‖ * ‖R F‖ ≤ ‖F‖ + ‖c‖ * (‖R‖ * ‖F‖) := by gcongr; exact R.le_opNorm F
    _ = _ := by ring

/-- Sharp `H →L[ℂ] V` norm bound for `formResolventSubV` on semibounded forms. -/
theorem norm_formResolventSubV_le_of_semibounded {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {γ μ α : ℝ} (hγμ : 0 < γ + μ) (hα : 0 < α)
    (hq_lb : ∀ u : V, γ * ‖ι u‖ ^ 2 ≤ (q u u).re)
    (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re) :
    ‖formResolventSubV ι q hι_inj hι_dense hζ‖ ≤
      (Real.sqrt α)⁻¹ * (Real.sqrt (γ + μ))⁻¹ *
        (1 + ‖ζ + (μ : ℂ)‖ * ‖formResolventSub ι q hι_inj hι_dense ζ‖) := by
  set R := formResolventSub ι q hι_inj hι_dense ζ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  set u := formResolventSubV ι q hι_inj hι_dense hζ F
  set E : ℝ := (shiftedForm ι q μ u u).re
  have hE_lb_w : (γ + μ) * ‖ι u‖ ^ 2 ≤ E := by
    change (γ + μ) * ‖ι u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re
    rw [shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_inner_self_complex']; linarith [hq_lb u]
  have hE_nonneg : 0 ≤ E := (mul_nonneg hα.le (sq_nonneg ‖u‖)).trans (hq_α u)
  have hw_le : ‖ι u‖ ≤ (Real.sqrt (γ + μ))⁻¹ * Real.sqrt E :=
    (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hγμ)).mpr (le_of_pow_le_pow_left₀ two_ne_zero
      (Real.sqrt_nonneg E) <| by
        rw [mul_pow, Real.sq_sqrt hγμ.le, Real.sq_sqrt hE_nonneg]; exact hE_lb_w)
  set K : ℝ := 1 + ‖ζ + (μ : ℂ)‖ * ‖R‖
  have hE_ub : E ≤ (Real.sqrt (γ + μ))⁻¹ * Real.sqrt E * (K * ‖F‖) := calc
    E = (⟪R F, F + (ζ + (μ : ℂ)) • R F⟫_ℂ).re := by
          dsimp only [E, u]; rw [shiftedForm_formResolventSubV_self hζ μ F]
    _ ≤ ‖ι u‖ * ‖F + (ζ + (μ : ℂ)) • R F‖ := (Complex.re_le_norm _).trans <| by
          rw [map_formResolventSubV hζ F]; exact norm_inner_le_norm _ _
    _ ≤ (Real.sqrt (γ + μ))⁻¹ * Real.sqrt E * (K * ‖F‖) :=
          mul_le_mul hw_le (norm_add_smul_resolvent_le R _ F) (norm_nonneg _) (by positivity)
  have hsqrtE_ub : Real.sqrt E ≤ (Real.sqrt (γ + μ))⁻¹ * (K * ‖F‖) := by
    rcases (Real.sqrt_nonneg E).eq_or_lt with hs0 | hs_pos
    · rw [← hs0]; positivity
    · exact le_of_mul_le_mul_right ((Real.mul_self_sqrt hE_nonneg).symm ▸
        hE_ub.trans_eq (by ring)) hs_pos
  have hu_le : ‖u‖ ≤ (Real.sqrt α)⁻¹ * Real.sqrt E :=
    (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hα)).mpr (le_of_pow_le_pow_left₀ two_ne_zero
      (Real.sqrt_nonneg E) <| by
        rw [mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hE_nonneg]; exact hq_α u)
  exact hu_le.trans ((mul_le_mul_of_nonneg_left hsqrtE_ub (by positivity)).trans_eq (by ring))

/-- Sharp `H →L[ℂ] V` norm bound for `formResolventAtV` on semibounded forms. -/
theorem norm_formResolventAtV_le_of_semibounded {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {γ μ α : ℝ} (hγμ : 0 < γ + μ) (hα : 0 < α)
    (hq_lb : ∀ u : V, γ * ‖ι u‖ ^ 2 ≤ (q u u).re)
    (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re) :
    ‖formResolventAtV ι q hι_inj hι_dense hζ‖ ≤ (Real.sqrt α)⁻¹ * (Real.sqrt (γ + μ))⁻¹ *
      (1 + ‖ζ + (μ : ℂ)‖ * ‖(formOperator ι q hι_inj hι_dense).resolvent ζ‖) := by
  rw [← norm_formResolventSubV_eq, ← norm_formResolventSub_eq]
  exact norm_formResolventSubV_le_of_semibounded hζ hγμ hα hq_lb hq_α

/-- Sharp `H →L[ℂ] V` norm bound for `formResolventSubV` on nonnegative forms (`γ = 0, μ = μp`). -/
theorem norm_formResolventSubV_le_of_nonneg {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {μp α : ℝ} (hμ : 0 < μp) (hα : 0 < α) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μp u u).re) :
    ‖formResolventSubV ι q hι_inj hι_dense hζ‖ ≤ (Real.sqrt α)⁻¹ * (Real.sqrt μp)⁻¹ *
      (1 + ‖ζ + (μp : ℂ)‖ * ‖formResolventSub ι q hι_inj hι_dense ζ‖) := by
  simpa only [zero_add] using norm_formResolventSubV_le_of_semibounded hζ (by linarith : 0 < 0 + μp)
    hα (fun u ↦ by simpa only [zero_mul] using hq_nonneg u) hq_α

/-- Sharp `H →L[ℂ] V` norm bound for `formResolventAtV` on nonnegative forms. -/
theorem norm_formResolventAtV_le_of_nonneg {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {μp α : ℝ} (hμ : 0 < μp) (hα : 0 < α) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μp u u).re) :
    ‖formResolventAtV ι q hι_inj hι_dense hζ‖ ≤ (Real.sqrt α)⁻¹ * (Real.sqrt μp)⁻¹ *
      (1 + ‖ζ + (μp : ℂ)‖ * ‖(formOperator ι q hι_inj hι_dense).resolvent ζ‖) := by
  rw [← norm_formResolventSubV_eq, ← norm_formResolventSub_eq]
  exact norm_formResolventSubV_le_of_nonneg hζ hμ hα hq_nonneg hq_α

/-- `β₀`-parameterized sharp `H →L[ℂ] V` bound for nonnegative forms. -/
theorem norm_formResolventSubV_le_of_beta {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {μp β₀ : ℝ} (hμ : 0 < μp) (hβ₀ : 0 < β₀) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    (hq_β : ∀ u : V, ‖u‖ ^ 2 ≤ β₀ ^ 2 * (shiftedForm ι q μp u u).re) :
    ‖formResolventSubV ι q hι_inj hι_dense hζ‖ ≤
      β₀ * (Real.sqrt μp)⁻¹ * (1 + ‖ζ + (μp : ℂ)‖ * ‖formResolventSub ι q hι_inj hι_dense ζ‖) := by
  have hbound := norm_formResolventSubV_le_of_nonneg hζ hμ (by positivity : 0 < (β₀ ^ 2)⁻¹)
    hq_nonneg (fun u ↦ (inv_mul_le_iff₀ (sq_pos_of_pos hβ₀)).mpr (hq_β u))
  rwa [Real.sqrt_inv, inv_inv, Real.sqrt_sq hβ₀.le] at hbound

/-- Coercive `H →L[ℂ] V` norm bound using `‖ι‖` and coercivity `α > 0` of `shiftedForm ι q μ`. -/
theorem norm_formResolventSubV_le_of_coercive {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {μ α : ℝ} (hα : 0 < α) (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re) :
    ‖formResolventSubV ι q hι_inj hι_dense hζ‖ ≤
      α⁻¹ * ‖ι‖ * (1 + ‖ζ + (μ : ℂ)‖ * ‖formResolventSub ι q hι_inj hι_dense ζ‖) := by
  set R := formResolventSub ι q hι_inj hι_dense ζ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  set u := formResolventSubV ι q hι_inj hι_dense hζ F
  have h1 : α * ‖u‖ ^ 2 ≤ ‖ι‖ * ‖u‖ * (1 + ‖ζ + (μ : ℂ)‖ * ‖R‖) * ‖F‖ := calc
    α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re := hq_α u
    _ = (⟪R F, F + (ζ + (μ : ℂ)) • R F⟫_ℂ).re := by
          dsimp only [u]; rw [shiftedForm_formResolventSubV_self hζ μ F]
    _ ≤ ‖R F‖ * ‖F + (ζ + (μ : ℂ)) • R F‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ (‖ι‖ * ‖u‖) * ((1 + ‖ζ + (μ : ℂ)‖ * ‖R‖) * ‖F‖) :=
          mul_le_mul (by rw [← map_formResolventSubV hζ F]; exact ι.le_opNorm u)
            (norm_add_smul_resolvent_le R _ F) (norm_nonneg _) (by positivity)
    _ = _ := by ring
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · simpa [← hu0] using show (0 : ℝ) ≤ _ by positivity
  · have h1' : (α * ‖u‖) * ‖u‖ ≤ (‖ι‖ * (1 + ‖ζ + (μ : ℂ)‖ * ‖R‖) * ‖F‖) * ‖u‖ := by
      linear_combination h1
    exact ((le_inv_mul_iff₀ hα).mpr (le_of_mul_le_mul_right h1' hu_pos)).trans_eq (by ring)

/-- Coercive `H →L[ℂ] V` norm bound for `formResolventAtV` using `‖ι‖`. -/
theorem norm_formResolventAtV_le_of_coercive {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {μ α : ℝ} (hα : 0 < α) (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re) :
    ‖formResolventAtV ι q hι_inj hι_dense hζ‖ ≤
      α⁻¹ * ‖ι‖ * (1 + ‖ζ + (μ : ℂ)‖ * ‖(formOperator ι q hι_inj hι_dense).resolvent ζ‖) := by
  rw [← norm_formResolventSubV_eq, ← norm_formResolventSub_eq]
  exact norm_formResolventSubV_le_of_coercive hζ hα hq_α

/-- Square-root `H →L[ℂ] V` norm bound depending only on `α > 0` and `‖A.resolvent ζ‖`. -/
theorem norm_formResolventAtV_le_sqrt_of_coercive {ζ : ℂ}
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    {μ α : ℝ} (hα : 0 < α) (hq_α : ∀ u : V, α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re) :
    ‖formResolventAtV ι q hι_inj hι_dense hζ‖ ≤
      Real.sqrt (α⁻¹ * ‖(formOperator ι q hι_inj hι_dense).resolvent ζ‖ *
        (1 + ‖ζ + (μ : ℂ)‖ * ‖(formOperator ι q hι_inj hι_dense).resolvent ζ‖)) := by
  set R := (formOperator ι q hι_inj hι_dense).resolvent ζ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  set u := formResolventAtV ι q hι_inj hι_dense hζ F
  have hbd : ‖(ζ + (μ : ℂ)) • R F - F‖ ≤ (1 + ‖ζ + (μ : ℂ)‖ * ‖R‖) * ‖F‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    calc ‖ζ + (μ : ℂ)‖ * ‖R F‖ + ‖F‖ ≤ ‖ζ + (μ : ℂ)‖ * (‖R‖ * ‖F‖) + ‖F‖ := by
            gcongr; exact R.le_opNorm F
      _ = _ := by ring
  have h1 : α * ‖u‖ ^ 2 ≤ ‖R‖ * (1 + ‖ζ + (μ : ℂ)‖ * ‖R‖) * ‖F‖ ^ 2 := calc
    α * ‖u‖ ^ 2 ≤ (shiftedForm ι q μ u u).re := hq_α u
    _ = (⟪R F, (ζ + (μ : ℂ)) • R F - F⟫_ℂ).re := by
          dsimp only [u]; rw [shiftedForm_formResolventAtV_self hζ μ F]
    _ ≤ ‖R F‖ * ‖(ζ + (μ : ℂ)) • R F - F‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ (‖R‖ * ‖F‖) * ((1 + ‖ζ + (μ : ℂ)‖ * ‖R‖) * ‖F‖) :=
          mul_le_mul (R.le_opNorm F) hbd (norm_nonneg _) (by positivity)
    _ = _ := by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact ((le_inv_mul_iff₀ hα).mpr h1).trans_eq (by ring)

end ResolventLift

end ComplexFormResolvent

/-! ### Section 2: General Variational Difference Identity and Riesz Operator `formDiffOp` -/

section VariationalDiffAndRiesz

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section VariationalDiff

variable [CompleteSpace H] {ι : V →L[ℂ] H} {q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι}

/-- **Universal complex-`ζ` variational resolvent-difference identity (`formResolventSub`)**:
`⟪(R_sub(ζ) - R_{0,sub}(ζ)) F, G⟫_H = -(q(u, w) - q₀(u, w))`. -/
theorem inner_formResolventSub_sub_eq (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ₀_conj : conj ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F G : H) :
    ⟪(formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ) F, G⟫_ℂ =
      -(q (formResolventSubV ι q hι_inj hι_dense hζ F)
          (formResolventSubV ι q₀ hι_inj hι_dense hζ₀_conj G) -
        q₀ (formResolventSubV ι q hι_inj hι_dense hζ F)
          (formResolventSubV ι q₀ hι_inj hι_dense hζ₀_conj G)) := by
  set u := formResolventSubV ι q hι_inj hι_dense hζ F
  set w := formResolventSubV ι q₀ hι_inj hι_dense hζ₀_conj G
  have h1 : ⟪formResolventSub ι q hι_inj hι_dense ζ F, G⟫_ℂ = q₀ u w - conj ζ * ⟪ι u, ι w⟫_ℂ := by
    rw [← map_formResolventSubV hζ F, ← apply_formResolventSubV hζ₀_conj G u]
  have h2 : ⟪formResolventSub ι q₀ hι_inj hι_dense ζ F, G⟫_ℂ = q u w - conj ζ * ⟪ι u, ι w⟫_ℂ := by
    have hadj : (formResolventSub ι q₀ hι_inj hι_dense ζ).adjoint =
        formResolventSub ι q₀ hι_inj hι_dense (conj ζ) := by
      rw [formResolventSub_def, formResolventSub_def, map_neg]
      exact congrArg Neg.neg
        ((formOperator_isFormalAdjoint hι_inj hι_dense hq₀_herm).adjoint_resolvent_eq hζ₀ hζ₀_conj)
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← map_formResolventSubV hζ₀_conj G,
      ← inner_conj_symm, ← apply_formResolventSubV hζ F w, map_sub, map_mul,
      inner_conj_symm, hq_herm w u]
  rw [sub_apply, inner_sub_left, h1, h2]; ring

/-- Swapped **universal complex-`ζ` variational resolvent-difference identity**
(`formResolventSub`). -/
theorem inner_formResolventSub_sub_eq' (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ_conj : conj ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F G : H) :
    ⟪(formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ) F, G⟫_ℂ =
      -(q (formResolventSubV ι q₀ hι_inj hι_dense hζ₀ F)
          (formResolventSubV ι q hι_inj hι_dense hζ_conj G) -
        q₀ (formResolventSubV ι q₀ hι_inj hι_dense hζ₀ F)
          (formResolventSubV ι q hι_inj hι_dense hζ_conj G)) := by
  have h := inner_formResolventSub_sub_eq hq_herm hq₀_herm hζ hζ_conj hζ₀ F G
  simp only [sub_apply, inner_sub_left] at h ⊢; linear_combination -h

/-- **Universal complex-`ζ` variational resolvent-difference identity (`LinearPMap.resolvent`)**. -/
theorem inner_resolvent_formOperator_sub_eq (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ₀_conj : conj ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (F G : H) :
    ⟪((formOperator ι q hι_inj hι_dense).resolvent ζ -
        (formOperator ι q₀ hι_inj hι_dense).resolvent ζ) F, G⟫_ℂ =
      q (formResolventAtV ι q hι_inj hι_dense hζ F)
          (formResolventAtV ι q₀ hι_inj hι_dense hζ₀_conj G) -
        q₀ (formResolventAtV ι q hι_inj hι_dense hζ F)
          (formResolventAtV ι q₀ hι_inj hι_dense hζ₀_conj G) := by
  have h := inner_formResolventSub_sub_eq hq₀_herm hq_herm hζ₀ hζ₀_conj hζ F G
  simp only [formResolventSub_def, formResolventSubV_apply, sub_apply, inner_sub_left,
    inner_neg_left, map_neg, neg_apply, neg_sub] at h ⊢; linear_combination -h

end VariationalDiff

section RieszDifferenceOperator

/-- The Riesz representation operator `formDiffOp q₀ q : V →L[ℂ] V` of `q - q₀`. -/
@[expose] def formDiffOp (q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ) : V →L[ℂ] V :=
  InnerProductSpace.continuousLinearMapOfBilin (q - q₀)

/-- Unfolding identity for `formDiffOp`. -/
theorem formDiffOp_def (q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ) :
    formDiffOp q₀ q = InnerProductSpace.continuousLinearMapOfBilin (q - q₀) := rfl

/-- Inner-product characterization of `formDiffOp`. -/
@[simp, grind =]
theorem inner_formDiffOp_apply (q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ) (u v : V) :
    ⟪formDiffOp q₀ q u, v⟫_ℂ = q u v - q₀ u v := by
  rw [formDiffOp_def, InnerProductSpace.continuousLinearMapOfBilin_apply, sub_apply, sub_apply]

/-- When `q₀` and `q` are Hermitian, `formDiffOp q₀ q` is self-adjoint on `V`. -/
theorem isSelfAdjoint_formDiffOp {q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u) (hq_herm : ∀ u v : V, conj (q u v) = q v u) :
    IsSelfAdjoint (formDiffOp q₀ q) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_
  rw [ContinuousLinearMap.coe_coe, inner_formDiffOp_apply, ← inner_conj_symm,
    inner_formDiffOp_apply, map_sub, hq_herm v u, hq₀_herm v u]

/-- Right-slot inner-product identity for Hermitian `q₀, q`. -/
theorem inner_apply_formDiffOp {q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u) (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    (u v : V) : ⟪u, formDiffOp q₀ q v⟫_ℂ = q u v - q₀ u v := by
  rw [← ContinuousLinearMap.coe_coe (formDiffOp q₀ q),
    ← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_formDiffOp hq₀_herm hq_herm)) u v,
    ContinuousLinearMap.coe_coe, inner_formDiffOp_apply]

/-- Operator-norm bound for `formDiffOp q₀ q` from a sesquilinear form bound. -/
theorem norm_formDiffOp_le {q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ u v : V, ‖q u v - q₀ u v‖ ≤ C * ‖u‖ * ‖v‖) : ‖formDiffOp q₀ q‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  by_cases hu : formDiffOp q₀ q u = 0
  · rw [hu, norm_zero]; positivity
  · have hsq : ‖formDiffOp q₀ q u‖ * ‖formDiffOp q₀ q u‖ ≤ (C * ‖u‖) * ‖formDiffOp q₀ q u‖ := by
      rw [← sq, ← re_inner_self_complex' (formDiffOp q₀ q u), inner_formDiffOp_apply]
      exact (Complex.re_le_norm _).trans (hdiff u (formDiffOp q₀ q u))
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hu)

/-- Sharp operator-norm bound for `formDiffOp q₀ q` from a diagonal real-part quadratic bound. -/
theorem norm_formDiffOp_le_of_abs_re_le {q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u) (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ v : V, |(q v v - q₀ v v).re| ≤ C * ‖v‖ ^ 2) :
    ‖formDiffOp q₀ q‖ ≤ C := by
  refine norm_formDiffOp_le hC fun u v ↦ ?_
  have hsub_herm : ∀ x y : V, conj ((q - q₀) x y) = (q - q₀) y x := fun x y ↦ by
    simp only [sub_apply, map_sub, hq_herm, hq₀_herm]
  simpa only [sub_apply] using norm_apply_le_of_hermitian_abs_re_le hsub_herm hC
    (fun w ↦ by simpa only [sub_apply] using hdiag w) u v

end RieszDifferenceOperator

end VariationalDiffAndRiesz

/-! ### Section 3: Birman–Suslina Form-Resolvent Difference Identity & Iterated Expansions -/

section BirmanSuslina

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section UpsilonDefs

/-- The Birman–Suslina auxiliary operator `Υ(ζ) := I + (ζ + μ) R_{0,sub}(ζ) : H →L[ℂ] H`. -/
@[expose] def formUpsilon (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) (ζ : ℂ) : H →L[ℂ] H :=
  1 + (ζ + (μ : ℂ)) • formResolventSub ι q₀ hι_inj hι_dense ζ

/-- Unfolding identity for `formUpsilon`. -/
theorem formUpsilon_def (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) (ζ : ℂ) :
    formUpsilon ι q₀ hι_inj hι_dense μ ζ =
      1 + (ζ + (μ : ℂ)) • formResolventSub ι q₀ hι_inj hι_dense ζ := rfl

/-- Expression of `formUpsilon` in terms of `LinearPMap.resolvent`. -/
theorem formUpsilon_eq_sub_resolvent (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) (ζ : ℂ) :
    formUpsilon ι q₀ hι_inj hι_dense μ ζ =
      1 - (ζ + (μ : ℂ)) • (formOperator ι q₀ hι_inj hι_dense).resolvent ζ := by
  rw [formUpsilon_def, formResolventSub_def, smul_neg, sub_eq_add_neg]

/-- Evaluation of `formUpsilon`. -/
@[simp, grind =]
theorem formUpsilon_apply (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) (ζ : ℂ) (F : H) :
    formUpsilon ι q₀ hι_inj hι_dense μ ζ F =
      F + (ζ + (μ : ℂ)) • formResolventSub ι q₀ hι_inj hι_dense ζ F := rfl

/-- At `ζ = -μ`, `formUpsilon μ (-μ) = 1`. -/
@[simp]
theorem formUpsilon_neg_ofReal (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) :
    formUpsilon ι q₀ hι_inj hι_dense μ (-(μ : ℂ)) = 1 := by
  rw [formUpsilon_def, neg_add_cancel, zero_smul, add_zero]

/-- Operator-norm bound `‖formUpsilon μ ζ‖ ≤ 1 + ‖ζ + μ‖ * ‖formResolventSub ζ‖`. -/
theorem norm_formUpsilon_le (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) (ζ : ℂ) :
    ‖formUpsilon ι q₀ hι_inj hι_dense μ ζ‖ ≤
      1 + ‖ζ + (μ : ℂ)‖ * ‖formResolventSub ι q₀ hι_inj hι_dense ζ‖ :=
  (norm_add_le _ _).trans <| add_le_add ContinuousLinearMap.norm_id_le (by rw [norm_smul])

/-- Operator-norm bound for `formUpsilon` in terms of `LinearPMap.resolvent`. -/
theorem norm_formUpsilon_le_resolvent (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) (ζ : ℂ) :
    ‖formUpsilon ι q₀ hι_inj hι_dense μ ζ‖ ≤
      1 + ‖ζ + (μ : ℂ)‖ * ‖(formOperator ι q₀ hι_inj hι_dense).resolvent ζ‖ := by
  simpa only [norm_formResolventSub_eq] using norm_formUpsilon_le ι q₀ hι_inj hι_dense μ ζ

/-- Adjoint of `formUpsilon` when `formOperator ι q₀` is self-adjoint. -/
theorem adjoint_formUpsilon [CompleteSpace H] {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι}
    (hsa : IsSelfAdjoint (formOperator ι q₀ hι_inj hι_dense)) (μ : ℝ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    (formUpsilon ι q₀ hι_inj hι_dense μ ζ).adjoint =
      formUpsilon ι q₀ hι_inj hι_dense μ (conj ζ) := by
  rw [formUpsilon_def, formUpsilon_def, map_add, ContinuousLinearMap.adjoint_one, map_smulₛₗ,
    map_add, Complex.conj_ofReal, adjoint_formResolventSub hsa hζ₀]

/-- Adjoint of `formUpsilon` using only formal self-adjointness of `q₀`. -/
theorem adjoint_formUpsilon_of_hermitian [CompleteSpace H] {ι : V →L[ℂ] H}
    {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ} {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι}
    (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u) (μ : ℝ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ₀_conj : conj ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    (formUpsilon ι q₀ hι_inj hι_dense μ ζ).adjoint =
      formUpsilon ι q₀ hι_inj hι_dense μ (conj ζ) := by
  rw [formUpsilon_def, formUpsilon_def, map_add, ContinuousLinearMap.adjoint_one, map_smulₛₗ,
    map_add, Complex.conj_ofReal, formResolventSub_def, formResolventSub_def, map_neg,
    (formOperator_isFormalAdjoint hι_inj hι_dense hq₀_herm).adjoint_resolvent_eq hζ₀ hζ₀_conj]

variable [CompleteSpace V] [CompleteSpace H]

/-- Restriction of `formUpsilon` to `V`: `id_V + (ζ + μ) • (formResolventSubV q₀ hζ₀ ∘L ι)`. -/
@[expose] def formUpsilonV (ι : V →L[ℂ] H) (q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) (μ : ℝ) : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V + (ζ + (μ : ℂ)) • (formResolventSubV ι q₀ hι_inj hι_dense hζ₀).comp ι

/-- Unfolding identity for `formUpsilonV`. -/
theorem formUpsilonV_def {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι} {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) (μ : ℝ) :
    formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μ = ContinuousLinearMap.id ℂ V +
      (ζ + (μ : ℂ)) • (formResolventSubV ι q₀ hι_inj hι_dense hζ₀).comp ι := rfl

/-- Evaluation of `formUpsilonV`. -/
@[simp, grind =]
theorem formUpsilonV_apply {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι} {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) (μ : ℝ) (v : V) :
    formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μ v =
      v + (ζ + (μ : ℂ)) • formResolventSubV ι q₀ hι_inj hι_dense hζ₀ (ι v) := rfl

/-- Intertwining identity `ι ∘L formUpsilonV = formUpsilon ∘L ι`. -/
@[simp, grind =]
theorem comp_formUpsilonV {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι} {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) (μ : ℝ) :
    ι.comp (formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μ) =
      (formUpsilon ι q₀ hι_inj hι_dense μ ζ).comp ι := by ext v; simp

/-- At `ζ = -μ`, `formUpsilonV = id_V`. -/
@[simp]
theorem formUpsilonV_neg_ofReal {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι} (μ : ℝ)
    (hζ₀ : -(μ : ℂ) ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μ = ContinuousLinearMap.id ℂ V := by
  rw [formUpsilonV_def, neg_add_cancel, zero_smul, add_zero]

/-- Operator-norm bound for `formUpsilonV`. -/
theorem norm_formUpsilonV_le {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι} {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) (μ : ℝ) :
    ‖formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μ‖ ≤
      1 + ‖ζ + (μ : ℂ)‖ * (‖formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖ * ‖ι‖) :=
  (norm_add_le _ _).trans <| add_le_add ContinuousLinearMap.norm_id_le <| by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _)

end UpsilonDefs

section ReferenceInnerProduct

variable {ι : V →L[ℂ] H} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ} {μp : ℝ}

/-- If `⟪u, v⟫_V = shiftedForm ι q₀ μp u v` for all `u, v : V`, then `q₀` is Hermitian. -/
theorem hermitian_of_inner_eq_shiftedForm (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (u v : V) : conj (q₀ u v) = q₀ v u := by
  have h1 := congrArg conj (hV u v)
  rw [inner_conj_symm, hV v u, shiftedForm_apply, shiftedForm_apply, map_add, map_mul,
    Complex.conj_ofReal, inner_conj_symm] at h1
  exact (add_right_cancel h1).symm

/-- If `⟪u, v⟫_V = shiftedForm ι q₀ μp u v`, then `shiftedForm ι q₀ μp` is coercive (`α = 1`). -/
theorem isSesqCoercive_of_inner_eq_shiftedForm
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) : (shiftedForm ι q₀ μp).IsSesqCoercive :=
  ⟨1, one_pos, fun u ↦ by
    rw [one_mul, RCLike.re_to_complex, ← hV u u]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u).le⟩

/-- Embedding bound `‖ι u‖_H ≤ μp⁻¹/² ‖u‖_V` when `⟪u, v⟫_V = shiftedForm ι q₀ μp u v`. -/
theorem norm_map_le_inv_sqrt_of_inner_eq_shiftedForm
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) (hμ : 0 < μp)
    (hq₀_nonneg : ∀ u : V, 0 ≤ (q₀ u u).re) (u : V) : ‖ι u‖ ≤ (Real.sqrt μp)⁻¹ * ‖u‖ := by
  have hnorm_u : ‖u‖ ^ 2 = (q₀ u u).re + μp * ‖ι u‖ ^ 2 := by
    have hre := congrArg Complex.re (hV u u)
    rw [show (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 from (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u).symm,
      shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_inner_self_complex'] at hre; exact hre
  refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hμ)).mpr (le_of_pow_le_pow_left₀ two_ne_zero
    (norm_nonneg u) ?_)
  rw [mul_pow, Real.sq_sqrt hμ.le, hnorm_u]; linarith [hq₀_nonneg u]

/-- Operator-norm bound `‖ι‖ ≤ μp⁻¹/²` when `⟪u, v⟫_V = shiftedForm ι q₀ μp u v`. -/
theorem opNorm_le_inv_sqrt_of_inner_eq_shiftedForm
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) (hμ : 0 < μp)
    (hq₀_nonneg : ∀ u : V, 0 ≤ (q₀ u u).re) : ‖ι‖ ≤ (Real.sqrt μp)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_map_le_inv_sqrt_of_inner_eq_shiftedForm hV hμ hq₀_nonneg)

variable [CompleteSpace V] [CompleteSpace H]

/-- If `⟪u, v⟫_V = shiftedForm ι q₀ μp u v`, then `formOperator ι q₀` is self-adjoint on `H`. -/
theorem isSelfAdjoint_formOperator_of_inner_eq_shiftedForm (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) :
    IsSelfAdjoint (formOperator ι q₀ hι_inj hι_dense) :=
  isSelfAdjoint_formOperator_of_semibounded hι_inj hι_dense (hermitian_of_inner_eq_shiftedForm hV)
    (isSesqCoercive_of_inner_eq_shiftedForm hV)

/-- Key adjoint factorization: `formResolventSubV q₀ hζ₀ = ι† ∘L formUpsilon μp ζ`. -/
theorem formResolventSubV_eq_adjoint_comp_formUpsilon (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      ι.adjoint ∘L formUpsilon ι q₀ hι_inj hι_dense μp ζ := by
  ext F; refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    hV v (formResolventSubV ι q₀ hι_inj hι_dense hζ₀ F), shiftedForm_apply,
    map_formResolventSubV hζ₀ F, formUpsilon_apply, inner_add_right, inner_smul_right]
  have happ := apply_formResolventSubV hζ₀ F v; rw [map_formResolventSubV hζ₀ F] at happ
  rw [show q₀ v (formResolventSubV ι q₀ hι_inj hι_dense hζ₀ F) =
      ⟪ι v, F⟫_ℂ + ζ * ⟪ι v, formResolventSub ι q₀ hι_inj hι_dense ζ F⟫_ℂ from
    eq_add_of_sub_eq happ]; ring

/-- Key adjoint factorization for `formResolventAtV` of the reference form `q₀`. -/
theorem formResolventAtV_eq_neg_adjoint_comp_formUpsilon (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    formResolventAtV ι q₀ hι_inj hι_dense hζ₀ =
      -(ι.adjoint ∘L formUpsilon ι q₀ hι_inj hι_dense μp ζ) := by
  rw [← neg_neg (formResolventAtV ι q₀ hι_inj hι_dense hζ₀), ← formResolventSubV_def,
    formResolventSubV_eq_adjoint_comp_formUpsilon hι_inj hι_dense hV hζ₀]

/-- Dual adjoint identity: `(formResolventSubV q₀ (conj ζ))† = formUpsilon μp ζ ∘L ι`. -/
theorem adjoint_formResolventSubV_eq_formUpsilon_comp (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) {ζ : ℂ}
    (hζ₀_conj : conj ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    (formResolventSubV ι q₀ hι_inj hι_dense hζ₀_conj).adjoint =
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι := by
  rw [formResolventSubV_eq_adjoint_comp_formUpsilon hι_inj hι_dense hV hζ₀_conj,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    adjoint_formUpsilon (isSelfAdjoint_formOperator_of_inner_eq_shiftedForm hι_inj hι_dense hV) μp
      hζ₀_conj, starRingEnd_self_apply]

/-- Reference `H →L[ℂ] V` resolvent norm bound `‖R_{0,V}(ζ)‖ ≤ μp⁻¹/² ‖Υ(ζ)‖`. -/
theorem norm_formResolventSubV_le_inv_sqrt (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) (hμ : 0 < μp)
    (hq₀_nonneg : ∀ u : V, 0 ≤ (q₀ u u).re) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    ‖formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖ ≤
      (Real.sqrt μp)⁻¹ * ‖formUpsilon ι q₀ hι_inj hι_dense μp ζ‖ := by
  rw [formResolventSubV_eq_adjoint_comp_formUpsilon hι_inj hι_dense hV hζ₀]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
  exact mul_le_mul_of_nonneg_right
    (opNorm_le_inv_sqrt_of_inner_eq_shiftedForm hV hμ hq₀_nonneg) (norm_nonneg _)

/-- Expanded reference `H →L[ℂ] V` norm bound covering `\eqref{R0_leq}`. -/
theorem norm_formResolventSubV_le_inv_sqrt_expanded (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) (hμ : 0 < μp)
    (hq₀_nonneg : ∀ u : V, 0 ≤ (q₀ u u).re) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    ‖formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖ ≤
      (Real.sqrt μp)⁻¹ * (1 + ‖ζ + (μp : ℂ)‖ * ‖formResolventSub ι q₀ hι_inj hι_dense ζ‖) :=
  (norm_formResolventSubV_le_inv_sqrt hι_inj hι_dense hV hμ hq₀_nonneg hζ₀).trans
    (mul_le_mul_of_nonneg_left (norm_formUpsilon_le ι q₀ hι_inj hι_dense μp ζ) (by positivity))

/-- Reference `H →L[ℂ] V` norm bound for `formResolventAtV`. -/
theorem norm_formResolventAtV_le_inv_sqrt (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) (hμ : 0 < μp)
    (hq₀_nonneg : ∀ u : V, 0 ≤ (q₀ u u).re) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet) :
    ‖formResolventAtV ι q₀ hι_inj hι_dense hζ₀‖ ≤ (Real.sqrt μp)⁻¹ *
      (1 + ‖ζ + (μp : ℂ)‖ * ‖(formOperator ι q₀ hι_inj hι_dense).resolvent ζ‖) := by
  rw [← norm_formResolventSubV_eq, ← norm_formResolventSub_eq]
  exact norm_formResolventSubV_le_inv_sqrt_expanded hι_inj hι_dense hV hμ hq₀_nonneg hζ₀

end ReferenceInnerProduct

/-! #### Main Birman–Suslina Form-Resolvent Difference Theorems -/

section MainIdentity

variable [CompleteSpace V] [CompleteSpace H]
  {ι : V →L[ℂ] H} {q₀ q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι} {μp : ℝ}

/-- **Birman–Suslina form-resolvent difference identity (`formResolventSub` convention)**. -/
theorem formResolventSub_sub_formResolventSub_eq
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ =
      -(formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formResolventSubV ι q hι_inj hι_dense hζ) := by
  have hsa₀ := isSelfAdjoint_formOperator_of_inner_eq_shiftedForm hι_inj hι_dense hV
  have hζ₀_conj := hsa₀.conj_mem_resolventSet hζ₀
  ext F; refine ext_inner_right ℂ fun G ↦ ?_
  rw [neg_apply, inner_neg_left,
    inner_formResolventSub_sub_eq (hermitian_of_inner_eq_shiftedForm hV) hq_herm hζ₀ hζ₀_conj hζ
      F G,
    hT (formResolventSubV ι q hι_inj hι_dense hζ F)
      (formResolventSubV ι q₀ hι_inj hι_dense hζ₀_conj G),
    formResolventSubV_eq_adjoint_comp_formUpsilon hι_inj hι_dense hV hζ₀_conj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_formUpsilon hsa₀ μp hζ₀_conj,
    starRingEnd_self_apply]; rfl

/-- **Birman–Suslina form-resolvent difference identity** using `T = formDiffOp q₀ q`. -/
theorem formResolventSub_sub_formResolventSub_eq_formDiffOp
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ =
      -(formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L formDiffOp q₀ q ∘L
        formResolventSubV ι q hι_inj hι_dense hζ) :=
  formResolventSub_sub_formResolventSub_eq hV hq_herm
    (fun u v ↦ (inner_formDiffOp_apply q₀ q u v).symm) hζ₀ hζ

/-- **Birman–Suslina form-resolvent difference identity (`LinearPMap.resolvent` convention)**. -/
theorem resolvent_formOperator_sub_resolvent_formOperator_eq
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    (formOperator ι q hι_inj hι_dense).resolvent ζ -
        (formOperator ι q₀ hι_inj hι_dense).resolvent ζ =
      -(formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formResolventAtV ι q hι_inj hι_dense hζ) := by
  have h := congrArg Neg.neg (formResolventSub_sub_formResolventSub_eq hV hq_herm hT hζ₀ hζ)
  simpa [formResolventSub_def, formResolventSubV_def, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, neg_add_eq_sub] using h

/-- **Birman–Suslina form-resolvent difference identity (`LinearPMap.resolvent`)** with
`T = formDiffOp q₀ q`. -/
theorem resolvent_formOperator_sub_resolvent_formOperator_eq_formDiffOp
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    (formOperator ι q hι_inj hι_dense).resolvent ζ -
        (formOperator ι q₀ hι_inj hι_dense).resolvent ζ =
      -(formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L formDiffOp q₀ q ∘L
        formResolventAtV ι q hι_inj hι_dense hζ) :=
  resolvent_formOperator_sub_resolvent_formOperator_eq hV hq_herm
    (fun u v ↦ (inner_formDiffOp_apply q₀ q u v).symm) hζ₀ hζ

/-- Symmetric adjoint form of the Birman–Suslina identity (`R_{0,V}(conj ζ)†` on the left). -/
theorem formResolventSub_sub_formResolventSub_eq_adjoint_right
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ =
      -((formResolventSubV ι q₀ hι_inj hι_dense
          ((isSelfAdjoint_formOperator_of_inner_eq_shiftedForm hι_inj hι_dense
            hV).conj_mem_resolventSet hζ₀)).adjoint ∘L
          T ∘L formResolventSubV ι q hι_inj hι_dense hζ) := by
  have hsa₀ := isSelfAdjoint_formOperator_of_inner_eq_shiftedForm hι_inj hι_dense hV
  rw [adjoint_formResolventSubV_eq_formUpsilon_comp hι_inj hι_dense hV
    (hsa₀.conj_mem_resolventSet hζ₀)]
  simpa only [ContinuousLinearMap.comp_assoc] using
    formResolventSub_sub_formResolventSub_eq hV hq_herm hT hζ₀ hζ

/-- Symmetric adjoint form of the Birman–Suslina identity (`R_{V,sub}(conj ζ)†` on the left). -/
theorem formResolventSub_sub_formResolventSub_eq_adjoint_left
    (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u) (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    {T : V →L[ℂ] V} (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ_conj : conj ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ =
      -((formResolventSubV ι q hι_inj hι_dense hζ_conj).adjoint ∘L T ∘L
        formResolventSubV ι q₀ hι_inj hι_dense hζ₀) := by
  ext F; refine ext_inner_right ℂ fun G ↦ ?_
  rw [neg_apply, inner_neg_left, inner_formResolventSub_sub_eq' hq₀_herm hq_herm hζ₀ hζ hζ_conj F G,
    hT (formResolventSubV ι q₀ hι_inj hι_dense hζ₀ F)
      (formResolventSubV ι q hι_inj hι_dense hζ_conj G),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Lifted `H →L[ℂ] V` Birman–Suslina form-resolvent difference identity. -/
theorem formResolventSubV_sub_formResolventSubV_eq
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSubV ι q hι_inj hι_dense hζ - formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      -(formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
        formResolventSubV ι q hι_inj hι_dense hζ) := by
  ext F; refine hι_inj ?_
  rw [sub_apply, neg_apply, map_sub, map_neg, map_formResolventSubV, map_formResolventSubV,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply ι (formUpsilonV _ _ _ _ _ _), comp_formUpsilonV]
  exact congrArg (fun M : H →L[ℂ] H ↦ M F)
    (formResolventSub_sub_formResolventSub_eq hV hq_herm hT hζ₀ hζ)

/-- Lifted `H →L[ℂ] V` Birman–Suslina identity (`LinearPMap.resolvent` convention). -/
theorem formResolventAtV_sub_formResolventAtV_eq
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventAtV ι q hι_inj hι_dense hζ - formResolventAtV ι q₀ hι_inj hι_dense hζ₀ =
      -(formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
        formResolventAtV ι q hι_inj hι_dense hζ) := by
  have h := congrArg Neg.neg (formResolventSubV_sub_formResolventSubV_eq hV hq_herm hT hζ₀ hζ)
  simpa [formResolventSubV_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    neg_add_eq_sub] using h

/-- Zero-step Birman–Suslina norm bound. -/
theorem norm_formResolventSub_sub_formResolventSub_le
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ‖formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ‖ ≤
      ‖formUpsilon ι q₀ hι_inj hι_dense μp ζ‖ * ‖ι.comp T‖ *
        ‖formResolventSubV ι q hι_inj hι_dense hζ‖ := by
  rw [formResolventSub_sub_formResolventSub_eq hV hq_herm hT hζ₀ hζ, norm_neg,
    show formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formResolventSubV ι q hι_inj hι_dense hζ =
      (formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L (ι.comp T)) ∘L
        formResolventSubV ι q hι_inj hι_dense hζ by ext F; rfl]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- Zero-step Birman–Suslina norm bound via `μp⁻¹/²` and `‖T‖`. -/
theorem norm_formResolventSub_sub_formResolventSub_le_inv_sqrt
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v) (hμ : 0 < μp)
    (hq₀_nonneg : ∀ u : V, 0 ≤ (q₀ u u).re) (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    {T : V →L[ℂ] V} (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ‖formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ‖ ≤
      ‖formUpsilon ι q₀ hι_inj hι_dense μp ζ‖ * ((Real.sqrt μp)⁻¹ * ‖T‖) *
        ‖formResolventSubV ι q hι_inj hι_dense hζ‖ := by
  have hιT : ‖ι.comp T‖ ≤ (Real.sqrt μp)⁻¹ * ‖T‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_inv_sqrt_of_inner_eq_shiftedForm hV hμ hq₀_nonneg)
      (norm_nonneg _))
  exact (norm_formResolventSub_sub_formResolventSub_le hV hq_herm hT hζ₀ hζ).trans (by gcongr)

/-! #### Iterated Birman–Suslina Neumann / Taylor Expansions -/

/-- General `n`-step iterated Birman–Suslina expansion of `formResolventSubV`. -/
theorem formResolventSubV_iterate_eq (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (n : ℕ) :
    formResolventSubV ι q hι_inj hι_dense hζ =
      (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k •
          (((formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T) ^ k) ∘L
            formResolventSubV ι q₀ hι_inj hι_dense hζ₀)) +
        (-1 : ℂ) ^ n • (((formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T) ^ n) ∘L
          formResolventSubV ι q hι_inj hι_dense hζ) := by
  set KV : V →L[ℂ] V := formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T
  set R0V := formResolventSubV ι q₀ hι_inj hι_dense hζ₀
  set RV := formResolventSubV ι q hι_inj hι_dense hζ
  have hstep : RV = R0V - KV ∘L RV := by
    have h := formResolventSubV_sub_formResolventSubV_eq hV hq_herm hT hζ₀ hζ
    rw [← ContinuousLinearMap.comp_assoc] at h; exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  induction n with
  | zero => simp [RV, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  | succ n ih =>
    rw [Finset.sum_range_succ]; nth_rw 1 [ih]
    conv_lhs => rhs; rw [hstep, ContinuousLinearMap.comp_sub, smul_sub,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, ← pow_succ]
    rw [sub_eq_add_neg, pow_succ' (-1 : ℂ) n, neg_one_mul, neg_smul, add_assoc]

/-- General `n`-step iterated Birman–Suslina Neumann/Taylor expansion in `H →L[ℂ] H`. -/
theorem formResolventSub_iterate_eq (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) (n : ℕ) :
    formResolventSub ι q hι_inj hι_dense ζ = formResolventSub ι q₀ hι_inj hι_dense ζ +
      (∑ k ∈ Finset.range n, (-1 : ℂ) ^ (k + 1) • (formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L
        T ∘L ((formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T) ^ k) ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀)) +
      (-1 : ℂ) ^ (n + 1) • (formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        ((formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T) ^ n) ∘L
          formResolventSubV ι q hι_inj hι_dense hζ) := by
  have hbase := sub_eq_iff_eq_add.mp (formResolventSub_sub_formResolventSub_eq hV hq_herm hT hζ₀ hζ)
  have hV_it := formResolventSubV_iterate_eq hV hq_herm hT hζ₀ hζ n
  ext F
  have hF := congrArg (fun M : H →L[ℂ] H ↦ M F) hbase
  have hVF := congrArg (fun M : H →L[ℂ] V ↦ M F) hV_it
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
    at hF hVF ⊢
  rw [hF]; nth_rw 1 [hVF]
  simp only [map_add, map_sum, map_smul, pow_succ', neg_one_mul, neg_smul, Finset.sum_neg_distrib]
  abel

/-- **1-step Birman–Suslina Taylor expansion (`formResolventSub`)**. -/
theorem formResolventSub_taylor_one_step (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
        formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
          formResolventSubV ι q hι_inj hι_dense hζ := by
  have h1 := formResolventSub_iterate_eq hV hq_herm hT hζ₀ hζ 1
  rw [Finset.sum_range_one] at h1
  simp only [pow_zero, pow_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, one_smul, show (-1 : ℂ) ^ (0 + 1) = -1 by norm_num,
    neg_smul, ContinuousLinearMap.comp_assoc] at h1
  rw [h1]; abel

/-- Expanded 1-step Birman–Suslina remainder splitting `Υ_V = I + (ζ + μp) R_{0,V,sub} ι`. -/
theorem formResolventSub_taylor_one_step_expanded
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
        formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L T ∘L
          formResolventSubV ι q hι_inj hι_dense hζ +
        (ζ + (μp : ℂ)) • (formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀ ∘L ι ∘L T ∘L
          formResolventSubV ι q hι_inj hι_dense hζ) := by
  rw [formResolventSub_taylor_one_step hV hq_herm hT hζ₀ hζ, formUpsilonV_def]
  ext F; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul]

omit [CompleteSpace V] [CompleteSpace H] in
private lemma opNorm_comp5 {A B C D E F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L₁ : E →L[ℂ] F) (L₂ : D →L[ℂ] E)
    (L₃ : C →L[ℂ] D) (L₄ : B →L[ℂ] C) (L₅ : A →L[ℂ] B) :
    ‖L₁ ∘L L₂ ∘L L₃ ∘L L₄ ∘L L₅‖ ≤ ‖L₁‖ * ‖L₂‖ * ‖L₃‖ * ‖L₄‖ * ‖L₅‖ := by
  calc ‖L₁ ∘L L₂ ∘L L₃ ∘L L₄ ∘L L₅‖
      ≤ ‖L₁‖ * ‖L₂ ∘L L₃ ∘L L₄ ∘L L₅‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L₁‖ * (‖L₂‖ * ‖L₃ ∘L L₄ ∘L L₅‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L₁‖ * (‖L₂‖ * (‖L₃‖ * ‖L₄ ∘L L₅‖)) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L₁‖ * (‖L₂‖ * (‖L₃‖ * (‖L₄‖ * ‖L₅‖))) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- Operator-norm bound for the 1-step Birman–Suslina remainder. -/
theorem norm_formResolventSub_taylor_one_step_le
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ‖formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
        formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖ ≤
      ‖formUpsilon ι q₀ hι_inj hι_dense μp ζ‖ * (‖ι.comp T‖ * ‖T‖ + ‖ζ + (μp : ℂ)‖ *
        ‖ι.comp T‖ ^ 2 * ‖formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖) *
        ‖formResolventSubV ι q hι_inj hι_dense hζ‖ := by
  rw [formResolventSub_taylor_one_step_expanded hV hq_herm hT hζ₀ hζ]
  set Υ := formUpsilon ι q₀ hι_inj hι_dense μp ζ
  set R0V := formResolventSubV ι q₀ hι_inj hι_dense hζ₀
  set RV := formResolventSubV ι q hι_inj hι_dense hζ
  have ht1 : ‖Υ ∘L ι ∘L T ∘L T ∘L RV‖ ≤ ‖Υ‖ * (‖ι.comp T‖ * ‖T‖) * ‖RV‖ := by
    rw [show Υ ∘L ι ∘L T ∘L T ∘L RV = Υ ∘L (ι.comp T) ∘L (ContinuousLinearMap.id ℂ V) ∘L T ∘L RV
      by ext F; rfl]
    refine (opNorm_comp5 Υ (ι.comp T) (ContinuousLinearMap.id ℂ V) T RV).trans ?_
    have hid : ‖ContinuousLinearMap.id ℂ V‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖Υ‖ * ‖ι.comp T‖ * ‖ContinuousLinearMap.id ℂ V‖ * ‖T‖ * ‖RV‖
        ≤ ‖Υ‖ * ‖ι.comp T‖ * 1 * ‖T‖ * ‖RV‖ := by gcongr
      _ = _ := by ring
  have ht2 : ‖(ζ + (μp : ℂ)) • (Υ ∘L ι ∘L T ∘L R0V ∘L ι ∘L T ∘L RV)‖ ≤
      ‖Υ‖ * (‖ζ + (μp : ℂ)‖ * ‖ι.comp T‖ ^ 2 * ‖R0V‖) * ‖RV‖ := by
    rw [norm_smul, show Υ ∘L ι ∘L T ∘L R0V ∘L ι ∘L T ∘L RV =
        Υ ∘L (ι.comp T) ∘L R0V ∘L (ι.comp T) ∘L RV by ext F; rfl]
    exact (mul_le_mul_of_nonneg_left (opNorm_comp5 Υ (ι.comp T) R0V (ι.comp T) RV)
      (norm_nonneg _)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- **2-step Birman–Suslina Taylor expansion (`formResolventSub`)**. -/
theorem formResolventSub_taylor_two_step (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ = formResolventSub ι q₀ hι_inj hι_dense ζ -
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formResolventSubV ι q₀ hι_inj hι_dense hζ₀ +
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L
        T ∘L formResolventSubV ι q₀ hι_inj hι_dense hζ₀ -
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L
        T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
          formResolventSubV ι q hι_inj hι_dense hζ := by
  have h2 := formResolventSub_iterate_eq hV hq_herm hT hζ₀ hζ 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [pow_zero, pow_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    show (-1 : ℂ) ^ (0 + 1) = -1 by norm_num, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
    show (-1 : ℂ) ^ (2 + 1) = -1 by norm_num, one_smul, neg_smul, sq,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] at h2
  rw [h2]; abel

/-- Exact 4-term rearrangement of the 2-step Birman–Suslina remainder. -/
theorem formResolventSub_taylor_two_step_expanded
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formResolventSubV ι q₀ hι_inj hι_dense hζ₀ -
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L
        T ∘L formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      -(formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L T ∘L T ∘L
          formResolventSubV ι q hι_inj hι_dense hζ) -
        (ζ + (μp : ℂ)) • (formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
            formResolventSubV ι q₀ hι_inj hι_dense hζ₀ ∘L ι ∘L T ∘L T ∘L
              formResolventSubV ι q hι_inj hι_dense hζ +
          formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L T ∘L
            formResolventSubV ι q₀ hι_inj hι_dense hζ₀ ∘L ι ∘L T ∘L
              formResolventSubV ι q hι_inj hι_dense hζ) -
        (ζ + (μp : ℂ)) ^ 2 • (formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀ ∘L ι ∘L T ∘L
            formResolventSubV ι q₀ hι_inj hι_dense hζ₀ ∘L ι ∘L T ∘L
              formResolventSubV ι q hι_inj hι_dense hζ) := by
  have hZ : formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formResolventSubV ι q₀ hι_inj hι_dense hζ₀ -
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L
        T ∘L formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      -(formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp
        ∘L T ∘L formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
          formResolventSubV ι q hι_inj hι_dense hζ) := by
    rw [formResolventSub_taylor_two_step hV hq_herm hT hζ₀ hζ]; abel
  rw [hZ, formUpsilonV_def]
  ext F
  simp only [neg_apply, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_smul, sq]; abel

/-- Operator-norm bound for the 2-step Birman–Suslina remainder in `H →L[ℂ] H`. -/
theorem norm_formResolventSub_taylor_two_step_le
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    ‖formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
        formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventSubV ι q₀ hι_inj hι_dense hζ₀ -
        formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
            formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖ ≤
      ‖formUpsilon ι q₀ hι_inj hι_dense μp ζ‖ * ‖ι.comp T‖ *
        ‖formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp‖ ^ 2 * ‖T‖ ^ 2 *
          ‖formResolventSubV ι q hι_inj hι_dense hζ‖ := by
  set Υ := formUpsilon ι q₀ hι_inj hι_dense μp ζ
  set ΥV := formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp
  set RV := formResolventSubV ι q hι_inj hι_dense hζ
  have hZ : formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ +
      Υ ∘L ι ∘L T ∘L formResolventSubV ι q₀ hι_inj hι_dense hζ₀ -
      Υ ∘L ι ∘L T ∘L ΥV ∘L T ∘L formResolventSubV ι q₀ hι_inj hι_dense hζ₀ =
      -(Υ ∘L (ι.comp T) ∘L (ΥV ∘L T) ∘L ΥV ∘L (T ∘L RV)) := by
    rw [formResolventSub_taylor_two_step hV hq_herm hT hζ₀ hζ]
    simp only [Υ, ΥV, RV, ContinuousLinearMap.comp_assoc]; abel
  rw [hZ, norm_neg]
  calc ‖Υ ∘L (ι.comp T) ∘L (ΥV ∘L T) ∘L ΥV ∘L (T ∘L RV)‖
      ≤ ‖Υ‖ * ‖ι.comp T‖ * ‖ΥV ∘L T‖ * ‖ΥV‖ * ‖T ∘L RV‖ :=
        opNorm_comp5 Υ (ι.comp T) (ΥV ∘L T) ΥV (T ∘L RV)
    _ ≤ ‖Υ‖ * ‖ι.comp T‖ * (‖ΥV‖ * ‖T‖) * ‖ΥV‖ * (‖T‖ * ‖RV‖) := by
        gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- **1-step Birman–Suslina Taylor expansion (`LinearPMap.resolvent` convention)**. -/
theorem resolvent_formOperator_taylor_one_step
    (hV : ∀ u v : V, ⟪u, v⟫_ℂ = shiftedForm ι q₀ μp u v)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {T : V →L[ℂ] V}
    (hT : ∀ u v : V, q u v - q₀ u v = ⟪T u, v⟫_ℂ) {ζ : ℂ}
    (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
    (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet) :
    (formOperator ι q hι_inj hι_dense).resolvent ζ -
        (formOperator ι q₀ hι_inj hι_dense).resolvent ζ +
        formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
          formResolventAtV ι q₀ hι_inj hι_dense hζ₀ =
      formUpsilon ι q₀ hι_inj hι_dense μp ζ ∘L ι ∘L T ∘L
        formUpsilonV ι q₀ hι_inj hι_dense hζ₀ μp ∘L T ∘L
          formResolventAtV ι q hι_inj hι_dense hζ := by
  have h := formResolventSub_taylor_one_step hV hq_herm hT hζ₀ hζ
  simp only [formResolventSub_def, formResolventSubV_def, neg_sub_neg,
    ContinuousLinearMap.comp_neg] at h
  have h' := congrArg Neg.neg h
  simp only [neg_add_rev, neg_neg, neg_sub] at h'; rwa [add_comm] at h'

end MainIdentity

end BirmanSuslina

/-! ### Section 4: Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private def witnessDiagOp (d₀ d₁ : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(d₀ : ℂ) * v 0, (d₁ : ℂ) * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private def witnessDiagForm (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  ContinuousLinearMap.toSesqForm (witnessDiagOp d₀ d₁)

private lemma witnessDiagOp_inj {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    Function.Injective (witnessDiagOp c₀ c₁) := fun u v huv ↦ by
  ext i; fin_cases i
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc₀) (congrArg (fun x ↦ x 0) huv)
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc₁) (congrArg (fun x ↦ x 1) huv)

private lemma witnessDiagOp_dense {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    DenseRange (witnessDiagOp c₀ c₁) := Function.Surjective.denseRange fun y ↦
  ⟨WithLp.toLp 2 ![(c₀⁻¹ : ℂ) * y 0, (c₁⁻¹ : ℂ) * y 1], by
    ext i; fin_cases i <;> simp [witnessDiagOp, Complex.ofReal_ne_zero.mpr, hc₀, hc₁]⟩

private lemma euclidean2_inner (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, v⟫_ℂ = conj (u.ofLp 0) * v.ofLp 0 + conj (u.ofLp 1) * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, RCLike.star_def]; ring

private lemma witnessDiagOp_coord (d₀ d₁ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    (witnessDiagOp d₀ d₁ v).ofLp 0 = (d₀ : ℂ) * v.ofLp 0 ∧
      (witnessDiagOp d₀ d₁ v).ofLp 1 = (d₁ : ℂ) * v.ofLp 1 := ⟨rfl, rfl⟩

private lemma witnessDiagForm_apply (d₀ d₁ : ℝ) (u v : EuclideanSpace ℂ (Fin 2)) :
    witnessDiagForm d₀ d₁ u v =
      (d₀ : ℂ) * conj (u.ofLp 0) * v.ofLp 0 + (d₁ : ℂ) * conj (u.ofLp 1) * v.ofLp 1 := by
  change ⟪u, witnessDiagOp d₀ d₁ v⟫_ℂ = _
  rw [euclidean2_inner, (witnessDiagOp_coord d₀ d₁ v).1, (witnessDiagOp_coord d₀ d₁ v).2]; ring

private lemma witnessDiagForm_herm (d₀ d₁ : ℝ) (u v : EuclideanSpace ℂ (Fin 2)) :
    conj (witnessDiagForm d₀ d₁ u v) = witnessDiagForm d₀ d₁ v u := by
  rw [witnessDiagForm_apply, witnessDiagForm_apply, map_add, map_mul, map_mul, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, starRingEnd_self_apply, starRingEnd_self_apply]; ring

private lemma witnessDiagForm_re_self (d₀ d₁ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    (witnessDiagForm d₀ d₁ v v).re = d₀ * ‖v.ofLp 0‖ ^ 2 + d₁ * ‖v.ofLp 1‖ ^ 2 := by
  rw [witnessDiagForm_apply, mul_assoc, mul_assoc, Complex.conj_mul', Complex.conj_mul',
    Complex.add_re]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma witness_formOperator_diag {c₀ c₁ d₀ d₁ e₀ e₁ : ℝ}
    (hι_inj : Function.Injective (witnessDiagOp c₀ c₁))
    (hι_dense : DenseRange (witnessDiagOp c₀ c₁))
    (he₀ : d₀ = c₀ ^ 2 * e₀) (he₁ : d₁ = c₁ ^ 2 * e₁) (x : EuclideanSpace ℂ (Fin 2)) :
    ∃ hx : witnessDiagOp c₀ c₁ x ∈
        (formOperator (witnessDiagOp c₀ c₁) (witnessDiagForm d₀ d₁) hι_inj hι_dense).domain,
      formOperator (witnessDiagOp c₀ c₁) (witnessDiagForm d₀ d₁) hι_inj hι_dense
        ⟨witnessDiagOp c₀ c₁ x, hx⟩ = witnessDiagOp e₀ e₁ (witnessDiagOp c₀ c₁ x) := by
  have hvar : ∀ v, witnessDiagForm d₀ d₁ v x =
      ⟪witnessDiagOp c₀ c₁ v, witnessDiagOp e₀ e₁ (witnessDiagOp c₀ c₁ x)⟫_ℂ := fun v ↦ by
    simp only [witnessDiagForm_apply, euclidean2_inner, witnessDiagOp_coord, map_mul,
      Complex.conj_ofReal, he₀, he₁, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hx : witnessDiagOp c₀ c₁ x ∈
      (formOperator (witnessDiagOp c₀ c₁) (witnessDiagForm d₀ d₁) hι_inj hι_dense).domain :=
    ⟨x, rfl, witnessDiagOp e₀ e₁ (witnessDiagOp c₀ c₁ x), hvar⟩
  exact ⟨hx, formOperator_apply_eq hι_inj hι_dense ⟨witnessDiagOp c₀ c₁ x, hx⟩ rfl hvar⟩

/-- **Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`**: anisotropic embedding
`ι = diag(1/2, 1/3)`, nonnegative `q₀ = diag(3/4, 8/9)` and `q = diag(7/4, 5/9)` with
indefinite difference `T = diag(1, -1/3)`, `μ₊ = 1`, and nonreal `ζ = i`. -/
theorem exists_birmanSuslina_euclideanSpace_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (ι : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (q₀ q : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
        (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
        (ζ : ℂ) (hζ₀ : ζ ∈ (formOperator ι q₀ hι_inj hι_dense).resolventSet)
        (hζ : ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet),
        ζ.im ≠ 0 ∧ (∀ u v, ⟪u, v⟫_ℂ = shiftedForm ι q₀ 1 u v) ∧
        (formResolventSub ι q hι_inj hι_dense ζ - formResolventSub ι q₀ hι_inj hι_dense ζ =
          -(formUpsilon ι q₀ hι_inj hι_dense 1 ζ ∘L ι ∘L formDiffOp q₀ q ∘L
            formResolventSubV ι q hι_inj hι_dense hζ)) ∧
        ((formOperator ι q hι_inj hι_dense).resolvent ζ -
            (formOperator ι q₀ hι_inj hι_dense).resolvent ζ =
          -(formUpsilon ι q₀ hι_inj hι_dense 1 ζ ∘L ι ∘L formDiffOp q₀ q ∘L
            formResolventAtV ι q hι_inj hι_dense hζ)) ∧
        ‖formResolventSubV ι q₀ hι_inj hι_dense hζ₀‖ ≤
          (Real.sqrt 1)⁻¹ * (1 + ‖ζ + 1‖ * ‖formResolventSub ι q₀ hι_inj hι_dense ζ‖) ∧
        ‖formResolventSubV ι q hι_inj hι_dense hζ‖ ≤ (Real.sqrt (5 / 8 : ℝ))⁻¹ *
          (Real.sqrt 1)⁻¹ * (1 + ‖ζ + 1‖ * ‖formResolventSub ι q hι_inj hι_dense ζ‖) ∧
        (formResolventSubV ι q hι_inj hι_dense hζ (EuclideanSpace.single 0 1)) 0 =
          2 / (7 - Complex.I) := by
  let ι := witnessDiagOp (1 / 2) (1 / 3)
  let q₀ := witnessDiagForm (3 / 4) (8 / 9)
  let q := witnessDiagForm (7 / 4) (5 / 9)
  have hι_inj : Function.Injective ι := witnessDiagOp_inj (by norm_num) (by norm_num)
  have hι_dense : DenseRange ι := witnessDiagOp_dense (by norm_num) (by norm_num)
  have hV : ∀ u v : EuclideanSpace ℂ (Fin 2), ⟪u, v⟫_ℂ = shiftedForm ι q₀ 1 u v := fun u v ↦ by
    simp only [ι, q₀, shiftedForm_apply, Complex.ofReal_one, one_mul, witnessDiagForm_apply,
      euclidean2_inner, witnessDiagOp_coord, map_mul, Complex.conj_ofReal]; push_cast; ring
  have hq₀_nonneg : ∀ u, 0 ≤ (q₀ u u).re := fun u ↦ by rw [witnessDiagForm_re_self]; positivity
  have hq_nonneg : ∀ u, 0 ≤ (q u u).re := fun u ↦ by rw [witnessDiagForm_re_self]; positivity
  have hq_coer : ∀ u, (5 / 8 : ℝ) * ‖u‖ ^ 2 ≤ (shiftedForm ι q 1 u u).re := fun u ↦ by
    simp only [ι, q, shiftedForm_apply, Complex.ofReal_one, one_mul, Complex.add_re,
      witnessDiagForm_re_self, re_inner_self_complex', EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      witnessDiagOp_coord, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    nlinarith [sq_nonneg ‖u.ofLp 0‖, sq_nonneg ‖u.ofLp 1‖]
  have hsa₀ := isSelfAdjoint_formOperator_of_inner_eq_shiftedForm hι_inj hι_dense hV
  have hsa := isSelfAdjoint_formOperator_of_semibounded hι_inj hι_dense
    (witnessDiagForm_herm (7 / 4) (5 / 9)) ⟨5 / 8, by norm_num, hq_coer⟩
  have hζ₀ := hsa₀.mem_resolventSet_of_im_ne_zero (by simp : RCLike.im Complex.I ≠ 0)
  have hζ := hsa.mem_resolventSet_of_im_ne_zero (by simp : RCLike.im Complex.I ≠ 0)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2 / (7 - Complex.I), 0]
  obtain ⟨hxw, hAxw⟩ := witness_formOperator_diag hι_inj hι_dense
    (by norm_num : (7 / 4 : ℝ) = (1 / 2) ^ 2 * 7) (by norm_num : (5 / 9 : ℝ) = (1 / 3) ^ 2 * 5) w
  have hres_e₀ : formResolventSub ι q hι_inj hι_dense Complex.I e₀ = ι w := by
    have heq : (formOperator ι q hι_inj hι_dense ⟨ι w, hxw⟩) - Complex.I • ι w = e₀ := by
      rw [hAxw]; ext i; fin_cases i
      · simp [ι, witnessDiagOp, w, e₀]
        have hne : (7 : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.re h0
        field_simp [hne]
      · simp [ι, witnessDiagOp, w, e₀]
    have hleft := formResolventSub_apply_sub_smul hζ ⟨ι w, hxw⟩; rwa [heq] at hleft
  have hRV_e₀ := (unique_formResolventSubV hζ hres_e₀.symm).symm
  refine ⟨inferInstance, ι, q₀, q, hι_inj, hι_dense, Complex.I, hζ₀, hζ, by simp, hV,
    formResolventSub_sub_formResolventSub_eq_formDiffOp hV (witnessDiagForm_herm (7 / 4) (5 / 9))
      hζ₀ hζ,
    resolvent_formOperator_sub_resolvent_formOperator_eq_formDiffOp hV
      (witnessDiagForm_herm (7 / 4) (5 / 9)) hζ₀ hζ, ?_, ?_, ?_⟩
  · simpa only [Complex.ofReal_one] using
      norm_formResolventSubV_le_inv_sqrt_expanded hι_inj hι_dense hV one_pos hq₀_nonneg hζ₀
  · simpa only [Complex.ofReal_one] using
      norm_formResolventSubV_le_of_nonneg hζ one_pos (by norm_num : (0 : ℝ) < 5 / 8) hq_nonneg
        hq_coer
  · change (formResolventSubV ι q hι_inj hι_dense hζ e₀) 0 = _; rw [hRV_e₀]; rfl

end Witnesses

end MagneticSchrodinger

end
