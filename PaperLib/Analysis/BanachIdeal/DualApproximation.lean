/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtAlgebra
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Normed.Module.ApproximationProperty.CompactOperator
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Grothendieck's Dual Characterization of the Approximation Property

Establishes Grothendieck's characterization of the approximation property for dual complex Banach
spaces (`Grothendieck 1955`; `Megginson 1998, Theorem 3.4.35`): the strong dual `StrongDual ℂ E`
of a complex Banach space `E` has the approximation property if and only if every compact linear
operator from `E` into any complex Banach space `F` is a norm limit of bounded finite-rank
operators.

## Main declarations

* `ContinuousLinearMap.approximable_of_isCompactOperator_of_hasApproximationProperty_dual`:
  if `StrongDual ℂ E` has the approximation property, every compact operator `S : E →L[ℂ] F` into
  any complex Banach space `F` (in an arbitrary universe) is approximable.
* `ContinuousLinearMap.hasApproximationProperty_strongDual_iff`:
  `TauCeti.HasApproximationProperty ℂ (StrongDual ℂ E)` holds iff every compact operator
  `S : E →L[ℂ] F` into any complex Banach space `F` is a norm limit of finite-rank operators.
* `ContinuousLinearMap.hasApproximationProperty_strongDual_hilbert`:
  every complex Hilbert space `H` has a strong dual satisfying the approximation property.
* `ContinuousLinearMap.hasApproximationProperty_strongDual_lp_two_witness`:
  concrete infinite-dimensional witness verifying the dual approximation property on
  `StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` and approximability of all compact operators out of it.

## References

* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955).
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998, Theorem 3.4.35.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ContinuousLinearMap

universe u v w

section CrossUniverse

private def uliftCLE (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ULift.{v} E ≃L[ℂ] E where
  toFun := ULift.down
  invFun := ULift.up
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

private lemma norm_uliftCLE (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ULift.{v} E) : ‖uliftCLE.{u, v} E x‖ = ‖x‖ := rfl

private lemma isometry_uliftCLE (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Isometry (uliftCLE.{u, v} E) :=
  AddMonoidHomClass.isometry_of_norm (uliftCLE.{u, v} E) (norm_uliftCLE E)

private def uliftDualCLE (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    StrongDual ℂ (ULift.{v} E) ≃L[ℂ] StrongDual ℂ E :=
  { toLinearEquiv :=
      { toFun := precomp ℂ ((uliftCLE.{u, v} E).symm : E →L[ℂ] ULift.{v} E)
        invFun := precomp ℂ (uliftCLE.{u, v} E : ULift.{v} E →L[ℂ] E)
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _
        left_inv := fun _ ↦ by ext x; rfl
        right_inv := fun _ ↦ by ext x; rfl }
    continuous_toFun := (precomp ℂ ((uliftCLE.{u, v} E).symm : E →L[ℂ] ULift.{v} E)).continuous
    continuous_invFun := (precomp ℂ (uliftCLE.{u, v} E : ULift.{v} E →L[ℂ] E)).continuous }

private lemma hasApproximationProperty_of_cle {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : A ≃L[ℂ] B) (hA : TauCeti.HasApproximationProperty ℂ A) :
    TauCeti.HasApproximationProperty ℂ B := by
  rw [TauCeti.hasApproximationProperty_iff] at hA ⊢
  intro K hK ε hε
  let Cpos : ℝ := max ‖(e : A →L[ℂ] B)‖ 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨T, hT, hTK⟩ :=
    hA (e.symm '' K) (hK.image e.symm.continuous) (ε / Cpos) (div_pos hε hCpos)
  refine ⟨(e : A →L[ℂ] B).comp (T.comp (e.symm : B →L[ℂ] A)), ?_, fun x hx ↦ ?_⟩
  · exact ((hT.comp_right (e.symm : B →L[ℂ] A).toLinearMap).comp_left
      (e : A →L[ℂ] B).toLinearMap)
  · have hx_img : e.symm x ∈ e.symm '' K := ⟨x, hx, rfl⟩
    have hdiff : ((e : A →L[ℂ] B).comp (T.comp (e.symm : B →L[ℂ] A))) x - x =
        (e : A →L[ℂ] B) (T (e.symm x) - e.symm x) := by
      simp [map_sub]
    rw [hdiff]
    calc ‖(e : A →L[ℂ] B) (T (e.symm x) - e.symm x)‖
        ≤ ‖(e : A →L[ℂ] B)‖ * ‖T (e.symm x) - e.symm x‖ := le_opNorm _ _
      _ ≤ Cpos * ‖T (e.symm x) - e.symm x‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < Cpos * (ε / Cpos) := mul_lt_mul_of_pos_left (hTK _ hx_img) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

private lemma isCompactOperator_comp_left {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (L : B →L[ℂ] C) {T : A →L[ℂ] B} (hT : IsCompactOperator T) :
    IsCompactOperator (L.comp T) :=
  hT.clm_comp L

private lemma isCompactOperator_comp_right {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {T : B →L[ℂ] C} (hT : IsCompactOperator T) (R : A →L[ℂ] B) :
    IsCompactOperator (T.comp R) :=
  hT.comp_clm R

private lemma mem_approximable_of_comp_equiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (eE : E₂ ≃L[ℂ] E₁) (eF : F₁ ≃L[ℂ] F₂) {S : E₁ →L[ℂ] F₁}
    (hS : (eF : F₁ →L[ℂ] F₂).comp (S.comp (eE : E₂ →L[ℂ] E₁)) ∈
      closure {R : E₂ →L[ℂ] F₂ | (R : E₂ →ₗ[ℂ] F₂).HasFiniteRange}) :
    S ∈ closure {R : E₁ →L[ℂ] F₁ | (R : E₁ →ₗ[ℂ] F₁).HasFiniteRange} := by
  let Φ : (E₂ →L[ℂ] F₂) →L[ℂ] (E₁ →L[ℂ] F₁) :=
    (compL ℂ E₁ F₂ F₁ (eF.symm : F₂ →L[ℂ] F₁)).comp
      ((compL ℂ E₁ E₂ F₂).flip (eE.symm : E₁ →L[ℂ] E₂))
  have hΦ_eq : Φ ((eF : F₁ →L[ℂ] F₂).comp (S.comp (eE : E₂ →L[ℂ] E₁))) = S := by
    ext x; simp [Φ]
  have himg := image_closure_subset_closure_image Φ.continuous ⟨_, hS, hΦ_eq⟩
  refine closure_mono (fun _ hR ↦ ?_) himg
  rcases hR with ⟨R, hR, rfl⟩
  exact ((hR.comp_right (eE.symm : E₁ →L[ℂ] E₂).toLinearMap).comp_left
    (eF.symm : F₂ →L[ℂ] F₁).toLinearMap)

/-- If `StrongDual ℂ E` has the approximation property, then every compact linear operator
`S : E →L[ℂ] F` into any complex Banach space `F` is a norm limit of bounded finite-rank
operators. -/
theorem approximable_of_isCompactOperator_of_hasApproximationProperty_dual
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (hE : TauCeti.HasApproximationProperty ℂ (StrongDual ℂ E))
    {S : E →L[ℂ] F} (hS : IsCompactOperator S) :
    S ∈ closure {R : E →L[ℂ] F | (R : E →ₗ[ℂ] F).HasFiniteRange} := by
  let eE := uliftCLE.{u, v} E
  let eF := uliftCLE.{v, u} F
  let S' : ULift.{v} E →L[ℂ] ULift.{u} F :=
    (eF.symm : F →L[ℂ] ULift.{u} F).comp (S.comp (eE : ULift.{v} E →L[ℂ] E))
  have hS'_comp : IsCompactOperator S' :=
    isCompactOperator_comp_left _ (isCompactOperator_comp_right hS _)
  have hS'_star : IsCompactOperator
      (precomp ℂ S' : StrongDual ℂ (ULift.{u} F) →L[ℂ] StrongDual ℂ (ULift.{v} E)) :=
    hS'_comp.precomp
  have hDualE : TauCeti.HasApproximationProperty ℂ (StrongDual ℂ (ULift.{v} E)) :=
    hasApproximationProperty_of_cle (uliftDualCLE E).symm hE
  have hS'_star_app :
      (precomp ℂ S' : StrongDual ℂ (ULift.{u} F) →L[ℂ] StrongDual ℂ (ULift.{v} E)) ∈
        closure {R : StrongDual ℂ (ULift.{u} F) →L[ℂ] StrongDual ℂ (ULift.{v} E) |
          (R : StrongDual ℂ (ULift.{u} F) →ₗ[ℂ] StrongDual ℂ (ULift.{v} E)).HasFiniteRange} :=
    hDualE.mem_closure_setOf_hasFiniteRange hS'_star
  have hS'_mem : S' ∈ approximableIdeal.{max u v}.dual.component (ULift.{v} E) (ULift.{u} F) :=
    hS'_star_app
  rw [approximableIdeal_dual, mem_approximableIdeal_iff] at hS'_mem
  exact mem_approximable_of_comp_equiv eE eF.symm (by simpa [S'] using hS'_mem)

/-- **Grothendieck's dual approximation property theorem**: for a complex Banach space `E`,
`StrongDual ℂ E` has the approximation property if and only if every compact linear operator
`S : E →L[ℂ] F` into every complex Banach space `F` is a norm limit of bounded finite-rank
operators. -/
theorem hasApproximationProperty_strongDual_iff {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    TauCeti.HasApproximationProperty ℂ (StrongDual ℂ E) ↔
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
        (S : E →L[ℂ] F), IsCompactOperator S →
          S ∈ closure {R : E →L[ℂ] F | (R : E →ₗ[ℂ] F).HasFiniteRange} := by
  refine ⟨fun hE F _ _ _ S hS ↦
    approximable_of_isCompactOperator_of_hasApproximationProperty_dual hE hS, fun h ↦ ?_⟩
  rw [TauCeti.hasApproximationProperty_iff_forall_isCompactOperator.{0, u, u}
    (𝕜 := ℂ) (E := StrongDual ℂ E)]
  intro Y _ _ _ T hT
  let S : E →L[ℂ] StrongDual ℂ Y :=
    (precomp ℂ T : StrongDual ℂ (StrongDual ℂ E) →L[ℂ] StrongDual ℂ Y).comp
      (NormedSpace.inclusionInDoubleDual ℂ E)
  have hS_comp : IsCompactOperator S := isCompactOperator_comp_right hT.precomp _
  have hS_app : S ∈ closure {R : E →L[ℂ] StrongDual ℂ Y |
      (R : E →ₗ[ℂ] StrongDual ℂ Y).HasFiniteRange} :=
    h (StrongDual ℂ Y) S hS_comp
  have hS_dual : S ∈ approximableIdeal.{u}.dual.component E (StrongDual ℂ Y) := by
    rw [approximableIdeal_dual, mem_approximableIdeal_iff]
    exact hS_app
  rw [OperatorIdeal.mem_dual_component_iff, mem_approximableIdeal_iff] at hS_dual
  have hT_eq : (precomp ℂ S : StrongDual ℂ (StrongDual ℂ Y) →L[ℂ] StrongDual ℂ E).comp
      (NormedSpace.inclusionInDoubleDual ℂ Y) = T := by
    ext y e; rfl
  rw [← hT_eq]
  let Φ : (StrongDual ℂ (StrongDual ℂ Y) →L[ℂ] StrongDual ℂ E) →L[ℂ]
      (Y →L[ℂ] StrongDual ℂ E) :=
    (compL ℂ Y (StrongDual ℂ (StrongDual ℂ Y)) (StrongDual ℂ E)).flip
      (NormedSpace.inclusionInDoubleDual ℂ Y)
  have himg := image_closure_subset_closure_image Φ.continuous ⟨_, hS_dual, rfl⟩
  refine closure_mono (fun _ hR ↦ ?_) himg
  rcases hR with ⟨R, hR, rfl⟩
  exact hR.comp_right (NormedSpace.inclusionInDoubleDual ℂ Y).toLinearMap

/-- Universe-polymorphic corollary of Grothendieck's dual approximation property characterization:
if `StrongDual ℂ E` has the approximation property, then for every universe `v`, every
compact operator `S : E →L[ℂ] F` (`F : Type v`) is approximable; conversely, validity for all
`F : Type u` implies `TauCeti.HasApproximationProperty ℂ (StrongDual ℂ E)`. -/
theorem hasApproximationProperty_strongDual_iff_all_universes {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    TauCeti.HasApproximationProperty ℂ (StrongDual ℂ E) ↔
      (∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
        (S : E →L[ℂ] F), IsCompactOperator S →
          S ∈ closure {R : E →L[ℂ] F | (R : E →ₗ[ℂ] F).HasFiniteRange}) := by
  refine ⟨fun hE F _ _ _ S hS ↦
    approximable_of_isCompactOperator_of_hasApproximationProperty_dual hE hS, fun h ↦ ?_⟩
  rw [hasApproximationProperty_strongDual_iff]
  intro F _ _ _ S hS
  let eF := uliftCLE.{u, max u v} F
  let S' : E →L[ℂ] ULift.{max u v} F :=
    (eF.symm : F →L[ℂ] ULift.{max u v} F).comp S
  have hS'_app := h (ULift.{max u v} F) S' (isCompactOperator_comp_left _ hS)
  exact mem_approximable_of_comp_equiv (ContinuousLinearEquiv.refl ℂ E) eF.symm
    (by simpa [S'] using hS'_app)

end CrossUniverse

section Witness

/-- Every complex Hilbert space `H` has a strong dual with the approximation property, because
`StrongDual ℂ H` is real-linearly isometrically isomorphic to `H` (via Riesz representation) and
every Hilbert space has the approximation property. -/
theorem hasApproximationProperty_strongDual_hilbert (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    TauCeti.HasApproximationProperty ℂ (StrongDual ℂ H) := by
  have hH : TauCeti.HasApproximationProperty ℂ H :=
    PaperLib.OperatorIdeal.hasApproximationProperty_hilbertSpace H
  rw [TauCeti.hasApproximationProperty_iff] at hH ⊢
  intro K hK ε hε
  let J := InnerProductSpace.toDual ℂ H
  let K' : Set H := J.symm '' K
  have hK' : IsCompact K' := hK.image J.symm.continuous
  obtain ⟨T, hT_fin, hTK'⟩ := hH K' hK' ε hε
  let Tdual_lin : StrongDual ℂ H →ₗ[ℂ] StrongDual ℂ H :=
    { toFun := fun φ ↦ J (T (J.symm φ))
      map_add' := fun φ ψ ↦ by simp
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_apply, star_star] }
  let Tdual : StrongDual ℂ H →L[ℂ] StrongDual ℂ H :=
    Tdual_lin.mkContinuous ‖T‖ fun φ ↦ by
      change ‖J (T (J.symm φ))‖ ≤ ‖T‖ * ‖φ‖
      rw [J.norm_map]
      exact (T.le_opNorm _).trans (by rw [J.symm.norm_map])
  refine ⟨Tdual, ?_, fun φ hφ ↦ ?_⟩
  · have hT_mod : Module.Finite ℂ (LinearMap.range T.toLinearMap) :=
      Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hT_fin)
    obtain ⟨s, hs_span⟩ := (Module.Finite.iff_fg.mp hT_mod)
    have hT_range : LinearMap.range Tdual.toLinearMap ≤
        Submodule.span ℂ ((J : H → StrongDual ℂ H) '' (s : Set H)) := by
      rintro _ ⟨φ, rfl⟩
      have hmem : T (J.symm φ) ∈ Submodule.span ℂ (s : Set H) := by
        rw [hs_span]; exact ⟨J.symm φ, rfl⟩
      change J (T (J.symm φ)) ∈ Submodule.span ℂ ((J : H → StrongDual ℂ H) '' (s : Set H))
      generalize T (J.symm φ) = w at hmem ⊢
      induction hmem using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c y _ hy =>
        rw [map_smulₛₗ, starRingEnd_apply]
        exact Submodule.smul_mem _ _ hy
    have : Module.Finite ℂ (Submodule.span ℂ ((J : H → StrongDual ℂ H) '' (s : Set H))) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span (s.finite_toSet.image J))
    exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp
      (FiniteDimensional.of_injective _ (Submodule.inclusion_injective hT_range)))
  · change ‖J (T (J.symm φ)) - φ‖ < ε
    conv_lhs => arg 1; arg 2; rw [← J.apply_symm_apply φ]
    rw [← map_sub, J.norm_map]
    exact hTK' (J.symm φ) ⟨φ, hφ, rfl⟩

/-- Concrete infinite-dimensional witness: `StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` has the
approximation property, and every compact operator out of `lp (fun _ : ℕ ↦ ℂ) 2` is approximable. -/
theorem hasApproximationProperty_strongDual_lp_two_witness :
    let E := lp (fun _ : ℕ ↦ ℂ) 2
    TauCeti.HasApproximationProperty ℂ (StrongDual ℂ E) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
        (S : E →L[ℂ] F), IsCompactOperator S →
          S ∈ closure {R : E →L[ℂ] F | (R : E →ₗ[ℂ] F).HasFiniteRange} := by
  have hE : TauCeti.HasApproximationProperty ℂ (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    hasApproximationProperty_strongDual_hilbert (lp (fun _ : ℕ ↦ ℂ) 2)
  exact ⟨hE, fun _ _ _ _ _ hS ↦
    approximable_of_isCompactOperator_of_hasApproximationProperty_dual hE hS⟩

end Witness

end ContinuousLinearMap

end
