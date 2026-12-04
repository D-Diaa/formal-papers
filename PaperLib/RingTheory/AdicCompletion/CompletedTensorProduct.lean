/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.AdicRing.CompletedAway
public import TauCeti.RingTheory.AdicRing.CompletedTensorProduct
public import TauCeti.RingTheory.Huber.Restricted.Adic
public import TauCeti.RingTheory.Huber.TensorProduct.Adic

import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicRing.CompletedTensorProduct.Restricted
import TauCeti.RingTheory.AdicRing.Quotient
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Adic
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Symmetric Monoidal Structure, Quotients, Completed Localizations, and Huber Comparison

Symmetric monoidal equivalences, transitivity of completed base change, closed-ideal quotients,
completed principal localizations, and Huber comparison for
`TauCeti.AdicRing.CompletedTensorProduct`, proved unconditionally under standard Lean axioms inside
`namespace PaperLib.AdicRing.CompletedTensorProduct`.

## Main definitions

* `PaperLib.AdicRing.CompletedTensorProduct.comm`, `PaperLib.AdicRing.CompletedTensorProduct.assoc`,
  `PaperLib.AdicRing.CompletedTensorProduct.rightUnitor`,
  `PaperLib.AdicRing.CompletedTensorProduct.leftUnitor`,
  `PaperLib.AdicRing.CompletedTensorProduct.rightAlgebra`,
  `PaperLib.AdicRing.CompletedTensorProduct.iteratedBaseAlgebra`,
  `PaperLib.AdicRing.CompletedTensorProduct.cancelBaseChange`: symmetric monoidal structure and
  transitivity of completed base change.
* `PaperLib.AdicRing.CompletedTensorProduct.factorQuotientIdeal`,
  `PaperLib.AdicRing.CompletedTensorProduct.quotientClosureAlgEquiv`,
  `PaperLib.AdicRing.CompletedTensorProduct.quotientAlgEquiv`: closed-ideal and Noetherian
  quotient presentations.
* `PaperLib.AdicRing.CompletedTensorProduct.completedAwayBaseAlgebra`,
  `PaperLib.AdicRing.CompletedTensorProduct.completedAwayAlgEquiv`: commutation of completed
  principal localizations with completed tensor products.
* `PaperLib.AdicRing.CompletedTensorProduct.huberTensorAlgebra`,
  `PaperLib.AdicRing.CompletedTensorProduct.huberCompletedTensorRingEquiv`,
  `PaperLib.AdicRing.CompletedTensorProduct.huberCompletedTensorAlgEquiv`,
  `PaperLib.AdicRing.CompletedTensorProduct.huberCompletedTensorBaseAlgEquiv`: homeomorphic
  comparisons with `TauCeti.Huber.CompletedTensor A B C`.

## Main results

* `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_comm`,
  `PaperLib.AdicRing.CompletedTensorProduct.comm_unique`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_assoc`,
  `PaperLib.AdicRing.CompletedTensorProduct.assoc_unique`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_rightUnitor`,
  `PaperLib.AdicRing.CompletedTensorProduct.rightUnitor_unique`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_leftUnitor`,
  `PaperLib.AdicRing.CompletedTensorProduct.leftUnitor_unique`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_cancelBaseChange`,
  `PaperLib.AdicRing.CompletedTensorProduct.cancelBaseChange_unique`: bicontinuity and universal
  uniqueness for the symmetric monoidal and base-change equivalences.
* `PaperLib.AdicRing.CompletedTensorProduct.surjective_mapRingHom_quotient`,
  `PaperLib.AdicRing.CompletedTensorProduct.ker_mapRingHom_quotient`,
  `PaperLib.AdicRing.CompletedTensorProduct.closure_factorQuotientIdeal_eq_of_isNoetherianRing`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_quotientClosureAlgEquiv`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_quotientAlgEquiv`: kernel and
  homeomorphism theorems for quotients.
* `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_completedAwayAlgEquiv`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_huberCompletedTensorAlgEquiv`,
  `PaperLib.AdicRing.CompletedTensorProduct.isHomeomorph_huberCompletedTensorBaseAlgEquiv`:
  homeomorphism properties for completed localizations and the Huber comparison.
* `PaperLib.AdicRing.CompletedTensorProduct.padicIntIsAdicRing`,
  `PaperLib.AdicRing.CompletedTensorProduct.nontrivial_completedTensorProduct_padicInt_two`,
  `PaperLib.AdicRing.CompletedTensorProduct.nontrivial_completedTensorProduct_restricted_two`,
  `PaperLib.AdicRing.CompletedTensorProduct.subsingleton_completedTensorProduct_away_two`:
  `p`-adic integer adic-ring theorem and `2`-adic non-Tate and localization contrast examples.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166,
  Ch. 0, §7.7 and Ch. I, §10.7, ISBN 978-3-540-05113-8.
* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020),
  Annals of Mathematics Studies **207**, Princeton University Press, Lectures II–III,
  ISBN 978-0-691-20209-9, MR4446467.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Mathematische
  Zeitschrift **217** (1994), §3, Lemma 3.9.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics **E30** (1996), §1.2, Proposition 1.2.2.
-/

public section

namespace PaperLib.AdicRing.CompletedTensorProduct

open Filter Topology TensorProduct
open TauCeti TauCeti.AdicRing TauCeti.AdicRing.CompletedTensorProduct
open scoped TauCeti.IsAdicRing TauCeti.AdicRing.CompletedAway

local notation "ctensor" => TauCeti.AdicRing.CompletedTensorProduct
local notation "caway" => TauCeti.AdicRing.CompletedAway

section PrivateHelpers

variable {A B C : Type*} [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

section LiftRingHom

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [CompleteSpace R] [T2Space R] (φ : B →+* R) (ψ : C →+* R)
  (h : φ.comp (algebraMap A B) = ψ.comp (algebraMap A C)) (hφ : Continuous φ) (hψ : Continuous ψ)

private noncomputable def liftRingHom : ctensor A B C →+* R :=
  let _ : Algebra A R := (φ.comp (algebraMap A B)).toAlgebra
  (lift { φ with commutes' _ := rfl }
    { ψ with commutes' a := (RingHom.congr_fun h a).symm } hφ hψ).toRingHom

private theorem continuous_liftRingHom : Continuous (liftRingHom φ ψ h hφ hψ) :=
  let _ : Algebra A R := (φ.comp (algebraMap A B)).toAlgebra
  continuous_lift (β := { φ with commutes' _ := rfl })
    (γ := { ψ with commutes' a := (RingHom.congr_fun h a).symm }) hφ hψ

private theorem liftRingHom_inl (b : B) : liftRingHom φ ψ h hφ hψ (inl A B C b) = φ b :=
  let _ : Algebra A R := (φ.comp (algebraMap A B)).toAlgebra
  lift_inl { φ with commutes' _ := rfl }
    { ψ with commutes' a := (RingHom.congr_fun h a).symm } hφ hψ b

private theorem liftRingHom_inr (c : C) : liftRingHom φ ψ h hφ hψ (inr A B C c) = ψ c :=
  let _ : Algebra A R := (φ.comp (algebraMap A B)).toAlgebra
  lift_inr { φ with commutes' _ := rfl }
    { ψ with commutes' a := (RingHom.congr_fun h a).symm } hφ hψ c

end LiftRingHom

section LiftAdic

variable {D : Type*} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D]
  [Algebra A D] (β : B →ₐ[A] D) (γ : C →ₐ[A] D) (hβ : Continuous β) (hγ : Continuous γ)

private noncomputable def liftAdic : ctensor A B C →ₐ[A] D :=
  let _ : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
  have _ : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  lift β γ hβ hγ

private theorem continuous_liftAdic : Continuous (liftAdic β γ hβ hγ) :=
  let _ : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
  have _ : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  continuous_lift β γ hβ hγ

private theorem liftAdic_inl (b : B) : liftAdic β γ hβ hγ (inl A B C b) = β b :=
  let _ : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
  have _ : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  lift_inl β γ hβ hγ b

private theorem liftAdic_inr (c : C) : liftAdic β γ hβ hγ (inr A B C c) = γ c :=
  let _ : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
  have _ : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  lift_inr β γ hβ hγ c

end LiftAdic

end PrivateHelpers

/-! ### Part 1(a): Symmetry of completed tensor products -/

section Symmetry

variable (A B C : Type*) [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

private noncomputable def commHom : ctensor A B C →ₐ[A] ctensor A C B :=
  lift (inr A C B) (inl A C B) (continuous_inr A C B) (continuous_inl A C B)

private theorem commHom_comp_commHom :
    (commHom A C B).comp (commHom A B C) = AlgHom.id A (ctensor A B C) :=
  algHom_ext ((continuous_lift _ _ _ _).comp (continuous_lift _ _ _ _)) continuous_id
    (AlgHom.ext fun b ↦ by simp [commHom]) (AlgHom.ext fun c ↦ by simp [commHom])

/-- Symmetry isomorphism `B ⊗̂_A C ≃ₐ[A] C ⊗̂_A B` exchanging the left and right factors. -/
noncomputable def comm : ctensor A B C ≃ₐ[A] ctensor A C B :=
  AlgEquiv.ofAlgHom (commHom A B C) (commHom A C B)
    (commHom_comp_commHom A C B) (commHom_comp_commHom A B C)

/-- Unfolding equation for `(comm A B C).toAlgHom` via the universal lift. -/
theorem comm_def : (comm A B C).toAlgHom =
    lift (inr A C B) (inl A C B) (continuous_inr A C B) (continuous_inl A C B) := by ext; rfl

/-- `comm A B C` sends the left coprojection `inl A B C b` to `inr A C B b`. -/
@[simp, grind =] theorem comm_inl (b : B) : comm A B C (inl A B C b) = inr A C B b :=
  lift_inl (inr A C B) (inl A C B) (continuous_inr A C B) (continuous_inl A C B) b

/-- `comm A B C` sends the right coprojection `inr A B C c` to `inl A C B c`. -/
@[simp, grind =] theorem comm_inr (c : C) : comm A B C (inr A B C c) = inl A C B c :=
  lift_inr (inr A C B) (inl A C B) (continuous_inr A C B) (continuous_inl A C B) c

/-- `comm A B C` swaps the factors of a pure tensor `b ⊗ₜ[A] c`. -/
@[simp, grind =] theorem comm_algebraMap_tmul (b : B) (c : C) :
    comm A B C (algebraMap (B ⊗[A] C) (ctensor A B C) (b ⊗ₜ[A] c)) =
      algebraMap (C ⊗[A] B) (ctensor A C B) (c ⊗ₜ[A] b) := by
  rw [algebraMap_tmul, map_mul, comm_inl, comm_inr, mul_comm, ← algebraMap_tmul]

/-- The inverse of `comm A B C` is `comm A C B`. -/
@[simp, grind =] theorem comm_symm : (comm A B C).symm = comm A C B := AlgEquiv.ext fun _ ↦ rfl

/-- Composing `comm A B C` with `comm A C B` yields the identity equivalence. -/
@[simp, grind =] theorem comm_trans_comm : (comm A B C).trans (comm A C B) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ AlgHom.congr_fun (commHom_comp_commHom A B C) x

/-- The symmetry isomorphism `comm A B C` is continuous. -/
@[fun_prop] theorem continuous_comm : Continuous (comm A B C) := continuous_lift _ _ _ _

/-- The symmetry isomorphism `comm A B C` is a homeomorphism. -/
theorem isHomeomorph_comm : IsHomeomorph (comm A B C) :=
  (comm A B C).toEquiv.isHomeomorph_iff.mpr ⟨continuous_comm A B C, continuous_comm A C B⟩

variable {A B C} in
/-- `comm A B C` is the unique continuous `A`-algebra map swapping `inl` and `inr`. -/
theorem comm_unique {ψ : ctensor A B C →ₐ[A] ctensor A C B} (hψ : Continuous ψ)
    (hl : ψ.comp (inl A B C) = inr A C B) (hr : ψ.comp (inr A B C) = inl A C B) :
    ψ = (comm A B C).toAlgHom :=
  (lift_unique (continuous_inr A C B) (continuous_inl A C B) hψ hl hr).trans (comm_def A B C).symm

end Symmetry

/-! ### Part 1(b): Associativity of completed tensor products -/

section Associativity

variable (A B C D : Type*) [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D] [Algebra A D]

private noncomputable def assocHom :
    ctensor A (ctensor A B C) D →ₐ[A] ctensor A B (ctensor A C D) :=
  lift (lift (inl A B _) ((inr A B _).comp (inl A C D))
      (continuous_inl _ _ _) ((continuous_inr _ _ _).comp (continuous_inl A C D)))
    ((inr A B _).comp (inr A C D)) (continuous_lift _ _ _ _)
    ((continuous_inr _ _ _).comp (continuous_inr A C D))

private theorem assocHom_inl_inl (b : B) :
    assocHom A B C D (inl A (ctensor A B C) D (inl A B C b)) = inl A B (ctensor A C D) b :=
  (lift_inl _ _ _ _ _).trans (lift_inl _ _ _ _ b)

private theorem assocHom_inl_inr (c : C) :
    assocHom A B C D (inl A (ctensor A B C) D (inr A B C c)) =
      inr A B (ctensor A C D) (inl A C D c) := (lift_inl _ _ _ _ _).trans (lift_inr _ _ _ _ c)

private theorem assocHom_inr (d : D) :
    assocHom A B C D (inr A (ctensor A B C) D d) = inr A B (ctensor A C D) (inr A C D d) :=
  lift_inr _ _ _ _ d

private noncomputable def assocInv :
    ctensor A B (ctensor A C D) →ₐ[A] ctensor A (ctensor A B C) D :=
  lift ((inl A _ D).comp (inl A B C)) (lift ((inl A _ D).comp (inr A B C)) (inr A _ D)
      ((continuous_inl _ _ _).comp (continuous_inr A B C)) (continuous_inr _ _ _))
    ((continuous_inl _ _ _).comp (continuous_inl A B C)) (continuous_lift _ _ _ _)

private theorem assocInv_inl (b : B) :
    assocInv A B C D (inl A B (ctensor A C D) b) = inl A (ctensor A B C) D (inl A B C b) :=
  lift_inl _ _ _ _ b

private theorem assocInv_inr_inl (c : C) :
    assocInv A B C D (inr A B (ctensor A C D) (inl A C D c)) =
      inl A (ctensor A B C) D (inr A B C c) := (lift_inr _ _ _ _ _).trans (lift_inl _ _ _ _ c)

private theorem assocInv_inr_inr (d : D) :
    assocInv A B C D (inr A B (ctensor A C D) (inr A C D d)) = inr A (ctensor A B C) D d :=
  (lift_inr _ _ _ _ _).trans (lift_inr _ _ _ _ d)

private theorem assocInv_comp_assocHom :
    (assocInv A B C D).comp (assocHom A B C D) = AlgHom.id A _ := by
  have hc : Continuous ((assocInv A B C D).comp (assocHom A B C D)) :=
    (continuous_lift _ _ _ _).comp (continuous_lift _ _ _ _)
  refine algHom_ext hc continuous_id ?_
    (AlgHom.ext fun d ↦ by simp [assocHom_inr, assocInv_inr_inr])
  exact algHom_ext (hc.comp (continuous_inl _ _ _)) (continuous_inl _ _ _)
    (AlgHom.ext fun b ↦ by simp [assocHom_inl_inl, assocInv_inl])
    (AlgHom.ext fun c ↦ by simp [assocHom_inl_inr, assocInv_inr_inl])

private theorem assocHom_comp_assocInv :
    (assocHom A B C D).comp (assocInv A B C D) = AlgHom.id A _ := by
  have hc : Continuous ((assocHom A B C D).comp (assocInv A B C D)) :=
    (continuous_lift _ _ _ _).comp (continuous_lift _ _ _ _)
  refine algHom_ext hc continuous_id
    (AlgHom.ext fun b ↦ by simp [assocInv_inl, assocHom_inl_inl]) ?_
  exact algHom_ext (hc.comp (continuous_inr _ _ _)) (continuous_inr _ _ _)
    (AlgHom.ext fun c ↦ by simp [assocInv_inr_inl, assocHom_inl_inr])
    (AlgHom.ext fun d ↦ by simp [assocInv_inr_inr, assocHom_inr])

/-- Associativity isomorphism `(B ⊗̂_A C) ⊗̂_A D ≃ₐ[A] B ⊗̂_A (C ⊗̂_A D)`. -/
noncomputable def assoc : ctensor A (ctensor A B C) D ≃ₐ[A] ctensor A B (ctensor A C D) :=
  AlgEquiv.ofAlgHom (assocHom A B C D) (assocInv A B C D)
    (assocHom_comp_assocInv A B C D) (assocInv_comp_assocHom A B C D)

/-- Unfolding equation for `(assoc A B C D).toAlgHom` via nested universal lifts. -/
theorem assoc_def : (assoc A B C D).toAlgHom =
    lift (lift (inl A B _) ((inr A B _).comp (inl A C D))
        (continuous_inl _ _ _) ((continuous_inr _ _ _).comp (continuous_inl A C D)))
      ((inr A B _).comp (inr A C D)) (continuous_lift _ _ _ _)
      ((continuous_inr _ _ _).comp (continuous_inr A C D)) := by ext; rfl

/-- Action of `assoc A B C D` on the first factor coprojection `inl (inl b)`. -/
@[simp, grind =] theorem assoc_inl_inl (b : B) :
    assoc A B C D (inl A (ctensor A B C) D (inl A B C b)) = inl A B (ctensor A C D) b :=
  assocHom_inl_inl A B C D b

/-- Action of `assoc A B C D` on the middle factor coprojection `inl (inr c)`. -/
@[simp, grind =] theorem assoc_inl_inr (c : C) :
    assoc A B C D (inl A (ctensor A B C) D (inr A B C c)) =
      inr A B (ctensor A C D) (inl A C D c) := assocHom_inl_inr A B C D c

/-- Action of `assoc A B C D` on the right factor coprojection `inr d`. -/
@[simp, grind =] theorem assoc_inr (d : D) :
    assoc A B C D (inr A (ctensor A B C) D d) = inr A B (ctensor A C D) (inr A C D d) :=
  assocHom_inr A B C D d

/-- Action of `(assoc A B C D).symm` on the left factor coprojection `inl b`. -/
@[simp, grind =] theorem assoc_symm_inl (b : B) :
    (assoc A B C D).symm (inl A B (ctensor A C D) b) = inl A (ctensor A B C) D (inl A B C b) :=
  assocInv_inl A B C D b

/-- Action of `(assoc A B C D).symm` on the middle factor coprojection `inr (inl c)`. -/
@[simp, grind =] theorem assoc_symm_inr_inl (c : C) :
    (assoc A B C D).symm (inr A B (ctensor A C D) (inl A C D c)) =
      inl A (ctensor A B C) D (inr A B C c) := assocInv_inr_inl A B C D c

/-- Action of `(assoc A B C D).symm` on the right factor coprojection `inr (inr d)`. -/
@[simp, grind =] theorem assoc_symm_inr_inr (d : D) :
    (assoc A B C D).symm (inr A B (ctensor A C D) (inr A C D d)) = inr A (ctensor A B C) D d :=
  assocInv_inr_inr A B C D d

/-- Action of `assoc A B C D` on nested pure tensors `(b ⊗ c) ⊗ d`. -/
theorem assoc_tmul (b : B) (c : C) (d : D) : assoc A B C D (algebraMap (ctensor A B C ⊗[A] D) _
    (algebraMap (B ⊗[A] C) _ (b ⊗ₜ[A] c) ⊗ₜ[A] d)) =
    algebraMap (B ⊗[A] ctensor A C D) _ (b ⊗ₜ[A] algebraMap (C ⊗[A] D) _ (c ⊗ₜ[A] d)) := by
  simp [algebraMap_tmul, mul_assoc]

/-- The associativity isomorphism `assoc A B C D` is continuous. -/
@[fun_prop] theorem continuous_assoc : Continuous (assoc A B C D) := continuous_lift _ _ _ _

/-- The inverse associativity isomorphism `(assoc A B C D).symm` is continuous. -/
@[fun_prop] theorem continuous_assoc_symm :
    Continuous (assoc A B C D).symm := continuous_lift _ _ _ _

/-- The associativity isomorphism `assoc A B C D` is a homeomorphism. -/
theorem isHomeomorph_assoc : IsHomeomorph (assoc A B C D) :=
  (assoc A B C D).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_assoc A B C D, continuous_assoc_symm A B C D⟩

variable {A B C D} in
/-- `assoc A B C D` is the unique continuous `A`-algebra map preserving the three coprojections. -/
theorem assoc_unique {ψ : ctensor A (ctensor A B C) D →ₐ[A] ctensor A B (ctensor A C D)}
    (hψ : Continuous ψ) (hB : ∀ b, ψ (inl A _ D (inl A B C b)) = inl A B _ b)
    (hC : ∀ c, ψ (inl A _ D (inr A B C c)) = inr A B _ (inl A C D c))
    (hD : ∀ d, ψ (inr A _ D d) = inr A B _ (inr A C D d)) : ψ = (assoc A B C D).toAlgHom := by
  refine algHom_ext hψ (continuous_assoc A B C D) ?_ (AlgHom.ext fun d ↦ by simp [hD])
  exact algHom_ext (hψ.comp (continuous_inl _ _ _))
    ((continuous_assoc A B C D).comp (continuous_inl _ _ _))
    (AlgHom.ext fun b ↦ by simp [hB]) (AlgHom.ext fun c ↦ by simp [hC])

end Associativity

/-! ### Part 1(c): Left and right unitors -/

section Unitors

variable (A B : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]

private noncomputable def rightUnitorHom (hAB : Continuous (algebraMap A B)) :
    ctensor A B A →ₐ[A] B := liftAdic (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB

/-- Right unitor `B ⊗̂_A A ≃ₐ[A] B` for a complete adic `A`-algebra `B` with `A → B` continuous. -/
noncomputable def rightUnitor (hAB : Continuous (algebraMap A B)) : ctensor A B A ≃ₐ[A] B :=
  AlgEquiv.ofAlgHom (rightUnitorHom A B hAB) (inl A B A)
    (AlgHom.ext fun b ↦ liftAdic_inl (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB b)
    (algHom_ext ((continuous_inl A B A).comp (continuous_liftAdic _ _ _ _)) continuous_id
      (AlgHom.ext fun b ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, rightUnitorHom]
        rw [liftAdic_inl (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB b, AlgHom.id_apply])
      (AlgHom.ext fun a ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, rightUnitorHom]
        rw [liftAdic_inr (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB a, Algebra.ofId_apply]
        exact ((inl A B A).commutes a).trans ((inr A B A).commutes a).symm))

/-- Unfolding equation for `(rightUnitor A B hAB).toAlgHom` via the universal lift. -/
theorem rightUnitor_def (hAB : Continuous (algebraMap A B)) :
    (rightUnitor A B hAB).toAlgHom =
      let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
      have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
      lift (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB := by rfl

/-- `rightUnitor A B hAB` fixes elements coming from `B` via `inl A B A`. -/
@[simp, grind =] theorem rightUnitor_inl (hAB : Continuous (algebraMap A B)) (b : B) :
    rightUnitor A B hAB (inl A B A b) = b :=
  liftAdic_inl (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB b

/-- `rightUnitor A B hAB` maps `inr A B A a` to `algebraMap A B a`. -/
@[simp, grind =] theorem rightUnitor_inr (hAB : Continuous (algebraMap A B)) (a : A) :
    rightUnitor A B hAB (inr A B A a) = algebraMap A B a :=
  liftAdic_inr (AlgHom.id A B) (Algebra.ofId A B) continuous_id hAB a

/-- Action of `rightUnitor A B hAB` on a pure tensor `b ⊗ₜ[A] a`. -/
@[simp, grind =] theorem rightUnitor_algebraMap_tmul (hAB : Continuous (algebraMap A B))
    (b : B) (a : A) : rightUnitor A B hAB (algebraMap (B ⊗[A] A) (ctensor A B A) (b ⊗ₜ[A] a)) =
      algebraMap A B a * b := by
  rw [algebraMap_tmul, map_mul, rightUnitor_inl, rightUnitor_inr, mul_comm]

/-- The inverse of `rightUnitor A B hAB` is the left coprojection `inl A B A`. -/
@[simp, grind =] theorem rightUnitor_symm_apply (hAB : Continuous (algebraMap A B)) (b : B) :
    (rightUnitor A B hAB).symm b = inl A B A b := by apply (rightUnitor A B hAB).injective; simp

/-- The right unitor `rightUnitor A B hAB` is a homeomorphism. -/
theorem isHomeomorph_rightUnitor (hAB : Continuous (algebraMap A B)) :
    IsHomeomorph (rightUnitor A B hAB) :=
  (rightUnitor A B hAB).toEquiv.isHomeomorph_iff.mpr ⟨continuous_liftAdic _ _ _ _,
    (continuous_inl A B A).congr fun b ↦ (rightUnitor_symm_apply A B hAB b).symm⟩

variable {A B} in
/-- `rightUnitor A B hAB` is the unique continuous `A`-algebra map `B ⊗̂_A A →ₐ[A] B` fixing `B`. -/
theorem rightUnitor_unique (hAB : Continuous (algebraMap A B)) {ψ : ctensor A B A →ₐ[A] B}
    (hψ : Continuous ψ) (hl : ψ.comp (inl A B A) = AlgHom.id A B) :
    ψ = (rightUnitor A B hAB).toAlgHom := by
  refine algHom_ext hψ (continuous_liftAdic _ _ _ _)
    (hl.trans (AlgHom.ext (rightUnitor_inl A B hAB)).symm) (AlgHom.ext fun a ↦ ?_)
  change ψ (inr A B A a) = rightUnitor A B hAB (inr A B A a)
  rw [rightUnitor_inr, show inr A B A a = algebraMap A _ a from (inr A B A).commutes a, ψ.commutes]

/-- Left unitor `A ⊗̂_A B ≃ₐ[A] B` for a complete adic `A`-algebra `B` with `A → B` continuous. -/
noncomputable def leftUnitor (hAB : Continuous (algebraMap A B)) : ctensor A A B ≃ₐ[A] B :=
  (comm A A B).trans (rightUnitor A B hAB)

/-- Unfolding equation for `leftUnitor A B hAB` via `comm` and `rightUnitor`. -/
theorem leftUnitor_def (hAB : Continuous (algebraMap A B)) :
    leftUnitor A B hAB = (comm A A B).trans (rightUnitor A B hAB) := by ext; rfl

/-- `leftUnitor A B hAB` maps `inl A A B a` to `algebraMap A B a`. -/
@[simp, grind =] theorem leftUnitor_inl (hAB : Continuous (algebraMap A B)) (a : A) :
    leftUnitor A B hAB (inl A A B a) = algebraMap A B a := by simp [leftUnitor_def]

/-- `leftUnitor A B hAB` fixes elements coming from `B` via `inr A A B`. -/
@[simp, grind =] theorem leftUnitor_inr (hAB : Continuous (algebraMap A B)) (b : B) :
    leftUnitor A B hAB (inr A A B b) = b := by simp [leftUnitor_def]

/-- Action of `leftUnitor A B hAB` on a pure tensor `a ⊗ₜ[A] b`. -/
@[simp, grind =] theorem leftUnitor_algebraMap_tmul (hAB : Continuous (algebraMap A B))
    (a : A) (b : B) : leftUnitor A B hAB (algebraMap (A ⊗[A] B) (ctensor A A B) (a ⊗ₜ[A] b)) =
      algebraMap A B a * b := by rw [algebraMap_tmul, map_mul, leftUnitor_inl, leftUnitor_inr]

/-- The inverse of `leftUnitor A B hAB` is the right coprojection `inr A A B`. -/
@[simp, grind =] theorem leftUnitor_symm_apply (hAB : Continuous (algebraMap A B)) (b : B) :
    (leftUnitor A B hAB).symm b = inr A A B b := by simp [leftUnitor_def]

/-- The left unitor `leftUnitor A B hAB` is a homeomorphism. -/
theorem isHomeomorph_leftUnitor (hAB : Continuous (algebraMap A B)) :
    IsHomeomorph (leftUnitor A B hAB) :=
  (isHomeomorph_rightUnitor A B hAB).comp (isHomeomorph_comm A A B)

variable {A B} in
/-- `leftUnitor A B hAB` is the unique continuous `A`-algebra map `A ⊗̂_A B →ₐ[A] B` fixing `B`. -/
theorem leftUnitor_unique (hAB : Continuous (algebraMap A B)) {ψ : ctensor A A B →ₐ[A] B}
    (hψ : Continuous ψ) (hr : ψ.comp (inr A A B) = AlgHom.id A B) :
    ψ = (leftUnitor A B hAB).toAlgHom := by
  refine algHom_ext hψ (isHomeomorph_leftUnitor A B hAB).continuous (AlgHom.ext fun a ↦ ?_)
    (hr.trans (AlgHom.ext (leftUnitor_inr A B hAB)).symm)
  change ψ (inl A A B a) = leftUnitor A B hAB (inl A A B a)
  rw [leftUnitor_inl, show inl A A B a = algebraMap A _ a from (inl A A B).commutes a, ψ.commutes]

end Unitors

/-! ### Part 1(d): Transitivity of completed base change -/

section BaseChange

variable (A B C : Type*) [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

/-- The `C`-algebra structure on `CompletedTensorProduct A B C` induced by `inr A B C`. -/
@[instance_reducible] noncomputable def rightAlgebra : Algebra C (ctensor A B C) :=
  (inr A B C).toRingHom.toAlgebra

attribute [local instance] rightAlgebra

/-- Unfolding equation for `rightAlgebra A B C`. -/
theorem rightAlgebra_def :
    rightAlgebra A B C = (inr A B C).toRingHom.toAlgebra := by rfl

/-- The `C`-algebra map of `rightAlgebra A B C` agrees with `inr A B C`. -/
@[scoped simp] theorem rightAlgebra_algebraMap_apply (c : C) :
    algebraMap C (ctensor A B C) c = inr A B C c := by rfl

/-- Scalar tower `A → C → CompletedTensorProduct A B C` induced by `rightAlgebra`. -/
scoped instance isScalarTower_rightAlgebra : IsScalarTower A C (ctensor A B C) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ ((inr A B C).commutes a).symm

/-- Base `A`-algebra structure on `(B ⊗̂_A C) ⊗̂_C D` via `A → C → (B ⊗̂_A C) ⊗̂_C D`. -/
@[instance_reducible] noncomputable def iteratedBaseAlgebra (D : Type*) [CommRing D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D] [Algebra C D] :
    Algebra A (ctensor C (ctensor A B C) D) :=
  ((algebraMap C (ctensor C (ctensor A B C) D)).comp (algebraMap A C)).toAlgebra

/-- Unfolding equation for `iteratedBaseAlgebra A B C D`. -/
theorem iteratedBaseAlgebra_def (D : Type*) [CommRing D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D] [Algebra C D] :
    iteratedBaseAlgebra A B C D =
      ((algebraMap C (ctensor C (ctensor A B C) D)).comp (algebraMap A C)).toAlgebra := by rfl

attribute [local instance] iteratedBaseAlgebra

/-- Scalar tower `A → C → (B ⊗̂_A C) ⊗̂_C D` induced by `iteratedBaseAlgebra`. -/
scoped instance isScalarTower_iteratedBaseAlgebra (D : Type*) [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] [IsAdicRing D] [Algebra C D] :
    IsScalarTower A C (ctensor C (ctensor A B C) D) := IsScalarTower.of_algebraMap_eq' rfl

private theorem inl_inr_eq_inr_algebraMap (D : Type*) [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] [IsAdicRing D] [Algebra C D] (c : C) :
    inl C (ctensor A B C) D (inr A B C c) = inr C (ctensor A B C) D (algebraMap C D c) := by
  change inl C _ D (algebraMap C _ c) = _; rw [AlgHom.commutes, AlgHom.commutes]

variable (D : Type*) [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D]
  [Algebra A D] [Algebra C D] [IsScalarTower A C D]

private noncomputable def baseChangeHom (hCD : Continuous (algebraMap C D)) :
    ctensor C (ctensor A B C) D →+* ctensor A B D :=
  liftRingHom (liftRingHom (inl A B D).toRingHom ((inr A B D).toRingHom.comp (algebraMap C D))
      (RingHom.ext fun a ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          ← IsScalarTower.algebraMap_apply A C D]
        exact ((inl A B D).commutes a).trans ((inr A B D).commutes a).symm)
      (continuous_inl A B D) ((continuous_inr A B D).comp hCD)) (inr A B D).toRingHom
    (RingHom.ext fun c ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, rightAlgebra_algebraMap_apply]
      exact liftRingHom_inr _ _ _ _ _ c)
    (continuous_liftRingHom _ _ _ _ _) (continuous_inr A B D)

private noncomputable def baseChangeInv : ctensor A B D →+* ctensor C (ctensor A B C) D :=
  liftRingHom ((inl C (ctensor A B C) D).toRingHom.comp (inl A B C).toRingHom)
    (inr C (ctensor A B C) D).toRingHom (RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
      change inl C _ D (inl A B C (algebraMap A B a)) = inr C _ D (algebraMap A D a)
      rw [(inl A B C).commutes a, ← (inr A B C).commutes a, inl_inr_eq_inr_algebraMap,
        ← IsScalarTower.algebraMap_apply A C D])
    ((continuous_inl C _ D).comp (continuous_inl A B C)) (continuous_inr C _ D)

private theorem baseChangeHom_comp_baseChangeInv (hCD : Continuous (algebraMap C D)) :
    (baseChangeHom A B C D hCD).comp (baseChangeInv A B C D) = RingHom.id _ :=
  ringHom_ext ((continuous_liftRingHom _ _ _ _ _).comp (continuous_liftRingHom _ _ _ _ _))
    continuous_id (RingHom.ext fun b ↦ by simp [baseChangeInv, baseChangeHom, liftRingHom_inl])
    (RingHom.ext fun d ↦ by simp [baseChangeInv, baseChangeHom, liftRingHom_inr])

private theorem baseChangeInv_comp_baseChangeHom (hCD : Continuous (algebraMap C D)) :
    (baseChangeInv A B C D).comp (baseChangeHom A B C D hCD) = RingHom.id _ := by
  have hc : Continuous ((baseChangeInv A B C D).comp (baseChangeHom A B C D hCD)) :=
    (continuous_liftRingHom _ _ _ _ _).comp (continuous_liftRingHom _ _ _ _ _)
  refine ringHom_ext hc continuous_id ?_
    (RingHom.ext fun d ↦ by simp [baseChangeHom, baseChangeInv, liftRingHom_inr])
  exact ringHom_ext (hc.comp (continuous_inl _ _ _)) (continuous_inl _ _ _)
    (RingHom.ext fun b ↦ by simp [baseChangeHom, baseChangeInv, liftRingHom_inl])
    (RingHom.ext fun c ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
        baseChangeHom, baseChangeInv, liftRingHom_inl, liftRingHom_inr,
        ← inl_inr_eq_inr_algebraMap])

/-- Transitivity of completed base change: `(B ⊗̂_A C) ⊗̂_C D ≃ₐ[A] B ⊗̂_A D` along `A → C → D`. -/
noncomputable def cancelBaseChange (hCD : Continuous (algebraMap C D)) :
    ctensor C (ctensor A B C) D ≃ₐ[A] ctensor A B D :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (baseChangeHom A B C D hCD)
      (baseChangeInv A B C D) (baseChangeHom_comp_baseChangeInv A B C D hCD)
      (baseChangeInv_comp_baseChangeHom A B C D hCD)) fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A C (ctensor C (ctensor A B C) D),
      ← (inr C (ctensor A B C) D).commutes]
    change baseChangeHom A B C D hCD (inr C _ D _) = _
    rw [baseChangeHom, liftRingHom_inr, ← IsScalarTower.algebraMap_apply A C D]
    exact (inr A B D).commutes a

/-- Action of `cancelBaseChange A B C D hCD` on the left factor coprojection `inl (inl b)`. -/
@[simp, grind =] theorem cancelBaseChange_inl_inl (hCD : Continuous (algebraMap C D)) (b : B) :
    cancelBaseChange A B C D hCD (inl C (ctensor A B C) D (inl A B C b)) = inl A B D b := by
  change baseChangeHom A B C D hCD _ = _; simp [baseChangeHom, liftRingHom_inl]

/-- Action of `cancelBaseChange A B C D hCD` on the middle factor coprojection `inl (inr c)`. -/
@[simp, grind =] theorem cancelBaseChange_inl_inr (hCD : Continuous (algebraMap C D)) (c : C) :
    cancelBaseChange A B C D hCD (inl C (ctensor A B C) D (inr A B C c)) =
      inr A B D (algebraMap C D c) := by
  change baseChangeHom A B C D hCD _ = _; simp [baseChangeHom, liftRingHom_inl, liftRingHom_inr]

/-- Action of `cancelBaseChange A B C D hCD` on the right factor coprojection `inr d`. -/
@[simp, grind =] theorem cancelBaseChange_inr (hCD : Continuous (algebraMap C D)) (d : D) :
    cancelBaseChange A B C D hCD (inr C (ctensor A B C) D d) = inr A B D d :=
  liftRingHom_inr _ _ _ _ _ d

/-- Action of `(cancelBaseChange A B C D hCD).symm` on the left coprojection `inl A B D b`. -/
@[simp, grind =] theorem cancelBaseChange_symm_inl (hCD : Continuous (algebraMap C D)) (b : B) :
    (cancelBaseChange A B C D hCD).symm (inl A B D b) = inl C (ctensor A B C) D (inl A B C b) :=
  liftRingHom_inl _ _ _ _ _ b

/-- Action of `(cancelBaseChange A B C D hCD).symm` on the right coprojection `inr A B D d`. -/
@[simp, grind =] theorem cancelBaseChange_symm_inr (hCD : Continuous (algebraMap C D)) (d : D) :
    (cancelBaseChange A B C D hCD).symm (inr A B D d) = inr C (ctensor A B C) D d :=
  liftRingHom_inr _ _ _ _ _ d

/-- Action of `cancelBaseChange A B C D hCD` on nested pure tensors `(b ⊗_A c) ⊗_C d`. -/
theorem cancelBaseChange_tmul (hCD : Continuous (algebraMap C D)) (b : B) (c : C) (d : D) :
    cancelBaseChange A B C D hCD (algebraMap (ctensor A B C ⊗[C] D) _
      (algebraMap (B ⊗[A] C) _ (b ⊗ₜ[A] c) ⊗ₜ[C] d)) =
      algebraMap (B ⊗[A] D) _ (b ⊗ₜ[A] (c • d)) := by
  rw [Algebra.smul_def, algebraMap_tmul, algebraMap_tmul, algebraMap_tmul]; simp [mul_assoc]

/-- The base-change cancellation equivalence `cancelBaseChange A B C D hCD` is continuous. -/
@[fun_prop] theorem continuous_cancelBaseChange (hCD : Continuous (algebraMap C D)) :
    Continuous (cancelBaseChange A B C D hCD) := continuous_liftRingHom _ _ _ _ _

/-- The inverse equivalence `(cancelBaseChange A B C D hCD).symm` is continuous. -/
@[fun_prop] theorem continuous_cancelBaseChange_symm (hCD : Continuous (algebraMap C D)) :
    Continuous (cancelBaseChange A B C D hCD).symm := continuous_liftRingHom _ _ _ _ _

/-- The base-change cancellation equivalence `cancelBaseChange A B C D hCD` is a homeomorphism. -/
theorem isHomeomorph_cancelBaseChange (hCD : Continuous (algebraMap C D)) :
    IsHomeomorph (cancelBaseChange A B C D hCD) :=
  (cancelBaseChange A B C D hCD).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_cancelBaseChange A B C D hCD, continuous_cancelBaseChange_symm A B C D hCD⟩

variable {A B C D} in
/-- `cancelBaseChange` is the unique continuous `A`-algebra map compatible with `B`, `C`, `D`. -/
theorem cancelBaseChange_unique (hCD : Continuous (algebraMap C D))
    {ψ : ctensor C (ctensor A B C) D →ₐ[A] ctensor A B D} (hψ : Continuous ψ)
    (hB : ∀ b, ψ (inl C _ D (inl A B C b)) = inl A B D b)
    (hC : ∀ c, ψ (inl C _ D (inr A B C c)) = inr A B D (algebraMap C D c))
    (hD : ∀ d, ψ (inr C _ D d) = inr A B D d) : ψ = (cancelBaseChange A B C D hCD).toAlgHom := by
  apply AlgHom.toRingHom_injective
  refine ringHom_ext hψ (continuous_cancelBaseChange A B C D hCD)
    (ringHom_ext (hψ.comp (continuous_inl ..))
      ((continuous_cancelBaseChange A B C D hCD).comp (continuous_inl ..))
      (RingHom.ext fun b ↦ by simp [hB]) (RingHom.ext fun c ↦ by simp [hC]))
    (RingHom.ext fun d ↦ by simp [hD])

end BaseChange

/-! ### Part 2(a): Closed-ideal quotients of completed tensor products -/

section Quotients

variable (A B C : Type*) [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

/-- The ideal `inl(K_B)(B ⊗̂_A C) + inr(K_C)(B ⊗̂_A C)` inside `CompletedTensorProduct A B C`. -/
noncomputable def factorQuotientIdeal (K_B : Ideal B) (K_C : Ideal C) : Ideal (ctensor A B C) :=
  K_B.map (inl A B C).toRingHom ⊔ K_C.map (inr A B C).toRingHom

/-- Unfolding equation for `factorQuotientIdeal A B C K_B K_C`. -/
theorem factorQuotientIdeal_def (K_B : Ideal B) (K_C : Ideal C) :
    factorQuotientIdeal A B C K_B K_C =
      K_B.map (inl A B C).toRingHom ⊔ K_C.map (inr A B C).toRingHom := by rfl

local notation "qideal" => factorQuotientIdeal
local notation "qmapHom " A:arg KB:arg KC:arg =>
  mapRingHom (RingHom.id A) (Ideal.Quotient.mk KB) (Ideal.Quotient.mk KC)
    (RingHom.ext fun _ ↦ rfl) (RingHom.ext fun _ ↦ rfl)
    (IsOpenQuotientMap.continuous (QuotientRing.isOpenQuotientMap_mk KB))
    (IsOpenQuotientMap.continuous (QuotientRing.isOpenQuotientMap_mk KC))

section ClosedQuotients

variable {A B C} (K_B : Ideal B) (K_C : Ideal C)
variable [IsAdicRing (B ⧸ K_B)] [IsAdicRing (C ⧸ K_C)]

private theorem isAdicRing_quotientClosure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsAdicRing R] (K : Ideal R) : IsAdicRing (R ⧸ K.closure) := by
  obtain ⟨I₀, hfg, hI₀, hcomp⟩ := IsAdicRing.exists_isAdic (A := R)
  have _ : IsAdicComplete I₀ R := hcomp
  have hIq : IsAdic (I₀.map (Ideal.Quotient.mk K.closure)) :=
    hI₀.map_of_isOpenQuotientMap _ (QuotientRing.isOpenQuotientMap_mk K.closure)
  have _ : T1Space (R ⧸ K.closure) := (Ideal.Quotient.t1Space_iff K.closure).mpr isClosed_closure
  have hprec : IsPrecomplete I₀ (R ⧸ K.closure) := IsPrecomplete.of_finite I₀ (R ⧸ K.closure)
  rw [← IsPrecomplete.map_algebraMap_iff (S := R ⧸ K.closure),
    Ideal.Quotient.algebraMap_eq] at hprec
  exact ⟨⟨I₀.map (Ideal.Quotient.mk K.closure), hfg.map _, hIq,
    { hIq.isHausdorff_iff.mpr inferInstance, hprec with }⟩⟩

private noncomputable def quotientFactorLift : ctensor A B C →ₐ[A] ctensor A (B ⧸ K_B) (C ⧸ K_C) :=
  lift ((inl A (B ⧸ K_B) (C ⧸ K_C)).comp (Ideal.Quotient.mkₐ A K_B))
    ((inr A (B ⧸ K_B) (C ⧸ K_C)).comp (Ideal.Quotient.mkₐ A K_C))
    ((continuous_inl _ _ _).comp (QuotientRing.isOpenQuotientMap_mk K_B).continuous)
    ((continuous_inr _ _ _).comp (QuotientRing.isOpenQuotientMap_mk K_C).continuous)

private theorem quotientFactorLift_inl (b : B) :
    quotientFactorLift (A := A) K_B K_C (inl A B C b) =
      inl A (B ⧸ K_B) (C ⧸ K_C) (Ideal.Quotient.mk K_B b) := lift_inl _ _ _ _ b

private theorem quotientFactorLift_inr (c : C) :
    quotientFactorLift (A := A) K_B K_C (inr A B C c) =
      inr A (B ⧸ K_B) (C ⧸ K_C) (Ideal.Quotient.mk K_C c) := lift_inr _ _ _ _ c

private noncomputable def quotientClosureForward :
    (ctensor A B C ⧸ (qideal A B C K_B K_C).closure) →ₐ[A] ctensor A (B ⧸ K_B) (C ⧸ K_C) :=
  Ideal.Quotient.liftₐ (qideal A B C K_B K_C).closure (quotientFactorLift (A := A) K_B K_C) <|
    let hle : qideal A B C K_B K_C ≤
        RingHom.ker (quotientFactorLift (A := A) K_B K_C).toRingHom :=
      sup_le
        (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ by
          change quotientFactorLift (A := A) K_B K_C (inl A B C b) = 0
          rw [quotientFactorLift_inl, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero])
        (Ideal.map_le_iff_le_comap.mpr fun c hc ↦ by
          change quotientFactorLift (A := A) K_B K_C (inr A B C c) = 0
          rw [quotientFactorLift_inr, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero])
    fun _ hx ↦ ((isClosed_singleton (x := (0 : ctensor A (B ⧸ K_B) (C ⧸ K_C)))).preimage
      (continuous_lift _ _ _ _)).closure_subset_iff.mpr hle hx

private noncomputable def quotientClosureBackward : ctensor A (B ⧸ K_B) (C ⧸ K_C) →ₐ[A]
    (ctensor A B C ⧸ (qideal A B C K_B K_C).closure) :=
  let _ : IsAdicRing _ := isAdicRing_quotientClosure (qideal A B C K_B K_C)
  liftAdic (Ideal.Quotient.liftₐ K_B
      ((Ideal.Quotient.mkₐ A (qideal A B C K_B K_C).closure).comp (inl A B C))
      fun b hb ↦ by change Ideal.Quotient.mk _ (inl A B C b) = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem, ← SetLike.mem_coe, Ideal.coe_closure]
                    exact subset_closure (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hb)))
    (Ideal.Quotient.liftₐ K_C
      ((Ideal.Quotient.mkₐ A (qideal A B C K_B K_C).closure).comp (inr A B C))
      fun c hc ↦ by change Ideal.Quotient.mk _ (inr A B C c) = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem, ← SetLike.mem_coe, Ideal.coe_closure]
                    exact subset_closure (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hc)))
    ((QuotientRing.isOpenQuotientMap_mk K_B).isQuotientMap.continuous_iff.mpr
      ((QuotientRing.isOpenQuotientMap_mk _).continuous.comp (continuous_inl A B C)))
    ((QuotientRing.isOpenQuotientMap_mk K_C).isQuotientMap.continuous_iff.mpr
      ((QuotientRing.isOpenQuotientMap_mk _).continuous.comp (continuous_inr A B C)))

private theorem quotientClosureBackward_inl_mk (b : B) :
    quotientClosureBackward (A := A) K_B K_C
      (inl A (B ⧸ K_B) (C ⧸ K_C) (Ideal.Quotient.mk K_B b)) =
      Ideal.Quotient.mk (qideal A B C K_B K_C).closure (inl A B C b) :=
  have _ : IsAdicRing _ := isAdicRing_quotientClosure (qideal A B C K_B K_C)
  liftAdic_inl _ _ _ _ (Ideal.Quotient.mk K_B b)

private theorem quotientClosureBackward_inr_mk (c : C) :
    quotientClosureBackward (A := A) K_B K_C
      (inr A (B ⧸ K_B) (C ⧸ K_C) (Ideal.Quotient.mk K_C c)) =
      Ideal.Quotient.mk (qideal A B C K_B K_C).closure (inr A B C c) :=
  have _ : IsAdicRing _ := isAdicRing_quotientClosure (qideal A B C K_B K_C)
  liftAdic_inr _ _ _ _ (Ideal.Quotient.mk K_C c)

private theorem quotientClosureForward_comp_backward :
    (quotientClosureForward (A := A) K_B K_C).comp (quotientClosureBackward (A := A) K_B K_C) =
      AlgHom.id A _ := by
  have _ : IsAdicRing _ := isAdicRing_quotientClosure (qideal A B C K_B K_C)
  have hcF : Continuous (quotientClosureForward (A := A) K_B K_C) :=
    (QuotientRing.isOpenQuotientMap_mk _).isQuotientMap.continuous_iff.mpr (continuous_lift _ _ _ _)
  refine algHom_ext (hcF.comp (continuous_liftAdic _ _ _ _)) continuous_id
    (AlgHom.ext fun qb ↦ ?_) (AlgHom.ext fun qc ↦ ?_)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
    simp only [AlgHom.comp_apply, AlgHom.id_apply, quotientClosureBackward_inl_mk]
    exact quotientFactorLift_inl K_B K_C b
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective qc
    simp only [AlgHom.comp_apply, AlgHom.id_apply, quotientClosureBackward_inr_mk]
    exact quotientFactorLift_inr K_B K_C c

private theorem quotientClosureBackward_comp_forward :
    (quotientClosureBackward (A := A) K_B K_C).comp (quotientClosureForward (A := A) K_B K_C) =
      AlgHom.id A _ := by
  have _ : IsAdicRing _ := isAdicRing_quotientClosure (qideal A B C K_B K_C)
  have hcF : Continuous (quotientClosureForward (A := A) K_B K_C) :=
    (QuotientRing.isOpenQuotientMap_mk _).isQuotientMap.continuous_iff.mpr (continuous_lift _ _ _ _)
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine AlgHom.congr_fun (algHom_ext (g₁ := ((quotientClosureBackward (A := A) K_B K_C).comp
      (quotientClosureForward (A := A) K_B K_C)).comp (Ideal.Quotient.mkₐ A _))
    (g₂ := Ideal.Quotient.mkₐ A _)
    (((continuous_liftAdic _ _ _ _).comp hcF).comp (QuotientRing.isOpenQuotientMap_mk _).continuous)
    (QuotientRing.isOpenQuotientMap_mk _).continuous
    (AlgHom.ext fun b ↦ ?_) (AlgHom.ext fun c ↦ ?_)) x
  · change quotientClosureBackward (A := A) K_B K_C (quotientFactorLift _ _ (inl A B C b)) = _
    rw [quotientFactorLift_inl, quotientClosureBackward_inl_mk]; rfl
  · change quotientClosureBackward (A := A) K_B K_C (quotientFactorLift _ _ (inr A B C c)) = _
    rw [quotientFactorLift_inr, quotientClosureBackward_inr_mk]; rfl

variable (A) in
/-- Quotient presentation `(B ⊗̂_A C) ⧸ K.closure ≃ₐ[A] (B ⧸ K_B) ⊗̂_A (C ⧸ K_C)`. -/
noncomputable def quotientClosureAlgEquiv :
    (ctensor A B C ⧸ (qideal A B C K_B K_C).closure) ≃ₐ[A] ctensor A (B ⧸ K_B) (C ⧸ K_C) :=
  AlgEquiv.ofAlgHom (quotientClosureForward (A := A) K_B K_C)
    (quotientClosureBackward (A := A) K_B K_C)
    (quotientClosureForward_comp_backward K_B K_C) (quotientClosureBackward_comp_forward K_B K_C)

/-- `quotientClosureAlgEquiv A K_B K_C` sends `Ideal.Quotient.mk _ x` to the functorial image of
`x` in `(B ⧸ K_B) ⊗̂_A (C ⧸ K_C)`. -/
@[simp, grind =] theorem quotientClosureAlgEquiv_mk (x : ctensor A B C) :
    quotientClosureAlgEquiv A K_B K_C (Ideal.Quotient.mk (qideal A B C K_B K_C).closure x) =
      (qmapHom A K_B K_C) x := by
  have heq : (qmapHom A K_B K_C) = (quotientFactorLift (A := A) K_B K_C).toRingHom :=
    ringHom_ext (continuous_mapRingHom _ _ _ _ _ _ _) (continuous_lift _ _ _ _)
      (RingHom.ext fun b ↦ by simp [quotientFactorLift_inl])
      (RingHom.ext fun c ↦ by simp [quotientFactorLift_inr])
  rw [heq]; rfl

/-- Action of `(quotientClosureAlgEquiv A K_B K_C).symm` on the left coprojection `inl (mk b)`. -/
@[simp, grind =] theorem quotientClosureAlgEquiv_symm_inl_mk (b : B) :
    (quotientClosureAlgEquiv A K_B K_C).symm
      (inl A (B ⧸ K_B) (C ⧸ K_C) (Ideal.Quotient.mk K_B b)) =
      Ideal.Quotient.mk (qideal A B C K_B K_C).closure (inl A B C b) :=
  quotientClosureBackward_inl_mk K_B K_C b

/-- Action of `(quotientClosureAlgEquiv A K_B K_C).symm` on the right coprojection `inr (mk c)`. -/
@[simp, grind =] theorem quotientClosureAlgEquiv_symm_inr_mk (c : C) :
    (quotientClosureAlgEquiv A K_B K_C).symm
      (inr A (B ⧸ K_B) (C ⧸ K_C) (Ideal.Quotient.mk K_C c)) =
      Ideal.Quotient.mk (qideal A B C K_B K_C).closure (inr A B C c) :=
  quotientClosureBackward_inr_mk K_B K_C c

/-- The quotient presentation `quotientClosureAlgEquiv A K_B K_C` is a homeomorphism. -/
theorem isHomeomorph_quotientClosureAlgEquiv : IsHomeomorph (quotientClosureAlgEquiv A K_B K_C) :=
  have _ : IsAdicRing _ := isAdicRing_quotientClosure (qideal A B C K_B K_C)
  (quotientClosureAlgEquiv A K_B K_C).toEquiv.isHomeomorph_iff.mpr
    ⟨(QuotientRing.isOpenQuotientMap_mk _).isQuotientMap.continuous_iff.mpr
      (continuous_lift _ _ _ _), continuous_liftAdic _ _ _ _⟩

/-- The functorial homomorphism `B ⊗̂_A C → (B ⧸ K_B) ⊗̂_A (C ⧸ K_C)` is surjective. -/
theorem surjective_mapRingHom_quotient : Function.Surjective (qmapHom A K_B K_C) := fun z ↦ by
  obtain ⟨q, rfl⟩ := (quotientClosureAlgEquiv A K_B K_C).surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x, (quotientClosureAlgEquiv_mk K_B K_C x).symm⟩

/-- The kernel of `B ⊗̂_A C → (B ⧸ K_B) ⊗̂_A (C ⧸ K_C)` equals `K.closure`. -/
theorem ker_mapRingHom_quotient :
    RingHom.ker (qmapHom A K_B K_C) = (qideal A B C K_B K_C).closure := by
  ext x
  rw [RingHom.mem_ker, ← quotientClosureAlgEquiv_mk K_B K_C x,
    map_eq_zero_iff _ (quotientClosureAlgEquiv A K_B K_C).injective, Ideal.Quotient.eq_zero_iff_mem]

end ClosedQuotients

section NoetherianQuotients

variable {A B C} [IsNoetherianRing (ctensor A B C)]

variable (A) in
/-- When `CompletedTensorProduct A B C` is Noetherian, `K.closure = K`. -/
theorem closure_factorQuotientIdeal_eq_of_isNoetherianRing (K_B : Ideal B) (K_C : Ideal C) :
    (factorQuotientIdeal A B C K_B K_C).closure = factorQuotientIdeal A B C K_B K_C :=
  have _ : IsAdicRing (ctensor A B C ⧸ factorQuotientIdeal A B C K_B K_C) :=
    TauCeti.IsAdicRing.quotient _
  Ideal.closure_eq_of_isClosed _ ((Ideal.Quotient.t1Space_iff _).mp inferInstance)

section NoethEquiv

variable (K_B : Ideal B) (K_C : Ideal C) [IsAdicRing (B ⧸ K_B)] [IsAdicRing (C ⧸ K_C)]

variable (A) in
/-- Quotient presentation `(B ⊗̂_A C) ⧸ K ≃ₐ[A] (B ⧸ K_B) ⊗̂_A (C ⧸ K_C)` when `B ⊗̂_A C` is
Noetherian and `B ⧸ K_B`, `C ⧸ K_C` are complete adic rings (e.g. when `K_B`, `K_C` are closed). -/
noncomputable def quotientAlgEquiv :
    (ctensor A B C ⧸ qideal A B C K_B K_C) ≃ₐ[A] ctensor A (B ⧸ K_B) (C ⧸ K_C) :=
  (Ideal.quotientEquivAlgOfEq A (closure_factorQuotientIdeal_eq_of_isNoetherianRing A
    K_B K_C).symm).trans (quotientClosureAlgEquiv A K_B K_C)

variable (A) in
/-- `quotientAlgEquiv A K_B K_C` sends `Ideal.Quotient.mk _ x` to the functorial image of `x` in
`(B ⧸ K_B) ⊗̂_A (C ⧸ K_C)`. -/
@[simp, grind =] theorem quotientAlgEquiv_mk (x : ctensor A B C) :
    quotientAlgEquiv A K_B K_C (Ideal.Quotient.mk (qideal A B C K_B K_C) x) =
      (qmapHom A K_B K_C) x := quotientClosureAlgEquiv_mk K_B K_C x

variable (A) in
/-- When `B ⊗̂_A C` is Noetherian, `quotientAlgEquiv A K_B K_C` is a homeomorphism. -/
theorem isHomeomorph_quotientAlgEquiv : IsHomeomorph (quotientAlgEquiv A K_B K_C) :=
  (isHomeomorph_quotientClosureAlgEquiv (A := A) K_B K_C).comp
    ((Ideal.quotientEquivAlgOfEq A
      (closure_factorQuotientIdeal_eq_of_isNoetherianRing A K_B K_C).symm
      ).toEquiv.isHomeomorph_iff.mpr
      ⟨continuous_coinduced_dom.mpr continuous_quotient_mk',
        continuous_coinduced_dom.mpr continuous_quotient_mk'⟩)

end NoethEquiv

end NoetherianQuotients

end Quotients

/-! ### Part 2(b): Completed localization commutes with completed tensor products -/

section CompletedAway

/-- Base `R`-algebra structure on `CompletedAway S f` for any complete adic `R`-algebra `S`. -/
@[instance_reducible] noncomputable def completedAwayBaseAlgebra {R S : Type*} [CommRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsAdicRing S] [Algebra R S] (f : S) :
    Algebra R (caway S f) := ((algebraMap S (caway S f)).comp (algebraMap R S)).toAlgebra

/-- Unfolding equation for `completedAwayBaseAlgebra`. -/
theorem completedAwayBaseAlgebra_def {R S : Type*} [CommRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsAdicRing S] [Algebra R S] (f : S) :
    completedAwayBaseAlgebra (R := R) f =
      ((algebraMap S (caway S f)).comp (algebraMap R S)).toAlgebra := by rfl

/-- Scalar tower `R → S → CompletedAway S f` induced by `completedAwayBaseAlgebra`. -/
theorem isScalarTower_completedAwayBaseAlgebra {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [IsAdicRing S] [Algebra R S] (f : S) :
    let _ := completedAwayBaseAlgebra (R := R) f; IsScalarTower R S (caway S f) :=
  let _ := completedAwayBaseAlgebra (R := R) f; IsScalarTower.of_algebraMap_eq' rfl

attribute [local instance 90] completedAwayBaseAlgebra isScalarTower_completedAwayBaseAlgebra

private theorem isUnit_inlToAway_self {A B C : Type*} [CommRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
    (f : B) (g : C) : IsUnit (((algebraMap (ctensor A B C)
      (caway (ctensor A B C) (inl A B C f * inr A B C g))).comp (inl A B C).toRingHom) f) :=
  isUnit_of_mul_isUnit_left (y := algebraMap _ _ (inr A B C g)) <| by
    change IsUnit (algebraMap _ _ (inl A B C f) * algebraMap _ _ (inr A B C g))
    rw [← map_mul]; exact CompletedAway.isUnit_algebraMap_self _ _

private theorem isUnit_inrToAway_self {A B C : Type*} [CommRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
    (f : B) (g : C) : IsUnit (((algebraMap (ctensor A B C)
      (caway (ctensor A B C) (inl A B C f * inr A B C g))).comp (inr A B C).toRingHom) g) :=
  isUnit_of_mul_isUnit_right (x := algebraMap _ _ (inl A B C f)) <| by
    change IsUnit (algebraMap _ _ (inl A B C f) * algebraMap _ _ (inr A B C g))
    rw [← map_mul]; exact CompletedAway.isUnit_algebraMap_self _ _

variable (A B C : Type*) [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
  (f : B) (g : C) [Algebra A (caway B f)] [IsScalarTower A B (caway B f)]
  [Algebra A (caway C g)] [IsScalarTower A C (caway C g)]

private noncomputable def completedAwayInvBase :
    ctensor A B C →ₐ[A] ctensor A (caway B f) (caway C g) :=
  lift ((inl A (caway B f) (caway C g)).comp (IsScalarTower.toAlgHom A B (caway B f)))
    ((inr A (caway B f) (caway C g)).comp (IsScalarTower.toAlgHom A C (caway C g)))
    ((continuous_inl _ _ _).comp (CompletedAway.continuous_algebraMap B f))
    ((continuous_inr _ _ _).comp (CompletedAway.continuous_algebraMap C g))

private theorem completedAwayInvBase_inl (b : B) : completedAwayInvBase A B C f g (inl A B C b) =
    inl A (caway B f) (caway C g) (algebraMap B (caway B f) b) := lift_inl _ _ _ _ b

private theorem completedAwayInvBase_inr (c : C) : completedAwayInvBase A B C f g (inr A B C c) =
    inr A (caway B f) (caway C g) (algebraMap C (caway C g) c) := lift_inr _ _ _ _ c

private theorem isUnit_completedAwayInvBase_prod :
    IsUnit ((completedAwayInvBase A B C f g).toRingHom (inl A B C f * inr A B C g)) := by
  change IsUnit (completedAwayInvBase A B C f g (inl A B C f * inr A B C g))
  rw [map_mul, completedAwayInvBase_inl, completedAwayInvBase_inr]
  exact ((CompletedAway.isUnit_algebraMap_self B f).map _).mul
    ((CompletedAway.isUnit_algebraMap_self C g).map _)

variable [Algebra A (caway (ctensor A B C) (inl A B C f * inr A B C g))]
  [IsScalarTower A (ctensor A B C) (caway (ctensor A B C) (inl A B C f * inr A B C g))]

omit [Algebra A (caway C g)] [IsScalarTower A C (caway C g)] in
private noncomputable def toCompletedAwayLeft :
    caway B f →ₐ[A] caway (ctensor A B C) (inl A B C f * inr A B C g) where
  toRingHom := CompletedAway.lift ((algebraMap _ _).comp (inl A B C).toRingHom)
    ((CompletedAway.continuous_algebraMap _ _).comp (continuous_inl A B C))
    (isUnit_inlToAway_self (A := A) f g)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A B (caway B f)]
    refine (CompletedAway.lift_algebraMap _ _ (isUnit_inlToAway_self (A := A) f g) _).trans ?_
    change algebraMap (ctensor A B C) _ (inl A B C (algebraMap A B a)) = _
    rw [(inl A B C).commutes a, ← IsScalarTower.algebraMap_apply A (ctensor A B C) _]

omit [Algebra A (caway C g)] [IsScalarTower A C (caway C g)] in
private theorem toCompletedAwayLeft_algebraMap (b : B) :
    toCompletedAwayLeft A B C f g (algebraMap B (caway B f) b) =
      algebraMap (ctensor A B C) _ (inl A B C b) :=
  CompletedAway.lift_algebraMap _ _ (isUnit_inlToAway_self (A := A) f g) b

omit [Algebra A (caway B f)] [IsScalarTower A B (caway B f)] in
private noncomputable def toCompletedAwayRight :
    caway C g →ₐ[A] caway (ctensor A B C) (inl A B C f * inr A B C g) where
  toRingHom := CompletedAway.lift ((algebraMap _ _).comp (inr A B C).toRingHom)
    ((CompletedAway.continuous_algebraMap _ _).comp (continuous_inr A B C))
    (isUnit_inrToAway_self (A := A) f g)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A C (caway C g)]
    refine (CompletedAway.lift_algebraMap _ _ (isUnit_inrToAway_self (A := A) f g) _).trans ?_
    change algebraMap (ctensor A B C) _ (inr A B C (algebraMap A C a)) = _
    rw [(inr A B C).commutes a, ← IsScalarTower.algebraMap_apply A (ctensor A B C) _]

omit [Algebra A (caway B f)] [IsScalarTower A B (caway B f)] in
private theorem toCompletedAwayRight_algebraMap (c : C) :
    toCompletedAwayRight A B C f g (algebraMap C (caway C g) c) =
      algebraMap (ctensor A B C) _ (inr A B C c) :=
  CompletedAway.lift_algebraMap _ _ (isUnit_inrToAway_self (A := A) f g) c

private noncomputable def completedAwayHom :
    ctensor A (caway B f) (caway C g) →ₐ[A] caway (ctensor A B C) (inl A B C f * inr A B C g) :=
  lift (toCompletedAwayLeft A B C f g) (toCompletedAwayRight A B C f g)
    (CompletedAway.continuous_lift _ _ (isUnit_inlToAway_self (A := A) f g))
    (CompletedAway.continuous_lift _ _ (isUnit_inrToAway_self (A := A) f g))

private theorem completedAwayHom_inl (x : caway B f) :
    completedAwayHom A B C f g (inl A (caway B f) (caway C g) x) =
      toCompletedAwayLeft A B C f g x := lift_inl _ _ _ _ x

private theorem completedAwayHom_inr (y : caway C g) :
    completedAwayHom A B C f g (inr A (caway B f) (caway C g) y) =
      toCompletedAwayRight A B C f g y := lift_inr _ _ _ _ y

private noncomputable def completedAwayInv :
    caway (ctensor A B C) (inl A B C f * inr A B C g) →ₐ[A] ctensor A (caway B f) (caway C g) where
  toRingHom := CompletedAway.lift (completedAwayInvBase A B C f g).toRingHom
    (continuous_lift _ _ _ _) (isUnit_completedAwayInvBase_prod A B C f g)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A (ctensor A B C) _]
    exact (CompletedAway.lift_algebraMap (completedAwayInvBase A B C f g).toRingHom
      (continuous_lift _ _ _ _) (isUnit_completedAwayInvBase_prod A B C f g) _).trans
      ((completedAwayInvBase A B C f g).commutes a)

private theorem continuous_completedAwayInv : Continuous (completedAwayInv A B C f g) :=
  CompletedAway.continuous_lift (completedAwayInvBase A B C f g).toRingHom
    (continuous_lift _ _ _ _) (isUnit_completedAwayInvBase_prod A B C f g)

private theorem completedAwayInv_algebraMap (x : ctensor A B C) :
    completedAwayInv A B C f g (algebraMap (ctensor A B C) _ x) =
      completedAwayInvBase A B C f g x :=
  CompletedAway.lift_algebraMap (completedAwayInvBase A B C f g).toRingHom
    (continuous_lift _ _ _ _) (isUnit_completedAwayInvBase_prod A B C f g) x

private theorem completedAwayHom_comp_completedAwayInv :
    (completedAwayHom A B C f g).comp (completedAwayInv A B C f g) = AlgHom.id A _ := by
  have hc : Continuous ((completedAwayHom A B C f g).comp (completedAwayInv A B C f g)) :=
    (continuous_lift _ _ _ _).comp (continuous_completedAwayInv A B C f g)
  apply AlgHom.toRingHom_injective
  refine CompletedAway.ringHom_ext _ _ hc continuous_id ?_
  exact ringHom_ext (hc.comp (CompletedAway.continuous_algebraMap _ _))
    (CompletedAway.continuous_algebraMap _ _)
    (RingHom.ext fun b ↦ by
      simp [completedAwayInv_algebraMap, completedAwayInvBase_inl, completedAwayHom_inl,
        toCompletedAwayLeft_algebraMap])
    (RingHom.ext fun c ↦ by
      simp [completedAwayInv_algebraMap, completedAwayInvBase_inr, completedAwayHom_inr,
        toCompletedAwayRight_algebraMap])

private theorem completedAwayInv_comp_completedAwayHom :
    (completedAwayInv A B C f g).comp (completedAwayHom A B C f g) = AlgHom.id A _ := by
  have hc : Continuous ((completedAwayInv A B C f g).comp (completedAwayHom A B C f g)) :=
    (continuous_completedAwayInv A B C f g).comp (continuous_lift _ _ _ _)
  refine algHom_ext hc continuous_id ?_ ?_ <;> apply AlgHom.toRingHom_injective
  · refine CompletedAway.ringHom_ext _ _ (hc.comp (continuous_inl _ _ _)) (continuous_inl _ _ _)
      (RingHom.ext fun b ↦ by simp [completedAwayHom_inl, toCompletedAwayLeft_algebraMap,
        completedAwayInv_algebraMap, completedAwayInvBase_inl])
  · refine CompletedAway.ringHom_ext _ _ (hc.comp (continuous_inr _ _ _)) (continuous_inr _ _ _)
      (RingHom.ext fun c ↦ by simp [completedAwayHom_inr, toCompletedAwayRight_algebraMap,
        completedAwayInv_algebraMap, completedAwayInvBase_inr])

/-- Completed localization commutes with completed tensor products:
`B_{f} ⊗̂_A C_{g} ≃ₐ[A] (B ⊗̂_A C)_{inl f * inr g}`. -/
noncomputable def completedAwayAlgEquiv :
    ctensor A (caway B f) (caway C g) ≃ₐ[A] caway (ctensor A B C) (inl A B C f * inr A B C g) :=
  AlgEquiv.ofAlgHom (completedAwayHom A B C f g) (completedAwayInv A B C f g)
    (completedAwayHom_comp_completedAwayInv A B C f g)
    (completedAwayInv_comp_completedAwayHom A B C f g)

/-- Action of `completedAwayAlgEquiv A B C f g` on the left localized coprojection
`inl (algebraMap B (CompletedAway B f) b)`. -/
@[simp, grind =] theorem completedAwayAlgEquiv_inl_algebraMap (b : B) :
    completedAwayAlgEquiv A B C f g (inl A (caway B f) (caway C g) (algebraMap B (caway B f) b)) =
      algebraMap (ctensor A B C) _ (inl A B C b) := by
  change completedAwayHom A B C f g _ = _; rw [completedAwayHom_inl, toCompletedAwayLeft_algebraMap]

/-- Action of `completedAwayAlgEquiv A B C f g` on the right localized coprojection
`inr (algebraMap C (CompletedAway C g) c)`. -/
@[simp, grind =] theorem completedAwayAlgEquiv_inr_algebraMap (c : C) :
    completedAwayAlgEquiv A B C f g (inr A (caway B f) (caway C g) (algebraMap C (caway C g) c)) =
      algebraMap (ctensor A B C) _ (inr A B C c) := by
  change completedAwayHom A B C f g _ = _
  rw [completedAwayHom_inr, toCompletedAwayRight_algebraMap]

/-- Action of `completedAwayAlgEquiv A B C f g` on pure tensors `ι_f(b) ⊗ ι_g(c)`. -/
theorem completedAwayAlgEquiv_tmul (b : B) (c : C) :
    completedAwayAlgEquiv A B C f g (algebraMap (caway B f ⊗[A] caway C g) _
      (algebraMap B (caway B f) b ⊗ₜ[A] algebraMap C (caway C g) c)) =
      algebraMap (ctensor A B C) _ (algebraMap (B ⊗[A] C) (ctensor A B C) (b ⊗ₜ[A] c)) := by
  rw [algebraMap_tmul, algebraMap_tmul, map_mul, map_mul,
    completedAwayAlgEquiv_inl_algebraMap, completedAwayAlgEquiv_inr_algebraMap]

/-- Action of `(completedAwayAlgEquiv A B C f g).symm` on the image of `x : B ⊗̂_A C`. -/
@[simp, grind =] theorem completedAwayAlgEquiv_symm_algebraMap (x : ctensor A B C) :
    (completedAwayAlgEquiv A B C f g).symm
      (algebraMap (ctensor A B C) (caway (ctensor A B C) (inl A B C f * inr A B C g)) x) =
      lift ((inl A (caway B f) (caway C g)).comp (IsScalarTower.toAlgHom A B (caway B f)))
        ((inr A (caway B f) (caway C g)).comp (IsScalarTower.toAlgHom A C (caway C g)))
        ((continuous_inl _ _ _).comp (CompletedAway.continuous_algebraMap B f))
        ((continuous_inr _ _ _).comp (CompletedAway.continuous_algebraMap C g)) x :=
  completedAwayInv_algebraMap A B C f g x

/-- The completed-localization tensor equivalence `completedAwayAlgEquiv A B C f g` is a
homeomorphism. -/
theorem isHomeomorph_completedAwayAlgEquiv : IsHomeomorph (completedAwayAlgEquiv A B C f g) :=
  (completedAwayAlgEquiv A B C f g).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_lift _ _ _ _, continuous_completedAwayInv A B C f g⟩

end CompletedAway

/-! ### Part 2(c): Comparison with Huber's completed tensor product -/

section HuberComparison

/-- The `(B ⊗[A] C)`-algebra structure on `Huber.CompletedTensor A B C`. -/
@[instance_reducible] noncomputable def huberTensorAlgebra
    (A B C : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [Algebra A C]
    [Huber.IsAdicHom (algebraMap A B)] [Huber.IsAdicHom (algebraMap A C)] :
    Algebra (B ⊗[A] C) (Huber.CompletedTensor A B C) :=
  (Huber.CompletedTensor.toCompletion A B C).toAlgebra

/-- Unfolding equation for `huberTensorAlgebra A B C`. -/
theorem huberTensorAlgebra_def
    (A B C : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [Algebra A C]
    [Huber.IsAdicHom (algebraMap A B)] [Huber.IsAdicHom (algebraMap A C)] :
    huberTensorAlgebra A B C = (Huber.CompletedTensor.toCompletion A B C).toAlgebra := by rfl

section HuberTensorAlgebraApply

attribute [local instance] huberTensorAlgebra

/-- The `(B ⊗[A] C)`-algebra map of `huberTensorAlgebra A B C` agrees with `toCompletion`. -/
@[scoped simp] theorem huberTensorAlgebra_algebraMap_apply
    (A B C : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [Algebra A C]
    [Huber.IsAdicHom (algebraMap A B)] [Huber.IsAdicHom (algebraMap A C)] (x : B ⊗[A] C) :
    algebraMap (B ⊗[A] C) (Huber.CompletedTensor A B C) x =
      Huber.CompletedTensor.toCompletion A B C x := by rfl

end HuberTensorAlgebraApply

variable (A B C : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
  [Huber.IsAdicHom (algebraMap A B)] [Huber.IsAdicHom (algebraMap A C)]

/-- Canonical ring isomorphism `Huber.CompletedTensor A B C ≃+* CompletedTensorProduct A B C`. -/
noncomputable def huberCompletedTensorRingEquiv : Huber.CompletedTensor A B C ≃+* ctensor A B C :=
  (Huber.CompletedTensor.equivAdicCompletion A (IsAdicRing.ideal_spec B).2.1
    (IsAdicRing.ideal_spec B).1 (IsAdicRing.ideal_spec C).2.1 (IsAdicRing.ideal_spec C).1).trans
    (tensorIdeal_def A B C ▸ (adicCompletionEquiv A B C).symm).toRingEquiv

/-- Unfolding equation for `huberCompletedTensorRingEquiv A B C`. -/
theorem huberCompletedTensorRingEquiv_def : huberCompletedTensorRingEquiv A B C =
    (Huber.CompletedTensor.equivAdicCompletion A (IsAdicRing.ideal_spec B).2.1
      (IsAdicRing.ideal_spec B).1 (IsAdicRing.ideal_spec C).2.1 (IsAdicRing.ideal_spec C).1).trans
      (tensorIdeal_def A B C ▸ (adicCompletionEquiv A B C).symm).toRingEquiv := by rfl

/-- `huberCompletedTensorRingEquiv A B C` intertwines `toCompletion` with
`algebraMap (B ⊗[A] C) (CompletedTensorProduct A B C)`. -/
@[simp, grind =] theorem huberCompletedTensorRingEquiv_toCompletion (x : B ⊗[A] C) :
    huberCompletedTensorRingEquiv A B C (Huber.CompletedTensor.toCompletion A B C x) =
      algebraMap (B ⊗[A] C) (ctensor A B C) x := by
  change (tensorIdeal_def A B C ▸ (adicCompletionEquiv A B C).symm)
    (Huber.CompletedTensor.equivAdicCompletion A _ _ _ _ _) = _
  rw [Huber.CompletedTensor.equivAdicCompletion_toCompletion]
  exact (tensorIdeal_def A B C ▸ (adicCompletionEquiv A B C).symm).commutes x

/-- `huberCompletedTensorRingEquiv A B C` maps `Huber.CompletedTensor.inl` to `inl`. -/
@[simp, grind =] theorem huberCompletedTensorRingEquiv_inl (b : B) :
    huberCompletedTensorRingEquiv A B C (Huber.CompletedTensor.inl A B C b) = inl A B C b := by
  have hb : Huber.CompletedTensor.inl A B C b =
      Huber.CompletedTensor.toCompletion A B C (b ⊗ₜ[A] 1) := by simp
  rw [hb, huberCompletedTensorRingEquiv_toCompletion, ← inl_apply]

/-- `huberCompletedTensorRingEquiv A B C` maps `Huber.CompletedTensor.inr` to `inr`. -/
@[simp, grind =] theorem huberCompletedTensorRingEquiv_inr (c : C) :
    huberCompletedTensorRingEquiv A B C (Huber.CompletedTensor.inr A B C c) = inr A B C c := by
  have hc : Huber.CompletedTensor.inr A B C c =
      Huber.CompletedTensor.toCompletion A B C (1 ⊗ₜ[A] c) := by simp
  rw [hc, huberCompletedTensorRingEquiv_toCompletion, ← inr_apply]

/-- Canonical `A`-algebra isomorphism `Huber.CompletedTensor A B C ≃ₐ[A] B ⊗̂_A C`. -/
noncomputable def huberCompletedTensorAlgEquiv : Huber.CompletedTensor A B C ≃ₐ[A] ctensor A B C :=
  AlgEquiv.ofRingEquiv (f := huberCompletedTensorRingEquiv A B C) fun a ↦ by
    rw [← Huber.CompletedTensor.inl_algebraMap, huberCompletedTensorRingEquiv_inl, AlgHom.commutes]

/-- Unfolding equation for `(huberCompletedTensorAlgEquiv A B C).toRingEquiv`. -/
theorem huberCompletedTensorAlgEquiv_def :
    (huberCompletedTensorAlgEquiv A B C).toRingEquiv = huberCompletedTensorRingEquiv A B C := by
  ext; rfl

/-- `huberCompletedTensorAlgEquiv A B C` intertwines `toCompletion` with
`algebraMap (B ⊗[A] C) (CompletedTensorProduct A B C)`. -/
@[simp, grind =] theorem huberCompletedTensorAlgEquiv_toCompletion (x : B ⊗[A] C) :
    huberCompletedTensorAlgEquiv A B C (Huber.CompletedTensor.toCompletion A B C x) =
      algebraMap (B ⊗[A] C) (ctensor A B C) x := huberCompletedTensorRingEquiv_toCompletion A B C x

/-- `huberCompletedTensorAlgEquiv A B C` maps `Huber.CompletedTensor.inl` to `inl`. -/
@[simp, grind =] theorem huberCompletedTensorAlgEquiv_inl (b : B) :
    huberCompletedTensorAlgEquiv A B C (Huber.CompletedTensor.inl A B C b) = inl A B C b :=
  huberCompletedTensorRingEquiv_inl A B C b

/-- `huberCompletedTensorAlgEquiv A B C` maps `Huber.CompletedTensor.inr` to `inr`. -/
@[simp, grind =] theorem huberCompletedTensorAlgEquiv_inr (c : C) :
    huberCompletedTensorAlgEquiv A B C (Huber.CompletedTensor.inr A B C c) = inr A B C c :=
  huberCompletedTensorRingEquiv_inr A B C c

/-- `(huberCompletedTensorAlgEquiv A B C).symm` sends `algebraMap (B ⊗[A] C) _ x` to
`Huber.CompletedTensor.toCompletion A B C x`. -/
@[simp, grind =] theorem huberCompletedTensorAlgEquiv_symm_algebraMap (x : B ⊗[A] C) :
    (huberCompletedTensorAlgEquiv A B C).symm (algebraMap (B ⊗[A] C) (ctensor A B C) x) =
      Huber.CompletedTensor.toCompletion A B C x := by
  apply (huberCompletedTensorAlgEquiv A B C).injective; simp

/-- `(huberCompletedTensorAlgEquiv A B C).symm` maps `inl` to `Huber.CompletedTensor.inl`. -/
@[simp, grind =] theorem huberCompletedTensorAlgEquiv_symm_inl (b : B) :
    (huberCompletedTensorAlgEquiv A B C).symm (inl A B C b) =
      Huber.CompletedTensor.inl A B C b := by
  apply (huberCompletedTensorAlgEquiv A B C).injective; simp

/-- `(huberCompletedTensorAlgEquiv A B C).symm` maps `inr` to `Huber.CompletedTensor.inr`. -/
@[simp, grind =] theorem huberCompletedTensorAlgEquiv_symm_inr (c : C) :
    (huberCompletedTensorAlgEquiv A B C).symm (inr A B C c) =
      Huber.CompletedTensor.inr A B C c := by
  apply (huberCompletedTensorAlgEquiv A B C).injective; simp

/-- The Huber comparison `huberCompletedTensorAlgEquiv A B C` is a homeomorphism. -/
theorem isHomeomorph_huberCompletedTensorAlgEquiv :
    IsHomeomorph (huberCompletedTensorAlgEquiv A B C) := by
  have h1 : IsAdic ((tensorIdeal A B C).map (Huber.CompletedTensor.toCompletion A B C)) :=
    (tensorIdeal_def A B C).symm ▸ Huber.CompletedTensor.isAdic_map_toCompletion A
      (IsAdicRing.ideal_spec B).2.1 (IsAdicRing.ideal_spec B).1
      (IsAdicRing.ideal_spec C).2.1 (IsAdicRing.ideal_spec C).1
  have hmap : ((tensorIdeal A B C).map (Huber.CompletedTensor.toCompletion A B C)).map
      (huberCompletedTensorRingEquiv A B C : Huber.CompletedTensor A B C →+* ctensor A B C) =
      (tensorIdeal A B C).map (algebraMap (B ⊗[A] C) (ctensor A B C)) := by
    rw [Ideal.map_map]
    exact congrArg ((tensorIdeal A B C).map ·)
      (RingHom.ext (huberCompletedTensorRingEquiv_toCompletion A B C))
  exact (huberCompletedTensorRingEquiv A B C).toEquiv.isHomeomorph_iff.mpr
    ⟨h1.continuous_of_map_le_radical (TauCeti.AdicRing.CompletedTensorProduct.isAdic A B C)
      ((tensorIdeal_fg A B C).map _) (by rw [hmap]; exact Ideal.le_radical),
     (TauCeti.AdicRing.CompletedTensorProduct.isAdic A B C).continuous_of_map_le_radical h1
      ((tensorIdeal_fg A B C).map _)
      (by rw [← hmap, Ideal.map_of_equiv (huberCompletedTensorRingEquiv A B C)]
          exact Ideal.le_radical)⟩

section TensorAlgebra

attribute [local instance] huberTensorAlgebra

/-- `(B ⊗[A] C)`-algebra isomorphism `Huber.CompletedTensor A B C ≃ₐ[B ⊗[A] C] B ⊗̂_A C`. -/
noncomputable def huberCompletedTensorBaseAlgEquiv :
    Huber.CompletedTensor A B C ≃ₐ[B ⊗[A] C] ctensor A B C :=
  AlgEquiv.ofRingEquiv (f := huberCompletedTensorRingEquiv A B C)
    (huberCompletedTensorRingEquiv_toCompletion A B C)

/-- Unfolding equation for `(huberCompletedTensorBaseAlgEquiv A B C).toRingEquiv`. -/
theorem huberCompletedTensorBaseAlgEquiv_def :
    (huberCompletedTensorBaseAlgEquiv A B C).toRingEquiv = huberCompletedTensorRingEquiv A B C := by
  ext; rfl

/-- The `(B ⊗[A] C)`-algebra Huber comparison `huberCompletedTensorBaseAlgEquiv A B C` is a
homeomorphism. -/
theorem isHomeomorph_huberCompletedTensorBaseAlgEquiv :
    IsHomeomorph (huberCompletedTensorBaseAlgEquiv A B C) :=
  isHomeomorph_huberCompletedTensorAlgEquiv A B C

end TensorAlgebra

end HuberComparison

/-! ### Nontrivial and contrasting `2`-adic examples -/

section Examples

/-- For every prime `p`, `ℤ_[p]` is a complete adic ring of finite ideal type. -/
theorem padicIntIsAdicRing (p : ℕ) [Fact p.Prime] : IsAdicRing ℤ_[p] :=
  ⟨IsLocalRing.maximalIdeal ℤ_[p],
    by rw [_root_.PadicInt.maximalIdeal_eq_span_p]; exact Submodule.fg_span_singleton _,
    Huber.PadicInt.isAdic_maximalIdeal, inferInstance⟩

attribute [local instance] padicIntIsAdicRing

/-- Active `[Nontrivial]` example on `2`-adic integers: `ℤ_[2] ⊗̂_ℤ ℤ_[2]` is a nontrivial complete
adic ring that is not Tate, and `rightUnitor` is a homeomorphism on `ℤ_[2] ⊗̂_{ℤ_[2]} ℤ_[2]`. -/
theorem nontrivial_completedTensorProduct_padicInt_two :
    Nontrivial (ctensor ℤ ℤ_[2] ℤ_[2]) ∧
      IsAdicRing (ctensor ℤ ℤ_[2] ℤ_[2]) ∧ ¬ Huber.IsTateRing (ctensor ℤ ℤ_[2] ℤ_[2]) ∧
      IsHomeomorph (rightUnitor ℤ_[2] ℤ_[2] continuous_id) := by
  have hnt : Nontrivial (ctensor ℤ ℤ_[2] ℤ_[2]) := RingHom.domain_nontrivial
    (lift (AlgHom.id ℤ ℤ_[2]) (AlgHom.id ℤ ℤ_[2]) continuous_id continuous_id).toRingHom
  exact ⟨hnt, inferInstance, IsAdicRing.not_isTateRing,
    isHomeomorph_rightUnitor ℤ_[2] ℤ_[2] continuous_id⟩

/-- Active `[Nontrivial]` example for restricted power series over `ℤ_[2]` exercising
`huberCompletedTensorAlgEquiv`. -/
theorem nontrivial_completedTensorProduct_restricted_two :
    ∃ (_ : IsAdicRing ℤ_[2]) (_ : Huber.IsAdicHom (algebraMap ℤ_[2] ℤ_[2]))
      (_ : Huber.IsAdicHom (algebraMap ℤ_[2] (Huber.restrictedMvPowerSeriesCompletion 1 ℤ_[2]))),
      Nontrivial (ctensor ℤ_[2] (Huber.restrictedMvPowerSeriesCompletion 1 ℤ_[2]) ℤ_[2]) ∧
      IsHomeomorph (huberCompletedTensorAlgEquiv ℤ_[2]
        (Huber.restrictedMvPowerSeriesCompletion 1 ℤ_[2]) ℤ_[2]) := by
  have hadic_id : Huber.IsAdicHom (algebraMap ℤ_[2] ℤ_[2]) := Huber.IsAdicHom.id
  have hadic_res :
      Huber.IsAdicHom (algebraMap ℤ_[2] (Huber.restrictedMvPowerSeriesCompletion 1 ℤ_[2])) :=
    Huber.isAdicHom_algebraMap_completion_weightedRestrictedSubring
  have _ : Nontrivial (Huber.restrictedMvPowerSeriesCompletion 1 ℤ_[2]) :=
    RingHom.domain_nontrivial (Huber.weightedEvalHomCompletion Huber.isWeightFamily_one_weight
      continuous_id.continuousAt (Huber.isWeightBounded_of_isLinearTopology (RingHom.id ℤ_[2])
        (fun _ : Fin 1 ↦ ({1} : Set ℤ_[2])) fun _ ↦ (0 : ℤ_[2])))
  exact ⟨inferInstance, hadic_id, hadic_res,
    RingHom.domain_nontrivial (restrictedEquiv 1 ℤ_[2] ℤ_[2]).toRingHom,
    isHomeomorph_huberCompletedTensorAlgEquiv ℤ_[2] _ ℤ_[2]⟩

/-- Contrasting example for `completedAwayAlgEquiv` over `ℤ_[2]`: localizing away from `1`
preserves nontriviality, whereas localizing away from `2 ∈ ℤ_[2]` collapses to `Subsingleton`. -/
theorem subsingleton_completedTensorProduct_away_two :
    ∃ (_ : IsAdicRing ℤ_[2]) (_ : Algebra ℤ_[2] (caway ℤ_[2] (1 : ℤ_[2])))
      (_ : IsScalarTower ℤ_[2] ℤ_[2] (caway ℤ_[2] (1 : ℤ_[2])))
      (_ : Algebra ℤ_[2] (caway ℤ_[2] (2 : ℤ_[2]))),
      Nontrivial (ctensor ℤ_[2] (caway ℤ_[2] (1 : ℤ_[2])) (caway ℤ_[2] (1 : ℤ_[2]))) ∧
      Subsingleton (ctensor ℤ_[2] (caway ℤ_[2] (2 : ℤ_[2])) (caway ℤ_[2] (1 : ℤ_[2]))) := by
  let _ : IsScalarTower ℤ_[2] ℤ_[2] (caway ℤ_[2] (1 : ℤ_[2])) :=
    IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · -- Step 1: localizing away from `1` preserves nontriviality via `completedAwayAlgEquiv`.
    have h1 : inl ℤ_[2] ℤ_[2] ℤ_[2] 1 * inr ℤ_[2] ℤ_[2] ℤ_[2] 1 = 1 := by simp
    have _ : Nontrivial (ctensor ℤ_[2] ℤ_[2] ℤ_[2]) :=
      RingHom.domain_nontrivial (rightUnitor ℤ_[2] ℤ_[2] continuous_id).toAlgHom.toRingHom
    have hnt_away : Nontrivial (caway (ctensor ℤ_[2] ℤ_[2] ℤ_[2])
        (inl ℤ_[2] ℤ_[2] ℤ_[2] 1 * inr ℤ_[2] ℤ_[2] ℤ_[2] 1)) := by
      refine not_subsingleton_iff_nontrivial.mp ?_
      rw [CompletedAway.subsingleton_iff, h1]
      exact fun hmem ↦ IsAdicRing.ideal_ne_top (A := ctensor ℤ_[2] ℤ_[2] ℤ_[2])
        (Ideal.radical_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one))
    let _ : Algebra ℤ_[2] (caway (ctensor ℤ_[2] ℤ_[2] ℤ_[2])
        (inl ℤ_[2] ℤ_[2] ℤ_[2] 1 * inr ℤ_[2] ℤ_[2] ℤ_[2] 1)) :=
      completedAwayBaseAlgebra (R := ℤ_[2]) _
    let _ : IsScalarTower ℤ_[2] (ctensor ℤ_[2] ℤ_[2] ℤ_[2])
        (caway (ctensor ℤ_[2] ℤ_[2] ℤ_[2])
          (inl ℤ_[2] ℤ_[2] ℤ_[2] 1 * inr ℤ_[2] ℤ_[2] ℤ_[2] 1)) :=
      isScalarTower_completedAwayBaseAlgebra (R := ℤ_[2]) _
    exact @RingHom.domain_nontrivial _ _ _ _
      (completedAwayAlgEquiv ℤ_[2] ℤ_[2] ℤ_[2] 1 1).toAlgHom.toRingHom hnt_away
  · -- Step 2: localizing away from `2 ∈ (p)` collapses the first factor and tensor product.
    have _ : Subsingleton (caway ℤ_[2] (2 : ℤ_[2])) := by
      rw [CompletedAway.subsingleton_iff]
      have hrad : (IsAdicRing.ideal ℤ_[2]).radical = (IsLocalRing.maximalIdeal ℤ_[2]).radical :=
        (IsAdicRing.ideal_spec ℤ_[2]).2.1.radical_eq Huber.PadicInt.isAdic_maximalIdeal
      rw [hrad, (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).isPrime.radical,
        _root_.PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span rfl
    refine subsingleton_of_zero_eq_one (Eq.symm ?_)
    rw [← map_one (inl ℤ_[2] (caway ℤ_[2] (2 : ℤ_[2])) (caway ℤ_[2] (1 : ℤ_[2]))),
      Subsingleton.elim (1 : caway ℤ_[2] (2 : ℤ_[2])) 0, map_zero]

end Examples

end PaperLib.AdicRing.CompletedTensorProduct
