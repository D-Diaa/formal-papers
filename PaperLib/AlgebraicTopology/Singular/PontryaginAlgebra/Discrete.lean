/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Singular.PontryaginAlgebra.Exterior
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Discrete Monoid Pontryagin Algebras and Separation Witnesses

Building on `PaperLib.AlgebraicTopology.Singular.PontryaginAlgebra.Exterior`, this module
identifies the graded Pontryagin homology algebra of a discrete topological monoid with its monoid
algebra and establishes separation and non-vacuity witnesses for graded commutativity and the
universal exterior-algebra homomorphism. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Discrete monoid algebras**: the vertex-class monoid homomorphism
   `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginMonoidHom`, the induced
   `k`-algebra homomorphism
   `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginAlgHom`, its bijectivity
   `PaperLib.AlgebraicTopology.Singular.bijective_discreteMonoidToPontryaginAlgHom`, and the
   resulting isomorphism
   `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv`
   (`MonoidAlgebra k Γ ≃ₐ[k] H_•(Γ; k)`).
2. **Non-vacuity and separation witnesses**:
   - non-commutativity of `H_•(S₃; ℤ)`
     (`PaperLib.AlgebraicTopology.Singular.exists_mul_ne_mul_pontryaginHomology_perm_fin_three`),
   - anticommuting degree-`1` classes with nonzero product on `T²` over `ℤ`
     (`PaperLib.AlgebraicTopology.Singular.exists_deg_one_mul_ne_zero_and_anticomm_torus_fin_two`),
   - non-surjectivity of `TopCat.pontryaginExteriorAlgHom` for any nontrivial discrete commutative
     monoid
    (`PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_of_discrete`),
     specialized to `Multiplicative ℤ`, multiplicative `ℤ`, and additive `ℤ`:
   `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_multiplicative_int`,
     `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_mul_int`, and
     `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_int`.

## Main definitions

* `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginMonoidHom`: vertex-class monoid
  homomorphism `Γ →* H_•(Γ; k)` sending `g` to `ι₀([g])`.
* `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginAlgHom`: induced unital
  `k`-algebra homomorphism `MonoidAlgebra k Γ →ₐ[k] H_•(Γ; k)`.
* `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv`: canonical unital
  `k`-algebra isomorphism `MonoidAlgebra k Γ ≃ₐ[k] H_•(Γ; k)` for discrete `Γ`.
* `PaperLib.AlgebraicTopology.Singular.intAddMonObj`: additive monoid object structure on
  `TopCat.of ℤ`.

## Main results

* `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginMonoidHom_apply`,
  `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginAlgHom_single`,
  `PaperLib.AlgebraicTopology.Singular.bijective_discreteMonoidToPontryaginAlgHom`,
  `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv_apply`,
  `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv_single`,
  `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv_symm_lof_zero`:
  evaluation and bijectivity of the discrete monoid Pontryagin algebra map.
* `PaperLib.AlgebraicTopology.Singular.exists_mul_ne_mul_pontryaginHomology_perm_fin_three`:
  non-commutativity of the graded Pontryagin ring `H_•(S₃; ℤ)`.
* `PaperLib.AlgebraicTopology.Singular.exists_deg_one_mul_ne_zero_and_anticomm_torus_fin_two`:
  existence of anticommuting degree-`1` classes on `T²` over `ℤ` with nonzero product.
* `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_of_discrete`,
  `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_multiplicative_int`,
  `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_mul_int`,
  `PaperLib.AlgebraicTopology.Singular.intAddIsCommMonObj`,
  `PaperLib.AlgebraicTopology.Singular.not_surjective_pontryaginExteriorAlgHom_int`:
  non-surjectivity of `TopCat.pontryaginExteriorAlgHom` on nontrivial discrete commutative
  monoids, including `Multiplicative ℤ`, multiplicative `(ℤ, ·, 1)`, and additive `(ℤ, +, 0)`.

## References

* A. Hatcher, *Algebraic topology* (2002), Cambridge: Cambridge University Press, Chapter 2 (§2.1)
  and Chapter 3 (§3.C), ISBN 0-521-79540-0, Zbl 1044.55001.
* S. Lang, *Algebra* (2002), 3rd ed., Springer New York, NY, Chapter II (§1),
  ISBN 978-0-387-95385-4, doi:10.1007/978-1-4613-0041-0.

## Tags

Pontryagin algebra, singular homology, discrete monoid, monoid algebra, exterior algebra
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology DirectSum
open _root_.TopCat

universe u

namespace PaperLib.AlgebraicTopology.Singular

section DiscreteHomologyZero

variable (k : Type u) [CommRing k] (Γ : Type u) [TopologicalSpace Γ] [DiscreteTopology Γ]

private noncomputable def discreteHomology₀ToMonoidAlgebra :
    ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ (ModuleCat.{u} k))).obj (TopCat.of Γ) ⟶
      ModuleCat.of k (MonoidAlgebra k Γ) :=
  TauCeti.singularHomology₀Desc (𝟙_ (ModuleCat.{u} k))
    (fun g : TopCat.of Γ ↦
      ModuleCat.ofHom
        (LinearMap.toSpanSingleton k (MonoidAlgebra k Γ) (MonoidAlgebra.single g (1 : k))))
    fun _ _ p ↦ by
      have hconst : p 0 = p 1 :=
        isPreconnected_univ.constant p.continuous.continuousOn (Set.mem_univ 0) (Set.mem_univ 1)
      cases p.source.symm.trans (hconst.trans p.target)
      rfl

private lemma discreteHomology₀ToMonoidAlgebra_section (g : Γ) :
    discreteHomology₀ToMonoidAlgebra k Γ
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (g : TopCat.of Γ) (1 : k)) =
      MonoidAlgebra.single g (1 : k) := by
  rw [discreteHomology₀ToMonoidAlgebra, ← CategoryTheory.comp_apply,
    TauCeti.singularHomology₀Section_singularHomology₀Desc]
  exact one_smul k (MonoidAlgebra.single g (1 : k))

end DiscreteHomologyZero

section DiscreteMonoid

variable (k : Type u) [CommRing k] (Γ : Type u) [Monoid Γ] [TopologicalSpace Γ]
  [DiscreteTopology Γ]

/-- Vertex-class monoid homomorphism sending `g : Γ` to `[g] ∈ H₀(Γ; k)` in `H_•(Γ; k)`. -/
noncomputable def discreteMonoidToPontryaginMonoidHom :
    Γ →* ⨁ n : ℕ, PontryaginHomology k (TopCat.of Γ) n where
  toFun g := pontryaginLof k (TopCat.of Γ) 0
    (.ofHomology
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (g : TopCat.of Γ) (1 : k)))
  map_one' := rfl
  map_mul' g h := by
    rw [pontryaginLof_mul_pontryaginLof, pontryaginMul_singularHomology₀Section]
    rfl

/-- Evaluation of `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginMonoidHom` on
`g : Γ`. -/
@[simp, grind =]
theorem discreteMonoidToPontryaginMonoidHom_apply (g : Γ) :
    discreteMonoidToPontryaginMonoidHom k Γ g =
      pontryaginLof k (TopCat.of Γ) 0
        (.ofHomology
          (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (g : TopCat.of Γ) (1 : k))) := by
  rfl

/-- Unital `k`-algebra homomorphism `k[Γ] →ₐ[k] H_•(Γ; k)` induced by vertex classes `[g]`. -/
noncomputable def discreteMonoidToPontryaginAlgHom :
    MonoidAlgebra k Γ →ₐ[k] ⨁ n : ℕ, PontryaginHomology k (TopCat.of Γ) n :=
  MonoidAlgebra.lift k (⨁ n : ℕ, PontryaginHomology k (TopCat.of Γ) n) Γ
    (discreteMonoidToPontryaginMonoidHom k Γ)

/-- Evaluation of `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginAlgHom` on
`MonoidAlgebra.single g r`. -/
@[simp, grind =]
theorem discreteMonoidToPontryaginAlgHom_single (g : Γ) (r : k) :
    discreteMonoidToPontryaginAlgHom k Γ (MonoidAlgebra.single g r) =
      pontryaginLof k (TopCat.of Γ) 0
        (r • .ofHomology
          (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (g : TopCat.of Γ) (1 : k))) := by
  rw [discreteMonoidToPontryaginAlgHom, MonoidAlgebra.lift_single,
    discreteMonoidToPontryaginMonoidHom_apply, map_smul]

private noncomputable def discretePontryaginToMonoidAlgebra :
    (⨁ n : ℕ, PontryaginHomology k (TopCat.of Γ) n) →ₗ[k] MonoidAlgebra k Γ :=
  (discreteHomology₀ToMonoidAlgebra k Γ).hom ∘ₗ
    (PontryaginHomology.linearEquiv k (TopCat.of Γ) 0).toLinearMap ∘ₗ
    DirectSum.component k ℕ (PontryaginHomology k (TopCat.of Γ)) 0

private lemma discretePontryaginToMonoidAlgebra_comp_algHom :
    (discretePontryaginToMonoidAlgebra k Γ).comp
        (discreteMonoidToPontryaginAlgHom k Γ).toLinearMap =
      LinearMap.id := by
  refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
  change discretePontryaginToMonoidAlgebra k Γ
      (discreteMonoidToPontryaginAlgHom k Γ (MonoidAlgebra.single g 1)) =
    MonoidAlgebra.single g 1
  rw [discreteMonoidToPontryaginAlgHom_single, one_smul]
  simp only [discretePontryaginToMonoidAlgebra, LinearMap.comp_apply, pontryaginLof_def,
    DirectSum.component.lof_self, LinearEquiv.coe_coe, PontryaginHomology.linearEquiv_apply]
  exact discreteHomology₀ToMonoidAlgebra_section k Γ g

private lemma discreteMonoidToPontryaginAlgHom_comp_toMonoidAlgebra :
    (discreteMonoidToPontryaginAlgHom k Γ).toLinearMap.comp
        (discretePontryaginToMonoidAlgebra k Γ) =
      LinearMap.id := by
  let R : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)
  refine DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun a ↦ ?_
  cases n with
  | zero =>
    obtain ⟨x, rfl⟩ := (PontryaginHomology.linearEquiv k (TopCat.of Γ) 0).symm.surjective a
    let L₁ : ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).obj (TopCat.of Γ) ⟶
        ModuleCat.of k (⨁ m : ℕ, PontryaginHomology k (TopCat.of Γ) m) :=
      ModuleCat.ofHom
        ((discreteMonoidToPontryaginAlgHom k Γ).toLinearMap ∘ₗ
          (discreteHomology₀ToMonoidAlgebra k Γ).hom)
    let L₂ : ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).obj (TopCat.of Γ) ⟶
        ModuleCat.of k (⨁ m : ℕ, PontryaginHomology k (TopCat.of Γ) m) :=
      ModuleCat.ofHom
        ((pontryaginLof k (TopCat.of Γ) 0) ∘ₗ
          (PontryaginHomology.linearEquiv k (TopCat.of Γ) 0).symm.toLinearMap)
    have hL : L₁ = L₂ := TauCeti.singularHomology₀_hom_ext R fun g ↦
      ModuleCat.hom_ext (LinearMap.ext_ring (by
        change discreteMonoidToPontryaginAlgHom k Γ
            (discreteHomology₀ToMonoidAlgebra k Γ (TauCeti.singularHomology₀Section R g (1 : k))) =
          pontryaginLof k (TopCat.of Γ) 0
            (.ofHomology (TauCeti.singularHomology₀Section R g (1 : k)))
        rw [discreteHomology₀ToMonoidAlgebra_section k Γ g, discreteMonoidToPontryaginAlgHom_single,
          one_smul]))
    change discreteMonoidToPontryaginAlgHom k Γ
        (discretePontryaginToMonoidAlgebra k Γ (DirectSum.lof k ℕ _ 0 (.ofHomology x))) =
      DirectSum.lof k ℕ _ 0 (.ofHomology x)
    simp only [discretePontryaginToMonoidAlgebra, LinearMap.comp_apply,
      DirectSum.component.lof_self, LinearEquiv.coe_coe, PontryaginHomology.linearEquiv_apply]
    exact ConcreteCategory.congr_hom hL x
  | succ n =>
    have hsub : Subsingleton
        (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj R).obj (TopCat.of Γ)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat.{u} k) (n + 1) R (TopCat.of Γ) n.succ_ne_zero)
    rw [Subsingleton.elim a 0, map_zero, map_zero]

/-- Bijectivity of `PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginAlgHom` for a
discrete monoid `Γ`. -/
theorem bijective_discreteMonoidToPontryaginAlgHom :
    Function.Bijective (discreteMonoidToPontryaginAlgHom k Γ) := by
  refine ⟨?_, ?_⟩
  · -- Step 1: Injectivity via left inverse `discretePontryaginToMonoidAlgebra`.
    exact LinearMap.injective_of_comp_eq_id (discreteMonoidToPontryaginAlgHom k Γ).toLinearMap
      (discretePontryaginToMonoidAlgebra k Γ) (discretePontryaginToMonoidAlgebra_comp_algHom k Γ)
  · -- Step 2: Surjectivity via right inverse `discretePontryaginToMonoidAlgebra`.
    exact LinearMap.surjective_of_comp_eq_id (discretePontryaginToMonoidAlgebra k Γ)
      (discreteMonoidToPontryaginAlgHom k Γ).toLinearMap
      (discreteMonoidToPontryaginAlgHom_comp_toMonoidAlgebra k Γ)

/-- **Discrete monoid Pontryagin algebra isomorphism**: `MonoidAlgebra k Γ ≃ₐ[k] H_•(Γ; k)` for any
discrete topological monoid `Γ` and commutative ring `k`. -/
noncomputable def discreteMonoidPontryaginAlgEquiv :
    MonoidAlgebra k Γ ≃ₐ[k] ⨁ n : ℕ, PontryaginHomology k (TopCat.of Γ) n :=
  AlgEquiv.ofBijective (discreteMonoidToPontryaginAlgHom k Γ)
    (bijective_discreteMonoidToPontryaginAlgHom k Γ)

/-- Evaluation of `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv` as
`PaperLib.AlgebraicTopology.Singular.discreteMonoidToPontryaginAlgHom`. -/
@[grind =]
theorem discreteMonoidPontryaginAlgEquiv_apply (x : MonoidAlgebra k Γ) :
    discreteMonoidPontryaginAlgEquiv k Γ x = discreteMonoidToPontryaginAlgHom k Γ x := by
  rfl

/-- Evaluation of `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv` on
`MonoidAlgebra.single g r`. -/
@[simp, grind =]
theorem discreteMonoidPontryaginAlgEquiv_single (g : Γ) (r : k) :
    discreteMonoidPontryaginAlgEquiv k Γ (MonoidAlgebra.single g r) =
      pontryaginLof k (TopCat.of Γ) 0
        (r • .ofHomology
          (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (g : TopCat.of Γ) (1 : k))) :=
  discreteMonoidToPontryaginAlgHom_single k Γ g r

/-- Inverse evaluation of `PaperLib.AlgebraicTopology.Singular.discreteMonoidPontryaginAlgEquiv` on
a degree-zero vertex homology class `ι₀([g])`. -/
@[simp, grind =]
theorem discreteMonoidPontryaginAlgEquiv_symm_lof_zero (g : Γ) :
    (discreteMonoidPontryaginAlgEquiv k Γ).symm
        (pontryaginLof k (TopCat.of Γ) 0
          (.ofHomology
            (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (g : TopCat.of Γ) (1 : k)))) =
      MonoidAlgebra.single g (1 : k) := by
  apply (discreteMonoidPontryaginAlgEquiv k Γ).injective
  simp

end DiscreteMonoid

section Witnesses

/-- **Non-commutative Pontryagin ring witness (`Γ = S₃`, `k = ℤ`)**: the graded Pontryagin ring of
the discrete symmetric group `Equiv.Perm (Fin 3)` with integer coefficients is non-commutative,
confirming that `[IsCommMonObj G]` is essential for Koszul graded commutativity. -/
theorem exists_mul_ne_mul_pontryaginHomology_perm_fin_three :
    ∃ x y : ⨁ n : ℕ, PontryaginHomology ℤ (TopCat.of (Equiv.Perm (Fin 3))) n,
      x * y ≠ y * x := by
  let e := discreteMonoidPontryaginAlgEquiv ℤ (Equiv.Perm (Fin 3))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨e (MonoidAlgebra.single σ 1), e (MonoidAlgebra.single τ 1), fun hcomm ↦ ?_⟩
  have halg : MonoidAlgebra.single σ (1 : ℤ) * MonoidAlgebra.single τ 1 =
      MonoidAlgebra.single τ 1 * MonoidAlgebra.single σ 1 :=
    e.injective (by rw [map_mul, map_mul, hcomm])
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at halg
  have hcoeff := congrArg (fun f : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦ f.coeff (σ * τ)) halg
  have hne : σ * τ ≠ τ * σ := by
    intro hστ
    have h0 := Equiv.Perm.ext_iff.mp hστ 0
    revert h0
    decide
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte,
    ite_eq_right_iff.mpr (fun h ↦ (hne.symm h).elim)] at hcoeff
  exact one_ne_zero hcoeff

/-- **Nontrivial anticommuting degree-`1` classes on the `2`-torus (`T²`, `k = ℤ`)**: on
`TopCat.of (Fin 2 → ULift.{0} Circle)` over `ℤ`, there exist two homogeneous degree-`1` classes in
the graded Pontryagin ring whose product is nonzero and satisfies `e₀ * e₁ = -(e₁ * e₀)`. -/
theorem exists_deg_one_mul_ne_zero_and_anticomm_torus_fin_two :
    ∃ a₀ a₁ : PontryaginHomology ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1,
      pontryaginLof ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1 a₀ *
          pontryaginLof ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1 a₁ ≠ 0 ∧
        pontryaginLof ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1 a₀ *
            pontryaginLof ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1 a₁ =
          -(pontryaginLof ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1 a₁ *
            pontryaginLof ℤ (TopCat.of (Fin 2 → ULift.{0} Circle)) 1 a₀) := by
  let T₂ : TopCat.{0} := TopCat.of (Fin 2 → ULift.{0} Circle)
  have instFree : Module.Free ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj T₂) :=
    TauCeti.free_singularHomology_pi_circle ℤ (𝟙_ (ModuleCat.{0} ℤ)) (Fin 2) 1
  have instFin : Module.Finite ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj T₂) :=
    TauCeti.finite_singularHomology_pi_circle ℤ (𝟙_ (ModuleCat.{0} ℤ)) (Fin 2) 1
  have hfin : Module.finrank ℤ (PontryaginHomology ℤ T₂ 1) = 2 := by
    rw [(PontryaginHomology.linearEquiv ℤ T₂ 1).finrank_eq,
      TauCeti.finrank_singularHomology_pi_circle, ModuleCat.finrank_tensorUnit]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.choose_one_right, mul_one]
  let b := Module.finBasisOfFinrankEq ℤ (PontryaginHomology ℤ T₂ 1) hfin
  refine ⟨b 0, b 1, ?_, ?_⟩
  · intro hmul
    let s : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Finset.card_fin 2⟩
    have hdual := exteriorPower.ιMultiDual_apply_diag ℤ 2 b s
    have hs_emb : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = _root_.id := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact (Finset.orderEmbOfFin_unique (Finset.card_fin 2)
        (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
    have hwedge : (exteriorPower.ιMulti_family ℤ 2 b s :
        ExteriorAlgebra ℤ (PontryaginHomology ℤ T₂ 1)) =
        ExteriorAlgebra.ι ℤ (b 0) * ExteriorAlgebra.ι ℤ (b 1) := by
      simp only [exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe, hs_emb,
        ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.prod_cons,
        List.prod_nil, _root_.mul_one]
      rfl
    have hzero_ext : ExteriorAlgebra.ι ℤ (b 0) * ExteriorAlgebra.ι ℤ (b 1) = 0 := by
      apply (TauCeti.torusPontryaginAlgEquiv ℤ (Fin 2)).injective
      rw [map_mul, _root_.map_zero (TauCeti.torusPontryaginAlgEquiv ℤ (Fin 2)),
        TauCeti.torusPontryaginAlgEquiv_ι, TauCeti.torusPontryaginAlgEquiv_ι]
      exact hmul
    have hsub_zero : exteriorPower.ιMulti_family ℤ 2 b s = 0 := Subtype.ext (hwedge.trans hzero_ext)
    rw [hsub_zero, map_zero] at hdual
    exact zero_ne_one hdual
  · rw [pontryaginLof_mul_comm 1 1 (b 0) (b 1), mul_one, pow_one, neg_one_zsmul]

private lemma pontryaginExteriorAlgHom_mem_range_algebraMap_of_totallyDisconnected
    (k : Type u) [CommRing k] (G : TopCat.{u}) [MonObj G] [IsCommMonObj G]
    [TotallyDisconnectedSpace G] (z : ExteriorAlgebra k (PontryaginHomology k G 1)) :
    ∃ r : k, pontryaginExteriorAlgHom k G z =
      algebraMap k (⨁ n : ℕ, PontryaginHomology k G n) r := by
  have hsub : Subsingleton (((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (𝟙_ _)).obj G) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{u} k) 1 (𝟙_ _) G one_ne_zero)
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, AlgHom.commutes _ r⟩
  | ι x =>
    refine ⟨0, ?_⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  | mul u v ihu ihv =>
    obtain ⟨r, hr⟩ := ihu
    obtain ⟨s, hs⟩ := ihv
    exact ⟨r * s, by rw [map_mul, hr, hs, ← map_mul]⟩
  | add u v ihu ihv =>
    obtain ⟨r, hr⟩ := ihu
    obtain ⟨s, hs⟩ := ihv
    exact ⟨r + s, by rw [map_add, hr, hs, ← map_add]⟩

/-- **Non-surjectivity of `TopCat.pontryaginExteriorAlgHom` on nontrivial discrete commutative
monoids**: for any nontrivial commutative ring `k` and nontrivial discrete commutative topological
monoid `Γ`, `H₁(Γ; k) = 0` whereas `H₀(Γ; k) ≅ k[Γ]` is not spanned by the identity class. -/
theorem not_surjective_pontryaginExteriorAlgHom_of_discrete
    (k : Type u) [CommRing k] [Nontrivial k] (Γ : Type u) [CommMonoid Γ] [Nontrivial Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    ¬ Function.Surjective (pontryaginExteriorAlgHom k (TopCat.of Γ)) := by
  intro hsurj
  let e := discreteMonoidPontryaginAlgEquiv k Γ
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : Γ)
  obtain ⟨z, hz⟩ := hsurj (e (MonoidAlgebra.single g₁ 1))
  obtain ⟨r, hr⟩ :=
    pontryaginExteriorAlgHom_mem_range_algebraMap_of_totallyDisconnected k (TopCat.of Γ) z
  have heq : MonoidAlgebra.single g₁ (1 : k) = algebraMap k (MonoidAlgebra k Γ) r :=
    e.injective (hz.symm.trans (hr.trans (e.commutes r).symm))
  have hcoeff := congrArg (fun f : MonoidAlgebra k Γ ↦ f.coeff g₁) heq
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hg₁] at hcoeff
  exact one_ne_zero hcoeff

/-- **Non-surjectivity of `TopCat.pontryaginExteriorAlgHom` on discrete `Multiplicative ℤ`**:
`H₁(Multiplicative ℤ; ℤ) = 0` whereas `H₀(Multiplicative ℤ; ℤ) ≅ ℤ[Multiplicative ℤ]` is not
spanned by the identity point class. -/
theorem not_surjective_pontryaginExteriorAlgHom_multiplicative_int :
    ¬ Function.Surjective (pontryaginExteriorAlgHom ℤ (TopCat.of (Multiplicative ℤ))) :=
  not_surjective_pontryaginExteriorAlgHom_of_discrete ℤ (Multiplicative ℤ)

/-- **Non-surjectivity of `TopCat.pontryaginExteriorAlgHom` on multiplicative discrete `ℤ`**:
with ordinary integer multiplication `(ℤ, ·, 1)`, `H₁(ℤ; ℤ) = 0` whereas `H₀(ℤ; ℤ) ≅ ℤ[ℤ]` is
not spanned by `[1]`. -/
theorem not_surjective_pontryaginExteriorAlgHom_mul_int :
    ¬ Function.Surjective (pontryaginExteriorAlgHom ℤ (TopCat.of ℤ)) :=
  not_surjective_pontryaginExteriorAlgHom_of_discrete ℤ ℤ

/-- Additive commutative monoid object structure on `TopCat.of ℤ` (addition and unit `0`). -/
@[expose, instance_reducible]
noncomputable def intAddMonObj : MonObj (TopCat.of ℤ) where
  one := TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩
  mul := TopCat.ofHom ⟨fun x ↦ x.1 + x.2, continuous_add⟩
  one_mul := by ext x; exact zero_add x.2
  mul_one := by ext x; exact add_zero x.1
  mul_assoc := by ext x; exact add_assoc x.1.1 x.1.2 x.2

/-- Commutativity of the additive monoid object structure
`PaperLib.AlgebraicTopology.Singular.intAddMonObj` on `TopCat.of ℤ`. -/
theorem intAddIsCommMonObj : @IsCommMonObj TopCat _ _ _ (TopCat.of ℤ) intAddMonObj :=
  let instMon : MonObj (TopCat.of ℤ) := intAddMonObj
  { mul_comm := by ext x; exact add_comm x.2 x.1 }

/-- **Non-surjectivity of `TopCat.pontryaginExteriorAlgHom` on additive discrete `ℤ`**:
equipped with its additive commutative monoid object structure (`intAddMonObj`),
`pontryaginExteriorAlgHom` is not surjective because `H₁(ℤ; ℤ) = 0` whereas `H₀(ℤ; ℤ) ≅ ℤ[ℤ]` is
not spanned by `[0]`. -/
theorem not_surjective_pontryaginExteriorAlgHom_int :
    ¬ Function.Surjective
      (@pontryaginExteriorAlgHom ℤ _ (TopCat.of ℤ) intAddMonObj intAddIsCommMonObj) := by
  let instMon : MonObj (TopCat.of ℤ) := intAddMonObj
  have instComm : IsCommMonObj (TopCat.of ℤ) := intAddIsCommMonObj
  let iso : TopCat.of (Multiplicative ℤ) ≅ TopCat.of ℤ :=
    TopCat.isoOfHomeo ⟨Multiplicative.toAdd, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩
  have instHom : IsMonHom iso.hom := { one_hom := by ext; rfl, mul_hom := by ext x; rfl }
  intro hsurj
  apply not_surjective_pontryaginExteriorAlgHom_multiplicative_int
  intro y
  obtain ⟨z, hz⟩ := hsurj (pontryaginAlgEquivOfIso ℤ iso y)
  let eExt : ExteriorAlgebra ℤ (PontryaginHomology ℤ (TopCat.of (Multiplicative ℤ)) 1) ≃ₐ[ℤ]
      ExteriorAlgebra ℤ (PontryaginHomology ℤ (TopCat.of ℤ) 1) :=
    AlgEquiv.ofAlgHom
      (ExteriorAlgebra.map (PontryaginHomology.map (k := ℤ) iso.hom 1))
      (ExteriorAlgebra.map (PontryaginHomology.map (k := ℤ) iso.inv 1))
      (by
        rw [ExteriorAlgebra.map_comp_map, ← PontryaginHomology.map_comp, iso.inv_hom_id,
          PontryaginHomology.map_id, ExteriorAlgebra.map_id])
      (by
        rw [ExteriorAlgebra.map_comp_map, ← PontryaginHomology.map_comp, iso.hom_inv_id,
          PontryaginHomology.map_id, ExteriorAlgebra.map_id])
  refine ⟨eExt.symm z, (pontryaginAlgEquivOfIso ℤ iso).injective ?_⟩
  rw [pontryaginAlgEquivOfIso_apply, pontryaginExteriorAlgHom_naturality_apply,
    show ExteriorAlgebra.map (PontryaginHomology.map (k := ℤ) iso.hom 1) (eExt.symm z) = z from
      eExt.apply_symm_apply z]
  exact hz

end Witnesses

end PaperLib.AlgebraicTopology.Singular
