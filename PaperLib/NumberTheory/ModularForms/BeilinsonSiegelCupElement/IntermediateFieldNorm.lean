/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Galois Fixed-Field Norm Formula for Intermediate Field Towers

This module proves an abstract Galois-theoretic norm formula expressing `ι_H (Algebra.norm F_H x)`
in a finite tower `F_H → F_Δ → F_K` of fields over a base ring `k` as the product over a
coset transversal of `W' \ W` inside `Aut_k(F_K)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberTheory.ModularForms.algebra_norm_of_intermediateField_eq_prod`: coset-product
  norm formula in a finite Galois fixed-field tower.

## References

* [S. Lang, *Algebra*][lang2002] (2002), 3rd ed., Grad. Texts in Math. 211, Springer-Verlag,
  Ch. VI, §§1--5.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.ModularForms

/-- In a tower `F_H → F_Δ → F_K` where `F_H` and `F_Δ` identify with the fixed fields of finite
subgroups `W, W' ≤ Aut_k(F_K)`, `ι_H (Algebra.norm F_H x)` equals the product over any coset
transversal `γ : ι → W` of `W / (W' ⊓ W)` of `(γ i) (ι_Δ x)`. -/
theorem algebra_norm_of_intermediateField_eq_prod {k F_K F_H F_Δ : Type*}
    [Field k] [Field F_K] [Field F_H] [Field F_Δ]
    [Algebra k F_K] [Algebra k F_H] [Algebra k F_Δ]
    (ι_H : F_H →ₐ[k] F_K) (ι_Δ : F_Δ →ₐ[k] F_K) (ι_HΔ : F_H →ₐ[k] F_Δ)
    (hcomp : ι_Δ.comp ι_HΔ = ι_H)
    (W W' : Subgroup (F_K ≃ₐ[k] F_K)) [Finite W] [Finite W']
    (hfixH : IntermediateField.fixedField W = ι_H.fieldRange)
    (hfixΔ : IntermediateField.fixedField W' = ι_Δ.fieldRange)
    {ι : Type*} [Fintype ι] (e : ι ≃ (W ⧸ W'.subgroupOf W)) (γ : ι → W)
    (hγ : ∀ i, e i = QuotientGroup.mk (γ i)) (x : F_Δ) :
    let _instAlg := ι_HΔ.toRingHom.toAlgebra
    ι_H (Algebra.norm F_H x) = ∏ i : ι, (γ i : F_K ≃ₐ[k] F_K) (ι_Δ x) := by
  intro _instAlg
  have hle : ι_H.fieldRange ≤ ι_Δ.fieldRange := fun _ ⟨y, hy⟩ ↦
    ⟨ι_HΔ y, (congrArg (· y) hcomp).trans hy⟩
  let _instAlgRange : Algebra ι_H.fieldRange ι_Δ.fieldRange :=
    RingHom.toAlgebra (Subsemiring.inclusion hle)
  let eH := ι_H.equivFieldRange
  let eΔ := ι_Δ.equivFieldRange
  have _instGal : IsGalois ι_H.fieldRange F_K := by
    rw [← hfixH]; exact IntermediateField.isGalois_fixedField W
  have _instFinK : FiniteDimensional ι_H.fieldRange F_K := by
    rw [← hfixH]; exact IntermediateField.finiteDimensional_fixedField W
  have htower : IsScalarTower ι_H.fieldRange ι_Δ.fieldRange F_K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _instFinRange : FiniteDimensional ι_H.fieldRange ι_Δ.fieldRange :=
    Module.Finite.left ι_H.fieldRange ι_Δ.fieldRange F_K
  let φ := IsScalarTower.toAlgHom ι_H.fieldRange ι_Δ.fieldRange F_K
  have _instSepK : Algebra.IsSeparable ι_H.fieldRange F_K := IsGalois.to_isSeparable
  have _instSepRange : Algebra.IsSeparable ι_H.fieldRange ι_Δ.fieldRange :=
    Algebra.IsSeparable.of_algHom ι_H.fieldRange F_K φ
  have hsplits : ∀ y : ι_Δ.fieldRange,
      ((minpoly ι_H.fieldRange y).map (algebraMap ι_H.fieldRange F_K)).Splits := fun y ↦ by
    rw [← minpoly.algHom_eq φ φ.injective y]
    exact Normal.splits inferInstance (φ y)
  have hnorm_eq : ι_H (Algebra.norm F_H x) =
      ((@Algebra.norm ι_H.fieldRange ι_Δ.fieldRange _ _ _ (eΔ x) : ι_H.fieldRange) : F_K) := by
    have hnorm_H : Algebra.norm F_H x =
        eH.toRingEquiv.symm (@Algebra.norm ι_H.fieldRange ι_Δ.fieldRange _ _ _ (eΔ x)) :=
      Algebra.norm_eq_of_equiv_equiv eH.toRingEquiv eΔ.toRingEquiv
        (RingHom.ext fun y ↦ Subtype.ext (congrArg (· y) hcomp).symm) x
    have hval (a : F_H) : ι_H a = (eH.toRingEquiv a : F_K) := rfl
    rw [hnorm_H, hval, eH.toRingEquiv.apply_symm_apply]
  have hW_fix : ι_H.fieldRange.fixingSubgroup = W := by
    rw [← hfixH]; exact IntermediateField.fixingSubgroup_fixedField_of_finite W
  have hW'_fix : ι_Δ.fieldRange.fixingSubgroup = W' := by
    rw [← hfixΔ]; exact IntermediateField.fixingSubgroup_fixedField_of_finite W'
  let eW : W ≃* (F_K ≃ₐ[ι_H.fieldRange] F_K) :=
    (MulEquiv.subgroupCongr hW_fix.symm).trans ι_H.fieldRange.fixingSubgroupEquiv
  have heW (g : W) (y : F_K) : eW g y = (g : F_K ≃ₐ[k] F_K) y := rfl
  have hmem (g : W) : g ∈ W'.subgroupOf W ↔ eW g ∈ φ.fieldRange.fixingSubgroup := by
    rw [Subgroup.mem_subgroupOf, ← hW'_fix, IntermediateField.mem_fixingSubgroup_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h ↦ ?_, fun h y hy ↦ h y ⟨⟨y, hy⟩, rfl⟩⟩
    rintro _ ⟨y, rfl⟩
    exact h _ y.2
  have hcongr (a b : W) :
      QuotientGroup.leftRel (W'.subgroupOf W) a b ↔
        QuotientGroup.leftRel φ.fieldRange.fixingSubgroup (eW a) (eW b) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hmem, MulEquiv.map_mul, map_inv]
  let f : ι ≃ (ι_Δ.fieldRange →ₐ[ι_H.fieldRange] AlgebraicClosure F_K) :=
    e.trans ((Quotient.congr eW.toEquiv hcongr).trans
      ((TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom φ).trans
        (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure F_K) F_K hsplits)))
  refine (algebraMap F_K (AlgebraicClosure F_K)).injective ?_
  rw [hnorm_eq, map_prod, ← IntermediateField.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply ι_H.fieldRange F_K (AlgebraicClosure F_K),
    Algebra.norm_eq_prod_embeddings (K := ι_H.fieldRange) (L := ι_Δ.fieldRange)
      (E := AlgebraicClosure F_K) (eΔ x)]
  refine (Fintype.prod_equiv f _ _ fun i ↦ ?_).symm
  have heq : f i =
      (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure F_K) F_K hsplits)
        ((TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom φ)
          (QuotientGroup.mk (eW (γ i)))) := by
    simp only [f, Equiv.trans_apply, hγ i]
    rfl
  rw [heq, Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply,
    TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk]
  exact congrArg (algebraMap F_K (AlgebraicClosure F_K)) (heW (γ i) (ι_Δ x))

end PaperLib.NumberTheory.ModularForms

end
