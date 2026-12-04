/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSpreading
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Spreading Out Smoothness of Relative Dimension `d`

This module spreads out smoothness of relative dimension `d` for projective quotient schemes over a
field `k`, proves base-change permanence of very ample tensor powers, and spreads out smooth
projective schemes over a characteristic-zero field `k` equipped with an ample invertible sheaf to
smooth finitely generated `ℤ`-subalgebras `A ⊆ k` (including over any prescribed finitely generated
`ℤ`-subalgebra `A₀ ⊆ k`, together with localization permanence away from any nonzero `f ∈ A`).

## Main declarations

* `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_projQuotient_iff`: `Proj I.quotientGrading`
  is smooth of relative dimension `d` over `Spec R` if and only if each standard dehomogenized
  chart ring is locally standard smooth of relative dimension `d` over `R`.
* `PaperLib.AlgebraicGeometry.exists_smoothOfRelativeDimension_subalgebra`: spreading out
  `SmoothOfRelativeDimension d` for `Proj I.quotientGrading` from `k` to a finitely generated
  `ℤ`-subalgebra `A' ⊆ k`.
* `PaperLib.AlgebraicGeometry.isVeryAmple_pullback_npow`: stability of very ampleness of `L.npow m`
  under base change along a Cartesian square over `Spec S ⟶ Spec R`.
* `PaperLib.AlgebraicGeometry.exists_smoothProjectiveSpread_adjoinInv`: localization permanence
  for smooth projective spreads away from any nonzero element `f : A`.
* `PaperLib.AlgebraicGeometry.exists_smoothProjectiveSpread_over` and
  `PaperLib.AlgebraicGeometry.exists_smoothProjectiveSpread`: spreading out a smooth projective
  scheme `X` of relative dimension `d` over a characteristic-zero field `k` with an ample line
  bundle `L` to a smooth finitely generated `ℤ`-subalgebra `A ⊆ k` (containing a prescribed
  finitely generated `ℤ`-subalgebra `A₀ ⊆ k`).

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Troisième partie*, Publ. Math. IHÉS **28** (1966),
  DOI `10.1007/bf02684343`.
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Vieweg+Teubner, 2010,
  DOI `10.1007/978-3-658-30733-2`.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace PaperLib.AlgebraicGeometry

section AlgebraSmoothSpreading

variable {k : Type u} [Field k]

private theorem exists_sup_fin_subalgebra (A : Subalgebra ℤ k) (hA : A.FG) :
    ∀ {m : ℕ} (F : Fin m → Subalgebra ℤ k),
      (∀ j, (F j).FG) →
      ∃ B : Subalgebra ℤ k, B.FG ∧ A ≤ B ∧ ∀ j, F j ≤ B
  | 0, _, _ => ⟨A, hA, le_rfl, fun j ↦ j.elim0⟩
  | m + 1, F, hF => by
    obtain ⟨B₀, hB₀, hAB₀, hFB₀⟩ :=
      exists_sup_fin_subalgebra A hA (fun j : Fin m ↦ F j.castSucc) (fun j ↦ hF j.castSucc)
    refine ⟨B₀ ⊔ F (Fin.last m), hB₀.sup (hF (Fin.last m)), hAB₀.trans le_sup_left, fun j ↦ ?_⟩
    exact Fin.lastCases le_sup_right (fun i ↦ (hFB₀ i).trans le_sup_left) j

private theorem isStandardSmoothOfRelativeDimension_of_baseChange_algEquiv {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] {C E : Type u} [CommRing C] [Algebra R C] [CommRing E] [Algebra S E]
    (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d S E]
    (e : T ⊗[S] (S ⊗[R] C) ≃ₐ[T] T ⊗[S] E) :
    Algebra.IsStandardSmoothOfRelativeDimension d T (T ⊗[R] C) := by
  let eCF : T ⊗[R] C ≃ₐ[T] T ⊗[S] E :=
    (Algebra.TensorProduct.cancelBaseChange R S T T C).symm.trans e
  have : Algebra.IsStandardSmoothOfRelativeDimension d T (T ⊗[S] E) := inferInstance
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d eCF.symm

private theorem isStandardSmoothOfRelativeDimension_away_of_tensor {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] {B : Type u} [CommRing B] [Algebra R B] (g : B) (d : ℕ)
    (hS : Algebra.IsStandardSmoothOfRelativeDimension d S (S ⊗[R] Localization.Away g)) :
    Algebra.IsStandardSmoothOfRelativeDimension d T (Localization.Away ((1 : T) ⊗ₜ[R] g)) := by
  let C := Localization.Away g
  have : Algebra.IsStandardSmoothOfRelativeDimension d T (T ⊗[S] (S ⊗[R] C)) := inferInstance
  let eT : T ⊗[S] (S ⊗[R] C) ≃ₐ[T] Localization.Away ((1 : T) ⊗ₜ[R] g) :=
    (Algebra.TensorProduct.cancelBaseChange R S T T C).trans
      (IsLocalization.Away.tensorProductEquivTMulRight R T g C)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d eT

private theorem tensorMap_ofId_comp_map {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing U] [Algebra R S] [Algebra R T] [Algebra S T] [Algebra R U] [Algebra S U]
    [Algebra T U] [IsScalarTower R S T] [IsScalarTower S T U] [IsScalarTower R S U]
    [IsScalarTower R T U] {B : Type u} [CommRing B] [Algebra R B] (w : S ⊗[R] B) :
    Algebra.TensorProduct.map (Algebra.ofId T U) (AlgHom.id R B)
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S T) (AlgHom.id R B) w) =
      Algebra.TensorProduct.map (Algebra.ofId S U) (AlgHom.id R B) w := by
  induction w using TensorProduct.inductionOn with
  | tmul s b =>
    simp [Algebra.TensorProduct.map_tmul, IsScalarTower.algebraMap_apply S T U]
  | add x y hx hy => simp [hx, hy]

private theorem exists_subalgebra_standardSmooth_of_algEquiv (A D E : Subalgebra ℤ k)
    (hE_fg : E.FG) [Algebra A E] [Algebra D E] [IsScalarTower A E k] [IsScalarTower D E k]
    {C S : Type u} [CommRing C] [Algebra A C] [Algebra.FiniteType A C]
    [CommRing S] [Algebra D S] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d D S]
    (eDS : k ⊗[A] C ≃ₐ[k] k ⊗[D] S) :
    ∃ (F : Subalgebra ℤ k) (_ : Algebra A F) (_ : IsScalarTower ℤ A F)
      (_ : IsScalarTower A F k),
      F.FG ∧ Algebra.IsStandardSmoothOfRelativeDimension d F (F ⊗[A] C) := by
  let CE := E ⊗[A] C
  let TE := E ⊗[D] S
  have : Algebra.IsStandardSmoothOfRelativeDimension d E TE := inferInstance
  have : Algebra.IsStandardSmooth E TE :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Algebra.FiniteType E TE := Algebra.FiniteType.of_finitePresentation
  have : Algebra.FiniteType E CE := inferInstance
  let e_k : k ⊗[E] CE ≃ₐ[k] k ⊗[E] TE :=
    (Algebra.TensorProduct.cancelBaseChange A E k k C).trans
      (eDS.trans (Algebra.TensorProduct.cancelBaseChange D E k k S).symm)
  obtain ⟨F, _, _, _, hF_fg, ⟨eF⟩⟩ := exists_algEquiv_baseChange_of_field E hE_fg e_k
  have hAE : A ≤ E := fun x hx ↦ by
    have h1 : ((algebraMap A E ⟨x, hx⟩ : E) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap A E ⟨x, hx⟩).2
  have hEF : E ≤ F := fun x hx ↦ by
    have h1 : ((algebraMap E F ⟨x, hx⟩ : F) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap E F ⟨x, hx⟩).2
  have hAF : A ≤ F := hAE.trans hEF
  let : Algebra A F := (Subalgebra.inclusion hAF).toRingHom.toAlgebra
  have : IsScalarTower A E F := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap E F (algebraMap A E a) : F) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  exact ⟨F, inferInstance, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, hF_fg,
    isStandardSmoothOfRelativeDimension_of_baseChange_algEquiv (R := A) (S := E) (T := F) d eF⟩

private theorem exists_subalgebra_standardSmooth_of_baseChange (A : Subalgebra ℤ k) (hA : A.FG)
    {C : Type u} [CommRing C] [Algebra A C] [Algebra.FiniteType A C] (d : ℕ)
    (hsm : Algebra.IsStandardSmoothOfRelativeDimension d k (k ⊗[A] C)) :
    ∃ (F : Subalgebra ℤ k) (_ : Algebra A F) (_ : IsScalarTower ℤ A F)
      (_ : IsScalarTower A F k),
      F.FG ∧ Algebra.IsStandardSmoothOfRelativeDimension d F (F ⊗[A] C) := by
  obtain ⟨D, S, _, _, hD_fg, _, ⟨eDS⟩⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg ℤ k (k ⊗[A] C) d
  let E : Subalgebra ℤ k := A ⊔ D
  let : Algebra A E := (Subalgebra.inclusion (le_sup_left : A ≤ E)).toRingHom.toAlgebra
  let : Algebra D E := (Subalgebra.inclusion (le_sup_right : D ≤ E)).toRingHom.toAlgebra
  have : IsScalarTower A E k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower D E k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact exists_subalgebra_standardSmooth_of_algEquiv A D E (hA.sup hD_fg) d eDS

private theorem locally_standardSmooth_of_algEquiv {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (d : ℕ) (e : A ≃ₐ[R] B)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap R A)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap R B) := by
  have hcomp : algebraMap R B = e.toRingEquiv.toRingHom.comp (algebraMap R A) :=
    RingHom.ext fun x ↦ (e.commutes x).symm
  rw [hcomp]
  exact (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e.toRingEquiv h

private theorem exists_subalgebra_standardSmooth_away (R : Subalgebra ℤ k) (hR : R.FG)
    {S : Type u} [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (g : S) (d : ℕ)
    (hsm : Algebra.IsStandardSmoothOfRelativeDimension d k
      (Localization.Away ((1 : k) ⊗ₜ[R] g))) :
    ∃ (F : Subalgebra ℤ k) (_ : Algebra R F) (_ : IsScalarTower ℤ R F)
      (_ : IsScalarTower R F k),
      F.FG ∧
        Algebra.IsStandardSmoothOfRelativeDimension d F (F ⊗[R] Localization.Away g) := by
  let C := Localization.Away g
  have : Algebra.IsStandardSmooth S C := Algebra.IsStandardSmooth.localization_away g
  have : Algebra.FiniteType S C := Algebra.FiniteType.of_finitePresentation
  have : Algebra.FiniteType R C :=
    Algebra.FiniteType.trans (R := R) (S := S) (A := C) inferInstance inferInstance
  let eCk : k ⊗[R] C ≃ₐ[k] Localization.Away ((1 : k) ⊗ₜ[R] g) :=
    IsLocalization.Away.tensorProductEquivTMulRight R k g C
  have hCk : Algebra.IsStandardSmoothOfRelativeDimension d k (k ⊗[R] C) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d eCk.symm
  exact exists_subalgebra_standardSmooth_of_baseChange R hR (C := C) d hCk

private theorem isStandardSmoothOfRelativeDimension_away_of_algEquiv {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (e : S ≃ₐ[R] T) (g : S) (t : T) (he : e g = t) (d : ℕ)
    (ht : Algebra.IsStandardSmoothOfRelativeDimension d R (Localization.Away t)) :
    Algebra.IsStandardSmoothOfRelativeDimension d R (Localization.Away g) := by
  let eLoc : Localization.Away g ≃ₐ[R] Localization.Away t :=
    IsLocalization.algEquivOfAlgEquiv (Localization.Away g) (Localization.Away t) e
      (by rw [Submonoid.map_powers, he])
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d eLoc.symm

private theorem cancelBaseChange_one_tmul {R S U B : Type u} [CommRing R] [CommRing S]
    [CommRing U] [CommRing B] [Algebra R S] [Algebra R U] [Algebra S U] [Algebra R B]
    [IsScalarTower R S U] (w : S ⊗[R] B) :
    Algebra.TensorProduct.cancelBaseChange R S U U B ((1 : U) ⊗ₜ[S] w) =
      Algebra.TensorProduct.map (Algebra.ofId S U) (AlgHom.id R B) w := by
  induction w using TensorProduct.inductionOn with
  | tmul s b =>
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
      Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.id_apply]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

private theorem exists_subalgebra_span_one_of_baseChange (A : Subalgebra ℤ k) (hA : A.FG)
    {B : Type u} [CommRing B] [Algebra A B] {m : ℕ} (t : Fin m → k ⊗[A] B)
    (h1 : (1 : k ⊗[A] B) ∈ Ideal.span (Set.range t)) :
    ∃ (A₄ : Subalgebra ℤ k) (_ : Algebra A A₄) (_ : IsScalarTower ℤ A A₄)
      (_ : IsScalarTower A A₄ k) (g₄ d₄ : Fin m → A₄ ⊗[A] B),
      A₄.FG ∧ (∑ j : Fin m, d₄ j * g₄ j = 1) ∧
        ∀ j, Algebra.TensorProduct.map (Algebra.ofId A₄ k) (AlgHom.id A B) (g₄ j) = t j := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  obtain ⟨A₁, _, _, _, g₁, hfg₁, hg₁⟩ := exists_subalgebra_lift_fin_tmul A hA m t
  obtain ⟨A₂, _, _, _, d₁, hfg₂, hd₁⟩ := exists_subalgebra_lift_fin_tmul A hA m c
  obtain ⟨A₃, _, _, _, _, _, _, hfg₃⟩ := exists_sup_subalgebra A₁ A₂ hfg₁ hfg₂
  have hA_le_A₃ : A ≤ A₃ := fun a ha ↦ by
    have h1' : ((algebraMap A₁ A₃ (algebraMap A A₁ ⟨a, ha⟩) : A₃) : k) = a := by
      rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
    exact h1' ▸ (algebraMap A₁ A₃ (algebraMap A A₁ ⟨a, ha⟩)).2
  let : Algebra A A₃ := (Subalgebra.inclusion hA_le_A₃).toRingHom.toAlgebra
  have : IsScalarTower A A₁ A₃ := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₁ A₃ (algebraMap A A₁ a) : A₃) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  have : IsScalarTower A A₂ A₃ := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₂ A₃ (algebraMap A A₂ a) : A₃) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  have : IsScalarTower A A₃ k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let inc₁₃ : A₁ ⊗[A] B →ₐ[A] A₃ ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₃) (AlgHom.id A B)
  let inc₂₃ : A₂ ⊗[A] B →ₐ[A] A₃ ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₂ A₃) (AlgHom.id A B)
  let g₃ : Fin m → A₃ ⊗[A] B := fun j ↦ inc₁₃ (g₁ j)
  let d₃ : Fin m → A₃ ⊗[A] B := fun j ↦ inc₂₃ (d₁ j)
  have hg₃_k : ∀ j, Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A B) (g₃ j) = t j :=
    fun j ↦ (tensorMap_ofId_comp_map (R := A) (S := A₁) (T := A₃) (U := k) (g₁ j)).trans (hg₁ j)
  have hd₃_k : ∀ j, Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A B) (d₃ j) = c j :=
    fun j ↦ (tensorMap_ofId_comp_map (R := A) (S := A₂) (T := A₃) (U := k) (d₁ j)).trans (hd₁ j)
  let z : A₃ ⊗[A] B := (∑ j : Fin m, d₃ j * g₃ j) - 1
  have hz0 : Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A B) z = 0 := by
    simp only [z, map_sub, map_sum, map_mul, map_one, hd₃_k, hg₃_k]
    rw [hc, sub_self]
  obtain ⟨u, hu_ne, hu_kill⟩ := exists_smul_eq_zero_of_baseChange_eq_zero hz0
  obtain ⟨A₄, _, _, _, _, _, _, hfg₄, hunit⟩ := exists_adjoinInv_over A A₃ hfg₃ hu_ne
  let inc₃₄ : A₃ ⊗[A] B →ₐ[A] A₄ ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₃ A₄) (AlgHom.id A B)
  let g₄ : Fin m → A₄ ⊗[A] B := fun j ↦ inc₃₄ (g₃ j)
  let d₄ : Fin m → A₄ ⊗[A] B := fun j ↦ inc₃₄ (d₃ j)
  have hsum₄ : ∑ j : Fin m, d₄ j * g₄ j = 1 := by
    have hsmul0 : algebraMap A₃ A₄ u • inc₃₄ z = 0 := by
      rw [← tensorMap_smul_eq u z, hu_kill, map_zero]
    have hinc_z : inc₃₄ z = 0 := hunit.smul_eq_zero.mp hsmul0
    have hsub : (∑ j : Fin m, d₄ j * g₄ j) - 1 = 0 := by
      simpa only [z, map_sub, map_sum, map_mul, map_one, d₄, g₄] using hinc_z
    exact sub_eq_zero.mp hsub
  have hg₄_k : ∀ j, Algebra.TensorProduct.map (Algebra.ofId A₄ k) (AlgHom.id A B) (g₄ j) = t j :=
    fun j ↦ (tensorMap_ofId_comp_map (R := A) (S := A₃) (T := A₄) (U := k) (g₃ j)).trans (hg₃_k j)
  exact ⟨A₄, inferInstance, inferInstance, inferInstance, g₄, d₄, hfg₄, hsum₄, hg₄_k⟩

private theorem exists_locally_isStandardSmooth_of_span_one (R : Subalgebra ℤ k) (hR : R.FG)
    {S : Type u} [CommRing S] [Algebra R S] [Algebra.FiniteType R S] {m : ℕ}
    (g dS : Fin m → S) (hsum : ∑ j : Fin m, dS j * g j = 1) (d : ℕ)
    (hsm : ∀ j, Algebra.IsStandardSmoothOfRelativeDimension d k
      (Localization.Away ((1 : k) ⊗ₜ[R] g j))) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra R A') (_ : IsScalarTower ℤ R A')
      (_ : IsScalarTower R A' k),
      A'.FG ∧ RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
        (algebraMap A' (A' ⊗[R] S)) := by
  have hstep : ∀ j : Fin m,
      ∃ (F : Subalgebra ℤ k) (_ : Algebra R F) (_ : IsScalarTower ℤ R F)
        (_ : IsScalarTower R F k),
        F.FG ∧
          Algebra.IsStandardSmoothOfRelativeDimension d F (F ⊗[R] Localization.Away (g j)) :=
    fun j ↦ exists_subalgebra_standardSmooth_away R hR (g j) d (hsm j)
  choose F hAlgF hZF hKF hF_fg hF_sm using hstep
  obtain ⟨A', hA'_fg, hRA', hFA'⟩ := exists_sup_fin_subalgebra R hR F hF_fg
  let : Algebra R A' := (Subalgebra.inclusion hRA').toRingHom.toAlgebra
  have : IsScalarTower ℤ R A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A' k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨A', inferInstance, inferInstance, inferInstance, hA'_fg, ?_⟩
  let g' : Fin m → A' ⊗[R] S := fun j ↦ (1 : A') ⊗ₜ[R] g j
  have hspan : Ideal.span (Set.range g') = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j ↦ (1 : A') ⊗ₜ[R] dS j, ?_⟩
    simp only [g', Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.tmul_sum, hsum]
    rfl
  refine RingHom.locally_of_exists
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ g' hspan
    (fun j ↦ Localization.Away (g' j)) fun j ↦ ?_
  rw [← IsScalarTower.algebraMap_eq A' (A' ⊗[R] S) (Localization.Away (g' j)),
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let : Algebra R (F j) := hAlgF j
  have : IsScalarTower R (F j) k := hKF j
  let : Algebra (F j) A' := (Subalgebra.inclusion (hFA' j)).toRingHom.toAlgebra
  have : IsScalarTower R (F j) A' := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap R (F j) a : F j) : k)
    exact (subalgebra_coe_algebraMap a).symm
  exact isStandardSmoothOfRelativeDimension_away_of_tensor (R := R) (S := F j) (T := A')
    (g j) d (hF_sm j)

private theorem exists_locally_isStandardSmooth_of_baseChange (A : Subalgebra ℤ k) (hA : A.FG)
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (d : ℕ)
    (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap k (k ⊗[A] B))) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧ RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
        (algebraMap A' (A' ⊗[A] B)) := by
  classical
  obtain ⟨s, hs_top, hs_sm⟩ :=
    (RingHom.locally_iff_finite (RingHom.IsStandardSmoothOfRelativeDimension d) _).mp hsm
  let m := s.card
  let es : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let t : Fin m → k ⊗[A] B := fun j ↦ (es j).1
  have hrange_t : Set.range t = (s : Set (k ⊗[A] B)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (es j).2
    · intro hx; exact ⟨es.symm ⟨x, hx⟩, by simp [t]⟩
  have hmem1 : (1 : k ⊗[A] B) ∈ Ideal.span (Set.range t) := by
    rw [hrange_t, hs_top]; trivial
  obtain ⟨A₄, _, _, _, g₄, d₄, hfg₄, hsum₄, hg₄_k⟩ :=
    exists_subalgebra_span_one_of_baseChange A hA t hmem1
  have hgj : ∀ j : Fin m, Algebra.IsStandardSmoothOfRelativeDimension d k
      (Localization.Away ((1 : k) ⊗ₜ[A₄] g₄ j)) := fun j ↦ by
    have htj : Algebra.IsStandardSmoothOfRelativeDimension d k (Localization.Away (t j)) := by
      have h1 := hs_sm (t j) (es j).2
      rw [← IsScalarTower.algebraMap_eq k (k ⊗[A] B) (Localization.Away (t j)),
        RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h1
      exact h1
    exact isStandardSmoothOfRelativeDimension_away_of_algEquiv
      (Algebra.TensorProduct.cancelBaseChange A A₄ k k B) ((1 : k) ⊗ₜ[A₄] g₄ j) (t j)
      ((cancelBaseChange_one_tmul (g₄ j)).trans (hg₄_k j)) d htj
  obtain ⟨A', _, _, _, hA'_fg, hloc₄⟩ :=
    exists_locally_isStandardSmooth_of_span_one A₄ hfg₄ (S := A₄ ⊗[A] B) g₄ d₄ hsum₄ d hgj
  have hAA₄ : A ≤ A₄ := fun a ha ↦ by
    have h1 : ((algebraMap A A₄ ⟨a, ha⟩ : A₄) : k) = a := subalgebra_coe_algebraMap ⟨a, ha⟩
    exact h1 ▸ (algebraMap A A₄ ⟨a, ha⟩).2
  have hA₄A' : A₄ ≤ A' := fun a ha ↦ by
    have h1 : ((algebraMap A₄ A' ⟨a, ha⟩ : A') : k) = a := subalgebra_coe_algebraMap ⟨a, ha⟩
    exact h1 ▸ (algebraMap A₄ A' ⟨a, ha⟩).2
  have hAA' : A ≤ A' := hAA₄.trans hA₄A'
  let : Algebra A A' := (Subalgebra.inclusion hAA').toRingHom.toAlgebra
  have : IsScalarTower ℤ A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A' k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A₄ A' := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₄ A' (algebraMap A A₄ a) : A') : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  exact ⟨A', inferInstance, inferInstance, inferInstance, hA'_fg,
    locally_standardSmooth_of_algEquiv d
      (Algebra.TensorProduct.cancelBaseChange A A₄ A' A' B) hloc₄⟩

end AlgebraSmoothSpreading

section SchemeSmoothSpreading

/-- `Proj I.quotientGrading` is smooth of relative dimension `d` over `Spec R` if and only if each
standard dehomogenized chart ring `R[Y₀, …, Yₙ₋₁] ⧸ I|_{Xᵢ = 1}` is locally standard smooth of
relative dimension `d` over `R`. -/
theorem smoothOfRelativeDimension_projQuotient_iff (R : Type u) [CommRing R] {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (d : ℕ) :
    SmoothOfRelativeDimension d (Proj I.quotientGrading ↘ Spec (.of R)) ↔
      ∀ i : Fin (N + 1), RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
        (algebraMap R (MvPolynomial (Fin N) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i))) := by
  let 𝒰₀ := Proj.affineOpenCoverOfIrrelevantLESpan I.quotientGrading
    (fun i ↦ Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) I.mk_X_mem_quotientGrading
    (fun _ ↦ one_pos) I.irrelevant_le_span_range_mk_X
  have : ∀ i, IsAffine (𝒰₀.openCover.X i) := fun _ ↦ inferInstanceAs (IsAffine (Spec _))
  rw [HasRingHomProperty.iff_of_source_openCover
    (P := @SmoothOfRelativeDimension.{u} d) 𝒰₀.openCover]
  refine forall_congr' fun i ↦ ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension.{u} d)]
  change SmoothOfRelativeDimension d
      (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
        (I.mk_X_mem_quotientGrading i) one_pos ≫ (Proj I.quotientGrading ↘ Spec (.of R))) ↔ _
  rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} d)]
  let e := I.awayEquivDehomogenize i
  exact ⟨locally_standardSmooth_of_algEquiv d e, locally_standardSmooth_of_algEquiv d e.symm⟩

private theorem locally_standardSmooth_chartRing_of_tensor {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (i : Fin (N + 1)) (d : ℕ)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap S
        (S ⊗[R] (MvPolynomial (Fin N) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i))))) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap S (MvPolynomial (Fin N) S ⧸
        (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i))) :=
  locally_standardSmooth_of_algEquiv d (chartRingBaseChangeEquiv R S I i) h

private theorem locally_standardSmooth_chartRing_baseChange {R S T : Type u} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {N : ℕ} (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (i : Fin (N + 1)) (d : ℕ)
    (hS : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap S (MvPolynomial (Fin N) S ⧸
        (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i)))) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap T (MvPolynomial (Fin N) T ⧸
        (homogeneousIdealBaseChange R T I).toIdeal.map (TauCeti.dehomogenize i))) := by
  have hBC : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap T (T ⊗[S] (MvPolynomial (Fin N) S ⧸
        (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i)))) :=
    (RingHom.locally_isStableUnderBaseChange
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso
      (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange d)).tensorProduct T hS
  have hcomp := locally_standardSmooth_chartRing_of_tensor (R := S) (S := T)
    (homogeneousIdealBaseChange R S I) i d hBC
  rwa [homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I] at hcomp

/-- If the base change of `Proj I.quotientGrading` to `k` is smooth of relative dimension `d`,
then it is already smooth of relative dimension `d` over some finitely generated `ℤ`-subalgebra
`A' ⊆ k` containing `A`. -/
theorem exists_smoothOfRelativeDimension_subalgebra {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (d : ℕ)
    (hsm : SmoothOfRelativeDimension d
      (Proj (homogeneousIdealBaseChange A k I).quotientGrading ↘ Spec (.of k))) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧ SmoothOfRelativeDimension d
        (Proj (homogeneousIdealBaseChange A A' I).quotientGrading ↘ Spec (.of A')) := by
  have hcharts := (smoothOfRelativeDimension_projQuotient_iff k
    (homogeneousIdealBaseChange A k I) d).mp hsm
  have hstep : ∀ i : Fin (N + 1),
      ∃ (F : Subalgebra ℤ k) (_ : Algebra A F) (_ : IsScalarTower ℤ A F)
        (_ : IsScalarTower A F k),
        F.FG ∧
          RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
            (algebraMap F (MvPolynomial (Fin N) F ⧸
              (homogeneousIdealBaseChange A F I).toIdeal.map (TauCeti.dehomogenize i))) := by
    intro i
    let B := MvPolynomial (Fin N) A ⧸ I.toIdeal.map (TauCeti.dehomogenize i)
    have : Algebra.FiniteType A B :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A _) Ideal.Quotient.mk_surjective
    have hBk : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
        (algebraMap k (k ⊗[A] B)) :=
      locally_standardSmooth_of_algEquiv d (chartRingBaseChangeEquiv A k I i).symm (hcharts i)
    obtain ⟨F, _, _, _, hF_fg, hBF⟩ :=
      exists_locally_isStandardSmooth_of_baseChange A hA (B := B) d hBk
    exact ⟨F, inferInstance, inferInstance, inferInstance, hF_fg,
      locally_standardSmooth_chartRing_of_tensor (R := A) (S := F) I i d hBF⟩
  choose F hAlgF hZF hKF hF_fg hF_loc using hstep
  obtain ⟨A', hA'_fg, hAA', hFA'⟩ := exists_sup_fin_subalgebra A hA F hF_fg
  let : Algebra A A' := (Subalgebra.inclusion hAA').toRingHom.toAlgebra
  have : IsScalarTower ℤ A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A' k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨A', inferInstance, inferInstance, inferInstance, hA'_fg, ?_⟩
  rw [smoothOfRelativeDimension_projQuotient_iff A' (homogeneousIdealBaseChange A A' I) d]
  intro i
  let : Algebra A (F i) := hAlgF i
  have : IsScalarTower A (F i) k := hKF i
  let : Algebra (F i) A' := (Subalgebra.inclusion (hFA' i)).toRingHom.toAlgebra
  have : IsScalarTower A (F i) A' := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A (F i) a : F i) : k)
    exact (subalgebra_coe_algebraMap a).symm
  exact locally_standardSmooth_chartRing_baseChange (R := A) (S := F i) (T := A') I i d (hF_loc i)

/-- Pullback of an invertible sheaf whose `m`-th power is very ample along a base-change pullback
square has very ample `m`-th power. -/
theorem isVeryAmple_pullback_npow {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] (f : Y ⟶ X)
    (H : IsPullback f (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (L : InvertibleSheaf X) (m : ℕ) (hL : (L.npow m).IsVeryAmple R) :
    (((InvertibleSheaf.pullback f).obj L).npow m).IsVeryAmple S := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, InvertibleSheaf.mk_npow]
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj L) ^ m =
      LineBundleClass.pullback f (LineBundleClass.mk (L.npow m)) := by
    rw [InvertibleSheaf.mk_npow, lineBundleClass_pullback_pow, LineBundleClass.pullback_mk]
  rw [hmk]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hL).of_isPullback_algebraMap H

private lemma pullback_comp_trans_eq' {X₀ X₁ X₂ X₃ X : Scheme.{u}} (g₁ : X₁ ⟶ X₀) (g₂ : X₂ ⟶ X₁)
    (g₀ : X₃ ⟶ X₀) (eI : X₂ ≅ X₃) (e₀ : X₃ ≅ X) (hcomp : g₂ ≫ g₁ = eI.hom ≫ g₀)
    (L₀ : InvertibleSheaf X₀) (L : InvertibleSheaf X)
    (hL₀ : LineBundleClass.pullback g₀ (LineBundleClass.mk L₀) =
      LineBundleClass.pullback e₀.hom (LineBundleClass.mk L)) :
    LineBundleClass.pullback g₂ (LineBundleClass.mk ((InvertibleSheaf.pullback g₁).obj L₀)) =
      LineBundleClass.pullback (eI ≪≫ e₀).hom (LineBundleClass.mk L) := by
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hcomp,
    ← LineBundleClass.pullback_comp, hL₀, LineBundleClass.pullback_comp, Iso.trans_hom]

private theorem smoothProjectiveSpread_baseChange {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ) (L : InvertibleSheaf X)
    (A B : Subalgebra ℤ k) [Algebra A B] [IsScalarTower A B k]
    {N : ℕ} (IA : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (hsmA : SmoothOfRelativeDimension d (Proj IA.quotientGrading ↘ Spec (.of A)))
    (LA : InvertibleSheaf (Proj IA.quotientGrading)) (m : ℕ)
    (hLA_va : (LA.npow m).IsVeryAmple A)
    (e : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅ X)
    (he_over : e.hom.IsOver (Spec (.of k)))
    (hLA_eq : LineBundleClass.pullback (projQuotientBaseChange A k IA) (LineBundleClass.mk LA) =
      LineBundleClass.pullback e.hom (LineBundleClass.mk L)) :
    let IB := homogeneousIdealBaseChange A B IA
    let LB := (InvertibleSheaf.pullback (projQuotientBaseChange A B IA)).obj LA
    SmoothOfRelativeDimension d (Proj IB.quotientGrading ↘ Spec (.of B)) ∧
      (LB.npow m).IsVeryAmple B ∧
      ∃ eB : Proj (homogeneousIdealBaseChange B k IB).quotientGrading ≅ X,
        eB.hom.IsOver (Spec (.of k)) ∧
          LineBundleClass.pullback (projQuotientBaseChange B k IB) (LineBundleClass.mk LB) =
            LineBundleClass.pullback eB.hom (LineBundleClass.mk L) := by
  let IB := homogeneousIdealBaseChange A B IA
  let π := projQuotientBaseChange A B IA
  have hpb := isPullback_projQuotientBaseChange A B IA
  have hsmB : SmoothOfRelativeDimension d (Proj IB.quotientGrading ↘ Spec (.of B)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} d) hpb hsmA
  let LB : InvertibleSheaf (Proj IB.quotientGrading) := (InvertibleSheaf.pullback π).obj LA
  have hLB_va : (LB.npow m).IsVeryAmple B := isVeryAmple_pullback_npow π hpb LA m hLA_va
  let eI : Proj (homogeneousIdealBaseChange B k IB).quotientGrading ≅
      Proj (homogeneousIdealBaseChange A k IA).quotientGrading :=
    eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
      (homogeneousIdealBaseChange_comp (R := A) (S := B) (T := k) IA))
  have heI_over : eI.hom.IsOver (Spec (.of k)) :=
    ⟨eqToIso_over_projQuotient (homogeneousIdealBaseChange_comp (R := A) (S := B) (T := k) IA)⟩
  let eB := eI ≪≫ e
  have heB_over : eB.hom.IsOver (Spec (.of k)) :=
    ⟨by rw [Iso.trans_hom, Category.assoc, comp_over e.hom, comp_over eI.hom]⟩
  exact ⟨hsmB, hLB_va, eB, heB_over,
    pullback_comp_trans_eq' π (projQuotientBaseChange B k IB) (projQuotientBaseChange A k IA)
      eI e (projQuotientBaseChange_comp (R := A) (S := B) (T := k) IA) LA L hLA_eq⟩

/-- Given a smooth projective spread of `(X, L)` over a smooth finitely generated `ℤ`-subalgebra
`A ⊆ k` and any nonzero element `f : A`, localizing away from `f` produces a smooth finitely
generated `ℤ`-subalgebra `B ⊆ k` with `IsLocalization.Away f B` to which the smooth projective
model, polarization, and `k`-isomorphism extend. -/
theorem exists_smoothProjectiveSpread_adjoinInv {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ) (L : InvertibleSheaf X)
    (A : Subalgebra ℤ k) (hA : A.FG) [Algebra.Smooth ℤ A]
    {N : ℕ} (IA : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (hsmA : SmoothOfRelativeDimension d (Proj IA.quotientGrading ↘ Spec (.of A)))
    (LA : InvertibleSheaf (Proj IA.quotientGrading)) (m : ℕ)
    (hLA_va : (LA.npow m).IsVeryAmple A)
    (e : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅ X)
    (he_over : e.hom.IsOver (Spec (.of k)))
    (hLA_eq : LineBundleClass.pullback (projQuotientBaseChange A k IA) (LineBundleClass.mk LA) =
      LineBundleClass.pullback e.hom (LineBundleClass.mk L))
    {f : A} (hf : f ≠ 0) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k),
      B.FG ∧ Algebra.Smooth ℤ B ∧ IsLocalization.Away f B ∧
      ∃ (IB : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
        (_ : SmoothOfRelativeDimension d (Proj IB.quotientGrading ↘ Spec (.of B)))
        (LB : InvertibleSheaf (Proj IB.quotientGrading))
        (_ : (LB.npow m).IsVeryAmple B)
        (eB : Proj (homogeneousIdealBaseChange B k IB).quotientGrading ≅ X),
        eB.hom.IsOver (Spec (.of k)) ∧
          LineBundleClass.pullback (projQuotientBaseChange B k IB) (LineBundleClass.mk LB) =
            LineBundleClass.pullback eB.hom (LineBundleClass.mk L) := by
  obtain ⟨B, _, _, _, hB_fg, hlocB⟩ := exists_adjoinInv A hA hf
  have : IsLocalization.Away f B := hlocB
  have : Algebra.IsStandardSmooth A B := Algebra.IsStandardSmooth.localization_away f
  have : Algebra.Smooth A B := inferInstance
  have hB_sm : Algebra.Smooth ℤ B := Algebra.Smooth.comp ℤ A B
  obtain ⟨hsmB, hLB_va, eB, heB_over, hLB_eq⟩ :=
    smoothProjectiveSpread_baseChange X d L A B IA hsmA LA m hLA_va e he_over hLA_eq
  exact ⟨B, inferInstance, inferInstance, inferInstance, hB_fg, hB_sm, hlocB,
    homogeneousIdealBaseChange A B IA, hsmB,
    (InvertibleSheaf.pullback (projQuotientBaseChange A B IA)).obj LA, hLB_va,
    eB, heB_over, hLB_eq⟩

private theorem exists_smooth_sup_subalgebra {k : Type u} [Field k] [CharZero k]
    (A₀ A₁ : Subalgebra ℤ k) (hA₀ : A₀.FG) (hA₁ : A₁.FG) :
    ∃ (A : Subalgebra ℤ k) (_ : Algebra A₀ A) (_ : Algebra A₁ A)
      (_ : IsScalarTower ℤ A₀ A) (_ : IsScalarTower A₀ A k) (_ : IsScalarTower A₁ A k),
      A₀ ≤ A ∧ A.FG ∧ Algebra.Smooth ℤ A := by
  obtain ⟨A₂, _, _, _, _, _, _, hA₂⟩ := exists_sup_subalgebra A₀ A₁ hA₀ hA₁
  obtain ⟨A, _, _, _, hA, hAsm, _⟩ := exists_smooth_subalgebra A₂ hA₂
  have hA₀A₂ : A₀ ≤ A₂ := fun x hx ↦ by
    have h1 : ((algebraMap A₀ A₂ ⟨x, hx⟩ : A₂) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap A₀ A₂ ⟨x, hx⟩).2
  have hA₁A₂ : A₁ ≤ A₂ := fun x hx ↦ by
    have h1 : ((algebraMap A₁ A₂ ⟨x, hx⟩ : A₂) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap A₁ A₂ ⟨x, hx⟩).2
  have hA₂A : A₂ ≤ A := fun x hx ↦ by
    have h1 : ((algebraMap A₂ A ⟨x, hx⟩ : A) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap A₂ A ⟨x, hx⟩).2
  have hA₀A : A₀ ≤ A := hA₀A₂.trans hA₂A
  have hA₁A : A₁ ≤ A := hA₁A₂.trans hA₂A
  let : Algebra A₀ A := (Subalgebra.inclusion hA₀A).toRingHom.toAlgebra
  let : Algebra A₁ A := (Subalgebra.inclusion hA₁A).toRingHom.toAlgebra
  exact ⟨A, inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    hA₀A, hA, hAsm⟩

/-- **Spreading out a smooth projective scheme with an ample line bundle**: given a smooth
projective scheme `X` of relative dimension `d` over a characteristic-zero field `k` and an ample
invertible sheaf `L` on `X`, there exist a smooth finitely generated `ℤ`-subalgebra `A ⊆ k`, a
homogeneous ideal `I` over `A` with `Proj I.quotientGrading` smooth of relative dimension `d`
over `Spec A`, an invertible sheaf `L_A` with `(L_A.npow m)` very ample over `A` for some
`m ≥ 1`, and a `k`-scheme isomorphism `Proj I_k.quotientGrading ≅ X` matching `L_A` with `L` in
`Pic`. -/
theorem exists_smoothProjectiveSpread {k : Type u} [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ (A : Subalgebra ℤ k) (_ : A.FG) (_ : Algebra.Smooth ℤ A) (N : ℕ)
      (IA : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      (_ : SmoothOfRelativeDimension d (Proj IA.quotientGrading ↘ Spec (.of A)))
      (LA : InvertibleSheaf (Proj IA.quotientGrading)) (m : ℕ) (_ : 1 ≤ m)
      (_ : (LA.npow m).IsVeryAmple A)
      (e : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅ X),
      e.hom.IsOver (Spec (.of k)) ∧
        LineBundleClass.pullback (projQuotientBaseChange A k IA) (LineBundleClass.mk LA) =
          LineBundleClass.pullback e.hom (LineBundleClass.mk L) := by
  obtain ⟨A₀, hA₀, N, I₀, L₀, m, hm, hL₀_va, e₀, he₀_over, hL₀_eq⟩ :=
    exists_projectiveLineBundleSpread (k := k) X L hL
  have hsm_k : SmoothOfRelativeDimension d
      (Proj (homogeneousIdealBaseChange A₀ k I₀).quotientGrading ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} d)
      (IsPullback.of_horiz_isIso (fst := e₀.hom)
        (snd := Proj (homogeneousIdealBaseChange A₀ k I₀).quotientGrading ↘ Spec (.of k))
        (f := X ↘ Spec (.of k)) (g := 𝟙 (Spec (.of k)))
        ⟨by rw [Category.comp_id, comp_over e₀.hom (Spec (.of k))]⟩)
      inferInstance
  obtain ⟨A₁, _, _, _, hA₁, hsm₁⟩ :=
    exists_smoothOfRelativeDimension_subalgebra A₀ hA₀ I₀ d hsm_k
  obtain ⟨A, _, _, _, hA, hAsm, _⟩ := exists_smooth_subalgebra A₁ hA₁
  have hA₀A₁ : A₀ ≤ A₁ := fun x hx ↦ by
    have h1 : ((algebraMap A₀ A₁ ⟨x, hx⟩ : A₁) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap A₀ A₁ ⟨x, hx⟩).2
  have hA₁A : A₁ ≤ A := fun x hx ↦ by
    have h1 : ((algebraMap A₁ A ⟨x, hx⟩ : A) : k) = x := subalgebra_coe_algebraMap ⟨x, hx⟩
    exact h1 ▸ (algebraMap A₁ A ⟨x, hx⟩).2
  have hA₀A : A₀ ≤ A := hA₀A₁.trans hA₁A
  let : Algebra A₀ A := (Subalgebra.inclusion hA₀A).toRingHom.toAlgebra
  have : IsScalarTower A₀ A k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A₀ A₁ A := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₁ A (algebraMap A₀ A₁ a) : A) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  let IA := homogeneousIdealBaseChange A₀ A I₀
  let I₁ := homogeneousIdealBaseChange A₀ A₁ I₀
  have hIA_eq : homogeneousIdealBaseChange A₁ A I₁ = IA :=
    homogeneousIdealBaseChange_comp (R := A₀) (S := A₁) (T := A) I₀
  have hsmA : SmoothOfRelativeDimension d (Proj IA.quotientGrading ↘ Spec (.of A)) := by
    have hsm_comp : SmoothOfRelativeDimension d
        (Proj (homogeneousIdealBaseChange A₁ A I₁).quotientGrading ↘ Spec (.of A)) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} d)
        (isPullback_projQuotientBaseChange A₁ A I₁) hsm₁
    rwa [hIA_eq] at hsm_comp
  let π₀A := projQuotientBaseChange A₀ A I₀
  let LA : InvertibleSheaf (Proj IA.quotientGrading) := (InvertibleSheaf.pullback π₀A).obj L₀
  have hLA_va : (LA.npow m).IsVeryAmple A :=
    isVeryAmple_pullback_npow π₀A (isPullback_projQuotientBaseChange A₀ A I₀) L₀ m hL₀_va
  let eI : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅
      Proj (homogeneousIdealBaseChange A₀ k I₀).quotientGrading :=
    eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
      (homogeneousIdealBaseChange_comp (R := A₀) (S := A) (T := k) I₀))
  have heI_over : eI.hom.IsOver (Spec (.of k)) :=
    ⟨eqToIso_over_projQuotient (homogeneousIdealBaseChange_comp (R := A₀) (S := A) (T := k) I₀)⟩
  let e := eI ≪≫ e₀
  have he_over : e.hom.IsOver (Spec (.of k)) :=
    ⟨by rw [Iso.trans_hom, Category.assoc, comp_over e₀.hom, comp_over eI.hom]⟩
  exact ⟨A, hA, hAsm, N, IA, hsmA, LA, m, hm, hLA_va, e, he_over,
    pullback_comp_trans_eq' π₀A (projQuotientBaseChange A k IA) (projQuotientBaseChange A₀ k I₀)
      eI e₀ (projQuotientBaseChange_comp (R := A₀) (S := A) (T := k) I₀) L₀ L hL₀_eq⟩

/-- **Spreading out a smooth projective scheme with an ample line bundle over a subalgebra**: given
a finitely generated `ℤ`-subalgebra `A₀ ⊆ k`, a smooth projective scheme `X` of relative dimension
`d` over a characteristic-zero field `k`, and an ample invertible sheaf `L` on `X`, there exist a
smooth finitely generated `ℤ`-subalgebra `A ⊆ k` containing `A₀`, a homogeneous ideal `I` over `A`
with `Proj I.quotientGrading` smooth of relative dimension `d` over `Spec A`, an invertible sheaf
`L_A` with `(L_A.npow m)` very ample over `A` for some `m ≥ 1`, and a `k`-scheme isomorphism
`Proj I_k.quotientGrading ≅ X` matching `L_A` with `L` in `Pic`. -/
theorem exists_smoothProjectiveSpread_over {k : Type u} [Field k] [CharZero k]
    (A₀ : Subalgebra ℤ k) (hA₀ : A₀.FG)
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ (A : Subalgebra ℤ k) (_ : Algebra A₀ A) (_ : IsScalarTower ℤ A₀ A)
      (_ : IsScalarTower A₀ A k) (_ : A.FG) (_ : Algebra.Smooth ℤ A) (N : ℕ)
      (IA : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      (_ : SmoothOfRelativeDimension d (Proj IA.quotientGrading ↘ Spec (.of A)))
      (LA : InvertibleSheaf (Proj IA.quotientGrading)) (m : ℕ) (_ : 1 ≤ m)
      (_ : (LA.npow m).IsVeryAmple A)
      (e : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅ X),
      A₀ ≤ A ∧ e.hom.IsOver (Spec (.of k)) ∧
        LineBundleClass.pullback (projQuotientBaseChange A k IA) (LineBundleClass.mk LA) =
          LineBundleClass.pullback e.hom (LineBundleClass.mk L) := by
  obtain ⟨A₁, hA₁, _, N, I₁, hsm₁, L₁, m, hm, hL₁_va, e₁, he₁_over, hL₁_eq⟩ :=
    exists_smoothProjectiveSpread (k := k) X d L hL
  obtain ⟨A, _, _, _, _, _, hA₀A, hA, hAsm⟩ := exists_smooth_sup_subalgebra A₀ A₁ hA₀ hA₁
  obtain ⟨hsmA, hLA_va, e, he_over, hL_eq⟩ :=
    smoothProjectiveSpread_baseChange X d L A₁ A I₁ hsm₁ L₁ m hL₁_va e₁ he₁_over hL₁_eq
  exact ⟨A, inferInstance, inferInstance, inferInstance, hA, hAsm, N,
    homogeneousIdealBaseChange A₁ A I₁, hsmA,
    (InvertibleSheaf.pullback (projQuotientBaseChange A₁ A I₁)).obj L₁, m, hm, hLA_va,
    e, hA₀A, he_over, hL_eq⟩

end SchemeSmoothSpreading

end PaperLib.AlgebraicGeometry

end
