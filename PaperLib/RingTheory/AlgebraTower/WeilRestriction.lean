/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.WeilRestriction.Semilinear

/-!
# Rational Points, Isomorphism Transport, Adjunction Diagonal, and Boundary Identifications

Let `A` be a commutative ring, `B` a finite projective `A`-algebra, and `C` a `B`-algebra.
Building on `TauCeti.RingTheory.WeilRestriction.Basic` and
`TauCeti.RingTheory.WeilRestriction.Semilinear`, this module develops the adjunction calculus of
`TauCeti.Algebra.WeilRestriction`:

1. **Algebraic rational points**: `pointsEquiv` identifies `A`-points
   `WeilRestriction A B C →ₐ[A] A` with `B`-points `C →ₐ[B] B`, evaluates inverse rational points
   on universal coefficients, and descends fixed rational points under compatible monoid actions.
2. **Source isomorphism transport and two-sided congruence**: `mapAlgEquiv` upgrades covariant
   functoriality to `B`-algebra isomorphisms `C ≃ₐ[B] D`, while `congrAlgEquiv` transports Weil
   restrictions across pairs `(eB : B₁ ≃ₐ[A] B₂, eC : C₁ ≃+* C₂)` between distinct base and
   source types (generalizing `TauCeti.Algebra.WeilRestriction.semilinearEquiv` and specializing to
   `baseCongrAlgEquiv`).
3. **Adjunction diagonal homomorphism**: for an `A`-algebra `D`, `diagonalAlgHom` classifies
   `AlgHom.id B (B ⊗[A] D)`, evaluates universal coefficients via
   `diagonalAlgHom A B D (universalCoefficient φ (b ⊗ₜ d)) = φ b • d`, and is surjective whenever
   `A → B` admits an `A`-linear retraction `φ 1 = 1` (geometrically a closed immersion
   `Spec D ↪ Res_{B/A}(Spec (B ⊗[A] D))`, contrasted with non-injectivity over `ℤ`, `ℤ × ℤ`, and
   `Polynomial ℤ`).
4. **Boundary identifications**: trivial-base isomorphism `selfAlgEquiv`
   (`Res_{A/A}(C) ≃ₐ[A] C`), terminal-source isomorphism `terminalAlgEquiv`
   (`Res_{B/A}(B) ≃ₐ[A] A`), subsingleton-base isomorphism `subsingletonBaseAlgEquiv`
   (`Res_{0/A}(C) ≃ₐ[A] A`, hence nontrivial whenever `A` is nontrivial even if `C` is
   subsingleton), and subsingleton collapse `subsingleton_of_subsingleton_of_retraction` when `C` is
   subsingleton and `A → B` admits an `A`-linear retraction.

## Main definitions

* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.pointsEquiv`: bijection between `A`-points
  `WeilRestriction A B C →ₐ[A] A` and `B`-points `C →ₐ[B] B`.
* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.mapAlgEquiv`: `A`-algebra isomorphism induced
  by a `B`-algebra isomorphism `C ≃ₐ[B] D`.
* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.congrAlgEquiv`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.baseCongrAlgEquiv`: two-sided semilinear
  congruence across distinct base algebras `B₁ ≃ₐ[A] B₂`.
* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.diagonalAlgHom`: adjunction diagonal
  homomorphism `WeilRestriction A B (B ⊗[A] D) →ₐ[A] D`.
* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.selfAlgEquiv`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.terminalAlgEquiv`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.subsingletonBaseAlgEquiv`: canonical boundary
  isomorphisms when `B = A`, `C = B`, or `Subsingleton B`.

## Main results

* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.pointsEquiv_symm_universalCoefficient`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.pointsEquiv_comp_map`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.pointsEquiv_comp_inducedAction_eq_iff`:
  universal-coefficient evaluation, functoriality, and equivariant fixed-point descent for rational
  points.
* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.diagonalAlgHom_universalCoefficient`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.diagonalAlgHom_comp_map_lTensor`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.diagonalAlgHom_surjective_of_retraction`:
  evaluation, naturality, and closed-immersion surjectivity of the adjunction diagonal under a
  retraction.
* Explicit separation over `ℤ`, `ℤ × ℤ`, and `Polynomial ℤ` showing surjectivity without
  injectivity (`surjective_diagonalAlgHom_int_prod_polynomial`,
  `not_injective_diagonalAlgHom_int_prod_polynomial`).
* `PaperLib.RingTheory.AlgebraTower.WeilRestriction.nontrivial_of_subsingleton_base`,
  `PaperLib.RingTheory.AlgebraTower.WeilRestriction.subsingleton_of_subsingleton_of_retraction`:
  nontriviality under a subsingleton base and collapse under a subsingleton source with retraction.

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models* (1990), Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **21**, Springer-Verlag, Berlin, Section 7.6.
* B. Conrad, O. Gabber, and G. Prasad, *Pseudo-reductive Groups* (2015), 2nd ed., New Mathematical
  Monographs **26**, Cambridge University Press, Cambridge, Appendix A.5.
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local. II. Schémas en groupes. Existence
  d'une donnée radicielle valuée* (1984), Publications Mathématiques de l'IHÉS **60**, Section 1.5.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 05Y8.

## Tags

Weil restriction, restriction of scalars, rational points, adjunction diagonal, closed immersion
-/

public section

noncomputable section

open Algebra TensorProduct

namespace PaperLib.RingTheory.AlgebraTower.WeilRestriction

open TauCeti.Algebra (WeilRestriction)
open TauCeti.Algebra.WeilRestriction

/-! ### 1. Algebraic Rational Points and Equivariant Fixed-Point Descent -/

section RationalPoints

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- **Algebraic rational points of the Weil restriction.** For a finite projective `A`-algebra `B`
and a `B`-algebra `C`, `A`-algebra homomorphisms `WeilRestriction A B C →ₐ[A] A`
correspond bijectively to `B`-algebra homomorphisms `C →ₐ[B] B` via `homEquiv` followed by the
right tensor unitor `B ⊗[A] A ≃ₐ[B] B`. -/
def pointsEquiv : (WeilRestriction A B C →ₐ[A] A) ≃ (C →ₐ[B] B) :=
  (homEquiv A B C A).trans <|
    AlgEquiv.arrowCongr (AlgEquiv.refl : C ≃ₐ[B] C) (Algebra.TensorProduct.rid A B B)

variable {A B C}

/-- Evaluating `pointsEquiv A B C x` at `c : C` applies the right tensor unitor `B ⊗[A] A ≃ₐ[B] B`
to `homEquiv A B C A x c`. -/
@[simp, grind =]
theorem pointsEquiv_apply (x : WeilRestriction A B C →ₐ[A] A) (c : C) :
    pointsEquiv A B C x c = Algebra.TensorProduct.rid A B B (homEquiv A B C A x c) := by
  rw [pointsEquiv]
  rfl

/-- The `A`-point attached to `y : C →ₐ[B] B` classifies `c ↦ y c ⊗ₜ 1` under `homEquiv`. -/
theorem homEquiv_pointsEquiv_symm (y : C →ₐ[B] B) :
    homEquiv A B C A ((pointsEquiv A B C).symm y) =
      (Algebra.TensorProduct.rid A B B).symm.toAlgHom.comp y := by
  rw [pointsEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  ext c
  simp

/-- Evaluating `homEquiv` of `(pointsEquiv A B C).symm y` at `c` gives `y c ⊗ₜ 1`. -/
@[grind =]
theorem homEquiv_pointsEquiv_symm_apply (y : C →ₐ[B] B) (c : C) :
    homEquiv A B C A ((pointsEquiv A B C).symm y) c = y c ⊗ₜ[A] 1 := by
  have h := DFunLike.congr_fun (homEquiv_pointsEquiv_symm (A := A) (B := B) (C := C) y) c
  simpa using h

/-- Applying `id_B ⊗ (pointsEquiv A B C).symm y` to `universalPoint A B C c` yields `y c ⊗ₜ 1`. -/
@[simp, grind =]
theorem lTensor_pointsEquiv_symm_universalPoint (y : C →ₐ[B] B) (c : C) :
    Algebra.TensorProduct.lTensor (S := B) B ((pointsEquiv A B C).symm y)
      (universalPoint A B C c) = y c ⊗ₜ[A] 1 := by
  simpa only [homEquiv_apply, AlgHom.comp_apply] using
    homEquiv_pointsEquiv_symm_apply (A := A) (B := B) (C := C) y c

/-- Evaluating `(pointsEquiv A B C).symm y` on `universalCoefficient φ c` gives `φ (y c)`. -/
@[simp, grind =]
theorem pointsEquiv_symm_universalCoefficient (y : C →ₐ[B] B) (φ : Module.Dual A B) (c : C) :
    (pointsEquiv A B C).symm y (universalCoefficient φ c) = φ (y c) := by
  rw [map_universalCoefficient, homEquiv_pointsEquiv_symm_apply]
  simp

/-- **Functoriality of `pointsEquiv` in the source algebra.** Precomposing an `A`-point with
`map A B f` corresponds to precomposing the classified `B`-point with `f`. -/
theorem pointsEquiv_comp_map {D : Type*} [CommRing D] [Algebra B D]
    (f : C →ₐ[B] D) (x : WeilRestriction A B D →ₐ[A] A) :
    pointsEquiv A B C (x.comp (map A B f)) = (pointsEquiv A B D x).comp f := by
  ext c
  rw [pointsEquiv_apply, homEquiv_comp_map, AlgHom.comp_apply, AlgHom.comp_apply, pointsEquiv_apply]

/-- **Rational fixed-point descent.** Under compatible actions `ρB` of a monoid `Γ` on `B` by
`A`-algebra automorphisms and `ρC` on `C` by ring automorphisms, an `A`-point
`x : WeilRestriction A B C →ₐ[A] A` is fixed by `inducedAction ρB ρC h γ` if and only if its
classified `B`-point `y = pointsEquiv A B C x` is `γ`-equivariant. -/
theorem pointsEquiv_comp_inducedAction_eq_iff {Γ : Type*} [Monoid Γ]
    (ρB : Γ →* (B ≃ₐ[A] B)) (ρC : Γ →* RingAut C)
    (h : ∀ γ b, ρC γ (algebraMap B C b) = algebraMap B C (ρB γ b))
    (γ : Γ) (x : WeilRestriction A B C →ₐ[A] A) :
    x.comp (inducedAction ρB ρC h γ : WeilRestriction A B C →ₐ[A] WeilRestriction A B C) = x ↔
      ∀ c, pointsEquiv A B C x (ρC γ c) = ρB γ (pointsEquiv A B C x c) := by
  rw [comp_inducedAction_eq_iff]
  refine forall_congr' fun c ↦ ?_
  have hx : ∀ z : C, homEquiv A B C A x z = pointsEquiv A B C x z ⊗ₜ[A] (1 : A) := fun z ↦ by
    have hz := homEquiv_pointsEquiv_symm_apply (A := A) (B := B) (C := C) (pointsEquiv A B C x) z
    rw [Equiv.symm_apply_apply] at hz
    exact hz
  have hr : Algebra.TensorProduct.rTensor A ((ρB γ : B →ₐ[A] B))
      (pointsEquiv A B C x c ⊗ₜ[A] (1 : A)) = ρB γ (pointsEquiv A B C x c) ⊗ₜ[A] (1 : A) := by
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]
  rw [hx (ρC γ c), hx c, hr]
  exact ⟨fun hEq ↦ by simpa using congrArg (Algebra.TensorProduct.rid A B B) hEq,
    fun hEq ↦ congrArg (· ⊗ₜ[A] (1 : A)) hEq⟩

end RationalPoints

/-! ### 2. Functoriality on Algebra Isomorphisms and Two-Sided Semilinear Congruence -/

section MapAlgEquiv

variable (A B : Type*) {C D E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [CommRing E] [Algebra A B] [Algebra B C] [Algebra B D] [Algebra B E]
  [Module.Finite A B] [Module.Projective A B]

/-- **Functoriality of the Weil restriction on `B`-algebra isomorphisms.** A `B`-algebra
isomorphism `e : C ≃ₐ[B] D` induces an `A`-algebra isomorphism of Weil restrictions with forward
homomorphism `map A B e.toAlgHom` and inverse `map A B e.symm.toAlgHom`. -/
def mapAlgEquiv (e : C ≃ₐ[B] D) : WeilRestriction A B C ≃ₐ[A] WeilRestriction A B D :=
  AlgEquiv.ofAlgHom (map A B e.toAlgHom) (map A B e.symm.toAlgHom)
    (by rw [← TauCeti.Algebra.WeilRestriction.map_comp, e.comp_symm,
      TauCeti.Algebra.WeilRestriction.map_id])
    (by rw [← TauCeti.Algebra.WeilRestriction.map_comp, e.symm_comp,
      TauCeti.Algebra.WeilRestriction.map_id])

variable {A B}

/-- Coercing `mapAlgEquiv A B e` to an `A`-algebra homomorphism yields `map A B e.toAlgHom`. -/
@[simp, grind =]
theorem mapAlgEquiv_toAlgHom (e : C ≃ₐ[B] D) :
    (mapAlgEquiv A B e : WeilRestriction A B C →ₐ[A] WeilRestriction A B D) =
      map A B e.toAlgHom := by
  rw [mapAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- Applying `mapAlgEquiv A B e` evaluates `map A B e.toAlgHom`. -/
@[simp, grind =]
theorem mapAlgEquiv_apply (e : C ≃ₐ[B] D) (x : WeilRestriction A B C) :
    mapAlgEquiv A B e x = map A B e.toAlgHom x :=
  DFunLike.congr_fun (mapAlgEquiv_toAlgHom e) x

/-- The inverse of `mapAlgEquiv A B e` is `mapAlgEquiv A B e.symm`. -/
@[simp, grind =]
theorem mapAlgEquiv_symm (e : C ≃ₐ[B] D) :
    (mapAlgEquiv A B e).symm = mapAlgEquiv A B e.symm :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `mapAlgEquiv` sends the identity `B`-algebra equivalence to the identity. -/
@[simp, grind =]
theorem mapAlgEquiv_refl :
    mapAlgEquiv A B (AlgEquiv.refl : C ≃ₐ[B] C) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ by simp [mapAlgEquiv_apply]

/-- `mapAlgEquiv` respects composition of `B`-algebra isomorphisms. -/
theorem mapAlgEquiv_trans (e₁ : C ≃ₐ[B] D) (e₂ : D ≃ₐ[B] E) :
    mapAlgEquiv A B (e₁.trans e₂) = (mapAlgEquiv A B e₁).trans (mapAlgEquiv A B e₂) :=
  AlgEquiv.ext fun x ↦ by
    rw [mapAlgEquiv_apply, AlgEquiv.trans_apply, mapAlgEquiv_apply, mapAlgEquiv_apply]
    change map A B (e₂.toAlgHom.comp e₁.toAlgHom) x = _
    rw [TauCeti.Algebra.WeilRestriction.map_comp, AlgHom.comp_apply]

/-- Precomposing a `T`-point with `mapAlgEquiv A B e` precomposes its classified point with `e`. -/
theorem homEquiv_comp_mapAlgEquiv {T : Type*} [CommRing T] [Algebra A T]
    (e : C ≃ₐ[B] D) (g : WeilRestriction A B D →ₐ[A] T) :
    homEquiv A B C T (g.comp (mapAlgEquiv A B e).toAlgHom) =
      (homEquiv A B D T g).comp e.toAlgHom := by
  rw [mapAlgEquiv_toAlgHom, homEquiv_comp_map]

end MapAlgEquiv

section CongrTwistHelper

variable {A B₁ B₂ C₁ C₂ T : Type*}
  [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing C₁] [CommRing C₂] [CommRing T]
  [Algebra A B₁] [Algebra A B₂] [Algebra B₁ C₁] [Algebra B₂ C₂] [Algebra A T]

-- Twisting a `B₂`-point `y : C₂ →ₐ[B₂] B₂ ⊗[A] T` across `(eB : B₁ ≃ₐ[A] B₂, eC : C₁ ≃+* C₂)`.
private def congrTwistPoint (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b))
    (y : C₂ →ₐ[B₂] B₂ ⊗[A] T) : C₁ →ₐ[B₁] B₁ ⊗[A] T where
  toRingHom := (Algebra.TensorProduct.rTensor T eB.symm.toAlgHom).toRingHom.comp
    (y.toRingHom.comp eC.toRingHom)
  commutes' b := by simp [he]

private lemma congrTwistPoint_apply (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b))
    (y : C₂ →ₐ[B₂] B₂ ⊗[A] T) (c : C₁) :
    congrTwistPoint eB eC he y c =
      Algebra.TensorProduct.rTensor T eB.symm.toAlgHom (y (eC c)) :=
  rfl

end CongrTwistHelper

private lemma baseCongr_compat {A B₁ B₂ : Type*} [CommRing A] [CommRing B₁] [CommRing B₂]
    [Algebra A B₁] [Algebra A B₂] (eB : B₁ ≃ₐ[A] B₂) (D : Type*) [CommRing D] [Algebra A D]
    (b : B₁) :
    (Algebra.TensorProduct.congr eB (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv
        (algebraMap B₁ (B₁ ⊗[A] D) b) =
      algebraMap B₂ (B₂ ⊗[A] D) (eB b) := by
  simp

section CongrAlgEquiv

variable {A B₁ B₂ B₃ C₁ C₂ C₃ : Type*}
  [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing B₃]
  [CommRing C₁] [CommRing C₂] [CommRing C₃]
  [Algebra A B₁] [Algebra A B₂] [Algebra A B₃]
  [Algebra B₁ C₁] [Algebra B₂ C₂] [Algebra B₃ C₃]
  [Module.Finite A B₁] [Module.Projective A B₁]
  [Module.Finite A B₂] [Module.Projective A B₂]
  [Module.Finite A B₃] [Module.Projective A B₃]

private def congrForwardHom (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b)) :
    WeilRestriction A B₁ C₁ →ₐ[A] WeilRestriction A B₂ C₂ :=
  (homEquiv A B₁ C₁ _).symm (congrTwistPoint eB eC he (universalPoint A B₂ C₂))

private lemma homEquiv_congrForwardHom_apply (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b)) (c : C₁) :
    homEquiv A B₁ C₁ _ (congrForwardHom eB eC he) c =
      Algebra.TensorProduct.rTensor _ eB.symm.toAlgHom (universalPoint A B₂ C₂ (eC c)) := by
  rw [congrForwardHom, Equiv.apply_symm_apply, congrTwistPoint_apply]

private lemma homEquiv_comp_congrForwardHom_apply {T : Type*} [CommRing T] [Algebra A T]
    (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b))
    (g : WeilRestriction A B₂ C₂ →ₐ[A] T) (c : C₁) :
    homEquiv A B₁ C₁ T (g.comp (congrForwardHom eB eC he)) c =
      Algebra.TensorProduct.rTensor T eB.symm.toAlgHom (homEquiv A B₂ C₂ T g (eC c)) := by
  rw [homEquiv_comp, AlgHom.comp_apply, homEquiv_congrForwardHom_apply, homEquiv_apply,
    AlgHom.comp_apply]
  exact LinearMap.lTensor_rTensor_comm eB.symm.toLinearMap g.toLinearMap _

private lemma congrForwardHom_comp (eB₁ : B₁ ≃ₐ[A] B₂) (eB₂ : B₂ ≃ₐ[A] B₁)
    (heBinv : ∀ b, eB₂.symm (eB₁.symm b) = b)
    (eC₁ : C₁ ≃+* C₂) (eC₂ : C₂ ≃+* C₁) (heC : ∀ c, eC₁ (eC₂ c) = c)
    (he₁ : ∀ b, eC₁ (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB₁ b))
    (he₂ : ∀ b, eC₂ (algebraMap B₂ C₂ b) = algebraMap B₁ C₁ (eB₂ b)) :
    (congrForwardHom eB₁ eC₁ he₁).comp (congrForwardHom eB₂ eC₂ he₂) =
      AlgHom.id A (WeilRestriction A B₂ C₂) := by
  apply (homEquiv A B₂ C₂ _).injective
  ext c₂
  rw [homEquiv_comp_congrForwardHom_apply, homEquiv_congrForwardHom_apply]
  have hmap := DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp eB₂.symm.toAlgHom eB₁.symm.toAlgHom
      (AlgHom.id A (WeilRestriction A B₂ C₂)) (AlgHom.id A (WeilRestriction A B₂ C₂)))
    (universalPoint A B₂ C₂ (eC₁ (eC₂ c₂)))
  have hcomp : eB₂.symm.toAlgHom.comp eB₁.symm.toAlgHom = AlgHom.id A B₂ :=
    AlgHom.ext heBinv
  rw [hcomp, AlgHom.comp_id, Algebra.TensorProduct.map_id, heC] at hmap
  rw [heC]
  simpa using hmap.symm

/-- **Two-sided congruence of Weil restrictions across distinct base and source algebras.** An
`A`-algebra isomorphism `eB : B₁ ≃ₐ[A] B₂` together with a compatible ring isomorphism
`eC : C₁ ≃+* C₂` (`∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b)`) induces an
`A`-algebra isomorphism `WeilRestriction A B₁ C₁ ≃ₐ[A] WeilRestriction A B₂ C₂`, generalizing
`semilinearEquiv` to distinct base types `B₁` and `B₂`. -/
def congrAlgEquiv (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b)) :
    WeilRestriction A B₁ C₁ ≃ₐ[A] WeilRestriction A B₂ C₂ :=
  have he' : ∀ b, eC.symm (algebraMap B₂ C₂ b) = algebraMap B₁ C₁ (eB.symm b) := fun b ↦ by
    rw [RingEquiv.symm_apply_eq, he, AlgEquiv.apply_symm_apply]
  AlgEquiv.ofAlgHom (congrForwardHom eB eC he) (congrForwardHom eB.symm eC.symm he')
    (congrForwardHom_comp eB eB.symm (AlgEquiv.apply_symm_apply eB) eC eC.symm eC.apply_symm_apply
      he he')
    (congrForwardHom_comp eB.symm eB (AlgEquiv.symm_apply_apply eB) eC.symm eC eC.symm_apply_apply
      he' he)

/-- `congrAlgEquiv eB eC he` classifies `(eB⁻¹ ⊗ id) ∘ u_{B₂/A, C₂} ∘ eC`. -/
theorem homEquiv_congrAlgEquiv_apply (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b)) (c : C₁) :
    homEquiv A B₁ C₁ _ (congrAlgEquiv eB eC he).toAlgHom c =
      Algebra.TensorProduct.rTensor _ eB.symm.toAlgHom (universalPoint A B₂ C₂ (eC c)) := by
  rw [congrAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]
  exact homEquiv_congrForwardHom_apply eB eC he c

/-- Precomposing a `T`-point `g` of `WeilRestriction A B₂ C₂` with `congrAlgEquiv eB eC he` twists
the classified point to `(eB⁻¹ ⊗ id) ∘ homEquiv g ∘ eC`. -/
theorem homEquiv_comp_congrAlgEquiv_apply {T : Type*} [CommRing T] [Algebra A T]
    (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b))
    (g : WeilRestriction A B₂ C₂ →ₐ[A] T) (c : C₁) :
    homEquiv A B₁ C₁ T (g.comp (congrAlgEquiv eB eC he).toAlgHom) c =
      Algebra.TensorProduct.rTensor T eB.symm.toAlgHom (homEquiv A B₂ C₂ T g (eC c)) := by
  rw [congrAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]
  exact homEquiv_comp_congrForwardHom_apply eB eC he g c

/-- The inverse of `congrAlgEquiv eB eC he` is `congrAlgEquiv eB.symm eC.symm` with the inverted
compatibility hypothesis. -/
@[simp, grind =]
theorem congrAlgEquiv_symm (eB : B₁ ≃ₐ[A] B₂) (eC : C₁ ≃+* C₂)
    (he : ∀ b, eC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB b)) :
    (congrAlgEquiv eB eC he).symm = congrAlgEquiv eB.symm eC.symm
      (fun b ↦ by rw [RingEquiv.symm_apply_eq, he, AlgEquiv.apply_symm_apply]) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `congrAlgEquiv` on the identity base and source equivalences is the identity. -/
@[simp, grind =]
theorem congrAlgEquiv_refl :
    congrAlgEquiv (AlgEquiv.refl : B₁ ≃ₐ[A] B₁) (RingEquiv.refl C₁)
      (fun b ↦ by simp) = AlgEquiv.refl := by
  have hr : ∀ b : B₁, (RingEquiv.refl C₁) (algebraMap B₁ C₁ b) =
      algebraMap B₁ C₁ ((AlgEquiv.refl : B₁ ≃ₐ[A] B₁) b) := fun b ↦ by simp
  suffices (congrAlgEquiv (AlgEquiv.refl : B₁ ≃ₐ[A] B₁) (RingEquiv.refl C₁) hr).toAlgHom =
      AlgHom.id A _ by
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun this x
  apply (homEquiv A B₁ C₁ _).injective
  ext c
  rw [homEquiv_congrAlgEquiv_apply (AlgEquiv.refl : B₁ ≃ₐ[A] B₁) (RingEquiv.refl C₁) hr c]
  simp

/-- `congrAlgEquiv` respects composition across triples of base and source algebras. -/
theorem congrAlgEquiv_trans (eB₁₂ : B₁ ≃ₐ[A] B₂) (eB₂₃ : B₂ ≃ₐ[A] B₃)
    (eC₁₂ : C₁ ≃+* C₂) (eC₂₃ : C₂ ≃+* C₃)
    (he₁₂ : ∀ b, eC₁₂ (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (eB₁₂ b))
    (he₂₃ : ∀ b, eC₂₃ (algebraMap B₂ C₂ b) = algebraMap B₃ C₃ (eB₂₃ b)) :
    congrAlgEquiv (eB₁₂.trans eB₂₃) (eC₁₂.trans eC₂₃) (fun b ↦ by simp [he₁₂, he₂₃]) =
      (congrAlgEquiv eB₁₂ eC₁₂ he₁₂).trans (congrAlgEquiv eB₂₃ eC₂₃ he₂₃) := by
  have he₁₃ : ∀ b, (eC₁₂.trans eC₂₃) (algebraMap B₁ C₁ b) =
      algebraMap B₃ C₃ ((eB₁₂.trans eB₂₃) b) := fun b ↦ by simp [he₁₂, he₂₃]
  suffices (congrAlgEquiv (eB₁₂.trans eB₂₃) (eC₁₂.trans eC₂₃) he₁₃).toAlgHom =
      (congrAlgEquiv eB₂₃ eC₂₃ he₂₃).toAlgHom.comp (congrAlgEquiv eB₁₂ eC₁₂ he₁₂).toAlgHom by
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun this x
  apply (homEquiv A B₁ C₁ _).injective
  ext c
  rw [homEquiv_congrAlgEquiv_apply (eB₁₂.trans eB₂₃) (eC₁₂.trans eC₂₃) he₁₃ c,
    homEquiv_comp_congrAlgEquiv_apply eB₁₂ eC₁₂ he₁₂ (congrAlgEquiv eB₂₃ eC₂₃ he₂₃).toAlgHom c,
    homEquiv_congrAlgEquiv_apply eB₂₃ eC₂₃ he₂₃ (eC₁₂ c), RingEquiv.trans_apply]
  exact DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp eB₁₂.symm.toAlgHom eB₂₃.symm.toAlgHom
      (AlgHom.id A _) (AlgHom.id A _))
    (universalPoint A B₃ C₃ (eC₂₃ (eC₁₂ c)))

/-- When `B₁ = B₂`, `congrAlgEquiv` agrees with `semilinearEquiv`. -/
theorem congrAlgEquiv_eq_semilinearEquiv {C D : Type*} [CommRing C] [CommRing D]
    [Algebra B₁ C] [Algebra B₁ D]
    (σ : B₁ ≃ₐ[A] B₁) (φ : C ≃+* D)
    (hφ : ∀ b, φ (algebraMap B₁ C b) = algebraMap B₁ D (σ b)) :
    congrAlgEquiv σ φ hφ = semilinearEquiv σ φ hφ := by
  have hφ' : ∀ b, (φ : C →+* D) (algebraMap B₁ C b) = algebraMap B₁ D (σ b) := hφ
  suffices (congrAlgEquiv σ φ hφ).toAlgHom = semilinearMap σ (φ : C →+* D) hφ' by
    exact AlgEquiv.ext fun x ↦ (DFunLike.congr_fun this x).trans
      (semilinearEquiv_apply σ φ hφ x).symm
  apply (homEquiv A B₁ C _).injective
  ext c
  rw [homEquiv_congrAlgEquiv_apply σ φ hφ c, homEquiv_semilinearMap_apply σ (φ : C →+* D) hφ' c]
  rfl

/-- **Base-algebra congruence on scalar-extended algebras.** An `A`-algebra isomorphism
`eB : B₁ ≃ₐ[A] B₂` induces an `A`-algebra isomorphism
`WeilRestriction A B₁ (B₁ ⊗[A] D) ≃ₐ[A] WeilRestriction A B₂ (B₂ ⊗[A] D)` for every
`A`-algebra `D`. -/
def baseCongrAlgEquiv (eB : B₁ ≃ₐ[A] B₂) (D : Type*) [CommRing D] [Algebra A D] :
    WeilRestriction A B₁ (B₁ ⊗[A] D) ≃ₐ[A] WeilRestriction A B₂ (B₂ ⊗[A] D) :=
  congrAlgEquiv eB (Algebra.TensorProduct.congr eB (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv
    (baseCongr_compat eB D)

/-- The inverse of `baseCongrAlgEquiv eB D` is `baseCongrAlgEquiv eB.symm D`. -/
@[simp, grind =]
theorem baseCongrAlgEquiv_symm (eB : B₁ ≃ₐ[A] B₂) (D : Type*) [CommRing D] [Algebra A D] :
    (baseCongrAlgEquiv eB D).symm = baseCongrAlgEquiv eB.symm D := by
  rw [baseCongrAlgEquiv, congrAlgEquiv_symm, baseCongrAlgEquiv]
  let φ₁ : B₂ ⊗[A] D ≃+* B₁ ⊗[A] D :=
    (Algebra.TensorProduct.congr eB (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv.symm
  let φ₂ : B₂ ⊗[A] D ≃+* B₁ ⊗[A] D :=
    (Algebra.TensorProduct.congr eB.symm (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv
  have h₁ : ∀ b, φ₁ (algebraMap B₂ (B₂ ⊗[A] D) b) = algebraMap B₁ (B₁ ⊗[A] D) (eB.symm b) :=
    fun b ↦ by rw [RingEquiv.symm_apply_eq]; simp
  have h₂ : ∀ b, φ₂ (algebraMap B₂ (B₂ ⊗[A] D) b) = algebraMap B₁ (B₁ ⊗[A] D) (eB.symm b) :=
    fun b ↦ by simp [φ₂]
  suffices (congrAlgEquiv eB.symm φ₁ h₁).toAlgHom = (congrAlgEquiv eB.symm φ₂ h₂).toAlgHom by
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun this x
  apply (homEquiv A B₂ (B₂ ⊗[A] D) _).injective
  apply AlgHom.ext
  intro x
  rw [homEquiv_congrAlgEquiv_apply eB.symm φ₁ h₁ x, homEquiv_congrAlgEquiv_apply eB.symm φ₂ h₂ x]
  have hx : φ₁ x = φ₂ x := by
    induction x using TensorProduct.inductionOn with
    | tmul b d => simp [φ₁, φ₂]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [hx]

/-- `baseCongrAlgEquiv` on the identity base equivalence is the identity. -/
@[simp, grind =]
theorem baseCongrAlgEquiv_refl (D : Type*) [CommRing D] [Algebra A D] :
    baseCongrAlgEquiv (AlgEquiv.refl : B₁ ≃ₐ[A] B₁) D = AlgEquiv.refl := by
  have hcongr : (Algebra.TensorProduct.congr (AlgEquiv.refl : B₁ ≃ₐ[A] B₁)
      (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv = RingEquiv.refl (B₁ ⊗[A] D) := by
    rw [Algebra.TensorProduct.congr_refl]
    rfl
  rw [baseCongrAlgEquiv]
  simp only [hcongr, congrAlgEquiv_refl]

/-- `baseCongrAlgEquiv` respects composition of base `A`-algebra isomorphisms. -/
theorem baseCongrAlgEquiv_trans (eB₁₂ : B₁ ≃ₐ[A] B₂) (eB₂₃ : B₂ ≃ₐ[A] B₃)
    (D : Type*) [CommRing D] [Algebra A D] :
    baseCongrAlgEquiv (eB₁₂.trans eB₂₃) D =
      (baseCongrAlgEquiv eB₁₂ D).trans (baseCongrAlgEquiv eB₂₃ D) := by
  have hcongr :
      (Algebra.TensorProduct.congr (eB₁₂.trans eB₂₃) (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv =
        (Algebra.TensorProduct.congr eB₁₂ (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv.trans
          (Algebra.TensorProduct.congr eB₂₃ (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv :=
    RingEquiv.ext fun x ↦ DFunLike.congr_fun
      (Algebra.TensorProduct.congr_trans eB₁₂ eB₂₃
        (AlgEquiv.refl : D ≃ₐ[A] D) AlgEquiv.refl) x
  rw [baseCongrAlgEquiv, baseCongrAlgEquiv, baseCongrAlgEquiv, ← congrAlgEquiv_trans]
  simp only [hcongr]

/-- Precomposing a `T`-point with `baseCongrAlgEquiv eB D` precomposes its `tensorHomEquiv` point
`D →ₐ[A] T ⊗[A] B₂` with `id_T ⊗ eB⁻¹`. -/
theorem tensorHomEquiv_comp_baseCongrAlgEquiv {D T : Type*} [CommRing D] [Algebra A D]
    [CommRing T] [Algebra A T]
    (eB : B₁ ≃ₐ[A] B₂) (g : WeilRestriction A B₂ (B₂ ⊗[A] D) →ₐ[A] T) :
    tensorHomEquiv A B₁ D T (g.comp (baseCongrAlgEquiv eB D).toAlgHom) =
      (Algebra.TensorProduct.lTensor T eB.symm.toAlgHom).comp (tensorHomEquiv A B₂ D T g) := by
  ext d
  rw [tensorHomEquiv_apply, AlgHom.comp_apply, tensorHomEquiv_apply, baseCongrAlgEquiv,
    homEquiv_comp_congrAlgEquiv_apply]
  have h1 : (Algebra.TensorProduct.congr eB (AlgEquiv.refl : D ≃ₐ[A] D)).toRingEquiv
      ((1 : B₁) ⊗ₜ[A] d) = (1 : B₂) ⊗ₜ[A] d := by simp
  rw [h1]
  exact Algebra.TensorProduct.comm_comp_map_apply eB.symm.toAlgHom (AlgHom.id A T) _

end CongrAlgEquiv

/-! ### 3. Adjunction Diagonal Homomorphism and Closed-Immersion Surjectivity -/

section Diagonal

variable (A B D : Type*) [CommRing A] [CommRing B] [CommRing D]
  [Algebra A B] [Algebra A D] [Module.Finite A B] [Module.Projective A B]

/-- **The adjunction diagonal homomorphism** `Res_{B/A}(B ⊗[A] D) →ₐ[A] D` classifying the
identity `B`-algebra homomorphism `AlgHom.id B (B ⊗[A] D)`. Geometrically, this is the adjunction
unit morphism `Spec D → Res_{B/A}(Spec (B ⊗[A] D))`. -/
def diagonalAlgHom : WeilRestriction A B (B ⊗[A] D) →ₐ[A] D :=
  (homEquiv A B (B ⊗[A] D) D).symm (AlgHom.id B (B ⊗[A] D))

variable {A B D}

/-- `diagonalAlgHom A B D` classifies `AlgHom.id B (B ⊗[A] D)` under `homEquiv`. -/
@[grind =]
theorem homEquiv_diagonalAlgHom :
    homEquiv A B (B ⊗[A] D) D (diagonalAlgHom A B D) = AlgHom.id B (B ⊗[A] D) :=
  Equiv.apply_symm_apply _ _

/-- Applying `id_B ⊗ diagonalAlgHom A B D` to `universalPoint A B (B ⊗[A] D) z` recovers `z`. -/
@[simp, grind =]
theorem lTensor_diagonalAlgHom_universalPoint (z : B ⊗[A] D) :
    Algebra.TensorProduct.lTensor (S := B) B (diagonalAlgHom A B D)
      (universalPoint A B (B ⊗[A] D) z) = z := by
  simpa only [homEquiv_apply, AlgHom.comp_apply, AlgHom.id_apply] using
    DFunLike.congr_fun (homEquiv_diagonalAlgHom (A := A) (B := B) (D := D)) z

/-- Postcomposing `diagonalAlgHom A B D` with `h : D →ₐ[A] T` classifies `B ⊗[A] h` under
`homEquiv`. -/
theorem homEquiv_comp_diagonalAlgHom {T : Type*} [CommRing T] [Algebra A T] (h : D →ₐ[A] T) :
    homEquiv A B (B ⊗[A] D) T (h.comp (diagonalAlgHom A B D)) =
      Algebra.TensorProduct.lTensor B h := by
  rw [homEquiv_comp, homEquiv_diagonalAlgHom, AlgHom.comp_id]

/-- Under `tensorHomEquiv`, `diagonalAlgHom A B D` classifies the left tensor inclusion
`Algebra.TensorProduct.includeLeft : D →ₐ[A] D ⊗[A] B`. -/
@[simp, grind =]
theorem tensorHomEquiv_diagonalAlgHom :
    tensorHomEquiv A B D D (diagonalAlgHom A B D) = Algebra.TensorProduct.includeLeft := by
  ext d
  rw [tensorHomEquiv_apply, homEquiv_diagonalAlgHom]
  simp

/-- Postcomposing `diagonalAlgHom A B D` with `h : D →ₐ[A] T` classifies `d ↦ h d ⊗ₜ 1` under
`tensorHomEquiv`. -/
theorem tensorHomEquiv_comp_diagonalAlgHom {T : Type*} [CommRing T] [Algebra A T] (h : D →ₐ[A] T) :
    tensorHomEquiv A B D T (h.comp (diagonalAlgHom A B D)) =
      Algebra.TensorProduct.includeLeft.comp h := by
  ext d
  rw [tensorHomEquiv_comp, tensorHomEquiv_diagonalAlgHom]
  simp

/-- `diagonalAlgHom A B D` evaluates `universalCoefficient φ (b ⊗ₜ d)` to `φ b • d`. -/
@[simp, grind =]
theorem diagonalAlgHom_universalCoefficient (φ : Module.Dual A B) (b : B) (d : D) :
    diagonalAlgHom A B D (universalCoefficient φ (b ⊗ₜ[A] d)) = φ b • d := by
  rw [map_universalCoefficient, homEquiv_diagonalAlgHom]
  simp

/-- **Naturality of `diagonalAlgHom` in `D`.** For any `A`-algebra homomorphism `f : D →ₐ[A] D'`,
postcomposing `diagonalAlgHom A B D` with `f` agrees with precomposing
`diagonalAlgHom A B D'` with `map A B (Algebra.TensorProduct.lTensor B f)`. -/
theorem diagonalAlgHom_comp_map_lTensor {D' : Type*} [CommRing D'] [Algebra A D']
    (f : D →ₐ[A] D') :
    (diagonalAlgHom A B D').comp (map A B (Algebra.TensorProduct.lTensor B f)) =
      f.comp (diagonalAlgHom A B D) := by
  apply (homEquiv A B (B ⊗[A] D) D').injective
  rw [homEquiv_comp_map, homEquiv_diagonalAlgHom, homEquiv_comp_diagonalAlgHom, AlgHom.id_comp]

/-- **Closed-immersion property of the adjunction diagonal.** Whenever `A → B` admits an
`A`-linear retraction (`∃ φ : Module.Dual A B, φ 1 = 1`), `diagonalAlgHom A B D` is surjective, so
`Spec D ↪ Res_{B/A}(Spec (B ⊗[A] D))` is a closed immersion. -/
theorem diagonalAlgHom_surjective_of_retraction (hφ : ∃ φ : Module.Dual A B, φ 1 = 1) :
    Function.Surjective (diagonalAlgHom A B D) := by
  obtain ⟨φ, hφ1⟩ := hφ
  intro d
  refine ⟨universalCoefficient φ ((1 : B) ⊗ₜ[A] d), ?_⟩
  rw [diagonalAlgHom_universalCoefficient, hφ1, one_smul]

end Diagonal

/-! ### 4. Boundary Identifications (`B = A`, `C = B`, `B = 0`, and `C = 0`) -/

section SelfBase

variable (A C : Type*) [CommRing A] [CommRing C] [Algebra A C]

/-- **Trivial-base isomorphism `Res_{A/A}(C) ≃ₐ[A] C`.** Restricting scalars along the identity
`A → A` recovers `C` up to canonical `A`-algebra isomorphism. -/
def selfAlgEquiv : WeilRestriction A A C ≃ₐ[A] C :=
  let fwd : WeilRestriction A A C →ₐ[A] C :=
    (homEquiv A A C C).symm (Algebra.TensorProduct.lid A C).symm.toAlgHom
  let bwd : C →ₐ[A] WeilRestriction A A C :=
    (Algebra.TensorProduct.lid A (WeilRestriction A A C)).toAlgHom.comp (universalPoint A A C)
  AlgEquiv.ofAlgHom fwd bwd
    (by
      -- Step 1: Verify `fwd ∘ bwd = id_C` via `lid A C`.
      ext c
      have h : homEquiv A A C C fwd c = (1 : A) ⊗ₜ[A] c := by
        simp [fwd]
      rw [homEquiv_apply, AlgHom.comp_apply] at h
      have hlid := congrArg (Algebra.TensorProduct.lid A C) h
      have hcomm : ∀ z : A ⊗[A] WeilRestriction A A C,
          Algebra.TensorProduct.lid A C (Algebra.TensorProduct.lTensor (S := A) A fwd z) =
            fwd (Algebra.TensorProduct.lid A (WeilRestriction A A C) z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a w => simp
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      rw [hcomm, Algebra.TensorProduct.lid_tmul, one_smul] at hlid
      simpa [bwd] using hlid)
    (by
      -- Step 2: Verify `bwd ∘ fwd = id` by universal-coefficient basis expansion of `A`.
      apply (homEquiv A A C _).injective
      rw [homEquiv_comp, homEquiv_apply (AlgHom.id A (WeilRestriction A A C))]
      have hfwd : homEquiv A A C C fwd = (Algebra.TensorProduct.lid A C).symm.toAlgHom :=
        Equiv.apply_symm_apply _ _
      rw [hfwd]
      apply AlgHom.ext
      intro c
      have hid : Algebra.TensorProduct.lTensor (S := A) A (AlgHom.id A (WeilRestriction A A C))
          (universalPoint A A C c) = universalPoint A A C c := by
        simp
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hid]
      have h := (Module.Basis.singleton Unit A).sum_tmul_universalCoefficient (C := C) c
      rw [Fintype.sum_unique] at h
      have h1 : (Module.Basis.singleton Unit A) () = 1 := Module.Basis.singleton_apply Unit A ()
      rw [h1] at h
      have hlid_symm : ((Algebra.TensorProduct.lid A C).symm.toAlgHom) c = (1 : A) ⊗ₜ[A] c := rfl
      rw [hlid_symm]
      have hlt : Algebra.TensorProduct.lTensor (S := A) A bwd ((1 : A) ⊗ₜ[A] c) =
          (1 : A) ⊗ₜ[A] bwd c := by
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [hlt]
      simp [bwd, ← h])

variable {A C}

/-- `selfAlgEquiv A C` classifies `(Algebra.TensorProduct.lid A C).symm` under `homEquiv`. -/
@[grind =]
theorem homEquiv_selfAlgEquiv :
    homEquiv A A C C (selfAlgEquiv A C).toAlgHom =
      (Algebra.TensorProduct.lid A C).symm.toAlgHom := by
  rw [selfAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, Equiv.apply_symm_apply]

/-- Applying `id_A ⊗ selfAlgEquiv A C` to `universalPoint A A C c` yields `1 ⊗ₜ c`. -/
@[simp, grind =]
theorem lTensor_selfAlgEquiv_universalPoint (c : C) :
    Algebra.TensorProduct.lTensor (S := A) A (selfAlgEquiv A C).toAlgHom
      (universalPoint A A C c) = 1 ⊗ₜ[A] c := by
  simpa only [homEquiv_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.lid_symm_apply] using
    DFunLike.congr_fun (homEquiv_selfAlgEquiv (A := A) (C := C)) c

/-- Precomposing `g : C →ₐ[A] T` with `selfAlgEquiv A C` classifies `(1 : A) ⊗ₜ g ·`. -/
theorem homEquiv_comp_selfAlgEquiv {T : Type*} [CommRing T] [Algebra A T] (g : C →ₐ[A] T) :
    homEquiv A A C T (g.comp (selfAlgEquiv A C).toAlgHom) =
      (Algebra.TensorProduct.lid A T).symm.toAlgHom.comp g := by
  ext c
  rw [homEquiv_comp, homEquiv_selfAlgEquiv]
  simp

/-- `selfAlgEquiv A C` evaluates `universalCoefficient φ c` to `φ 1 • c`. -/
@[simp, grind =]
theorem selfAlgEquiv_universalCoefficient (φ : Module.Dual A A) (c : C) :
    selfAlgEquiv A C (universalCoefficient φ c) = φ 1 • c := by
  change (selfAlgEquiv A C).toAlgHom (universalCoefficient φ c) = φ 1 • c
  rw [map_universalCoefficient, homEquiv_selfAlgEquiv]
  simp

/-- The inverse of `selfAlgEquiv A C` sends `c : C` to `universalCoefficient LinearMap.id c`. -/
@[simp, grind =]
theorem selfAlgEquiv_symm_apply (c : C) :
    (selfAlgEquiv A C).symm c = universalCoefficient LinearMap.id c := by
  apply (selfAlgEquiv A C).injective
  rw [AlgEquiv.apply_symm_apply, selfAlgEquiv_universalCoefficient, LinearMap.id_apply, one_smul]

/-- **Naturality of `selfAlgEquiv` in `C`.** For any `A`-algebra homomorphism `f : C →ₐ[A] D`,
`selfAlgEquiv` intertwines `map A A f` with `f`. -/
theorem selfAlgEquiv_comp_map {D : Type*} [CommRing D] [Algebra A D] (f : C →ₐ[A] D) :
    (selfAlgEquiv A D).toAlgHom.comp (map A A f) = f.comp (selfAlgEquiv A C).toAlgHom := by
  apply (homEquiv A A C D).injective
  rw [homEquiv_comp_map, homEquiv_selfAlgEquiv, homEquiv_comp_selfAlgEquiv]

end SelfBase

section TerminalSource

variable (A B : Type*) [CommRing A] [CommRing B]
  [Algebra A B] [Module.Finite A B] [Module.Projective A B]

/-- **Terminal-source isomorphism `Res_{B/A}(B) ≃ₐ[A] A`.** Because `B` is initial among
`B`-algebras, every `A`-algebra `T` admits a unique `B`-point `B →ₐ[B] B ⊗[A] T`, so
`WeilRestriction A B B` is canonically isomorphic to `A`. -/
def terminalAlgEquiv : WeilRestriction A B B ≃ₐ[A] A :=
  AlgEquiv.ofAlgHom
    ((homEquiv A B B A).symm (Algebra.ofId B (B ⊗[A] A)))
    (Algebra.ofId A (WeilRestriction A B B))
    (AlgHom.ext fun a ↦ by simp)
    (by
      apply (homEquiv A B B _).injective
      exact Subsingleton.elim _ _)

variable {A B}

/-- `terminalAlgEquiv A B` classifies `Algebra.ofId B (B ⊗[A] A)` under `homEquiv`. -/
@[grind =]
theorem homEquiv_terminalAlgEquiv :
    homEquiv A B B A (terminalAlgEquiv A B).toAlgHom = Algebra.ofId B (B ⊗[A] A) := by
  rw [terminalAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, Equiv.apply_symm_apply]

/-- Applying `id_B ⊗ terminalAlgEquiv A B` to `universalPoint A B B b` yields `b ⊗ₜ 1`. -/
@[simp, grind =]
theorem lTensor_terminalAlgEquiv_universalPoint (b : B) :
    Algebra.TensorProduct.lTensor (S := B) B (terminalAlgEquiv A B).toAlgHom
      (universalPoint A B B b) = b ⊗ₜ[A] 1 := by
  simpa only [homEquiv_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
    DFunLike.congr_fun (homEquiv_terminalAlgEquiv (A := A) (B := B)) b

/-- `terminalAlgEquiv A B` evaluates `universalCoefficient φ b` to `φ b`. -/
@[simp, grind =]
theorem terminalAlgEquiv_universalCoefficient (φ : Module.Dual A B) (b : B) :
    terminalAlgEquiv A B (universalCoefficient φ b) = φ b := by
  change (terminalAlgEquiv A B).toAlgHom (universalCoefficient φ b) = φ b
  rw [map_universalCoefficient, homEquiv_terminalAlgEquiv]
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- The inverse of `terminalAlgEquiv A B` is `algebraMap A (WeilRestriction A B B)`. -/
@[simp, grind =]
theorem terminalAlgEquiv_symm_apply (a : A) :
    (terminalAlgEquiv A B).symm a = algebraMap A (WeilRestriction A B B) a := by
  rw [terminalAlgEquiv]
  rfl

end TerminalSource

section SubsingletonBase

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Subsingleton B]

/-- **Subsingleton-base isomorphism `Res_{0/A}(C) ≃ₐ[A] A`.** When `B` is a subsingleton ring,
`B ⊗[A] T` is subsingleton for every `A`-algebra `T`, so `C →ₐ[B] B ⊗[A] T` is a singleton and
`WeilRestriction A B C` is canonically isomorphic to `A`. -/
def subsingletonBaseAlgEquiv : WeilRestriction A B C ≃ₐ[A] A :=
  have hSubA : Subsingleton (B ⊗[A] A) := TensorProduct.uniqueLeft.instSubsingleton
  have hSubW : Subsingleton (B ⊗[A] WeilRestriction A B C) :=
    TensorProduct.uniqueLeft.instSubsingleton
  let ptA : C →ₐ[B] B ⊗[A] A :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  AlgEquiv.ofAlgHom
    ((homEquiv A B C A).symm ptA)
    (Algebra.ofId A (WeilRestriction A B C))
    (AlgHom.ext fun a ↦ by simp)
    (by
      apply (homEquiv A B C _).injective
      ext c
      exact Subsingleton.elim _ _)

variable {A B C}

/-- The inverse of `subsingletonBaseAlgEquiv A B C` is `algebraMap A (WeilRestriction A B C)`. -/
@[simp, grind =]
theorem subsingletonBaseAlgEquiv_symm_apply (a : A) :
    (subsingletonBaseAlgEquiv A B C).symm a = algebraMap A (WeilRestriction A B C) a := by
  rw [subsingletonBaseAlgEquiv]
  rfl

/-- `subsingletonBaseAlgEquiv A B C` retracts `algebraMap A (WeilRestriction A B C)`. -/
@[grind =]
theorem subsingletonBaseAlgEquiv_algebraMap (a : A) :
    subsingletonBaseAlgEquiv A B C (algebraMap A (WeilRestriction A B C) a) = a := by
  rw [← subsingletonBaseAlgEquiv_symm_apply (B := B) (C := C), AlgEquiv.apply_symm_apply]

variable (A B C) in
/-- When `A` is nontrivial and `B` is subsingleton, `WeilRestriction A B C` is nontrivial even
when `C` is subsingleton (`Res_{∅/Spec A}(Spec C) ≃ Spec A`). -/
theorem nontrivial_of_subsingleton_base [Nontrivial A] :
    Nontrivial (WeilRestriction A B C) :=
  (subsingletonBaseAlgEquiv A B C).toEquiv.nontrivial

end SubsingletonBase

section SubsingletonSource

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]
  [Subsingleton C]

/-- **Subsingleton-source collapse under retraction.** When `C` is a subsingleton ring and
`A → B` admits an `A`-linear retraction `φ 1 = 1`, `WeilRestriction A B C` is a subsingleton ring
(`Res_{B/A}(∅) = ∅`). -/
theorem subsingleton_of_subsingleton_of_retraction (hφ : ∃ φ : Module.Dual A B, φ 1 = 1) :
    Subsingleton (WeilRestriction A B C) := by
  obtain ⟨φ, hφ1⟩ := hφ
  refine subsingleton_of_zero_eq_one ?_
  have h10 : (1 : C) = 0 := Subsingleton.elim 1 0
  have hu : universalPoint A B C 1 = 0 := by rw [h10, map_zero]
  have h1 : (1 : B) ⊗ₜ[A] (1 : WeilRestriction A B C) = 0 := by
    simpa only [map_one, Algebra.TensorProduct.one_def] using hu
  have hc := congrArg (fun z ↦ LinearMap.tensorComponent φ (TensorProduct.comm A B _ z)) h1
  simpa [hφ1] using hc.symm

end SubsingletonSource

/-! ### 5. Concrete `[Nontrivial]` Examples over `ℤ`, `ℤ × ℤ`, and `Polynomial ℤ` -/

section Examples

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `D = Polynomial ℤ`, the adjunction diagonal
`diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ)` is surjective (`Spec ℤ[X] ↪ Res_{(ℤ×ℤ)/ℤ}(Spec (ℤ×ℤ)[X])`
is a closed immersion). -/
theorem surjective_diagonalAlgHom_int_prod_polynomial :
    Function.Surjective (diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ)) :=
  diagonalAlgHom_surjective_of_retraction ⟨LinearMap.fst ℤ ℤ ℤ, rfl⟩

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `D = Polynomial ℤ`, the adjunction diagonal
`diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ)` is **not** injective: the difference of the two
coordinate universal coefficients of `(1, 1) ⊗ X` lies in the kernel of `diagonalAlgHom` yet
evaluates to `1 ≠ 0` at the `ℤ`-point classifying `X ↦ 1 ⊗ (0, 1)`. -/
theorem not_injective_diagonalAlgHom_int_prod_polynomial :
    ¬ Function.Injective (diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ)) := by
  intro hinj
  -- Step 1: Exhibit `w` in the kernel of `diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ)`.
  let φ₁ : Module.Dual ℤ (ℤ × ℤ) := LinearMap.fst ℤ ℤ ℤ
  let φ₂ : Module.Dual ℤ (ℤ × ℤ) := LinearMap.snd ℤ ℤ ℤ
  let z : (ℤ × ℤ) ⊗[ℤ] Polynomial ℤ := (1 : ℤ × ℤ) ⊗ₜ[ℤ] Polynomial.X
  let w : WeilRestriction ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ) :=
    universalCoefficient φ₂ z - universalCoefficient φ₁ z
  have hdiag : diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ) w =
      diagonalAlgHom ℤ (ℤ × ℤ) (Polynomial ℤ) 0 := by
    simp [w, z, φ₁, φ₂]
  have hw0 : w = 0 := hinj hdiag
  -- Step 2: Evaluate `w` at the `ℤ`-point `g` classifying `X ↦ 1 ⊗ (0, 1)` to get `1 ≠ 0`.
  let ψ : Polynomial ℤ →ₐ[ℤ] ℤ ⊗[ℤ] (ℤ × ℤ) :=
    Polynomial.aeval ((1 : ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ))
  let g : WeilRestriction ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ) →ₐ[ℤ] ℤ :=
    (tensorHomEquiv ℤ (ℤ × ℤ) (Polynomial ℤ) ℤ).symm ψ
  have hgX : homEquiv ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Polynomial ℤ) ℤ g z =
      ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] (1 : ℤ) := by
    have hcomm := tensorHomEquiv_apply g Polynomial.X
    rw [Equiv.apply_symm_apply] at hcomm
    apply (Algebra.TensorProduct.comm ℤ (ℤ × ℤ) ℤ).injective
    simpa [z, ψ] using hcomm.symm
  have hgw : g w = 1 := by
    simp only [w, map_sub, map_universalCoefficient, hgX, _root_.TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul, φ₁, φ₂, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul,
      mul_one, sub_zero]
  rw [hw0, map_zero] at hgw
  exact zero_ne_one hgw

end Examples

end PaperLib.RingTheory.AlgebraTower.WeilRestriction

end

end
