/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import PaperLib.RingTheory.Derivation.HochschildCohomology
public import PaperLib.RingTheory.OreLocalization.Basic

/-!
# Unique Extension of Derivations to Left Ore Localizations

This module establishes the universal property of left Ore localizations for associative
$k$-algebras and the unique extension of associative $k$-derivations via trivial square-zero
extensions:

1. **Trivial square-zero characterization of derivations and units**:
   Graph $k$-algebra homomorphism `PaperLib.TrivSqZeroExt.graphAlgHom`, characterizations
   `PaperLib.TrivSqZeroExt.exists_algHom_inl_add_inr_iff` and
   `PaperLib.TrivSqZeroExt.mem_derivationLieAlgebra_iff_exists_algHom`, unit characterization
   `PaperLib.TrivSqZeroExt.isUnit_inl_add_inr_iff`, explicit unit constructor
   `PaperLib.TrivSqZeroExt.unitsOfInlAddInr`, and inverse formula
   `PaperLib.TrivSqZeroExt.val_inv_eq_inl_sub_inr`.
2. **Algebra universal property and unique derivation lift along left Ore localizations**:
   Numerator $k$-algebra homomorphism `PaperLib.OreLocalization.numeratorAlgHom`, universal
   $k$-algebra homomorphism `PaperLib.OreLocalization.universalAlgHom`, universal lift
   `PaperLib.OreLocalization.liftDerivation`, left-fraction quotient formulas
   `PaperLib.OreLocalization.liftDerivation_oreDiv` and
   `PaperLib.OreLocalization.liftDerivation_one_oreDiv_mul_numeratorRingHom`, inner derivation
   compatibility `PaperLib.OreLocalization.liftDerivation_innerDerivation`, induced $\mathrm{HH}^1$
   Lie map `PaperLib.OreLocalization.mapFirstHochschildCohomology`, and regular injectivity
   `PaperLib.OreLocalization.liftDerivation_injective`.

## Main definitions

- `PaperLib.TrivSqZeroExt.graphAlgHom`, `PaperLib.TrivSqZeroExt.unitsOfInlAddInr`: graph
  $k$-algebra homomorphism into a trivial square-zero extension and explicit unit constructor for
  $\mathrm{inl}(u) + \mathrm{inr}(m)$.
- `PaperLib.OreLocalization.numeratorAlgHom`, `PaperLib.OreLocalization.universalAlgHom`:
  canonical numerator $k$-algebra map and universal $k$-algebra extension out of $A[S^{-1}]$.
- `PaperLib.OreLocalization.liftDerivationAlgHom`, `PaperLib.OreLocalization.liftDerivation`:
  universal square-zero lift and unique $k$-Lie algebra derivation extension
  $\mathrm{Der}_k(A) \to \mathrm{Der}_k(A[S^{-1}])$.
- `PaperLib.OreLocalization.mapFirstHochschildCohomology`: induced $k$-Lie homomorphism
  $\mathrm{HH}^1(A) \to \mathrm{HH}^1(A[S^{-1}])$.

## Main results

- `PaperLib.TrivSqZeroExt.exists_algHom_inl_add_inr_iff`,
  `PaperLib.TrivSqZeroExt.mem_derivationLieAlgebra_iff_exists_algHom`: square-zero graph
  characterization of $f$-Leibniz maps and associative $k$-derivations.
- `PaperLib.TrivSqZeroExt.isUnit_inl_add_inr_iff`,
  `PaperLib.TrivSqZeroExt.val_inv_eq_inl_sub_inr`: unit criterion and inverse formula in
  $B \oplus \varepsilon B$.
- `PaperLib.OreLocalization.universalAlgHom_numeratorRingHom`,
  `PaperLib.OreLocalization.universalAlgHom_unique`: compatibility and uniqueness for the
  $k$-algebra universal property of $A[S^{-1}]$.
- `PaperLib.OreLocalization.liftDerivation_numeratorRingHom`,
  `PaperLib.OreLocalization.liftDerivation_numeratorAlgHom`,
  `PaperLib.OreLocalization.liftDerivation_unique`: extension and uniqueness of the lifted
  derivation $\widetilde{D}$.
- `PaperLib.OreLocalization.liftDerivation_oreDiv`,
  `PaperLib.OreLocalization.liftDerivation_one_oreDiv_mul_numeratorRingHom`: noncommutative left
  quotient rule for $\widetilde{D}$.
- `PaperLib.OreLocalization.liftDerivation_innerDerivation`,
  `PaperLib.OreLocalization.mapFirstHochschildCohomology_mk`,
  `PaperLib.OreLocalization.liftDerivation_injective`: preservation of inner derivations, descent
  to first Hochschild cohomology, and injectivity for regular Ore submonoids.

## References

- K. R. Goodearl and R. B. Warfield Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts **61**, Cambridge University Press, Cambridge,
  2004, `doi:10.1017/cbo9780511841699`, ISBN 0-521-54537-4.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics **30**, American Mathematical Society, Providence, RI, 2001,
  `doi:10.1090/gsm/030`.

## Tags

Ore localization, derivation, trivial square-zero extension, Hochschild cohomology, inner derivation
-/

public section

namespace PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Trivial Square-Zero Characterization of Derivations and Units -/

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section Graph

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

private lemma map_one_eq_zero_of_leibniz (f : A →ₐ[k] B) (d : A →ₗ[k] B)
    (hd : ∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) : d 1 = 0 := by
  have h := hd 1 1; rw [mul_one, map_one f, one_mul, mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero (d 1)).symm)

/-- For a $k$-algebra homomorphism $f : A \to B$ and an $f$-Leibniz $k$-linear map $d : A \to B$,
the graph $\Gamma_{f, d}(a) := \mathrm{inl}(f(a)) + \mathrm{inr}(d(a))$ is a $k$-algebra
homomorphism $A \to B \oplus \varepsilon B$. -/
def graphAlgHom (f : A →ₐ[k] B) (d : A →ₗ[k] B)
    (hd : ∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) :
    A →ₐ[k] _root_.TrivSqZeroExt B B where
  toFun a := inl (f a) + inr (d a)
  map_one' := by rw [map_one f, map_one_eq_zero_of_leibniz f d hd, inl_one, inr_zero, add_zero]
  map_mul' a₁ a₂ := by
    ext
    · simp
    · simp [hd a₁ a₂, smul_eq_mul]
  map_zero' := by simp
  map_add' a₁ a₂ := by ext <;> simp
  commutes' c := by
    have hdc : d (algebraMap k A c) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_eq_zero_of_leibniz f d hd, smul_zero]
    rw [f.commutes c, hdc, inr_zero, add_zero, algebraMap_eq_inl']

/-- Definitional evaluation of `PaperLib.TrivSqZeroExt.graphAlgHom`. -/
theorem graphAlgHom_def (f : A →ₐ[k] B) (d : A →ₗ[k] B)
    (hd : ∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) (a : A) :
    graphAlgHom f d hd a = inl (f a) + inr (d a) := by rfl

@[simp, grind =] theorem fst_graphAlgHom (f : A →ₐ[k] B) (d : A →ₗ[k] B)
    (hd : ∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) (a : A) :
    fst (graphAlgHom f d hd a) = f a := by simp [graphAlgHom_def]

@[simp, grind =] theorem snd_graphAlgHom (f : A →ₐ[k] B) (d : A →ₗ[k] B)
    (hd : ∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) (a : A) :
    snd (graphAlgHom f d hd a) = d a := by simp [graphAlgHom_def]

@[simp, grind =] theorem fstHom_comp_graphAlgHom (f : A →ₐ[k] B) (d : A →ₗ[k] B)
    (hd : ∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) :
    (fstHom k B B).comp (graphAlgHom f d hd) = f := by ext a; simp

/-- Square-zero graph characterization: for a $k$-algebra homomorphism $f : A \to B$ and a map
$d : A \to B$, $a \mapsto \mathrm{inl}(f(a)) + \mathrm{inr}(d(a))$ is a $k$-algebra homomorphism
$A \to B \oplus \varepsilon B$ if and only if $d$ is $k$-linear and satisfies the $f$-Leibniz rule
$d(a_1 a_2) = f(a_1) d(a_2) + d(a_1) f(a_2)$. -/
theorem exists_algHom_inl_add_inr_iff (f : A →ₐ[k] B) (d : A → B) :
    (∃ γ : A →ₐ[k] _root_.TrivSqZeroExt B B, ∀ a : A, γ a = inl (f a) + inr (d a)) ↔
      (∀ a₁ a₂ : A, d (a₁ + a₂) = d a₁ + d a₂) ∧
        (∀ (c : k) (a : A), d (c • a) = c • d a) ∧
        (∀ a₁ a₂ : A, d (a₁ * a₂) = f a₁ * d a₂ + d a₁ * f a₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ⟩
    have hsnd : ∀ a : A, snd (γ a) = d a := fun a ↦ by simp [hγ a]
    have hfst : ∀ a : A, fst (γ a) = f a := fun a ↦ by simp [hγ a]
    refine ⟨fun a₁ a₂ ↦ ?_, fun c a ↦ ?_, fun a₁ a₂ ↦ ?_⟩
    · rw [← hsnd, map_add, snd_add, hsnd, hsnd]
    · rw [← hsnd, map_smul, snd_smul, hsnd]
    · rw [← hsnd, map_mul, snd_mul, hfst, hfst, hsnd, hsnd, smul_eq_mul, op_smul_eq_mul]
  · rintro ⟨hadd, hsmul, hmul⟩
    exact ⟨graphAlgHom f { toFun := d, map_add' := hadd, map_smul' := hsmul } hmul, fun _ ↦ rfl⟩

/-- Square-zero characterization of `TauCeti.derivationLieAlgebra k B`: a $k$-linear map
$D \in \mathrm{End}_k(B)$ is an associative $k$-derivation of $B$ if and only if
$b \mapsto \mathrm{inl}(b) + \mathrm{inr}(D(b))$ is a $k$-algebra homomorphism
$B \to B \oplus \varepsilon B$. -/
theorem mem_derivationLieAlgebra_iff_exists_algHom {D : Module.End k B} :
    D ∈ TauCeti.derivationLieAlgebra k B ↔
      ∃ γ : B →ₐ[k] _root_.TrivSqZeroExt B B, ∀ b : B, γ b = inl b + inr (D b) := by
  have h := exists_algHom_inl_add_inr_iff (AlgHom.id k B) D
  simp only [AlgHom.coe_id, id_eq] at h
  rw [h, TauCeti.mem_derivationLieAlgebra]
  exact ⟨fun hD ↦ ⟨D.map_add, D.map_smul, fun b₁ b₂ ↦ by rw [hD b₁ b₂, add_comm]⟩,
    fun ⟨_, _, hmul⟩ b₁ b₂ ↦ by rw [hmul b₁ b₂, add_comm]⟩

end Graph

section Units
variable {B : Type*} [Ring B]

/-- An element $\mathrm{inl}(b) + \mathrm{inr}(m) \in B \oplus \varepsilon B$ is a unit if and only
if $b \in B^\times$. -/
theorem isUnit_inl_add_inr_iff {b m : B} :
    IsUnit (inl b + inr m : _root_.TrivSqZeroExt B B) ↔ IsUnit b := by
  rw [isUnit_iff_isUnit_fst]; simp

/-- Explicit unit structure on $\mathrm{inl}(u) + \mathrm{inr}(m)$ in
$(B \oplus \varepsilon B)^\times$ for $u \in B^\times$ and $m \in B$, with inverse
$\mathrm{inl}(u^{-1}) - \mathrm{inr}(u^{-1} m u^{-1})$. -/
def unitsOfInlAddInr (u : Bˣ) (m : B) : (_root_.TrivSqZeroExt B B)ˣ where
  val := inl (u : B) + inr m
  inv := inl (↑u⁻¹ : B) - inr ((↑u⁻¹ : B) * m * (↑u⁻¹ : B))
  val_inv := by
    ext
    · simp
    · simp [smul_eq_mul, ← mul_assoc]
  inv_val := by
    ext
    · simp
    · simp [smul_eq_mul, mul_assoc]

@[simp, grind =] theorem val_unitsOfInlAddInr (u : Bˣ) (m : B) :
    (unitsOfInlAddInr u m : _root_.TrivSqZeroExt B B) = inl (u : B) + inr m := by rfl

@[simp, grind =] theorem val_inv_unitsOfInlAddInr (u : Bˣ) (m : B) :
    (↑(unitsOfInlAddInr u m)⁻¹ : _root_.TrivSqZeroExt B B) =
      inl (↑u⁻¹ : B) - inr ((↑u⁻¹ : B) * m * (↑u⁻¹ : B)) := by rfl

/-- Any unit $w \in (B \oplus \varepsilon B)^\times$ with value $\mathrm{inl}(u) + \mathrm{inr}(m)$
($u \in B^\times$) has inverse $\mathrm{inl}(u^{-1}) - \mathrm{inr}(u^{-1} m u^{-1})$. -/
theorem val_inv_eq_inl_sub_inr {w : (_root_.TrivSqZeroExt B B)ˣ} {u : Bˣ} {m : B}
    (hw : (w : _root_.TrivSqZeroExt B B) = inl (u : B) + inr m) :
    (↑w⁻¹ : _root_.TrivSqZeroExt B B) = inl (↑u⁻¹ : B) - inr ((↑u⁻¹ : B) * m * (↑u⁻¹ : B)) := by
  have heq : w = unitsOfInlAddInr u m := Units.ext hw
  rw [heq, val_inv_unitsOfInlAddInr]

end Units
end TrivSqZeroExt

/-! ### 2. Unique Extension of Derivations to Left Ore Localizations -/

namespace OreLocalization

open _root_.OreLocalization

section AlgebraUniversalProperty
variable (k : Type*) {A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] (S : Submonoid A) [OreSet S]

/-- The numerator $k$-algebra homomorphism $\iota : A \to A[S^{-1}]$,
$a \mapsto a /_{\mathrm{o}} 1$. -/
def numeratorAlgHom : A →ₐ[k] _root_.OreLocalization S A where
  __ := numeratorRingHom (S := S)
  commutes' _ := rfl

/-- Underlying ring homomorphism of `PaperLib.OreLocalization.numeratorAlgHom`. -/
theorem numeratorAlgHom_def :
    (numeratorAlgHom k S).toRingHom = numeratorRingHom (S := S) := by rfl

@[simp, grind =] theorem coe_numeratorAlgHom :
    ⇑(numeratorAlgHom k S) = numeratorRingHom (S := S) := by rfl

variable {k S}

/-- Universal $k$-algebra lift $\widetilde{\varphi} : A[S^{-1}] \to B$ of a $k$-algebra homomorphism
$\varphi : A \to B$ mapping $S$ into $B^\times$. -/
def universalAlgHom (f : A →ₐ[k] B) (fS : S →* Bˣ) (hf : ∀ s : S, f s = fS s) :
    _root_.OreLocalization S A →ₐ[k] B where
  __ := universalHom f.toRingHom fS hf
  commutes' c := by
    change universalHom f.toRingHom fS hf (numeratorRingHom (algebraMap k A c)) = algebraMap k B c
    rw [numeratorRingHom_apply, ← numeratorHom_apply, universalHom_commutes]; exact f.commutes c

/-- Definitional unfolding of `PaperLib.OreLocalization.universalAlgHom`. -/
theorem universalAlgHom_def (f : A →ₐ[k] B) (fS : S →* Bˣ) (hf : ∀ s : S, f s = fS s) :
    (universalAlgHom f fS hf).toRingHom = universalHom f.toRingHom fS hf := by rfl

@[simp, grind =] theorem universalAlgHom_apply (f : A →ₐ[k] B) (fS : S →* Bˣ)
    (hf : ∀ s : S, f s = fS s) (a : A) (s : S) :
    universalAlgHom f fS hf (a /ₒ s) = (↑(fS s)⁻¹ : B) * f a := by rfl

/-- Compatibility of `PaperLib.OreLocalization.universalAlgHom` with
`OreLocalization.numeratorRingHom`. -/
theorem universalAlgHom_numeratorRingHom (f : A →ₐ[k] B) (fS : S →* Bˣ)
    (hf : ∀ s : S, f s = fS s) (a : A) :
    universalAlgHom f fS hf (numeratorRingHom a) = f a :=
  universalHom_commutes f.toRingHom fS hf

/-- Uniqueness of the universal $k$-algebra homomorphism out of $A[S^{-1}]$. -/
theorem universalAlgHom_unique (f : A →ₐ[k] B) (fS : S →* Bˣ) (hf : ∀ s : S, f s = fS s)
    (ψ : _root_.OreLocalization S A →ₐ[k] B) (hψ : ∀ a : A, ψ (numeratorRingHom a) = f a) :
    ψ = universalAlgHom f fS hf :=
  AlgHom.toRingHom_injective (universalHom_unique f.toRingHom fS hf ψ.toRingHom hψ)

end AlgebraUniversalProperty

section LiftDerivation

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (S : Submonoid A) [OreSet S]

private def numeratorUnitMonoidHom : S →* (_root_.OreLocalization S A)ˣ where
  toFun := numeratorUnit
  map_one' := Units.ext (numeratorRingHom (S := S)).map_one
  map_mul' s₁ s₂ := Units.ext ((numeratorRingHom (S := S)).map_mul s₁ s₂)

private theorem numeratorAlgHom_eq_numeratorUnitMonoidHom (s : S) :
    numeratorAlgHom k S s = numeratorUnitMonoidHom S s := rfl

private def liftDerivationGraph (D : TauCeti.derivationLieAlgebra k A) :
    A →ₐ[k] _root_.TrivSqZeroExt (_root_.OreLocalization S A) (_root_.OreLocalization S A) :=
  TrivSqZeroExt.graphAlgHom (numeratorAlgHom k S)
    ((numeratorAlgHom k S).toLinearMap.comp (D : Module.End k A)) fun a₁ a₂ ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coe_numeratorAlgHom,
        TauCeti.derivationLieAlgebra.leibniz, map_add, map_mul, add_comm]

private def liftDerivationUnitHom (D : TauCeti.derivationLieAlgebra k A) :
    S →* (_root_.TrivSqZeroExt (_root_.OreLocalization S A) (_root_.OreLocalization S A))ˣ where
  toFun s := TrivSqZeroExt.unitsOfInlAddInr (numeratorUnit s)
    (numeratorRingHom ((D : Module.End k A) (s : A)))
  map_one' := Units.ext (liftDerivationGraph S D).map_one
  map_mul' s₁ s₂ := Units.ext ((liftDerivationGraph S D).map_mul s₁ s₂)

private theorem liftDerivationGraph_eq_unitHom (D : TauCeti.derivationLieAlgebra k A) (s : S) :
    liftDerivationGraph S D s = liftDerivationUnitHom S D s := rfl

/-- The universal $k$-algebra homomorphism $A[S^{-1}] \to A[S^{-1}] \oplus \varepsilon A[S^{-1}]$
lifting $a \mapsto \mathrm{inl}(\iota(a)) + \mathrm{inr}(\iota(D(a)))$. -/
def liftDerivationAlgHom (D : TauCeti.derivationLieAlgebra k A) :
    _root_.OreLocalization S A →ₐ[k]
      _root_.TrivSqZeroExt (_root_.OreLocalization S A) (_root_.OreLocalization S A) :=
  universalAlgHom (liftDerivationGraph S D) (liftDerivationUnitHom S D)
    (liftDerivationGraph_eq_unitHom S D)

/-- Evaluation of `PaperLib.OreLocalization.liftDerivationAlgHom` on `numeratorRingHom a`. -/
theorem liftDerivationAlgHom_numeratorRingHom (D : TauCeti.derivationLieAlgebra k A) (a : A) :
    liftDerivationAlgHom S D (numeratorRingHom a) =
      _root_.TrivSqZeroExt.inl (numeratorRingHom a) +
        _root_.TrivSqZeroExt.inr (numeratorRingHom ((D : Module.End k A) a)) := by
  rw [liftDerivationAlgHom, universalAlgHom_numeratorRingHom]; rfl

private theorem fstHom_comp_liftDerivationAlgHom (D : TauCeti.derivationLieAlgebra k A) :
    (_root_.TrivSqZeroExt.fstHom k (_root_.OreLocalization S A) (_root_.OreLocalization S A)).comp
        (liftDerivationAlgHom S D) = AlgHom.id k (_root_.OreLocalization S A) := by
  have h1 : (_root_.TrivSqZeroExt.fstHom k (_root_.OreLocalization S A)
      (_root_.OreLocalization S A)).comp (liftDerivationAlgHom S D) =
        universalAlgHom (numeratorAlgHom k S) (numeratorUnitMonoidHom S)
          (numeratorAlgHom_eq_numeratorUnitMonoidHom S) :=
    universalAlgHom_unique _ _ _ _ fun a ↦ by
      rw [AlgHom.comp_apply, liftDerivationAlgHom_numeratorRingHom]; simp
  have h2 : AlgHom.id k (_root_.OreLocalization S A) = universalAlgHom (numeratorAlgHom k S)
      (numeratorUnitMonoidHom S) (numeratorAlgHom_eq_numeratorUnitMonoidHom S) :=
    universalAlgHom_unique _ _ _ _ fun _ ↦ rfl
  exact h1.trans h2.symm

private def liftDerivationAux (D : TauCeti.derivationLieAlgebra k A) :
    TauCeti.derivationLieAlgebra k (_root_.OreLocalization S A) :=
  ⟨((_root_.TrivSqZeroExt.sndHom (_root_.OreLocalization S A)
      (_root_.OreLocalization S A)).restrictScalars k).comp
      (liftDerivationAlgHom S D).toLinearMap,
    TrivSqZeroExt.mem_derivationLieAlgebra_iff_exists_algHom.mpr
      ⟨liftDerivationAlgHom S D, fun t ↦ by
        have hfst : _root_.TrivSqZeroExt.fst (liftDerivationAlgHom S D t) = t :=
          DFunLike.congr_fun (fstHom_comp_liftDerivationAlgHom S D) t
        conv_lhs =>
          rw [← _root_.TrivSqZeroExt.inl_fst_add_inr_snd_eq (liftDerivationAlgHom S D t), hfst]
        rfl⟩⟩

private theorem liftDerivationAux_apply (D : TauCeti.derivationLieAlgebra k A)
    (t : _root_.OreLocalization S A) :
    (liftDerivationAux S D : Module.End k (_root_.OreLocalization S A)) t =
      _root_.TrivSqZeroExt.snd (liftDerivationAlgHom S D t) := rfl

private theorem liftDerivationAux_numeratorRingHom (D : TauCeti.derivationLieAlgebra k A) (a : A) :
    (liftDerivationAux S D : Module.End k (_root_.OreLocalization S A)) (numeratorRingHom a) =
      numeratorRingHom ((D : Module.End k A) a) := by
  rw [liftDerivationAux_apply, liftDerivationAlgHom_numeratorRingHom]; simp

private theorem liftDerivationAux_unique (D : TauCeti.derivationLieAlgebra k A)
    (D' : TauCeti.derivationLieAlgebra k (_root_.OreLocalization S A))
    (hD' : ∀ a : A, (D' : Module.End k (_root_.OreLocalization S A)) (numeratorRingHom a) =
      numeratorRingHom ((D : Module.End k A) a)) : D' = liftDerivationAux S D := by
  obtain ⟨γ', hγ'⟩ :=
    TrivSqZeroExt.mem_derivationLieAlgebra_iff_exists_algHom.mp (SetLike.coe_mem D')
  have hγ'_eq : γ' = liftDerivationAlgHom S D :=
    universalAlgHom_unique _ _ _ γ' fun a ↦ by rw [hγ', hD']; rfl
  ext t
  have hsnd := congrArg _root_.TrivSqZeroExt.snd (DFunLike.congr_fun hγ'_eq t)
  rw [hγ' t, _root_.TrivSqZeroExt.snd_add, _root_.TrivSqZeroExt.snd_inl, zero_add,
    _root_.TrivSqZeroExt.snd_inr] at hsnd
  exact hsnd.trans (liftDerivationAux_apply S D t).symm

/-- Unique extension of associative $k$-derivations along a left Ore localization:
the $k$-Lie algebra homomorphism $\mathrm{Der}_k(A) \to \mathrm{Der}_k(A[S^{-1}])$, $D \mapsto
\widetilde{D}$, characterized by $\widetilde{D} \circ \iota = \iota \circ D$. -/
def liftDerivation :
    TauCeti.derivationLieAlgebra k A →ₗ⁅k⁆
      TauCeti.derivationLieAlgebra k (_root_.OreLocalization S A) where
  toFun := liftDerivationAux S
  map_add' D₁ D₂ := (liftDerivationAux_unique S (D₁ + D₂)
    (liftDerivationAux S D₁ + liftDerivationAux S D₂) fun a ↦ by
      simp only [AddMemClass.coe_add, LinearMap.add_apply, liftDerivationAux_numeratorRingHom,
        map_add]).symm
  map_smul' c D := (liftDerivationAux_unique S (c • D) (c • liftDerivationAux S D) fun a ↦ by
    have hc : numeratorRingHom (c • (D : Module.End k A) a) =
        c • numeratorRingHom (S := S) ((D : Module.End k A) a) :=
      (numeratorAlgHom k S).map_smul_of_tower c _
    simp only [SetLike.val_smul, LinearMap.smul_apply, liftDerivationAux_numeratorRingHom, hc]).symm
  map_lie' {D₁ D₂} := (liftDerivationAux_unique S ⁅D₁, D₂⁆
    ⁅liftDerivationAux S D₁, liftDerivationAux S D₂⁆ fun a ↦ by
      simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        liftDerivationAux_numeratorRingHom, map_sub]).symm

/-- Underlying evaluation of `PaperLib.OreLocalization.liftDerivation` as the second projection of
`PaperLib.OreLocalization.liftDerivationAlgHom`. -/
theorem liftDerivation_def (D : TauCeti.derivationLieAlgebra k A)
    (t : _root_.OreLocalization S A) :
    (liftDerivation S D : Module.End k (_root_.OreLocalization S A)) t =
      _root_.TrivSqZeroExt.snd (liftDerivationAlgHom S D t) := by rfl

/-- The lifted derivation $\widetilde{D}$ extends $D$ along `OreLocalization.numeratorRingHom`. -/
@[grind =] theorem liftDerivation_numeratorRingHom
    (D : TauCeti.derivationLieAlgebra k A) (a : A) :
    (liftDerivation S D : Module.End k (_root_.OreLocalization S A)) (numeratorRingHom a) =
      numeratorRingHom ((D : Module.End k A) a) :=
  liftDerivationAux_numeratorRingHom S D a

/-- Evaluating `PaperLib.OreLocalization.liftDerivation` on
`PaperLib.OreLocalization.numeratorAlgHom`. -/
theorem liftDerivation_numeratorAlgHom (D : TauCeti.derivationLieAlgebra k A) (a : A) :
    (liftDerivation S D : Module.End k (_root_.OreLocalization S A)) (numeratorAlgHom k S a) =
      numeratorAlgHom k S ((D : Module.End k A) a) :=
  liftDerivationAux_numeratorRingHom S D a

variable {S} in
/-- Uniqueness of the lifted derivation on $A[S^{-1}]$: any $k$-derivation $D'$ of $A[S^{-1}]$
satisfying $D'(\iota(a)) = \iota(D(a))$ for all $a \in A$ equals
`PaperLib.OreLocalization.liftDerivation S D`. -/
theorem liftDerivation_unique {D : TauCeti.derivationLieAlgebra k A}
    {D' : TauCeti.derivationLieAlgebra k (_root_.OreLocalization S A)}
    (hD' : ∀ a : A, (D' : Module.End k (_root_.OreLocalization S A)) (numeratorRingHom a) =
      numeratorRingHom ((D : Module.End k A) a)) : D' = liftDerivation S D :=
  liftDerivationAux_unique S D D' hD'

/-- Explicit left-fraction quotient formula for $\widetilde{D}(\iota(s)^{-1} \iota(a))$ on
$((1 : A) /_{\mathrm{o}} s) \cdot \iota(a)$. -/
theorem liftDerivation_one_oreDiv_mul_numeratorRingHom
    (D : TauCeti.derivationLieAlgebra k A) (a : A) (s : S) :
    (liftDerivation S D : Module.End k (_root_.OreLocalization S A))
        (((1 : A) /ₒ s) * numeratorRingHom a) =
      ((1 : A) /ₒ s) * numeratorRingHom ((D : Module.End k A) a) -
        ((1 : A) /ₒ s) * numeratorRingHom ((D : Module.End k A) (s : A)) *
          ((1 : A) /ₒ s) * numeratorRingHom a := by
  have hmul : ((1 : A) /ₒ s) * numeratorRingHom a = a /ₒ s := by
    rw [numeratorRingHom_apply, mul_div_one, one_mul]
  have hinv : (↑(numeratorUnit s)⁻¹ : _root_.OreLocalization S A) = (1 : A) /ₒ s := rfl
  rw [hmul, liftDerivation_def, liftDerivationAlgHom, universalAlgHom_apply]
  change _root_.TrivSqZeroExt.snd (((↑(TrivSqZeroExt.unitsOfInlAddInr (numeratorUnit s)
      (numeratorRingHom ((D : Module.End k A) (s : A))))⁻¹ :
      _root_.TrivSqZeroExt (_root_.OreLocalization S A) (_root_.OreLocalization S A))) *
      liftDerivationGraph S D a) = _
  rw [TrivSqZeroExt.val_inv_unitsOfInlAddInr, hinv]
  simp only [liftDerivationGraph, TrivSqZeroExt.graphAlgHom_def, coe_numeratorAlgHom,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, _root_.TrivSqZeroExt.snd_mul,
    _root_.TrivSqZeroExt.fst_sub, _root_.TrivSqZeroExt.fst_inl, _root_.TrivSqZeroExt.fst_inr,
    sub_zero, _root_.TrivSqZeroExt.snd_add, _root_.TrivSqZeroExt.snd_inl, zero_add,
    _root_.TrivSqZeroExt.snd_inr, _root_.TrivSqZeroExt.snd_sub, zero_sub,
    _root_.TrivSqZeroExt.fst_add, add_zero, smul_eq_mul, op_smul_eq_mul]
  rw [sub_eq_add_neg, neg_mul]

/-- Explicit left-fraction quotient formula for `PaperLib.OreLocalization.liftDerivation` on
$a /_{\mathrm{o}} s$. -/
@[simp, grind =] theorem liftDerivation_oreDiv
    (D : TauCeti.derivationLieAlgebra k A) (a : A) (s : S) :
    (liftDerivation S D : Module.End k (_root_.OreLocalization S A)) (a /ₒ s) =
      ((D : Module.End k A) a /ₒ s) - ((D : Module.End k A) (s : A) /ₒ s) * (a /ₒ s) := by
  have hmul (x : A) : ((1 : A) /ₒ s) * numeratorRingHom x = x /ₒ s := by
    rw [numeratorRingHom_apply, mul_div_one, one_mul]
  have h := liftDerivation_one_oreDiv_mul_numeratorRingHom S D a s
  rwa [hmul a, hmul ((D : Module.End k A) a), hmul ((D : Module.End k A) (s : A)),
    mul_assoc (((D : Module.End k A) (s : A)) /ₒ s), hmul a] at h

/-- Lifting $\mathrm{ad}_u$ along `numeratorRingHom` yields $\mathrm{ad}_{\iota(u)}$ on
$A[S^{-1}]$. -/
@[simp, grind =] theorem liftDerivation_innerDerivation (u : A) :
    liftDerivation S (TauCeti.innerDerivation k u) =
      TauCeti.innerDerivation k (numeratorRingHom u) :=
  (liftDerivation_unique fun a ↦ by
    simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_sub,
      map_mul]).symm

/-- Induced $k$-Lie homomorphism $\mathrm{HH}^1(A) \to \mathrm{HH}^1(A[S^{-1}])$ along $S$. -/
def mapFirstHochschildCohomology :
    RingTheory.FirstHochschildCohomology k A →ₗ⁅k⁆
      RingTheory.FirstHochschildCohomology k (_root_.OreLocalization S A) :=
  RingTheory.FirstHochschildCohomology.liftQ
    ((RingTheory.FirstHochschildCohomology.mk k
      (_root_.OreLocalization S A)).comp (liftDerivation S))
    fun u ↦ by simp

@[simp, grind =] theorem mapFirstHochschildCohomology_mk (D : TauCeti.derivationLieAlgebra k A) :
    mapFirstHochschildCohomology S (RingTheory.FirstHochschildCohomology.mk k A D) =
      RingTheory.FirstHochschildCohomology.mk k (_root_.OreLocalization S A)
        (liftDerivation S D) :=
  RingTheory.FirstHochschildCohomology.liftQ_mk _ _ D

variable {S} in
/-- When $S \le \mathrm{nonZeroDivisorsLeft}(A)$, `liftDerivation S` is injective, using
`OreLocalization.isLeftOreLocalization_numeratorRingHom`. -/
theorem liftDerivation_injective_of_le_nonZeroDivisorsLeft (hS : S ≤ nonZeroDivisorsLeft A) :
    Function.Injective (liftDerivation (k := k) S) := by
  intro D₁ D₂ hD; ext a
  apply (isLeftOreLocalization_numeratorRingHom hS).injective
  rw [← liftDerivation_numeratorRingHom S D₁ a, ← liftDerivation_numeratorRingHom S D₂ a, hD]

variable {S} in
/-- When $S \subseteq A$ is regular (`OreLocalization.IsRegularSubmonoid S`), `liftDerivation S`
is injective. -/
theorem liftDerivation_injective (hS : IsRegularSubmonoid S) :
    Function.Injective (liftDerivation (k := k) S) :=
  liftDerivation_injective_of_le_nonZeroDivisorsLeft hS.le_nonZeroDivisorsLeft

end LiftDerivation
end OreLocalization

end PaperLib
