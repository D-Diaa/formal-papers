/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import PaperLib.RingTheory.ArtinWedderburn.SemiprimeGoldieTheorem.SemiprimeGoldieQuotient
import PaperLib.RingTheory.WeylAlgebra.SkewField
import TauCeti.RingTheory.Noetherian.MulOpposite

/-!
# Iterated Skew-Polynomial Ore Extensions: Hilbert Basis, Classical Quotients, and Primeness

Extensions to `TauCeti.OreExtension`, `OreLocalization`, `WeylAlgebra`, and `TauCeti.QuantumPlane`
under `namespace PaperLib` and proved unconditionally under standard Lean axioms:

- **Top-degree triple-product identities**
  (`PaperLib.OreExtension.coeff_mul_C_mul_X_pow_mul_leading`,
  `PaperLib.OreExtension.coeff_mul_C_mul_leading`): leading-degree coefficient formulas for
  `p * (C c * X ^ m) * q` and `p * C c * q` over an arbitrary ring, without assuming absence of zero
  divisors.
- **Classical skew fields of right fractions and iterated Ore towers**
  (`PaperLib.OreLocalization.exists_divisionRing_isRightOreLocalization_of_isNoetherian_op`,
  `PaperLib.OreExtension.isRightNoetherian_domain_and_skewField_of_bijective`,
  `PaperLib.OreExtension.iteratedTower_isDomain`,
  `PaperLib.OreExtension.iteratedTower_isRightNoetherian_rightOre_skewField`): every right
  Noetherian domain embeds into a division ring of right fractions realized as the opposite of the
  left Ore localization of `Rᵐᵒᵖ`, and finite iterated Ore towers with bijective twists preserve
  these properties across every intermediate and top stage.
- **First Weyl algebra and quantum plane specializations**
  (`PaperLib.WeylAlgebra.unit_isNoetherian_domain_and_rightSkewField`,
  `PaperLib.QuantumPlane.twist_bijective`,
  `PaperLib.QuantumPlane.isNoetherian_domain_and_rightSkewField`): over any commutative Noetherian
  integral domain `k`, both `WeylAlgebra k Unit` and `TauCeti.QuantumPlane (q : k)` (for `q : kˣ`)
  are left and right Noetherian right Ore domains admitting division rings of right fractions.
- **Primeness, semiprimeness transfer, and infinite-order sharpness**
  (`PaperLib.OreExtension.isPrimeRing_of_bijective`,
  `PaperLib.OreExtension.isSemiprimeRing_of_finiteOrder`,
  `PaperLib.OreExtension.isSemiprimeRing_of_id`,
  `PaperLib.OreExtension.isSemiprimeRing_of_isLeftGoldieRing`,
  `PaperLib.OreExtension.isSemiprimeRing_of_isNoetherianRing`,
  `PaperLib.OreExtension.exists_bijective_not_isSemiprimeRing`): primeness transfer for bijective
  twists, semiprimeness transfer for finite-order automorphisms, differential (`σ = id`) extensions,
  semiprime left Goldie rings, and semiprime left Noetherian rings, together with sharpness via the
  shift automorphism `f ↦ (n ↦ f (n + 1))` on `ℤ → ℚ`.

## Main results

- `PaperLib.OreExtension.coeff_mul_C_mul_X_pow_mul_leading`,
  `PaperLib.OreExtension.coeff_mul_C_mul_leading`: top-degree triple-product and constant-insertion
  coefficient identities over arbitrary rings.
- `PaperLib.OreLocalization.exists_divisionRing_isRightOreLocalization_of_isNoetherian_op`:
  classical division ring of right fractions for any right Noetherian domain.
- `PaperLib.OreExtension.isRightNoetherian_domain_and_skewField_of_bijective`,
  `PaperLib.OreExtension.iteratedTower_isDomain`,
  `PaperLib.OreExtension.iteratedTower_isRightNoetherian_rightOre_skewField`: skew Hilbert basis,
  domain, right Ore, and skew-field transfer for single-step and iterated Ore extensions.
- `PaperLib.WeylAlgebra.unit_isNoetherian_domain_and_rightSkewField`,
  `PaperLib.QuantumPlane.twist_bijective`,
  `PaperLib.QuantumPlane.isNoetherian_domain_and_rightSkewField`: specializations to `WeylAlgebra`
  and `TauCeti.QuantumPlane`.
- `PaperLib.OreExtension.isPrimeRing_of_bijective`,
  `PaperLib.OreExtension.isSemiprimeRing_of_finiteOrder`,
  `PaperLib.OreExtension.isSemiprimeRing_of_id`,
  `PaperLib.OreExtension.isSemiprimeRing_of_isLeftGoldieRing`,
  `PaperLib.OreExtension.isSemiprimeRing_of_isNoetherianRing`,
  `PaperLib.OreExtension.exists_bijective_not_isSemiprimeRing`: primeness and semiprimeness
  transfer theorems and infinite-order shift counterexample.

## References

* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings* (2004),
  2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press,
  Ch. 1–2, Ch. 6, Ch. 10, ISBN 0-521-54537-4.
* [P. M. Cohn, *Skew Fields: Theory of General Division Rings*][cohn_1995] (1995), Encyclopedia of
  Mathematics and its Applications, Cambridge University Press, Ch. 1–2,
  doi:10.1017/CBO9781139087193.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155,
  Springer-Verlag, New York, Ch. IV, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.

## Tags

Ore extension, skew polynomial, Hilbert basis, Goldie ring, prime ring, semiprime ring, Weyl
algebra, quantum plane
-/

public section

open scoped nonZeroDivisors Polynomial

namespace PaperLib

/-! ### 1. Top-Degree Triple-Product Coefficient Formulas -/

namespace OreExtension

open TauCeti (SigmaDerivation)
open TauCeti.OreExtension

section TripleProductCoefficients

/-- Top-degree coefficient formula for a triple product `p * (C c * X ^ m) * q` in an Ore extension
over an arbitrary ring, without assuming absence of zero divisors. -/
theorem coeff_mul_C_mul_X_pow_mul_leading {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (p q : TauCeti.OreExtension σ δ) (c : R) (m : ℕ) :
    coeff (p * (C c * X ^ m) * q) (p.natDegree + m + q.natDegree) =
      p.leadingCoeff * (σ : R → R)^[p.natDegree] c *
        (σ : R → R)^[p.natDegree + m] q.leadingCoeff := by
  have hmon : (C (σ := σ) (δ := δ) c) * X ^ m = monomial m c :=
    C_mul_X_pow_eq_monomial c m
  have hdeg_mid : (C (σ := σ) (δ := δ) c * X ^ m).natDegree ≤ m := by
    rw [hmon]
    exact natDegree_monomial_le m c
  have hdeg_left : (p * (C (σ := σ) (δ := δ) c * X ^ m)).natDegree ≤ p.natDegree + m :=
    (natDegree_mul_le p _).trans (Nat.add_le_add_left hdeg_mid _)
  rw [coeff_mul_add_eq_of_natDegree_le hdeg_left le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl hdeg_mid, hmon,
    coeff_monomial, leadingCoeff_def, leadingCoeff_def]
  simp only [↓reduceIte]

/-- Top-degree coefficient formula for `p * C c * q` in an Ore extension over an arbitrary ring. -/
theorem coeff_mul_C_mul_leading {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (p q : TauCeti.OreExtension σ δ) (c : R) :
    coeff (p * C c * q) (p.natDegree + q.natDegree) =
      p.leadingCoeff * (σ : R → R)^[p.natDegree] (c * q.leadingCoeff) := by
  have h := coeff_mul_C_mul_X_pow_mul_leading p q c 0
  simp only [pow_zero, mul_one, add_zero] at h
  rw [h, iterate_map_mul, mul_assoc]

end TripleProductCoefficients

end OreExtension

/-! ### 2. Classical Right Skew Fields and Iterated Ore Towers -/

namespace OreLocalization

/-- Every right Noetherian domain satisfies the right Ore condition on its regular elements and
embeds into a classical skew field of right fractions realized as the opposite of the left Ore
localization of `Rᵐᵒᵖ`. -/
theorem exists_divisionRing_isRightOreLocalization_of_isNoetherian_op.{u}
    (R : Type u) [Ring R] [IsDomain R] [IsNoetherian Rᵐᵒᵖ R] :
    _root_.OreLocalization.SatisfiesRightOre R⁰ ∧
      ∃ (D : Type u) (_ : DivisionRing D) (h : R →+* D),
        _root_.OreLocalization.IsRightOreLocalization R⁰ h := by
  refine ⟨satisfiesRightOre_nonZeroDivisors_of_isRightNoetherianDomain, ?_⟩
  let instOre : _root_.OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := oreSetOpOfIsRightNoetherianDomain
  let D : Type u := (_root_.OreLocalization (Rᵐᵒᵖ)⁰ Rᵐᵒᵖ)ᵐᵒᵖ
  let numOp : Rᵐᵒᵖ →+* _root_.OreLocalization (Rᵐᵒᵖ)⁰ Rᵐᵒᵖ :=
    _root_.OreLocalization.numeratorRingHom
  let h : R →+* D :=
    { toFun := fun r ↦ MulOpposite.op (numOp (MulOpposite.op r))
      map_one' := by
        change MulOpposite.op (numOp (MulOpposite.op (1 : R))) = 1
        rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
      map_mul' := fun a b ↦ by
        change MulOpposite.op (numOp (MulOpposite.op (a * b))) =
          MulOpposite.op (numOp (MulOpposite.op a)) * MulOpposite.op (numOp (MulOpposite.op b))
        rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by
        change MulOpposite.op (numOp (MulOpposite.op (0 : R))) = 0
        rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
      map_add' := fun a b ↦ by
        change MulOpposite.op (numOp (MulOpposite.op (a + b))) =
          MulOpposite.op (numOp (MulOpposite.op a)) + MulOpposite.op (numOp (MulOpposite.op b))
        rw [MulOpposite.op_add, map_add, MulOpposite.op_add] }
  have hleft : _root_.OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ numOp :=
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom
  refine ⟨D, inferInstance, h, _root_.OreLocalization.isRightOreLocalization_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro a b hab
    exact MulOpposite.op_injective (hleft.injective (MulOpposite.op_injective hab))
  · intro s
    let s' : (Rᵐᵒᵖ)⁰ :=
      ⟨MulOpposite.op (s : R), _root_.OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr s.2⟩
    exact (hleft.isUnit s').op
  · intro t
    obtain ⟨a', s', hEq⟩ := hleft.exists_mul_eq t.unop
    let s : R⁰ := ⟨s'.1.unop, _root_.OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp (by
      rw [MulOpposite.op_unop]; exact s'.2)⟩
    refine ⟨a'.unop, s, ?_⟩
    change t * MulOpposite.op (numOp (MulOpposite.op s.1)) =
      MulOpposite.op (numOp (MulOpposite.op a'.unop))
    have hs' : MulOpposite.op s.1 = s'.1 := MulOpposite.op_unop s'.1
    rw [hs', MulOpposite.op_unop]
    have ht : t = MulOpposite.op t.unop := (MulOpposite.op_unop t).symm
    conv_lhs => rw [ht]
    rw [← MulOpposite.op_mul, hEq]

end OreLocalization

namespace OreExtension

open TauCeti (SigmaDerivation)
open TauCeti.OreExtension

/-- Noncommutative Hilbert basis and classical skew field of right fractions theorem for a
skew-polynomial Ore extension over a right Noetherian domain by a bijective twist. -/
theorem isRightNoetherian_domain_and_skewField_of_bijective.{u} {k : Type*} {R : Type u}
    [CommSemiring k] [Ring R] [Algebra k R] [IsDomain R] [IsNoetherian Rᵐᵒᵖ R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (hσ : Function.Bijective σ) :
    IsDomain (TauCeti.OreExtension σ δ) ∧
      IsNoetherian (TauCeti.OreExtension σ δ)ᵐᵒᵖ (TauCeti.OreExtension σ δ) ∧
      _root_.OreLocalization.SatisfiesRightOre (TauCeti.OreExtension σ δ)⁰ ∧
      ∃ (D : Type u) (_ : DivisionRing D) (h : TauCeti.OreExtension σ δ →+* D),
        _root_.OreLocalization.IsRightOreLocalization (TauCeti.OreExtension σ δ)⁰ h := by
  have : IsDomain (TauCeti.OreExtension σ δ) := TauCeti.OreExtension.isDomain hσ.injective
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_mulOpposite_iff.mpr inferInstance
  have : IsNoetherian (TauCeti.OreExtension σ δ)ᵐᵒᵖ (TauCeti.OreExtension σ δ) :=
    isNoetherianRing_mulOpposite_iff.mp
      (TauCeti.OreExtension.isNoetherianRing_mulOpposite_of_bijective hσ)
  obtain ⟨hOre, hSkew⟩ :=
    PaperLib.OreLocalization.exists_divisionRing_isRightOreLocalization_of_isNoetherian_op
      (TauCeti.OreExtension σ δ)
  exact ⟨inferInstance, inferInstance, hOre, hSkew⟩

/-- Iterated Ore tower domain transfer: in any finite tower of Ore extensions with injective twists
starting from a domain `A 0`, every intermediate and top ring `A i` is a domain. -/
theorem iteratedTower_isDomain.{u} {k : Type*} [CommSemiring k] {n : ℕ}
    (A : Fin (n + 1) → Type u) (hRing : ∀ i, Ring (A i)) (hAlg : ∀ i, Algebra k (A i))
    (hDom0 : IsDomain (A 0))
    (σ : ∀ i : Fin n, A i.castSucc →ₐ[k] A i.castSucc)
    (δ : ∀ i : Fin n, SigmaDerivation (σ i))
    (hσ : ∀ i : Fin n, Function.Injective (σ i))
    (e : ∀ i : Fin n, A i.succ ≃+* TauCeti.OreExtension (σ i) (δ i)) :
    ∀ i : Fin (n + 1), IsDomain (A i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact hDom0
  | succ j ih =>
    have : IsDomain (A j.castSucc) := ih
    have : IsDomain (TauCeti.OreExtension (σ j) (δ j)) :=
      TauCeti.OreExtension.isDomain (hσ j)
    exact (e j).toMulEquiv.isDomain (TauCeti.OreExtension (σ j) (δ j))

/-- Iterated Ore tower Hilbert basis and skew-field theorem: in any finite tower of Ore extensions
with bijective twists starting from a right Noetherian domain `A 0`, every stage `A i` is a right
Noetherian right Ore domain admitting a classical skew field of right fractions. -/
theorem iteratedTower_isRightNoetherian_rightOre_skewField.{u} {k : Type*} [CommSemiring k]
    {n : ℕ} (A : Fin (n + 1) → Type u) (hRing : ∀ i, Ring (A i)) (hAlg : ∀ i, Algebra k (A i))
    (hDom0 : IsDomain (A 0)) (hNoeth0 : IsNoetherian (A 0)ᵐᵒᵖ (A 0))
    (σ : ∀ i : Fin n, A i.castSucc →ₐ[k] A i.castSucc)
    (δ : ∀ i : Fin n, SigmaDerivation (σ i))
    (hσ : ∀ i : Fin n, Function.Bijective (σ i))
    (e : ∀ i : Fin n, A i.succ ≃+* TauCeti.OreExtension (σ i) (δ i)) :
    ∀ i : Fin (n + 1),
      IsDomain (A i) ∧
        IsNoetherian (A i)ᵐᵒᵖ (A i) ∧
        _root_.OreLocalization.SatisfiesRightOre (A i)⁰ ∧
        ∃ (D : Type u) (_ : DivisionRing D) (h : A i →+* D),
          _root_.OreLocalization.IsRightOreLocalization (A i)⁰ h := by
  have hDomNoeth : ∀ i : Fin (n + 1), IsDomain (A i) ∧ IsNoetherian (A i)ᵐᵒᵖ (A i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨hDom0, hNoeth0⟩
    | succ j ih =>
      rcases ih with ⟨hDomj, hNoethj⟩
      have : IsDomain (A j.castSucc) := hDomj
      have : IsNoetherian (A j.castSucc)ᵐᵒᵖ (A j.castSucc) := hNoethj
      have : IsNoetherianRing (A j.castSucc)ᵐᵒᵖ :=
        isNoetherianRing_mulOpposite_iff.mpr inferInstance
      have : IsDomain (TauCeti.OreExtension (σ j) (δ j)) :=
        TauCeti.OreExtension.isDomain (hσ j).injective
      have : IsNoetherianRing (TauCeti.OreExtension (σ j) (δ j))ᵐᵒᵖ :=
        TauCeti.OreExtension.isNoetherianRing_mulOpposite_of_bijective (hσ j)
      have : IsNoetherian (A j.succ)ᵐᵒᵖ (A j.succ) :=
        isNoetherianRing_mulOpposite_iff.mp
          (isNoetherianRing_of_ringEquiv _ (e j).symm.op)
      exact ⟨(e j).toMulEquiv.isDomain (TauCeti.OreExtension (σ j) (δ j)), inferInstance⟩
  intro i
  rcases hDomNoeth i with ⟨hDom, hNoeth⟩
  obtain ⟨hOre, hSkew⟩ :=
    PaperLib.OreLocalization.exists_divisionRing_isRightOreLocalization_of_isNoetherian_op (A i)
  exact ⟨hDom, hNoeth, hOre, hSkew⟩

end OreExtension

/-! ### 3. Flagship Applications: First Weyl Algebra and Quantum Plane -/

namespace WeylAlgebra

/-- The first Weyl algebra `WeylAlgebra k Unit` over any commutative Noetherian integral domain
(in particular over any field) is a left and right Noetherian right Ore domain admitting a
classical skew field of right fractions. -/
theorem unit_isNoetherian_domain_and_rightSkewField.{u} (k : Type u)
    [CommRing k] [IsDomain k] [IsNoetherianRing k] :
    IsDomain (_root_.WeylAlgebra k Unit) ∧
      IsNoetherianRing (_root_.WeylAlgebra k Unit) ∧
      IsNoetherian (_root_.WeylAlgebra k Unit)ᵐᵒᵖ (_root_.WeylAlgebra k Unit) ∧
      _root_.OreLocalization.SatisfiesRightOre (_root_.WeylAlgebra k Unit)⁰ ∧
      ∃ (D : Type u) (_ : DivisionRing D) (h : _root_.WeylAlgebra k Unit →+* D),
        _root_.OreLocalization.IsRightOreLocalization (_root_.WeylAlgebra k Unit)⁰ h := by
  have : IsDomain (_root_.WeylAlgebra k Unit) := _root_.WeylAlgebra.isDomain_unit k
  have : IsNoetherian (_root_.WeylAlgebra k Unit)ᵐᵒᵖ (_root_.WeylAlgebra k Unit) :=
    isNoetherianRing_mulOpposite_iff.mp _root_.WeylAlgebra.isNoetherianRing_mulOpposite_unit
  obtain ⟨hOre, hSkew⟩ :=
    PaperLib.OreLocalization.exists_divisionRing_isRightOreLocalization_of_isNoetherian_op
      (_root_.WeylAlgebra k Unit)
  exact ⟨inferInstance, _root_.WeylAlgebra.isNoetherianRing_unit, inferInstance, hOre, hSkew⟩

end WeylAlgebra

namespace QuantumPlane

/-- When `q` is a unit of a commutative ring `k`, the quantum-plane polynomial twist `y ↦ q y` is
bijective with inverse `y ↦ q⁻¹ y`. -/
theorem twist_bijective {k : Type*} [CommRing k] (q : kˣ) :
    Function.Bijective (TauCeti.QuantumPlane.twist (q : k)) := by
  have hLeft : (TauCeti.QuantumPlane.twist (↑q⁻¹ : k)).comp
      (TauCeti.QuantumPlane.twist (q : k)) = AlgHom.id k k[X] := by
    apply Polynomial.algHom_ext
    simp [TauCeti.QuantumPlane.twist_X, smul_smul]
  have hRight : (TauCeti.QuantumPlane.twist (q : k)).comp
      (TauCeti.QuantumPlane.twist (↑q⁻¹ : k)) = AlgHom.id k k[X] := by
    apply Polynomial.algHom_ext
    simp [TauCeti.QuantumPlane.twist_X, smul_smul]
  refine ⟨Function.LeftInverse.injective (g := TauCeti.QuantumPlane.twist (↑q⁻¹ : k)) ?_,
    Function.RightInverse.surjective (g := TauCeti.QuantumPlane.twist (↑q⁻¹ : k)) ?_⟩
  · intro p
    exact AlgHom.congr_fun hLeft p
  · intro p
    exact AlgHom.congr_fun hRight p

/-- The quantum plane `TauCeti.QuantumPlane (q : k)` at any unit parameter `q : kˣ` over a
commutative Noetherian integral domain (in particular over any field) is a left and right
Noetherian right Ore domain admitting a classical skew field of right fractions. -/
theorem isNoetherian_domain_and_rightSkewField.{u} {k : Type u}
    [CommRing k] [IsDomain k] [IsNoetherianRing k] (q : kˣ) :
    IsDomain (TauCeti.QuantumPlane (q : k)) ∧
      IsNoetherianRing (TauCeti.QuantumPlane (q : k)) ∧
      IsNoetherian (TauCeti.QuantumPlane (q : k))ᵐᵒᵖ (TauCeti.QuantumPlane (q : k)) ∧
      _root_.OreLocalization.SatisfiesRightOre (TauCeti.QuantumPlane (q : k))⁰ ∧
      ∃ (D : Type u) (_ : DivisionRing D) (h : TauCeti.QuantumPlane (q : k) →+* D),
        _root_.OreLocalization.IsRightOreLocalization (TauCeti.QuantumPlane (q : k))⁰ h := by
  have : IsNoetherianRing k[X] := Polynomial.isNoetherianRing
  have : IsNoetherian k[X]ᵐᵒᵖ k[X] := isNoetherianRing_mulOpposite_iff.mp inferInstance
  have hq : Function.Bijective (TauCeti.QuantumPlane.twist (q : k)) := twist_bijective q
  have hLNoeth : IsNoetherianRing (TauCeti.QuantumPlane (q : k)) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective hq
  obtain ⟨hDom, hRNoeth, hOre, hSkew⟩ :=
    PaperLib.OreExtension.isRightNoetherian_domain_and_skewField_of_bijective
      (δ := (0 : TauCeti.SigmaDerivation _)) hq
  exact ⟨hDom, hLNoeth, hRNoeth, hOre, hSkew⟩

end QuantumPlane

/-! ### 4. Primeness, Semiprimeness Transfer, and Infinite-Order Sharpness -/

namespace OreExtension

open TauCeti (SigmaDerivation)
open TauCeti.OreExtension

section PrimenessAndSemiprimeness

/-- Primeness transfer: for any prime ring `R`, bijective algebra endomorphism `σ`, and
`σ`-derivation `δ`, the Ore extension `TauCeti.OreExtension σ δ` is a prime ring. -/
theorem isPrimeRing_of_bijective {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (hP : IsPrimeRing R) {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (hσ : Function.Bijective σ) :
    IsPrimeRing (TauCeti.OreExtension σ δ) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hP ⊢
  rcases hP with ⟨_, hPrime⟩
  refine ⟨inferInstance, ?_⟩
  intro p q hpq
  by_contra hne
  push Not at hne
  rcases hne with ⟨hp, hq⟩
  have hleadp : p.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hp
  have hleadq : q.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hq
  have hσq : (σ : R → R)^[p.natDegree] q.leadingCoeff ≠ 0 := by
    intro hzero
    apply hleadq
    apply hσ.injective.iterate p.natDegree
    rw [hzero, iterate_map_zero]
  have hmul : ∀ r : R, p.leadingCoeff * r * (σ : R → R)^[p.natDegree] q.leadingCoeff = 0 := by
    intro r
    obtain ⟨c, rfl⟩ := hσ.surjective.iterate p.natDegree r
    have hzero := hpq (C c)
    have hcoeff :=
      congrArg (fun f : TauCeti.OreExtension σ δ ↦ coeff f (p.natDegree + q.natDegree)) hzero
    rw [coeff_mul_C_mul_leading, iterate_map_mul, ← mul_assoc, coeff_zero] at hcoeff
    exact hcoeff
  rcases hPrime p.leadingCoeff ((σ : R → R)^[p.natDegree] q.leadingCoeff) hmul with h1 | h2
  · exact hleadp h1
  · exact hσq h2

/-- Semiprimeness transfer for finite-order automorphisms: if `R` is semiprime and `σ` is a
bijective algebra endomorphism of finite order `d > 0`, then `TauCeti.OreExtension σ δ` is
semiprime for every `σ`-derivation `δ`. -/
theorem isSemiprimeRing_of_finiteOrder {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (hsp : IsSemiprimeRing R) {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (hσ : Function.Bijective σ) (hord : ∃ d : ℕ, 0 < d ∧ (σ : R → R)^[d] = id) :
    IsSemiprimeRing (TauCeti.OreExtension σ δ) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hsp ⊢
  obtain ⟨d, hd_pos, hσd⟩ := hord
  intro p hp
  by_contra hp0
  have ha0 : p.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hp0
  let m : ℕ := p.natDegree
  let j : ℕ := (d - 1) * m
  have hmj : m + j = d * m := by
    have hd1 : 1 + (d - 1) = d := Nat.add_sub_of_le hd_pos
    calc
      m + j = 1 * m + (d - 1) * m := by rw [one_mul]
      _ = (1 + (d - 1)) * m := by rw [add_mul]
      _ = d * m := by rw [hd1]
  have hσdm : (σ : R → R)^[m + j] p.leadingCoeff = p.leadingCoeff := by
    rw [hmj, Function.iterate_mul, hσd, Function.iterate_id, id_eq]
  have hall : ∀ r : R, p.leadingCoeff * r * p.leadingCoeff = 0 := by
    intro r
    obtain ⟨c, rfl⟩ := hσ.surjective.iterate m r
    have hzero := hp (C c * X ^ j)
    have hcoeff :=
      congrArg (fun f : TauCeti.OreExtension σ δ ↦ coeff f (m + j + m)) hzero
    have hlead := coeff_mul_C_mul_X_pow_mul_leading p p c j
    change coeff (p * (C c * X ^ j) * p) (m + j + m) =
      p.leadingCoeff * (σ : R → R)^[m] c * (σ : R → R)^[m + j] p.leadingCoeff at hlead
    rw [hlead, hσdm, coeff_zero] at hcoeff
    exact hcoeff
  exact ha0 (hsp p.leadingCoeff hall)

/-- Semiprimeness transfer for differential operator extensions (`σ = id`): if `R` is semiprime,
then `TauCeti.OreExtension (AlgHom.id k R) δ` is semiprime for every derivation `δ`. -/
theorem isSemiprimeRing_of_id {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (hsp : IsSemiprimeRing R) (δ : SigmaDerivation (AlgHom.id k R)) :
    IsSemiprimeRing (TauCeti.OreExtension (AlgHom.id k R) δ) :=
  isSemiprimeRing_of_finiteOrder hsp Function.bijective_id ⟨1, Nat.one_pos, rfl⟩

/-- Semiprimeness transfer for semiprime left Goldie rings: if `R` is a semiprime left Goldie ring
and `σ` is a bijective algebra endomorphism, then `TauCeti.OreExtension σ δ` is semiprime for every
`σ`-derivation `δ`. -/
theorem isSemiprimeRing_of_isLeftGoldieRing.{u} {k : Type*} {R : Type u} [CommSemiring k]
    [Ring R] [Algebra k R] (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R)
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (hσ : Function.Bijective σ) :
    IsSemiprimeRing (TauCeti.OreExtension σ δ) := by
  -- Step 1: Decompose `R` into finitely many incomparable minimal prime ideals `P i`.
  obtain ⟨s, _, _, _, _, _, P, _, _, hInf, hPrime, _, _, _, hIncomp, hMin⟩ :=
    hsp.exists_finitePrimeDecomposition_leftGoldie hG
  -- Step 2: Show the automorphism `σ` permutes `{P i}` and obtain a common period `d > 0`.
  let eσ : R ≃+* R := (AlgEquiv.ofBijective σ hσ).toRingEquiv
  have hcomap_prime : ∀ i : Fin s, ((P i).comap eσ.toRingHom).IsPrime := fun i ↦
    (TwoSidedIdeal.comap_isPrime_iff_of_surjective eσ.toRingHom eσ.surjective).mpr (hPrime i)
  have hperm_ex : ∀ i : Fin s, ∃ j : Fin s, (P i).comap eσ.toRingHom = P j := by
    intro i
    obtain ⟨j, hle1⟩ := hMin ((P i).comap eσ.toRingHom) (hcomap_prime i)
    have hPj_prime : ((P j).comap eσ.symm.toRingHom).IsPrime :=
      (TwoSidedIdeal.comap_isPrime_iff_of_surjective eσ.symm.toRingHom eσ.symm.surjective).mpr
        (hPrime j)
    obtain ⟨l, hle2⟩ := hMin ((P j).comap eσ.symm.toRingHom) hPj_prime
    have hli : P l ≤ P i := fun x hx ↦ by
      have hx1 : eσ.symm x ∈ P j := (TwoSidedIdeal.mem_comap eσ.symm.toRingHom).mp (hle2 hx)
      have hx2 : eσ (eσ.symm x) ∈ P i := (TwoSidedIdeal.mem_comap eσ.toRingHom).mp (hle1 hx1)
      rwa [eσ.apply_symm_apply] at hx2
    have hl_eq : l = i := hIncomp l i hli
    refine ⟨j, le_antisymm ?_ hle1⟩
    intro x hx
    have hx' : eσ x ∈ P l := hl_eq ▸ (TwoSidedIdeal.mem_comap eσ.toRingHom).mp hx
    have hx'' : eσ.symm (eσ x) ∈ P j := (TwoSidedIdeal.mem_comap eσ.symm.toRingHom).mp (hle2 hx')
    rwa [eσ.symm_apply_apply] at hx''
  choose π hπ using hperm_ex
  have hπ_inj : Function.Injective π := fun i₁ i₂ hEq ↦ by
    have hPeq : P i₁ = P i₂ := by
      ext x
      have h1 := SetLike.ext_iff.mp (hπ i₁) (eσ.symm x)
      have h2 := SetLike.ext_iff.mp (hπ i₂) (eσ.symm x)
      simp only [TwoSidedIdeal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply] at h1 h2
      rw [h1, hEq, ← h2]
    exact hIncomp i₁ i₂ hPeq.le
  let g : Equiv.Perm (Fin s) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  let d : ℕ := orderOf g
  have hd_pos : 0 < d := orderOf_pos g
  have hπ_mem : ∀ (n : ℕ) (i : Fin s) (x : R),
      x ∈ P (π^[n] i) ↔ (σ : R → R)^[n] x ∈ P i := fun n ↦ by
    induction n with
    | zero => intro i x; rfl
    | succ n ih =>
      intro i x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      have hstep := SetLike.ext_iff.mp (hπ (π^[n] i)) x
      simp only [TwoSidedIdeal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hstep
      have heσx : eσ x = σ x := rfl
      rw [← hstep, heσx, ih]
  have hgd : ∀ i : Fin s, π^[d] i = i := fun i ↦ by
    have hval := congrArg (fun τ : Equiv.Perm (Fin s) ↦ τ i) (pow_orderOf_eq_one g)
    have hcoe : (g : Fin s → Fin s) = π := rfl
    change ((g ^ d : Equiv.Perm (Fin s)) : Fin s → Fin s) i = (1 : Equiv.Perm (Fin s)) i at hval
    rwa [Equiv.Perm.coe_pow, hcoe, Equiv.Perm.one_apply] at hval
  have hσd_mem : ∀ (m : ℕ) (i : Fin s) (x : R),
      (σ : R → R)^[d * m] x ∈ P i ↔ x ∈ P i := fun m i x ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← hπ_mem d i, hgd i, ih]
  -- Step 3: Pick `i` with `lc(p) ∉ P i` and test `p * (C c * X ^ ((d - 1) * m)) * p = 0`.
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro p hp
  by_contra hp0
  have ha0 : p.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hp0
  have hex : ∃ i : Fin s, p.leadingCoeff ∉ P i := by
    by_contra hall
    push Not at hall
    have hmem : p.leadingCoeff ∈ (⨅ i : Fin s, P i) := (TwoSidedIdeal.mem_iInf R).mpr hall
    rw [hInf] at hmem
    exact ha0 ((TwoSidedIdeal.mem_bot R).mp hmem)
  obtain ⟨i, hi⟩ := hex
  let m : ℕ := p.natDegree
  let j : ℕ := (d - 1) * m
  have hmj : m + j = d * m := by
    have hd1 : 1 + (d - 1) = d := Nat.add_sub_of_le hd_pos
    calc m + j = 1 * m + (d - 1) * m := by rw [one_mul]
      _ = (1 + (d - 1)) * m := by rw [add_mul]
      _ = d * m := by rw [hd1]
  have hmul_mem : ∀ r : R,
      p.leadingCoeff * r * (σ : R → R)^[d * m] p.leadingCoeff ∈ P i := fun r ↦ by
    obtain ⟨c, rfl⟩ := hσ.surjective.iterate m r
    have hzero := hp (C c * X ^ j)
    have hcoeff :=
      congrArg (fun f : TauCeti.OreExtension σ δ ↦ coeff f (m + j + m)) hzero
    have hlead := coeff_mul_C_mul_X_pow_mul_leading p p c j
    change coeff (p * (C c * X ^ j) * p) (m + j + m) =
      p.leadingCoeff * (σ : R → R)^[m] c * (σ : R → R)^[m + j] p.leadingCoeff at hlead
    rw [hlead, hmj, coeff_zero] at hcoeff
    rw [hcoeff]
    exact (P i).zero_mem
  rcases (hPrime i).mem_or_mem_of_forall_mul_mul_mem hmul_mem with h1 | h2
  · exact hi h1
  · exact hi ((hσd_mem m i p.leadingCoeff).mp h2)

/-- Semiprimeness transfer for semiprime left Noetherian rings: if `R` is a semiprime left
Noetherian ring and `σ` is a bijective algebra endomorphism, then `TauCeti.OreExtension σ δ` is
semiprime for every `σ`-derivation `δ`. -/
theorem isSemiprimeRing_of_isNoetherianRing.{u} {k : Type*} {R : Type u} [CommSemiring k]
    [Ring R] [Algebra k R] [IsNoetherianRing R] (hsp : IsSemiprimeRing R)
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (hσ : Function.Bijective σ) :
    IsSemiprimeRing (TauCeti.OreExtension σ δ) :=
  isSemiprimeRing_of_isLeftGoldieRing hsp isLeftGoldieRing_of_isNoetherianRing hσ

private def intShiftAlgHom : (ℤ → ℚ) →ₐ[ℚ] (ℤ → ℚ) where
  toFun f n := f (n + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem intShiftAlgHom_apply (f : ℤ → ℚ) (n : ℤ) : intShiftAlgHom f n = f (n + 1) :=
  rfl

private theorem intShiftAlgHom_iterate_apply (m : ℕ) (f : ℤ → ℚ) (n : ℤ) :
    (intShiftAlgHom : (ℤ → ℚ) → (ℤ → ℚ))^[m] f n = f (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', intShiftAlgHom_apply, ih]
    congr 1
    omega

/-- Sharpness of the finite-order / Goldie hypothesis for semiprimeness transfer: the infinite
product ring `ℤ → ℚ` is semiprime and admits a bijective `ℚ`-algebra endomorphism `σ` (the shift
`f ↦ (n ↦ f (n + 1))`) such that `TauCeti.OreExtension σ 0` is not semiprime (`C e₀ * X` satisfies
`p * r * p = 0`). -/
theorem exists_bijective_not_isSemiprimeRing :
    ∃ (σ : (ℤ → ℚ) →ₐ[ℚ] (ℤ → ℚ)),
      IsSemiprimeRing (ℤ → ℚ) ∧
        Function.Bijective σ ∧
        ¬ IsSemiprimeRing (TauCeti.OreExtension σ 0) := by
  refine ⟨intShiftAlgHom, ?_, ?_, ?_⟩
  -- Step 1: Show `ℤ → ℚ` is semiprime by pointwise evaluation at `1`.
  · rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro a ha
    ext n
    have h1 := congrFun (ha 1) n
    simp only [Pi.mul_apply, mul_one, Pi.zero_apply] at h1
    exact mul_self_eq_zero.mp h1
  -- Step 2: Verify `intShiftAlgHom` is bijective with inverse `g ↦ (n ↦ g (n - 1))`.
  · refine ⟨?_, ?_⟩
    · intro f g hfg
      ext n
      have h := congrFun hfg (n - 1)
      simpa [intShiftAlgHom_apply] using h
    · intro g
      refine ⟨fun n ↦ g (n - 1), ?_⟩
      ext n
      simp [intShiftAlgHom_apply]
  -- Step 3: Show `p = C e₀ * X ≠ 0` satisfies `p * r * p = 0` for every `r`.
  · intro hsp
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hsp
    let e₀ : ℤ → ℚ := fun n ↦ if n = 0 then 1 else 0
    let p : TauCeti.OreExtension intShiftAlgHom 0 := C e₀ * X
    have hp_ne : p ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : TauCeti.OreExtension intShiftAlgHom 0 ↦ coeff f 1) h0
      have hpmon : p = monomial 1 e₀ := by
        simpa [p, pow_one] using C_mul_X_pow_eq_monomial (σ := intShiftAlgHom) (δ := 0) e₀ 1
      rw [hpmon, coeff_monomial, coeff_zero] at hc
      simp only [↓reduceIte] at hc
      have h00 := congrFun hc 0
      simp [e₀] at h00
    have hprp : ∀ r : TauCeti.OreExtension intShiftAlgHom 0, p * r * p = 0 := by
      intro r
      induction r using induction_on with
      | zero => simp
      | add m a q _ _ ih =>
        rw [mul_add, add_mul, ih, add_zero]
        have hmon : monomial (σ := intShiftAlgHom) (δ := 0) m a = C a * X ^ m :=
          (C_mul_X_pow_eq_monomial a m).symm
        rw [hmon]
        have hX1 : (X : TauCeti.OreExtension intShiftAlgHom 0) * C a =
            C (intShiftAlgHom a) * X := by
          rw [X_mul_C]
          simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
        have hXm : (X : TauCeti.OreExtension intShiftAlgHom 0) ^ (m + 1) * C e₀ =
            C ((intShiftAlgHom : (ℤ → ℚ) → (ℤ → ℚ))^[m + 1] e₀) * X ^ (m + 1) :=
          X_pow_mul_C_zero (σ := intShiftAlgHom) (m + 1) e₀
        have hprod0 : e₀ * intShiftAlgHom a *
            (intShiftAlgHom : (ℤ → ℚ) → (ℤ → ℚ))^[m + 1] e₀ = 0 := by
          ext z
          simp only [Pi.mul_apply, Pi.zero_apply, intShiftAlgHom_iterate_apply]
          by_cases hz : z = 0
          · have hzm : z + ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
            have hez : e₀ (z + ((m + 1 : ℕ) : ℤ)) = 0 :=
              ite_eq_right_iff.mpr (fun h ↦ (hzm h).elim)
            rw [hez, mul_zero]
          · have hez : e₀ z = 0 := ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)
            rw [hez, zero_mul, zero_mul]
        calc
          p * (C a * X ^ m) * p
              = C e₀ * (X * C a) * X ^ m * C e₀ * X := by
                simp only [p, mul_assoc]
          _ = C e₀ * (C (intShiftAlgHom a) * X) * X ^ m * C e₀ * X := by rw [hX1]
          _ = C (e₀ * intShiftAlgHom a) * ((X * X ^ m) * C e₀) * X := by
                rw [C_mul]; simp only [mul_assoc]
          _ = C (e₀ * intShiftAlgHom a) * (X ^ (m + 1) * C e₀) * X := by
                rw [← pow_succ']
          _ = (C (e₀ * intShiftAlgHom a) *
                C ((intShiftAlgHom : (ℤ → ℚ) → (ℤ → ℚ))^[m + 1] e₀)) *
                X ^ (m + 1) * X := by
                rw [hXm]; simp only [mul_assoc]
          _ = C (e₀ * intShiftAlgHom a *
                (intShiftAlgHom : (ℤ → ℚ) → (ℤ → ℚ))^[m + 1] e₀) *
                X ^ (m + 1) * X := by rw [← C_mul]
          _ = 0 := by rw [hprod0, map_zero, zero_mul, zero_mul]
    exact hp_ne (hsp p hprp)

end PrimenessAndSemiprimeness

end OreExtension

end PaperLib
