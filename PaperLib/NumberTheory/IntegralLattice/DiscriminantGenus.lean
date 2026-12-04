/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Characteristic
public import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Form

import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.SmallRelations
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Classification
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.PiClassification
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.NumberTheory.IntegralLattice.Diagonalization
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Unimodular
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Diagonal
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.Basic

/-!
# Odd-Order Quadratic Refinements and Nikulin's Odd-Prime Discriminant Genus Criteria

Under standard Lean axioms, this module establishes the canonical quadratic refinement on finite
symmetric bilinear modules of odd cardinality and proves Nikulin's local and global converse
discriminant-form genus criteria for nondegenerate integral symmetric lattices at odd primes:

1. **Unique quadratic refinement at odd order** (`FiniteBilinearModule`, `FiniteQuadraticModule`):
   every finite symmetric bilinear module `A` of odd cardinality `|A| = 2 t + 1` admits a unique
   `ℚ/ℤ`-valued quadratic map `PaperLib.FiniteBilinearModule.oddQuadraticMap` whose polar pairing
   equals `A.pairing`, given explicitly by `((|A| + 1) / 2) • A.pairing x x`. Consequently, any
   pairing-preserving additive homomorphism between finite quadratic modules of odd cardinality
   preserves their quadratic maps, and `FiniteQuadraticModule` isometries coincide with polar
   `FiniteBilinearModule` isometries at odd order (`dyadicU 1` and `dyadicV 1` on `(ℤ/2)²` witness
   failure at even order `4`).
2. **Nikulin's odd-prime local converse and global genus reductions** (`IntegralLattice`):
   for nondegenerate integral lattices `L` and `M` of equal rank at an odd prime `p` with
   `det(L) · det(M)` a square in `ℚ_p`, an isometry of `p`-primary discriminant bilinear modules
   `(A_L, b_L)_p ≅ (A_M, b_M)_p` lifts to a `ℤ_p`-isometry `L_p ≅ M_p` of localized integral
   lattices. Globally, equal real signatures together with `(A_L, b_L) ≅ (A_M, b_M)` force
   `det L = det M`, yield `L_p ≅ M_p` at every odd prime `p`, reduce `L.SameGenus M` to dyadic
   equivalence `L_2 ≅ M_2`, and classify the genus of odd-discriminant lattices (both in the even
   case via `(A_L, q_L)` or `(A_L, b_L)` and in general via dyadic parity and characteristic-vector
   oddity modulo `8`).

## Main definitions

Inside `namespace PaperLib`:

- `FiniteBilinearModule.oddQuadraticMap`,
  `FiniteBilinearModule.toFiniteQuadraticModuleOfOdd`: canonical quadratic refinement
  and packaged finite quadratic module for an odd-order finite bilinear module.
- `FiniteBilinearModule.Isometry.restrictPrimaryComponent`: restriction of a global
  bilinear isometry to the `p`-primary torsion subgroup.
- `FiniteBilinearModule.Isometry.toFiniteQuadraticModuleOfOdd`: lift of a polar
  bilinear isometry to a quadratic isometry at odd cardinality.

## Main results

Inside `namespace PaperLib`:

- `FiniteBilinearModule.eq_oddQuadraticMap_of_polar_eq`,
  `FiniteBilinearModule.existsUnique_quadratic_polar_eq_of_odd`,
  `FiniteQuadraticModule.quadratic_eq_oddQuadraticMap`: existence and uniqueness of the
  compatible quadratic refinement on an odd-order finite bilinear module.
- `FiniteQuadraticModule.map_quadratic_of_odd`,
  `FiniteQuadraticModule.nonempty_isometry_iff_toFiniteBilinearModule_of_odd`:
  automatic quadratic preservation and equivalence of quadratic and polar bilinear isometries at
  odd order.
- `IntegralLattice.localIntegralForm_equivalent_of_primaryDiscriminantBilinearIsometry`,
  `IntegralLattice.localIntegralForm_equivalent_iff_primaryDiscriminantBilinearIsometry`:
  Nikulin's odd-prime local converse lifting `p`-primary discriminant bilinear isometries to
  `ℤ_p`-lattice isometries.
- `IntegralLattice.determinant_eq_of_signature_eq_of_discriminantBilinearIsometry`,
  `IntegralLattice.localIntegralForm_equivalent_of_signature_eq_of_discriminantBilinearIsometry`,
  `IntegralLattice.sameGenus_iff_localIntegralForm_two_equivalent_of_discriminantBilinearIsometry`:
  global determinant determination, odd-prime local equivalence, and genus reduction to `p = 2`.
- `IntegralLattice.IsEven.sameGenus_iff_signature_eq_and_discriminantBilinearIsometry_of_odd`,
  `IntegralLattice.IsEven.sameGenus_iff_signature_eq_and_discriminantQuadraticIsometry_of_odd`,
  `IntegralLattice.IsEven.sameGenus_tfae_of_odd`: Nikulin's genus theorem (`List.TFAE`)
  for even lattices of odd discriminant.
- `IntegralLattice.sameGenus_iff_of_odd_discriminant`: complete genus characterization
  for odd-discriminant nondegenerate lattices via signature, discriminant bilinear form, parity,
  and dyadic characteristic-vector oddity modulo `8`.
- `FiniteQuadraticModule.exists_nontrivial_odd_isometry_of_polar_isometry`,
  `FiniteQuadraticModule.exists_nontrivial_even_polar_isometry_not_isometry`,
  `IntegralLattice.exists_nontrivial_isEven_odd_discriminant_sameGenus`,
  `IntegralLattice.exists_nontrivial_odd_discriminant_signature_eq_not_sameGenus`:
  nontrivial positive and negative sharpness theorems.

## References

- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Grundlehren
  der mathematischen Wissenschaften **290**, Springer, New York, 1999,
  `doi:10.1007/978-1-4757-6568-7`.
- Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511666155`.
- J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Springer-Verlag, Berlin, 1973,
  `doi:10.1007/978-3-642-88330-9`.
- V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR-Izv. **14** (1980), 103–167, `doi:10.1070/im1980v014n01abeh001060`.
- W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften
  **270**, Springer-Verlag, Berlin, 1985, `doi:10.1007/978-3-642-69971-9`.
-/

public section

open Module AddCommGroup Finset TauCeti

/-! ### Unique quadratic refinement on finite bilinear modules of odd order -/

namespace PaperLib.FiniteBilinearModule

open TauCeti.FiniteBilinearModule

private lemma oddQuadraticMap_companion (A : FiniteBilinearModule) (hA : Odd (Nat.card A))
    (x y : A) :
    ((Nat.card A + 1) / 2) • A.pairing (x + y) (x + y) =
      ((Nat.card A + 1) / 2) • A.pairing x x + ((Nat.card A + 1) / 2) • A.pairing y y +
        A.pairing x y := by
  have hdiv : 2 * ((Nat.card A + 1) / 2) = Nat.card A + 1 := by obtain ⟨t, ht⟩ := hA; omega
  have hm : Nat.card A • A.pairing x y = 0 := by
    rw [A.pairing_comm, ← map_nsmul, card_nsmul_eq_zero', map_zero]
  rw [A.pairing_add_left, A.pairing_add_right, A.pairing_add_right, A.pairing_comm y x]
  simp only [smul_add]
  calc ((Nat.card A + 1) / 2) • A.pairing x x + ((Nat.card A + 1) / 2) • A.pairing x y +
        (((Nat.card A + 1) / 2) • A.pairing x y + ((Nat.card A + 1) / 2) • A.pairing y y)
      = ((Nat.card A + 1) / 2) • A.pairing x x + ((Nat.card A + 1) / 2) • A.pairing y y +
          (2 * ((Nat.card A + 1) / 2)) • A.pairing x y := by rw [mul_nsmul', two_nsmul]; abel
    _ = ((Nat.card A + 1) / 2) • A.pairing x x + ((Nat.card A + 1) / 2) • A.pairing y y +
          A.pairing x y := by rw [hdiv, add_nsmul, one_nsmul, hm, zero_add]

/-- For a finite symmetric bilinear module `A` of odd cardinality, the canonical `ℚ/ℤ`-valued
quadratic refinement `x ↦ ((|A| + 1) / 2) • A.pairing x x` whose polar pairing equals
`A.pairing`. -/
noncomputable def oddQuadraticMap (A : FiniteBilinearModule) (hA : Odd (Nat.card A)) :
    QuadraticMap ℤ A (AddCircle (1 : ℚ)) where
  toFun x := ((Nat.card A + 1) / 2) • A.pairing x x
  toFun_smul r x := by
    rw [A.pairing_comm (r • x) (r • x), map_zsmul, A.pairing_comm (r • x) x, map_zsmul,
      ← mul_zsmul, smul_comm]
  exists_companion' := ⟨A.toBilin, fun x y ↦ by
    rw [toBilin_apply]
    exact oddQuadraticMap_companion A hA x y⟩

/-- Evaluation formula for `oddQuadraticMap A hA`:
`x ↦ ((Nat.card A + 1) / 2) • A.pairing x x`. -/
@[simp, grind =]
theorem oddQuadraticMap_apply (A : FiniteBilinearModule) (hA : Odd (Nat.card A)) (x : A) :
    oddQuadraticMap A hA x = ((Nat.card A + 1) / 2) • A.pairing x x := by
  rfl

/-- `oddQuadraticMap` is `(|A| + 1) / 2` times the diagonal quadratic map of `A.toBilin`. -/
theorem oddQuadraticMap_def (A : FiniteBilinearModule) (hA : Odd (Nat.card A)) :
    oddQuadraticMap A hA =
      ((Nat.card A + 1) / 2) • LinearMap.BilinMap.toQuadraticMap A.toBilin := by
  ext x
  rw [oddQuadraticMap_apply, smul_apply, LinearMap.BilinMap.toQuadraticMap_apply, toBilin_apply]

/-- The polar form of `oddQuadraticMap` recovers the symmetric pairing of `A`. -/
@[simp, grind =]
theorem polar_oddQuadraticMap (A : FiniteBilinearModule) (hA : Odd (Nat.card A)) (x y : A) :
    QuadraticMap.polar (oddQuadraticMap A hA) x y = A.pairing x y := by
  rw [QuadraticMap.polar, oddQuadraticMap_apply, oddQuadraticMap_apply, oddQuadraticMap_apply,
    oddQuadraticMap_companion A hA x y]
  abel

/-- Package a finite bilinear module `A` of odd cardinality together with its canonical quadratic
refinement `oddQuadraticMap` as a `FiniteQuadraticModule`. -/
@[expose] noncomputable def toFiniteQuadraticModuleOfOdd (A : FiniteBilinearModule)
    (hA : Odd (Nat.card A)) : FiniteQuadraticModule where
  toFiniteBilinearModule := A
  quadratic := oddQuadraticMap A hA
  polar_eq_pairing' := polar_oddQuadraticMap A hA

/-- The underlying finite bilinear module of `toFiniteQuadraticModuleOfOdd A hA` is `A`. -/
@[simp]
theorem toFiniteQuadraticModuleOfOdd_toFiniteBilinearModule (A : FiniteBilinearModule)
    (hA : Odd (Nat.card A)) :
    (toFiniteQuadraticModuleOfOdd A hA).toFiniteBilinearModule = A :=
  rfl

/-- The quadratic map of `toFiniteQuadraticModuleOfOdd A hA` is `oddQuadraticMap A hA`. -/
@[simp]
theorem toFiniteQuadraticModuleOfOdd_quadratic (A : FiniteBilinearModule)
    (hA : Odd (Nat.card A)) :
    (toFiniteQuadraticModuleOfOdd A hA).quadratic = oddQuadraticMap A hA :=
  rfl

/-- Every `ℚ/ℤ`-valued quadratic map on `A` whose polar pairing equals `A.pairing` coincides with
`oddQuadraticMap A hA` when `|A|` is odd. -/
theorem eq_oddQuadraticMap_of_polar_eq (A : FiniteBilinearModule) (hA : Odd (Nat.card A))
    {q : QuadraticMap ℤ A (AddCircle (1 : ℚ))}
    (hq : ∀ x y, QuadraticMap.polar q x y = A.pairing x y) :
    q = oddQuadraticMap A hA := by
  ext x
  have hm : Nat.card A • q x = 0 :=
    (TauCeti.FiniteQuadraticModule.ofQuadraticMap q).nsmul_quadratic_of_odd hA x
      (card_nsmul_eq_zero' (G := A) (x := x))
  have hdiv : 2 * ((Nat.card A + 1) / 2) = Nat.card A + 1 := by obtain ⟨t, ht⟩ := hA; omega
  rw [oddQuadraticMap_apply, ← hq x x, QuadraticMap.polar_self, ← mul_nsmul, hdiv, add_nsmul,
    one_nsmul, hm, zero_add]

/-- Every finite symmetric bilinear module of odd cardinality admits a unique compatible
`ℚ/ℤ`-valued quadratic refinement. -/
theorem existsUnique_quadratic_polar_eq_of_odd (A : FiniteBilinearModule)
    (hA : Odd (Nat.card A)) :
    ∃! q : QuadraticMap ℤ A (AddCircle (1 : ℚ)),
      ∀ x y, QuadraticMap.polar q x y = A.pairing x y :=
  ⟨oddQuadraticMap A hA, polar_oddQuadraticMap A hA,
    fun _ hq ↦ eq_oddQuadraticMap_of_polar_eq A hA hq⟩

/-- Restrict an isometry `e : A ≃ B` of finite bilinear modules to the `p`-primary torsion
subgroups `primaryComponent A p` and `primaryComponent B p`. -/
noncomputable def Isometry.restrictPrimaryComponent {A B : FiniteBilinearModule}
    (e : TauCeti.FiniteBilinearModule.Isometry A B) (p : ℕ) :
    TauCeti.FiniteBilinearModule.Isometry
      (A.restrict (primaryComponent A p)) (B.restrict (primaryComponent B p)) where
  toAddEquiv :=
    { toFun := fun x ↦ ⟨e x.1, by
        obtain ⟨k, hk⟩ := mem_primaryComponent.mp x.2
        exact mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨k, hk⟩ := mem_primaryComponent.mp y.2
        exact mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  map_pairing' x y := e.map_pairing x.1 y.1

/-- Evaluating `Isometry.restrictPrimaryComponent e p` on `x` coerces to `e x.1` in `B`. -/
@[simp]
theorem Isometry.coe_restrictPrimaryComponent_apply {A B : FiniteBilinearModule}
    (e : TauCeti.FiniteBilinearModule.Isometry A B) (p : ℕ) (x : primaryComponent A p) :
    (Isometry.restrictPrimaryComponent e p x : B) = e x.1 := by
  rfl

end PaperLib.FiniteBilinearModule

namespace PaperLib.FiniteQuadraticModule

open TauCeti.FiniteQuadraticModule

/-- On any finite quadratic module `Q` of odd cardinality, the quadratic map is uniquely determined
by the polar bilinear module via `oddQuadraticMap`. -/
theorem quadratic_eq_oddQuadraticMap (Q : FiniteQuadraticModule) (hQ : Odd (Nat.card Q)) :
    Q.quadratic = PaperLib.FiniteBilinearModule.oddQuadraticMap Q.toFiniteBilinearModule hQ :=
  PaperLib.FiniteBilinearModule.eq_oddQuadraticMap_of_polar_eq
    Q.toFiniteBilinearModule hQ Q.polar_eq_pairing

private lemma odd_half_nsmul_pairing_self (Q : FiniteQuadraticModule) {N : ℕ} (hN : Odd N)
    (x : Q) (hx : N • x = 0) :
    ((N + 1) / 2) • Q.toFiniteBilinearModule.pairing x x = Q.quadratic x := by
  have hdiv : 2 * ((N + 1) / 2) = N + 1 := by obtain ⟨s, hs⟩ := hN; omega
  rw [← Q.polar_eq_pairing, QuadraticMap.polar_self, ← mul_nsmul, hdiv, add_nsmul, one_nsmul,
    Q.nsmul_quadratic_of_odd hN x hx, zero_add]

/-- Between two finite quadratic modules `Q₁` and `Q₂` of odd cardinality, every additive
homomorphism intertwining their polar bilinear pairings automatically preserves their quadratic
maps. -/
theorem map_quadratic_of_odd {Q₁ Q₂ : FiniteQuadraticModule}
    (hQ₁ : Odd (Nat.card Q₁)) (hQ₂ : Odd (Nat.card Q₂)) (f : Q₁ →+ Q₂)
    (hf : ∀ x y, Q₂.toFiniteBilinearModule.pairing (f x) (f y) =
      Q₁.toFiniteBilinearModule.pairing x y)
    (x : Q₁) :
    Q₂.quadratic (f x) = Q₁.quadratic x := by
  have hodd : Odd (Nat.card Q₁ * Nat.card Q₂) := hQ₁.mul hQ₂
  have h₁ := odd_half_nsmul_pairing_self Q₁ hodd x
    (by rw [mul_nsmul, card_nsmul_eq_zero', smul_zero])
  have h₂ := odd_half_nsmul_pairing_self Q₂ hodd (f x)
    (by rw [mul_comm, mul_nsmul, card_nsmul_eq_zero', smul_zero])
  rw [← h₂, hf x x, h₁]

end PaperLib.FiniteQuadraticModule

namespace PaperLib.FiniteBilinearModule.Isometry

open TauCeti.FiniteBilinearModule TauCeti.FiniteBilinearModule.Isometry

/-- Lift a polar bilinear isometry between finite quadratic modules to a quadratic isometry when
the source has odd cardinality. -/
noncomputable def toFiniteQuadraticModuleOfOdd {Q₁ Q₂ : FiniteQuadraticModule}
    (hQ₁ : Odd (Nat.card Q₁))
    (e : TauCeti.FiniteBilinearModule.Isometry
      Q₁.toFiniteBilinearModule Q₂.toFiniteBilinearModule) :
    TauCeti.FiniteQuadraticModule.Isometry Q₁ Q₂ where
  toLinearEquiv := e.toAddEquiv.toIntLinearEquiv
  map_app' x := by
    have hcard : Nat.card Q₁ = Nat.card Q₂ := Nat.card_congr e.toAddEquiv.toEquiv
    exact PaperLib.FiniteQuadraticModule.map_quadratic_of_odd hQ₁ (hcard ▸ hQ₁)
      e.toAddEquiv.toAddMonoidHom e.map_pairing x

/-- The lifted quadratic isometry `toFiniteQuadraticModuleOfOdd hQ₁ e` has the same underlying
function as `e`. -/
@[simp]
theorem toFiniteQuadraticModuleOfOdd_apply {Q₁ Q₂ : FiniteQuadraticModule}
    (hQ₁ : Odd (Nat.card Q₁))
    (e : TauCeti.FiniteBilinearModule.Isometry
      Q₁.toFiniteBilinearModule Q₂.toFiniteBilinearModule)
    (x : Q₁) :
    toFiniteQuadraticModuleOfOdd hQ₁ e x = e x := by
  rfl

/-- Passing from `toFiniteQuadraticModuleOfOdd hQ₁ e` back to its underlying bilinear isometry
recovers `e`. -/
@[simp]
theorem toFiniteQuadraticModuleOfOdd_toFiniteBilinearModule {Q₁ Q₂ : FiniteQuadraticModule}
    (hQ₁ : Odd (Nat.card Q₁))
    (e : TauCeti.FiniteBilinearModule.Isometry
      Q₁.toFiniteBilinearModule Q₂.toFiniteBilinearModule) :
    (toFiniteQuadraticModuleOfOdd hQ₁ e).toFiniteBilinearModule = e := by
  apply toAddEquiv_injective
  rw [TauCeti.FiniteQuadraticModule.Isometry.toFiniteBilinearModule_toAddEquiv]
  ext x
  exact toFiniteQuadraticModuleOfOdd_apply hQ₁ e x

end PaperLib.FiniteBilinearModule.Isometry

namespace PaperLib.FiniteQuadraticModule

open TauCeti.FiniteQuadraticModule

/-- Finite quadratic modules of odd cardinality are isometric if and only if their underlying
polar bilinear modules are isometric. -/
theorem nonempty_isometry_iff_toFiniteBilinearModule_of_odd {Q₁ Q₂ : FiniteQuadraticModule}
    (hQ₁ : Odd (Nat.card Q₁)) :
    Nonempty (Isometry Q₁ Q₂) ↔
      Nonempty (TauCeti.FiniteBilinearModule.Isometry
        Q₁.toFiniteBilinearModule Q₂.toFiniteBilinearModule) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toFiniteBilinearModule⟩,
    fun ⟨e⟩ ↦ ⟨PaperLib.FiniteBilinearModule.Isometry.toFiniteQuadraticModuleOfOdd hQ₁ e⟩⟩

/-- Positive non-vacuity witness: on a nontrivial carrier of odd order `3`, the odd cyclic
modules `oddCyclic 3 _ 1` and `oddCyclic 3 _ 4` have isometric polar bilinear modules and are
isometric as finite quadratic modules. -/
theorem exists_nontrivial_odd_isometry_of_polar_isometry :
    ∃ (Q₁ Q₂ : FiniteQuadraticModule.{0}),
      Nontrivial Q₁ ∧ Odd (Nat.card Q₁) ∧
      Nonempty (TauCeti.FiniteBilinearModule.Isometry
        Q₁.toFiniteBilinearModule Q₂.toFiniteBilinearModule) ∧
      Nonempty (Isometry Q₁ Q₂) := by
  have h3 : Odd 3 := by decide
  let Q₁ := oddCyclic 3 h3 1
  let Q₂ := oddCyclic 3 h3 4
  have hnt : Nontrivial Q₁ :=
    (Finite.one_lt_card_iff_nontrivial (α := Q₁)).mp (by rw [natCard_oddCyclic]; decide)
  have hiso : Nonempty (Isometry Q₁ Q₂) :=
    (nonempty_isometry_oddCyclic_iff 3 h3 1 4).mpr ⟨⟨2, 2, by decide, by decide⟩, by decide⟩
  obtain ⟨e⟩ := hiso
  exact ⟨Q₁, Q₂, hnt, by simpa only [Q₁, natCard_oddCyclic] using h3,
    ⟨e.toFiniteBilinearModule⟩, ⟨e⟩⟩

/-- Negative non-vacuity witness showing the odd-order hypothesis is sharp: at even order `4`,
Nikulin's rank-two dyadic modules `dyadicU 1` and `dyadicV 1` on `(ℤ/2)²` have isometric polar
bilinear modules (`dyadicUOneBilinearIsometryDyadicVOne`) yet are not isometric as finite
quadratic modules (`gaussSign` equal to `0` vs. `4` in `ZMod 8`). -/
theorem exists_nontrivial_even_polar_isometry_not_isometry :
    ∃ (Q₁ Q₂ : FiniteQuadraticModule.{0}),
      Nontrivial Q₁ ∧ Even (Nat.card Q₁) ∧
      Nonempty (TauCeti.FiniteBilinearModule.Isometry
        Q₁.toFiniteBilinearModule Q₂.toFiniteBilinearModule) ∧
      ¬ Nonempty (Isometry Q₁ Q₂) := by
  refine ⟨dyadicU 1, dyadicV 1,
    (Finite.one_lt_card_iff_nontrivial (α := dyadicU 1)).mp (by rw [natCard_dyadicU]; decide),
    by rw [natCard_dyadicU]; decide, ⟨dyadicUOneBilinearIsometryDyadicVOne⟩, ?_⟩
  rintro ⟨e⟩
  have hsign := e.gaussSign_eq
  rw [gaussSign_dyadicU, gaussSign_dyadicV] at hsign
  exact (by decide : (0 : ZMod 8) ≠ 4) hsign

end PaperLib.FiniteQuadraticModule

/-! ### Nikulin's local and global discriminant-form genus criteria at odd primes -/

namespace PaperLib.IntegralLattice

open TauCeti.IntegralLattice

private def weightedSumSquaresSubtypeProd {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (w : ι → R) (P : ι → Prop) [DecidablePred P] :
    (QuadraticMap.weightedSumSquares R w).IsometryEquiv
      ((QuadraticMap.weightedSumSquares R (fun i : {i // P i} ↦ w i)).prod
        (QuadraticMap.weightedSumSquares R (fun i : {i // ¬ P i} ↦ w i))) where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun y i := if h : P i then y.1 ⟨i, h⟩ else y.2 ⟨i, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun i ↦ by dsimp only; split_ifs <;> rfl
  right_inv y := Prod.ext (funext fun ⟨_, hi⟩ ↦ dite_eq_left hi)
    (funext fun ⟨_, hi⟩ ↦ dite_eq_right hi)
  map_app' x := by
    simp only [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    exact Fintype.sum_subtype_add_sum_subtype P fun i ↦ w i * (x i * x i)

private theorem equivalent_weightedSumSquares_of_same_exponents
    {R : Type*} [CommRing R] [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)]
    (h2 : IsUnit (2 : R)) (π : R) (s : Finset ℕ) :
    ∀ {ι : Type} [Fintype ι] (u v : ι → Rˣ) (k : ι → ℕ),
      (∀ i, k i ∈ s) →
      (∀ m, IsSquare ((∏ i : {i // k i = m}, u i.1) * ∏ i : {i // k i = m}, v i.1)) →
      (QuadraticMap.weightedSumSquares R (fun i ↦ (u i : R) * π ^ k i)).Equivalent
        (QuadraticMap.weightedSumSquares R (fun i ↦ (v i : R) * π ^ k i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ _ _ k hks _
    have : IsEmpty ι := ⟨fun i ↦ Finset.notMem_empty (k i) (hks i)⟩
    exact ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _
             map_app' := fun x ↦ by simp [Subsingleton.elim x 0] }⟩
  | insert m s _ ih =>
    intro ι _ u v k hks hsq
    let sp₁ := weightedSumSquaresSubtypeProd (fun i ↦ (u i : R) * π ^ k i) (fun i ↦ k i = m)
    let sp₂ := weightedSumSquaresSubtypeProd (fun i ↦ (v i : R) * π ^ k i) (fun i ↦ k i = m)
    let e := (Fintype.equivFin {i // k i = m}).symm
    have hunit : (QuadraticMap.weightedSumSquares R (fun a ↦ u (e a).1)).Equivalent
        (QuadraticMap.weightedSumSquares R (fun a ↦ v (e a).1)) := by
      rw [TauCeti.equivalent_weightedSumSquares_iff_isSquare_prod_mul_prod_of_isUnit_two h2,
        Equiv.prod_comp e (fun i : {i // k i = m} ↦ u i.1),
        Equiv.prod_comp e (fun i : {i // k i = m} ↦ v i.1)]
      exact hsq m
    rw [QuadraticMap.weightedSumSquares_units, QuadraticMap.weightedSumSquares_units] at hunit
    obtain ⟨g⟩ := (TauCeti.equivalent_weightedSumSquares_comp
      (fun i : {i // k i = m} ↦ (u i.1 : R)) e).trans
      (hunit.trans (TauCeti.equivalent_weightedSumSquares_comp
        (fun i : {i // k i = m} ↦ (v i.1 : R)) e).symm)
    have hhead : (QuadraticMap.weightedSumSquares R
        (fun i : {i // k i = m} ↦ (u i.1 : R) * π ^ k i.1)).Equivalent
        (QuadraticMap.weightedSumSquares R
        (fun i : {i // k i = m} ↦ (v i.1 : R) * π ^ k i.1)) := by
      refine ⟨{ toLinearEquiv := g.toLinearEquiv, map_app' := fun x ↦ ?_ }⟩
      change (QuadraticMap.weightedSumSquares R _) (g x) = _
      have hg := congrArg (π ^ m * ·) (g.map_app x)
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Finset.mul_sum] at hg ⊢
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [i.2]; ring).trans
        (hg.trans (Finset.sum_congr rfl fun i _ ↦ by rw [i.2]; ring))
    have htail := ih (ι := {i // ¬ k i = m}) (fun i ↦ u i.1) (fun i ↦ v i.1) (fun i ↦ k i.1)
      (fun i ↦ (Finset.mem_insert.mp (hks i.1)).resolve_left i.2) fun r ↦ by
        by_cases hrm : r = m
        · subst hrm
          have : IsEmpty {i : {i // ¬ k i = r} // k i.1 = r} := ⟨fun x ↦ x.1.2 x.2⟩
          simp
        · let eq : {i : {i // ¬ k i = m} // k i.1 = r} ≃ {i // k i = r} :=
            Equiv.subtypeSubtypeEquivSubtype (p := fun i ↦ ¬ k i = m) (q := fun i ↦ k i = r)
              fun {_} hx ↦ hx ▸ hrm
          have hp₁ : (∏ i : {i : {i // ¬ k i = m} // k i.1 = r}, u i.1.1) =
              ∏ i : {i // k i = r}, u i.1 :=
            Equiv.prod_comp eq (fun i : {i // k i = r} ↦ u i.1)
          have hp₂ : (∏ i : {i : {i // ¬ k i = m} // k i.1 = r}, v i.1.1) =
              ∏ i : {i // k i = r}, v i.1 :=
            Equiv.prod_comp eq (fun i : {i // k i = r} ↦ v i.1)
          rw [hp₁, hp₂]
          exact hsq r
    exact ⟨sp₁.trans ((hhead.some.prod htail.some).trans sp₂.symm)⟩

private lemma isCoprime_and_dvd_sub_appr_max_one {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (k : ℕ) :
    let θ : ℤ := ((u : ℤ_[p]).appr (max k 1) : ℤ)
    IsCoprime (p : ℤ) θ ∧ (p : ℤ_[p]) ^ k ∣ (u : ℤ_[p]) - θ ∧ (p : ℤ_[p]) ∣ (u : ℤ_[p]) - θ := by
  intro θ
  have hdvd_max : (p : ℤ_[p]) ^ max k 1 ∣ (u : ℤ_[p]) - θ := by simp [θ]
  have hdvd_one : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - θ := by
    simpa only [pow_one] using (pow_dvd_pow (p : ℤ_[p]) (le_max_right k 1)).trans hdvd_max
  refine ⟨(Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Fact.out)).mpr fun hpθ ↦ ?_,
    (pow_dvd_pow (p : ℤ_[p]) (le_max_left k 1)).trans hdvd_max, hdvd_one⟩
  have hpθ' : (p : ℤ_[p]) ∣ θ := by simpa using map_dvd (Int.castRingHom ℤ_[p]) hpθ
  exact (PadicInt.not_isUnit_iff_dvd.mpr (by simpa using hdvd_one.add hpθ')) u.isUnit

private lemma isSquare_padicInt_unit_iff_legendreSym_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (u : ℤ_[p]ˣ) {θ : ℤ} (hθ : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - θ) :
    IsSquare (u : ℤ_[p]) ↔ legendreSym p θ = 1 := by
  have hmem : (u : ℤ_[p]) - θ ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hres : IsLocalRing.residue ℤ_[p] (u : ℤ_[p]) = IsLocalRing.residue ℤ_[p] (θ : ℤ_[p]) := by
    rwa [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hθ0 : (θ : ZMod p) ≠ 0 := fun h0 ↦
    (u.isUnit.map (PadicInt.residueField.toRingHom.comp (IsLocalRing.residue ℤ_[p]))).ne_zero
      (by simpa [hres] using h0)
  rw [legendreSym.eq_one_iff p hθ0]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨PadicInt.residueField (IsLocalRing.residue ℤ_[p] x), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · simpa [hres, map_mul] using
      congrArg (fun z ↦ PadicInt.residueField (IsLocalRing.residue ℤ_[p] z)) hx
  · obtain ⟨y, hy⟩ := (IsLocalRing.residue_surjective (R := ℤ_[p])) (PadicInt.residueField.symm c)
    have hyres : IsLocalRing.residue ℤ_[p] y ^ 2 = IsLocalRing.residue ℤ_[p] (u : ℤ_[p]) :=
      PadicInt.residueField.injective (by simpa [sq, hy, hres, map_mul] using hc.symm)
    have hyu : IsUnit y := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      intro hy0
      rw [hy0, zero_pow two_ne_zero] at hyres
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit (x := (u : ℤ_[p]))).mpr u.isUnit) hyres.symm
    obtain ⟨z, hz, -⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (n := 2)
      (by exact_mod_cast PadicInt.isUnit_two hp) hyu hyres
    exact ⟨z, by rw [← hz, sq]⟩

private lemma legendreSym_finset_prod {p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (f : α → ℤ) :
    legendreSym p (∏ a ∈ s, f a) = ∏ a ∈ s, legendreSym p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, legendreSym.mul, ih, Finset.prod_insert ha]

private lemma dvd_prod_units_sub_prod_int {p : ℕ} [Fact p.Prime] {α : Type*} [Fintype α]
    (w : α → ℤ_[p]ˣ) (ξ : α → ℤ) (hw : ∀ a, (p : ℤ_[p]) ∣ (w a : ℤ_[p]) - ξ a) :
    (p : ℤ_[p]) ∣ (∏ a, (w a : ℤ_[p])) - (∏ a, ξ a : ℤ) := by
  rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, sub_eq_zero, map_prod, Int.cast_prod, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have ha := (PadicInt.toZMod_eq_zero_iff_dvd (p := p) _).mpr (hw a)
  rwa [map_sub, sub_eq_zero] at ha

private lemma isSquare_prod_units_mul_prod_units_iff_prod_legendreSym_eq {p : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (hp : p ≠ 2) (u : ι → ℤ_[p]ˣ) (v : κ → ℤ_[p]ˣ)
    {θ : ι → ℤ} {η : κ → ℤ}
    (hθ : ∀ i, (p : ℤ_[p]) ∣ (u i : ℤ_[p]) - θ i)
    (hη : ∀ j, (p : ℤ_[p]) ∣ (v j : ℤ_[p]) - η j) :
    IsSquare ((∏ i, u i) * ∏ j, v j) ↔
      (∏ i, legendreSym p (θ i)) = ∏ j, legendreSym p (η j) := by
  rw [← Units.isSquare_coe_iff]
  have hu_prod := dvd_prod_units_sub_prod_int u θ hθ
  have hv_prod := dvd_prod_units_sub_prod_int v η hη
  have huv_prod : (p : ℤ_[p]) ∣
      (((∏ i, u i) * ∏ j, v j : ℤ_[p]ˣ) : ℤ_[p]) - ((∏ i, θ i) * ∏ j, η j : ℤ) := by
    rw [← PadicInt.toZMod_eq_zero_iff_dvd] at hu_prod hv_prod ⊢
    rw [map_sub, sub_eq_zero] at hu_prod hv_prod ⊢
    simp only [Units.val_mul, Units.coe_prod, Int.cast_mul, map_mul, hu_prod, hv_prod]
  rw [isSquare_padicInt_unit_iff_legendreSym_eq_one hp ((∏ i, u i) * ∏ j, v j) huv_prod,
    legendreSym.mul, legendreSym_finset_prod, legendreSym_finset_prod]
  have hη_sq : (∏ j, legendreSym p (η j)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ ↦ legendreSym.sq_one p fun h0 ↦ ?_
    have hj := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (hη j)
    rw [map_sub, sub_eq_zero, map_intCast, h0] at hj
    exact (PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp hj)) (v j).isUnit
  refine ⟨fun h1 ↦ ?_, fun heq ↦ by rw [heq, ← sq, hη_sq]⟩
  calc ∏ i, legendreSym p (θ i)
      = ((∏ i, legendreSym p (θ i)) * ∏ j, legendreSym p (η j)) * ∏ j, legendreSym p (η j) := by
        linear_combination -(∏ i, legendreSym p (θ i)) * hη_sq
    _ = ∏ j, legendreSym p (η j) := by rw [h1, one_mul]

private lemma isSquare_prod_units_of_isSquare_det_mul_det {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p : ℕ} [Fact p.Prime] (L : IntegralLattice V) (M : IntegralLattice W) {n m : ℕ}
    (b : Basis (Fin n) ℤ_[p] (L.LocalCarrier p))
    (c : Basis (Fin m) ℤ_[p] (M.LocalCarrier p))
    {u : Fin n → ℤ_[p]ˣ} {v : Fin m → ℤ_[p]ˣ} {k : Fin n → ℕ} {l : Fin m → ℕ}
    (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i)
    (hc : (M.localIntegralForm p).iIsOrtho c)
    (hcv : ∀ j, M.localIntegralForm p (c j) (c j) = v j * (p : ℤ_[p]) ^ l j)
    (hsum : ∑ i, k i = ∑ j, l j)
    (hdet : IsSquare ((L.determinant : ℚ_[p]) * (M.determinant : ℚ_[p]))) :
    IsSquare ((∏ i, u i) * ∏ j, v j) := by
  classical
  have hn : finrank ℤ L = n := by
    simpa using (Module.finrank_eq_card_basis ((Module.finBasis ℤ L).baseChange ℤ_[p])).symm.trans
      (Module.finrank_eq_card_basis b)
  have hm : finrank ℤ M = m := by
    simpa using (Module.finrank_eq_card_basis ((Module.finBasis ℤ M).baseChange ℤ_[p])).symm.trans
      (Module.finrank_eq_card_basis c)
  let eL' := ((Module.finBasis ℤ L).reindex (finCongr hn)).baseChange ℤ_[p]
  let eM' := ((Module.finBasis ℤ M).reindex (finCongr hm)).baseChange ℤ_[p]
  have hchangeL := LinearMap.BilinForm.det_toMatrix_eq_det_sq_mul_det eL' b (L.localIntegralForm p)
  have hchangeM := LinearMap.BilinForm.det_toMatrix_eq_det_sq_mul_det eM' c (M.localIntegralForm p)
  rw [L.det_toMatrix_localIntegralForm p _, hb.det_toMatrix] at hchangeL
  rw [M.det_toMatrix_localIntegralForm p _, hc.det_toMatrix] at hchangeM
  simp only [hbu, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hchangeL
  simp only [hcv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hsum] at hchangeM
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hr⟩ := hdet
  have hcastL := congrArg (algebraMap ℤ_[p] ℚ_[p]) hchangeL
  have hcastM := congrArg (algebraMap ℤ_[p] ℚ_[p]) hchangeM
  simp only [map_mul, map_pow, map_natCast, map_intCast, PadicInt.algebraMap_apply]
    at hcastL hcastM
  have hsqQ : IsSquare ((((∏ i, u i) * ∏ j, v j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    set S := ∑ i, k i
    set dL : ℚ_[p] := ((eL'.toMatrix b).det : ℚ_[p])
    set dM : ℚ_[p] := ((eM'.toMatrix c).det : ℚ_[p])
    refine ⟨dL * dM * r / (p : ℚ_[p]) ^ S, ?_⟩
    have hmul : ((((∏ i, u i) * ∏ j, v j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        ((p : ℚ_[p]) ^ S) ^ 2 = (dL * dM * r) ^ 2 := by
      simp only [Units.val_mul, Units.coe_prod, PadicInt.coe_mul]
      calc ((∏ i, (u i : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) * ((∏ j, (v j : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
            ((p : ℚ_[p]) ^ S) ^ 2
          = (((∏ i, (u i : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ S) *
              (((∏ j, (v j : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ S) := by ring
        _ = (dL ^ 2 * (L.determinant : ℚ_[p])) * (dM ^ 2 * (M.determinant : ℚ_[p])) := by
            rw [← hcastL, ← hcastM]
        _ = (dL * dM * r) ^ 2 := by linear_combination (dL * dM) ^ 2 * hr
    have hpS : (p : ℚ_[p]) ^ S ≠ 0 := pow_ne_zero S hp0
    field_simp
    linear_combination hmul
  obtain ⟨x, hx⟩ := hsqQ
  have hx1 : ‖x‖ = 1 := by
    have hnorm : ‖x‖ * ‖x‖ = 1 := by
      rw [← norm_mul, ← hx, ← PadicInt.norm_def, PadicInt.norm_units]
    nlinarith [norm_nonneg x]
  rw [← Units.isSquare_coe_iff]
  exact ⟨(PadicInt.mkUnits hx1 : ℤ_[p]),
    Subtype.ext (by rw [PadicInt.coe_mul, PadicInt.mkUnits_eq]; exact hx)⟩

private lemma prod_subtype_eq_prod_filter {ι : Type*} [Fintype ι] (k : ι → ℕ) (f : ι → ℤ)
    (m : ℕ) :
    (∏ i : {i // k i = m}, f i.1) = ∏ i with k i = m, f i := by
  simpa using (Finset.prod_subtype (Finset.univ.filter fun i ↦ k i = m)
    (fun _ ↦ Finset.mem_filter_univ _) f).symm

section LocalAndGlobalCriteria

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- **Nikulin's odd-prime local converse.** For nondegenerate integral lattices `L` and `M` of
equal rank and an odd prime `p` such that `det(L) · det(M)` is a square in `ℚ_p`, any isometry
between the `p`-primary components of their discriminant bilinear modules lifts to an integral
`ℤ_p`-isometry between `(L_p, B_{L, p})` and `(M_p, B_{M, p})`. -/
theorem localIntegralForm_equivalent_of_primaryDiscriminantBilinearIsometry
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hrank : Module.finrank ℤ L = Module.finrank ℤ M)
    (hdet : IsSquare ((L.determinant : ℚ_[p]) * (M.determinant : ℚ_[p])))
    (hiso : Nonempty (TauCeti.FiniteBilinearModule.Isometry
      (L.discriminantBilinearModule.restrict
        (AddCommGroup.primaryComponent L.discriminantBilinearModule p))
      (M.discriminantBilinearModule.restrict
        (AddCommGroup.primaryComponent M.discriminantBilinearModule p)))) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) := by
  classical
  -- Step 1: Diagonalize L_p and M_p over ℤ_p and identify their p-primary discriminant modules
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨b, u, k, hb, hbu⟩ :=
    L.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow hp L.form_nondegenerate
  obtain ⟨c, v, l, hc, hcv⟩ :=
    M.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow hp M.form_nondegenerate
  let θ := fun i ↦ ((u i : ℤ_[p]).appr (max (k i) 1) : ℤ)
  let η := fun j ↦ ((v j : ℤ_[p]).appr (max (l j) 1) : ℤ)
  have hθ := fun i ↦ isCoprime_and_dvd_sub_appr_max_one (u i) (k i)
  have hη := fun j ↦ isCoprime_and_dvd_sub_appr_max_one (v j) (l j)
  obtain ⟨eL⟩ := nonempty_isometry_pi_oddCyclic_primaryComponent hp_odd hb hbu fun i ↦ (hθ i).2.1
  obtain ⟨eM⟩ := nonempty_isometry_pi_oddCyclic_primaryComponent hp_odd hc hcv fun j ↦ (hη j).2.1
  obtain ⟨eLM⟩ := hiso
  let Q₁ := TauCeti.FiniteQuadraticModule.pi fun i ↦
    TauCeti.FiniteQuadraticModule.oddCyclic (p ^ k i) hp_odd.pow (θ i)
  have hQ₁_odd : Odd (Nat.card Q₁) := by
    rw [show Nat.card Q₁ =
        ∏ i, Nat.card (TauCeti.FiniteQuadraticModule.oddCyclic (p ^ k i) hp_odd.pow (θ i))
      from Nat.card_pi]
    simp only [TauCeti.FiniteQuadraticModule.natCard_oddCyclic, Finset.prod_pow_eq_pow_sum]
    exact hp_odd.pow
  -- Step 2: Match positive-scale multiplicities and Legendre products via odd-cyclic classification
  have hclass := (TauCeti.FiniteQuadraticModule.nonempty_isometry_pi_oddCyclic_iff hp_odd k l
    (fun i ↦ (hθ i).1) (fun j ↦ (hη j).1)).mp
      ⟨PaperLib.FiniteBilinearModule.Isometry.toFiniteQuadraticModuleOfOdd hQ₁_odd
        (eL.trans (eLM.trans eM.symm))⟩
  let s : Finset ℕ := Finset.univ.image k ∪ Finset.univ.image l ∪ {0}
  have hks (i) : k i ∈ s :=
    Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hls (j) : l j ∈ s :=
    Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have h0s : 0 ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
  have hcard_pos (m : ℕ) (hm : 0 < m) : Function.occCount k m = Function.occCount l m := by
    rw [Function.occCount_eq_card_filter, Function.occCount_eq_card_filter]
    exact (hclass m hm).1
  have hcard_zero : Function.occCount k 0 = Function.occCount l 0 := by
    have hn_eq : finrank ℤ_[p] (L.LocalCarrier p) = finrank ℤ_[p] (M.LocalCarrier p) := by
      rw [Module.finrank_baseChange, Module.finrank_baseChange, hrank]
    have hk_tot := Function.sum_occCount_eq_card k hks
    have hl_tot := Function.sum_occCount_eq_card l hls
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hk_tot hl_tot
    rw [← Finset.add_sum_erase s _ h0s] at hk_tot hl_tot
    have herase : ∑ m ∈ s.erase 0, Function.occCount k m =
        ∑ m ∈ s.erase 0, Function.occCount l m :=
      Finset.sum_congr rfl fun m hm ↦ hcard_pos m (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm))
    omega
  have hocc_all (m : ℕ) : Function.occCount k m = Function.occCount l m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hcard_zero
    · exact hcard_pos m hm
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_occCount_eq hocc_all
  have hσ_app (i) : l (σ i) = k i := congrFun hσ i
  have hsum_kl : ∑ i, k i = ∑ j, l j := by
    rw [← Equiv.sum_comp σ l]
    exact Finset.sum_congr rfl fun i _ ↦ (hσ_app i).symm
  -- Step 3: Deduce zero-scale Legendre agreement from det(L) · det(M) ∈ (ℚ_pˣ)²
  have hprod_tot : (∏ i, legendreSym p (θ i)) = ∏ j, legendreSym p (η j) :=
    (isSquare_prod_units_mul_prod_units_iff_prod_legendreSym_eq hp u v
      (fun i ↦ (hθ i).2.2) (fun j ↦ (hη j).2.2)).mp
      (isSquare_prod_units_of_isSquare_det_mul_det L M b c hb hbu hc hcv hsum_kl hdet)
  have hprod_pos_erase :
      (∏ m ∈ s.erase 0, ∏ i with k i = m, legendreSym p (θ i)) =
        ∏ m ∈ s.erase 0, ∏ j with l j = m, legendreSym p (η j) :=
    Finset.prod_congr rfl fun m hm ↦
      (hclass m (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm))).2
  have hprod_erase_ne_zero :
      (∏ m ∈ s.erase 0, ∏ j with l j = m, legendreSym p (η j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (legendreSym.eq_zero_iff p (η j)).not.mpr
        ((ZMod.isUnit_intCast_iff_isCoprime (η j) p).mpr (hη j).1).ne_zero
  have hprod_zero :
      (∏ i with k i = 0, legendreSym p (θ i)) = ∏ j with l j = 0, legendreSym p (η j) := by
    have hk_fib := (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := s)
      (fun i _ ↦ hks i) (fun i ↦ legendreSym p (θ i))).symm
    have hl_fib := (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := s)
      (fun j _ ↦ hls j) (fun j ↦ legendreSym p (η j))).symm
    rw [← Finset.mul_prod_erase s _ h0s] at hk_fib hl_fib
    have heq := hk_fib.symm.trans (hprod_tot.trans hl_fib)
    rw [hprod_pos_erase] at heq
    exact mul_right_cancel₀ hprod_erase_ne_zero heq
  -- Step 4: Assemble the ℤ_p-isometry from scale-by-scale weighted sum of squares equivalence
  have hsq_same (m : ℕ) :
      IsSquare ((∏ i : {i // k i = m}, u i.1) * ∏ i : {i // k i = m}, v (σ i.1)) := by
    let σ_m : {i // k i = m} ≃ {j // l j = m} := σ.subtypeEquiv fun i ↦ by rw [hσ_app i]
    have hprod_σ : (∏ i : {i // k i = m}, v (σ i.1)) = ∏ j : {j // l j = m}, v j.1 :=
      Equiv.prod_comp σ_m (fun j : {j // l j = m} ↦ v j.1)
    rw [hprod_σ,
      isSquare_prod_units_mul_prod_units_iff_prod_legendreSym_eq hp
        (fun i : {i // k i = m} ↦ u i.1) (fun j : {j // l j = m} ↦ v j.1)
        (fun i ↦ (hθ i.1).2.2) (fun j ↦ (hη j.1).2.2),
      prod_subtype_eq_prod_filter k (fun i ↦ legendreSym p (θ i)) m,
      prod_subtype_eq_prod_filter l (fun j ↦ legendreSym p (η j)) m]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hprod_zero
    · exact (hclass m hm).2
  rw [(L.isSymm_localIntegralForm p).equivalent_iff_toQuadraticMap_equivalent
    (M.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp).mem_nonZeroDivisors]
  have hdiagL := hb.equivalent_weightedSumSquares
  have hdiagM := hc.equivalent_weightedSumSquares
  simp only [hbu] at hdiagL
  simp only [hcv] at hdiagM
  have hreindexM := TauCeti.equivalent_weightedSumSquares_comp
    (fun j ↦ (v j : ℤ_[p]) * (p : ℤ_[p]) ^ l j) σ
  have hfun_eq : ((fun j ↦ (v j : ℤ_[p]) * (p : ℤ_[p]) ^ l j) ∘ σ) =
      fun i ↦ (v (σ i) : ℤ_[p]) * (p : ℤ_[p]) ^ k i :=
    funext fun i ↦ by simp [Function.comp_apply, hσ_app i]
  rw [hfun_eq] at hreindexM
  exact hdiagL.trans
    ((equivalent_weightedSumSquares_of_same_exponents (PadicInt.isUnit_two hp) (p : ℤ_[p]) s u
      (v ∘ σ) k hks hsq_same).trans (hreindexM.symm.trans hdiagM.symm))

/-- At an odd prime `p`, nondegenerate integral lattices `L` and `M` of equal rank and equal
signed determinant have isometric `p`-adic localizations if and only if the `p`-primary components
of their discriminant bilinear modules are isometric. -/
theorem localIntegralForm_equivalent_iff_primaryDiscriminantBilinearIsometry
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hrank : Module.finrank ℤ L = Module.finrank ℤ M)
    (hdet : L.determinant = M.determinant) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      Nonempty (TauCeti.FiniteBilinearModule.Isometry
        (L.discriminantBilinearModule.restrict
          (AddCommGroup.primaryComponent L.discriminantBilinearModule p))
        (M.discriminantBilinearModule.restrict
          (AddCommGroup.primaryComponent M.discriminantBilinearModule p))) :=
  ⟨fun ⟨φ⟩ ↦ ⟨primaryDiscriminantBilinearIsometry φ⟩,
    localIntegralForm_equivalent_of_primaryDiscriminantBilinearIsometry L M hp hrank
      (hdet ▸ IsSquare.mul_self _)⟩

/-- Nondegenerate integral lattices with equal real signatures and isometric discriminant bilinear
modules have equal signed Gram determinants. -/
theorem determinant_eq_of_signature_eq_of_discriminantBilinearIsometry
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    (hsig : L.signature = M.signature)
    (hiso : Nonempty (TauCeti.FiniteBilinearModule.Isometry
      L.discriminantBilinearModule M.discriminantBilinearModule)) :
    L.determinant = M.determinant := by
  obtain ⟨e⟩ := hiso
  have hdisc : L.discriminant = M.discriminant := by
    rw [← L.natCard_discriminantGroup, ← M.natCard_discriminantGroup]
    exact Nat.card_congr e.toAddEquiv.toEquiv
  have hneg : L.sigNeg = M.sigNeg := congrArg (fun s ↦ s.2.2) hsig
  rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant,
    M.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hneg, hdisc]

/-- Nondegenerate integral lattices with equal real signatures and isometric discriminant bilinear
modules have isometric `p`-adic localizations at every odd prime `p`. -/
theorem localIntegralForm_equivalent_of_signature_eq_of_discriminantBilinearIsometry
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hsig : L.signature = M.signature)
    (hiso : Nonempty (TauCeti.FiniteBilinearModule.Isometry
      L.discriminantBilinearModule M.discriminantBilinearModule)) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) := by
  have hdet := determinant_eq_of_signature_eq_of_discriminantBilinearIsometry L M hsig hiso
  obtain ⟨e⟩ := hiso
  exact (localIntegralForm_equivalent_iff_primaryDiscriminantBilinearIsometry L M hp
    (L.finrank_eq_of_signature_eq hsig) hdet).mpr
    ⟨PaperLib.FiniteBilinearModule.Isometry.restrictPrimaryComponent e p⟩

/-- **Global genus reduction to `p = 2`.** When nondegenerate integral lattices `L` and `M` have
equal real signatures and isometric discriminant bilinear modules, they belong to the same genus
if and only if their dyadic localizations are isometric over `ℤ_2`. -/
theorem sameGenus_iff_localIntegralForm_two_equivalent_of_discriminantBilinearIsometry
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    (hsig : L.signature = M.signature)
    (hiso : Nonempty (TauCeti.FiniteBilinearModule.Isometry
      L.discriminantBilinearModule M.discriminantBilinearModule)) :
    L.SameGenus M ↔ (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2) := by
  refine ⟨fun h ↦ h.localIntegralForm_equivalent 2, fun h2 ↦ (sameGenus_iff L M).mpr ⟨hsig, ?_⟩⟩
  intro p _
  by_cases hp : p = 2
  · subst hp
    exact h2
  · exact localIntegralForm_equivalent_of_signature_eq_of_discriminantBilinearIsometry L M hp
      hsig hiso

private lemma isUnit_determinant_padicInt_two_of_odd_discriminant
    (L : IntegralLattice V) (hodd : Odd L.discriminant) :
    IsUnit (L.determinant : ℤ_[2]) := by
  rw [PadicInt.isUnit_intCast_iff, ← Int.dvd_natAbs, ← L.discriminant_def]
  exact_mod_cast hodd.not_two_dvd_nat

/-- **Nikulin's genus theorem for even lattices of odd discriminant (bilinear form).** Even
nondegenerate integral lattices `L` and `M` with `Odd L.discriminant` belong to the same genus if
and only if they have equal signatures and isometric discriminant bilinear modules. -/
theorem IsEven.sameGenus_iff_signature_eq_and_discriminantBilinearIsometry_of_odd
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    (hLe : L.IsEven) (hMe : M.IsEven) (hodd : Odd L.discriminant) :
    L.SameGenus M ↔
      L.signature = M.signature ∧
        Nonempty (TauCeti.FiniteBilinearModule.Isometry
          L.discriminantBilinearModule M.discriminantBilinearModule) := by
  refine ⟨fun h ↦ ⟨h.signature_eq, h.nonempty_isometry_discriminantBilinearModule⟩, ?_⟩
  rintro ⟨hsig, hiso⟩
  rw [sameGenus_iff_localIntegralForm_two_equivalent_of_discriminantBilinearIsometry L M hsig hiso]
  have hdet := determinant_eq_of_signature_eq_of_discriminantBilinearIsometry L M hsig hiso
  have huL := isUnit_determinant_padicInt_two_of_odd_discriminant L hodd
  rw [L.localIntegralForm_two_equivalent_iff_of_isEven M hLe hMe huL (hdet ▸ huL)]
  exact ⟨L.finrank_eq_of_signature_eq hsig, hdet ▸ IsSquare.mul_self _⟩

/-- **Nikulin's genus theorem for even lattices of odd discriminant (quadratic form).** Even
nondegenerate integral lattices `L` and `M` with `Odd L.discriminant` belong to the same genus if
and only if they have equal signatures and isometric discriminant quadratic modules. -/
theorem IsEven.sameGenus_iff_signature_eq_and_discriminantQuadraticIsometry_of_odd
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    (hLe : L.IsEven) (hMe : M.IsEven) (hodd : Odd L.discriminant) :
    L.SameGenus M ↔
      L.signature = M.signature ∧
        Nonempty (TauCeti.FiniteQuadraticModule.Isometry
          (L.discriminantQuadraticModule hLe) (M.discriminantQuadraticModule hMe)) := by
  have hcard : Odd (Nat.card (L.discriminantQuadraticModule hLe)) := by
    change Odd (Nat.card L.DiscriminantGroup)
    rwa [L.natCard_discriminantGroup]
  rw [IsEven.sameGenus_iff_signature_eq_and_discriminantBilinearIsometry_of_odd hLe hMe hodd,
    PaperLib.FiniteQuadraticModule.nonempty_isometry_iff_toFiniteBilinearModule_of_odd hcard,
    L.discriminantQuadraticModule_toFiniteBilinearModule hLe,
    M.discriminantQuadraticModule_toFiniteBilinearModule hMe]

/-- **Nikulin's genus theorem (`List.TFAE`) for even lattices of odd discriminant.** For even
nondegenerate integral lattices `L` and `M` with `Odd L.discriminant`, belonging to the same genus
is equivalent both to equal signatures with isometric discriminant quadratic modules and to equal
signatures with isometric discriminant bilinear modules. -/
theorem IsEven.sameGenus_tfae_of_odd
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    (hLe : L.IsEven) (hMe : M.IsEven) (hodd : Odd L.discriminant) :
    [L.SameGenus M,
     L.signature = M.signature ∧
       Nonempty (TauCeti.FiniteQuadraticModule.Isometry
         (L.discriminantQuadraticModule hLe) (M.discriminantQuadraticModule hMe)),
     L.signature = M.signature ∧
       Nonempty (TauCeti.FiniteBilinearModule.Isometry
         L.discriminantBilinearModule M.discriminantBilinearModule)].TFAE := by
  tfae_have 1 ↔ 2 :=
    IsEven.sameGenus_iff_signature_eq_and_discriminantQuadraticIsometry_of_odd hLe hMe hodd
  tfae_have 1 ↔ 3 :=
    IsEven.sameGenus_iff_signature_eq_and_discriminantBilinearIsometry_of_odd hLe hMe hodd
  tfae_finish

/-- **Genus classification for odd-discriminant lattices via dyadic parity and oddity.** Let `L`
and `M` be nondegenerate integral lattices with `Odd L.discriminant`, and let `w` and `w'` be
characteristic vectors of their dyadic localizations. Then `L` and `M` belong to the same genus if
and only if they have equal signatures, isometric discriminant bilinear modules, the same parity
(`L.IsEven ↔ M.IsEven`), and characteristic-vector norms congruent modulo `8` in `ℤ_2`. -/
theorem sameGenus_iff_of_odd_discriminant
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    (hodd : Odd L.discriminant)
    {w : L.LocalCarrier 2} {w' : M.LocalCarrier 2}
    (hw : (L.localIntegralForm 2).IsCharacteristic w)
    (hw' : (M.localIntegralForm 2).IsCharacteristic w') :
    L.SameGenus M ↔
      L.signature = M.signature ∧
        Nonempty (TauCeti.FiniteBilinearModule.Isometry
          L.discriminantBilinearModule M.discriminantBilinearModule) ∧
        (L.IsEven ↔ M.IsEven) ∧
        (8 : ℤ_[2]) ∣ M.localIntegralForm 2 w' w' - L.localIntegralForm 2 w w := by
  constructor
  · intro h
    have hdet := h.determinant_eq
    have huL := isUnit_determinant_padicInt_two_of_odd_discriminant L hodd
    have h2 := (L.localIntegralForm_two_equivalent_iff M huL (hdet ▸ huL) hw hw').mp
      (h.localIntegralForm_equivalent 2)
    exact ⟨h.signature_eq, h.nonempty_isometry_discriminantBilinearModule, h2.2.1, h2.2.2.2⟩
  · rintro ⟨hsig, hiso, heven, h8⟩
    rw [sameGenus_iff_localIntegralForm_two_equivalent_of_discriminantBilinearIsometry L M hsig
      hiso]
    have hdet := determinant_eq_of_signature_eq_of_discriminantBilinearIsometry L M hsig hiso
    have huL := isUnit_determinant_padicInt_two_of_odd_discriminant L hodd
    rw [L.localIntegralForm_two_equivalent_iff M huL (hdet ▸ huL) hw hw']
    exact ⟨L.finrank_eq_of_signature_eq hsig, heven, hdet ▸ IsSquare.mul_self _, h8⟩

end LocalAndGlobalCriteria

/-! ### Non-vacuity witnesses for odd-discriminant lattice genera -/

private theorem a2Matrix_isSymm : (Matrix.of ![![(2 : ℤ), -1], ![-1, 2]]).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Positive non-vacuity witness: the rank-two `A_2` Gram-matrix lattice on `Fin 2 → ℚ` is a
nontrivial, nondegenerate, even integral lattice of odd discriminant `3` satisfying the hypotheses
of Nikulin's odd-discriminant genus criteria. -/
theorem exists_nontrivial_isEven_odd_discriminant_sameGenus :
    ∃ L : IntegralLattice (Fin 2 → ℚ),
      L.IsNondegenerate ∧ Nontrivial L ∧ L.IsEven ∧ Odd L.discriminant ∧ L.SameGenus L := by
  let G : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]
  let L := ofGramMatrix (Pi.basisFun ℚ (Fin 2)) G a2Matrix_isSymm
  have hdet : L.determinant = 3 := by rw [determinant_ofGramMatrix]; decide
  let hLnd : L.IsNondegenerate := ⟨L.determinant_ne_zero_iff.mp (by rw [hdet]; decide)⟩
  have hnt : Nontrivial L := (Module.finrank_pos_iff (R := ℤ) (M := L)).mp
    (by rw [L.finrank_carrier, Module.finrank_fin_fun]; decide)
  have hLeven : L.IsEven := by
    rw [L.isEven_iff_basis (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) G a2Matrix_isSymm)]
    intro i
    rw [integralNorm_apply, integralForm_ofGramMatrix_apply]
    fin_cases i <;> decide
  exact ⟨L, hLnd, hnt, hLeven, by rw [L.discriminant_def, hdet]; decide, SameGenus.refl L⟩

private theorem hyperbolicMatrix_isSymm : (Matrix.of ![![(0 : ℤ), 1], ![1, 0]]).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem diagOneNegOne_isSymm : (Matrix.diagonal ![(1 : ℤ), -1]).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Negative non-vacuity witness showing dyadic parity cannot be dropped when evenness is omitted:
the hyperbolic plane `[[0, 1], [1, 0]]` and the diagonal lattice `⟨1, -1⟩` on `Fin 2 → ℚ` are
nontrivial, nondegenerate lattices of odd discriminant `1` with equal real signature `(1, 0, 1)`
and isometric discriminant bilinear modules, yet do not belong to the same genus. -/
theorem exists_nontrivial_odd_discriminant_signature_eq_not_sameGenus :
    ∃ (L M : IntegralLattice (Fin 2 → ℚ)),
      ∃ (hL : L.IsNondegenerate) (hM : M.IsNondegenerate),
      Nontrivial L ∧ Odd L.discriminant ∧
      L.signature = M.signature ∧
      Nonempty (TauCeti.FiniteBilinearModule.Isometry
        (@discriminantBilinearModule _ _ _ L hL) (@discriminantBilinearModule _ _ _ M hM)) ∧
      ¬ L.SameGenus M := by
  let GH : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
  let GI : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, -1]
  let L := ofGramMatrix (Pi.basisFun ℚ (Fin 2)) GH hyperbolicMatrix_isSymm
  let M := ofGramMatrix (Pi.basisFun ℚ (Fin 2)) GI diagOneNegOne_isSymm
  have hdetL : L.determinant = -1 := by rw [determinant_ofGramMatrix]; decide
  have hdetM : M.determinant = -1 := by rw [determinant_ofGramMatrix]; decide
  let hLnd : L.IsNondegenerate := ⟨L.determinant_ne_zero_iff.mp (by rw [hdetL]; decide)⟩
  let hMnd : M.IsNondegenerate := ⟨M.determinant_ne_zero_iff.mp (by rw [hdetM]; decide)⟩
  have hnt : Nontrivial L := (Module.finrank_pos_iff (R := ℤ) (M := L)).mp
    (by rw [L.finrank_carrier, Module.finrank_fin_fun]; decide)
  have hdiscL : L.discriminant = 1 := by rw [L.discriminant_def, hdetL]; decide
  have hdiscM : M.discriminant = 1 := by rw [M.discriminant_def, hdetM]; decide
  let φ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x ↦ ![x 0 + x 1 / 2, x 0 - x 1 / 2]
      invFun := fun u ↦ ![(u 0 + u 1) / 2, u 0 - u 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> dsimp <;> ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> dsimp <;> ring
      right_inv := fun u ↦ by ext i; fin_cases i <;> dsimp <;> ring }
  have hform : L.form.Equivalent M.form := by
    refine ⟨{ toLinearEquiv := φ, map_app' := fun x y ↦ ?_ }⟩
    change M.form (φ x) (φ y) = L.form x y
    rw [form_ofGramMatrix_basisFun_apply, form_ofGramMatrix_basisFun_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, GH, GI, φ]
    dsimp [Matrix.diagonal]
    ring
  have hsubL : Subsingleton L.discriminantBilinearModule :=
    Finite.card_le_one_iff_subsingleton.mp
      (by change Nat.card L.DiscriminantGroup ≤ 1; rw [L.natCard_discriminantGroup, hdiscL])
  have hsubM : Subsingleton M.discriminantBilinearModule :=
    Finite.card_le_one_iff_subsingleton.mp
      (by change Nat.card M.DiscriminantGroup ≤ 1; rw [M.natCard_discriminantGroup, hdiscM])
  have hiso : Nonempty (TauCeti.FiniteBilinearModule.Isometry
      L.discriminantBilinearModule M.discriminantBilinearModule) :=
    ⟨{ toAddEquiv := (LinearEquiv.ofSubsingleton (R := ℤ) _ _).toAddEquiv
       map_pairing' := fun x y ↦ by
         rw [Subsingleton.elim x 0, Subsingleton.elim y 0, map_zero,
           TauCeti.FiniteBilinearModule.pairing_zero_left,
           TauCeti.FiniteBilinearModule.pairing_zero_left] }⟩
  have hLeven : L.IsEven := by
    rw [L.isEven_iff_basis (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) GH hyperbolicMatrix_isSymm)]
    intro i
    rw [integralNorm_apply, integralForm_ofGramMatrix_apply]
    fin_cases i <;> decide
  have hModd : ¬ M.IsEven := fun h ↦
    (by decide : ¬ Even (1 : ℤ)) <| by
      have h0 :=
        (M.isEven_iff_basis (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) GI diagOneNegOne_isSymm)).mp
          h 0
      rwa [integralNorm_apply, integralForm_ofGramMatrix_apply] at h0
  exact ⟨L, M, hLnd, hMnd, hnt, by rw [hdiscL]; decide, signature_eq_of_equivalent hform, hiso,
    fun hgen ↦ hModd (hgen.isEven_iff.mp hLeven)⟩

end PaperLib.IntegralLattice
