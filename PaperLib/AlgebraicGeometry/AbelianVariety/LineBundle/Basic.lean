module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.AbelianTangent
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Mumford Commutators, Primitive, Symmetric, and Antisymmetric Line Bundles

For abelian varieties over an arbitrary field `K`, this module develops the foundational Picard
calculus of line-bundle pullbacks along abelian-variety homomorphisms:

* triviality of line-bundle pullback along the zero section `A.zeroSection`, the constant zero
  homomorphism `1 : A ⟶ B`, and `[0]_A = mulBy A 0`;
* the Mumford commutator class `Λ_L(f, g) = (f * g)^* L * (f^* L)⁻¹ * (g^* L)⁻¹ ∈ Pic(B)`, its
  symmetry, multiplicativity in `L`, contravariant functoriality, and factorization through the
  universal commutator `Λ_L(p₁, p₂)` on `prod A A`;
* primitive line-bundle classes (`IsPrimitiveLineBundle`, characterized by
  `m_A^* L = p₁^* L * p₂^* L`, equivalently `Λ_L(p₁, p₂) = 1`, equivalently vanishing of
  `m_A^* L * (p₂^* L)⁻¹` in the relative Picard quotient `Pic(A ×_K A) ⧸ p₁^* Pic(A)`), the induced
  pullback group homomorphism `(B ⟶ A) →* Pic(B)`, and the linear `[n]_A^* L = L ^ n` law;
* symmetric (`[-1]_A^* L = L`) and antisymmetric (`[-1]_A^* L = L⁻¹`) line-bundle classes, their
  subgroup and pullback stability, and the implication `IsPrimitiveLineBundle →
  IsAntisymmetricLineBundle`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.pullback_zeroSection`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.pullback_comp_zeroSection`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.pullback_toSchemeHom_one`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.pullback_mulBy_zero`: triviality of line-bundle
  pullback along the zero section, the unit homomorphism, and `[0]_A`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mumfordCommutator`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.mumfordCommutator_def`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.pullback_mumfordCommutator`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.mumfordCommutator_eq_pullback_universal`: the Mumford
  commutator pairing and its universal factorization.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsPrimitiveLineBundle`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isPrimitiveLineBundle_iff_mumfordCommutator_eq_one`,
  `AbelianVariety.quotient_pullback_mulHom_div_snd_eq_one_iff_isPrimitiveLineBundle`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsPrimitiveLineBundle.pullbackHomMonoidHom`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsPrimitiveLineBundle.pullback_mulBy`: primitive
  line-bundle classes and their linear pullback law.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsSymmetricLineBundle`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsAntisymmetricLineBundle`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsPrimitiveLineBundle.isAntisymmetricLineBundle`:
  `[-1]_A^*`-even and `[-1]_A^*`-odd line-bundle classes.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Pullback along the zero section, zero homomorphism, and Mumford commutator -/

section MumfordCommutator

variable {A B C : AbelianVariety K}

private lemma pullback_zpow {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundleClass Y) (n : ℤ) :
    LineBundleClass.pullback f (L ^ n) = (LineBundleClass.pullback f L) ^ n := by
  rw [← LineBundleClass.pullbackHom_apply, map_zpow, LineBundleClass.pullbackHom_apply]

/-- Pulling back any line-bundle class on an abelian variety `A` along the zero section
`Spec K ⟶ A` yields the trivial class `1` in `Pic(Spec K)`. -/
@[simp]
theorem pullback_zeroSection (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    LineBundleClass.pullback A.zeroSection L = 1 :=
  Subsingleton.elim _ _

/-- Pulling back any line-bundle class along a morphism factoring through `A.zeroSection` yields
the trivial class `1`. -/
@[simp]
theorem pullback_comp_zeroSection {Z : Scheme.{u}} (π : Z ⟶ Spec (.of K))
    (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (π ≫ A.zeroSection) L = 1 := by
  rw [← LineBundleClass.pullback_comp, pullback_zeroSection, LineBundleClass.pullback_one]

/-- Pulling back any line-bundle class along the constant zero homomorphism `1 : A ⟶ B` yields the
trivial class `1`. -/
-- Deliberately not `@[simp]`: `Hom.toSchemeHom_one` rewrites the LHS to `A.toOver.hom ≫
-- B.zeroSection`, which `pullback_comp_zeroSection` simplifies to `1`.
theorem pullback_toSchemeHom_one (A B : AbelianVariety K) (L : LineBundleClass B.toScheme) :
    LineBundleClass.pullback (Hom.toSchemeHom (1 : A ⟶ B)) L = 1 := by
  simp

/-- Pulling back any line-bundle class along `[0]_A = mulBy A 0` yields the trivial class `1`. -/
-- Deliberately not `@[simp]`: `mulBy_zero` and `Hom.toSchemeHom_one` rewrite the LHS to
-- `A.toOver.hom ≫ A.zeroSection`, which `pullback_comp_zeroSection` simplifies to `1`.
theorem pullback_mulBy_zero (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (Hom.toSchemeHom (mulBy A 0)) L = 1 := by
  simp

/-- The **Mumford commutator class** `Λ_L(f, g) = (f * g)^* L * (f^* L)⁻¹ * (g^* L)⁻¹ ∈ Pic(B)` of
a line-bundle class `L ∈ Pic(A)` along two homomorphisms `f, g : B ⟶ A` of abelian varieties. -/
def mumfordCommutator (L : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    LineBundleClass B.toScheme :=
  LineBundleClass.pullback (Hom.toSchemeHom (f * g)) L *
    (LineBundleClass.pullback (Hom.toSchemeHom f) L)⁻¹ *
    (LineBundleClass.pullback (Hom.toSchemeHom g) L)⁻¹

/-- Unfolded formula for `mumfordCommutator`. -/
theorem mumfordCommutator_def (L : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    mumfordCommutator L f g =
      LineBundleClass.pullback (Hom.toSchemeHom (f * g)) L *
        (LineBundleClass.pullback (Hom.toSchemeHom f) L)⁻¹ *
        (LineBundleClass.pullback (Hom.toSchemeHom g) L)⁻¹ := by rfl

/-- Evaluating `mumfordCommutator` at `1` on the left yields `1`. -/
@[simp]
theorem mumfordCommutator_one_left (L : LineBundleClass A.toScheme) (g : B ⟶ A) :
    mumfordCommutator L 1 g = 1 := by
  rw [mumfordCommutator_def, _root_.one_mul, pullback_toSchemeHom_one, inv_one, _root_.mul_one,
    mul_inv_cancel]

/-- Evaluating `mumfordCommutator` at `1` on the right yields `1`. -/
@[simp]
theorem mumfordCommutator_one_right (L : LineBundleClass A.toScheme) (f : B ⟶ A) :
    mumfordCommutator L f 1 = 1 := by
  rw [mumfordCommutator_def, _root_.mul_one, pullback_toSchemeHom_one, inv_one, _root_.mul_one,
    mul_inv_cancel]

/-- Symmetry of the Mumford commutator pairing `Λ_L(f, g) = Λ_L(g, f)`. -/
theorem mumfordCommutator_comm (L : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    mumfordCommutator L f g = mumfordCommutator L g f := by
  rw [mumfordCommutator_def, mumfordCommutator_def, mul_comm f g, mul_assoc,
    mul_comm (LineBundleClass.pullback (Hom.toSchemeHom f) L)⁻¹, ← mul_assoc]

/-- The Mumford commutator of the trivial bundle `1` vanishes identically. -/
@[simp]
theorem mumfordCommutator_one_bundle (f g : B ⟶ A) :
    mumfordCommutator (1 : LineBundleClass A.toScheme) f g = 1 := by
  simp [mumfordCommutator_def]

/-- Multiplicativity of `mumfordCommutator` in the line-bundle class `L`. -/
theorem mumfordCommutator_mul_bundle (L M : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    mumfordCommutator (L * M) f g = mumfordCommutator L f g * mumfordCommutator M f g := by
  simp only [mumfordCommutator_def, LineBundleClass.pullback_mul, mul_inv_rev]
  calc
    LineBundleClass.pullback (Hom.toSchemeHom (f * g)) L *
        LineBundleClass.pullback (Hom.toSchemeHom (f * g)) M *
        ((LineBundleClass.pullback (Hom.toSchemeHom f) M)⁻¹ *
          (LineBundleClass.pullback (Hom.toSchemeHom f) L)⁻¹) *
        ((LineBundleClass.pullback (Hom.toSchemeHom g) M)⁻¹ *
          (LineBundleClass.pullback (Hom.toSchemeHom g) L)⁻¹) =
      (LineBundleClass.pullback (Hom.toSchemeHom (f * g)) L *
          (LineBundleClass.pullback (Hom.toSchemeHom f) L)⁻¹ *
          (LineBundleClass.pullback (Hom.toSchemeHom g) L)⁻¹) *
        (LineBundleClass.pullback (Hom.toSchemeHom (f * g)) M *
          (LineBundleClass.pullback (Hom.toSchemeHom f) M)⁻¹ *
          (LineBundleClass.pullback (Hom.toSchemeHom g) M)⁻¹) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Compatibility of `mumfordCommutator` with inversion of the line-bundle class `L`. -/
theorem mumfordCommutator_inv_bundle (L : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    mumfordCommutator L⁻¹ f g = (mumfordCommutator L f g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mumfordCommutator_mul_bundle, inv_mul_cancel, mumfordCommutator_one_bundle]

/-- Compatibility of `mumfordCommutator` with integer powers of the line-bundle class `L`. -/
theorem mumfordCommutator_zpow_bundle (L : LineBundleClass A.toScheme) (n : ℤ) (f g : B ⟶ A) :
    mumfordCommutator (L ^ n) f g = (mumfordCommutator L f g) ^ n := by
  let φ : LineBundleClass A.toScheme →* LineBundleClass B.toScheme :=
    MonoidHom.mk' (fun M ↦ mumfordCommutator M f g) (fun M N ↦ mumfordCommutator_mul_bundle M N f g)
  exact φ.map_zpow L n

/-- Contravariant functoriality of `mumfordCommutator` under precomposition with `h : C ⟶ B`. -/
theorem pullback_mumfordCommutator (h : C ⟶ B) (L : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    LineBundleClass.pullback (Hom.toSchemeHom h) (mumfordCommutator L f g) =
      mumfordCommutator L (h ≫ f) (h ≫ g) := by
  simp only [mumfordCommutator_def, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp, Hom.comp_mul]

/-- Every Mumford commutator `Λ_L(f, g)` is the pullback along `prod.lift f g : B ⟶ prod A A` of
the universal commutator `Λ_L(p₁, p₂)` on `prod A A`. -/
theorem mumfordCommutator_eq_pullback_universal (L : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    mumfordCommutator L f g =
      LineBundleClass.pullback (Hom.toSchemeHom (prod.lift f g))
        (mumfordCommutator L (prod.fst A A) (prod.snd A A)) := by
  rw [pullback_mumfordCommutator, prod.lift_fst, prod.lift_snd]

end MumfordCommutator

/-! ### Primitive, symmetric, and antisymmetric line-bundle classes -/

section PrimitiveAndSymmetry

/-- A line-bundle class `L ∈ Pic(A)` on an abelian variety `A` is **primitive** if
`m_A^* L = p₁^* L * p₂^* L` in `Pic(A ×_K A)`. -/
def IsPrimitiveLineBundle (A : AbelianVariety K) (L : LineBundleClass A.toScheme) : Prop :=
  LineBundleClass.pullback (Hom.toSchemeHom (mulHom A)) L =
    LineBundleClass.pullback (Hom.toSchemeHom (prod.fst A A)) L *
      LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A A)) L

theorem isPrimitiveLineBundle_def (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    IsPrimitiveLineBundle A L =
      (LineBundleClass.pullback (Hom.toSchemeHom (mulHom A)) L =
        LineBundleClass.pullback (Hom.toSchemeHom (prod.fst A A)) L *
          LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A A)) L) := by rfl

@[simp, grind =]
theorem isPrimitiveLineBundle_iff {A : AbelianVariety K} {L : LineBundleClass A.toScheme} :
    IsPrimitiveLineBundle A L ↔
      LineBundleClass.pullback (Hom.toSchemeHom (mulHom A)) L =
        LineBundleClass.pullback (Hom.toSchemeHom (prod.fst A A)) L *
          LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A A)) L := Iff.rfl

/-- `L` is primitive if and only if its universal Mumford commutator `Λ_L(p₁, p₂)` on `prod A A`
is trivial. -/
theorem isPrimitiveLineBundle_iff_mumfordCommutator_eq_one {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} :
    IsPrimitiveLineBundle A L ↔ mumfordCommutator L (prod.fst A A) (prod.snd A A) = 1 := by
  rw [isPrimitiveLineBundle_iff, mumfordCommutator_def, ← mulHom_def, mul_assoc,
    ← mul_inv_rev, mul_comm (LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A A)) L),
    mul_inv_eq_one]

/-- **Relative Picard characterization of primitive line-bundle classes.** The universal
translation ratio `m_A^* L * (p₂^* L)⁻¹` vanishes in the relative Picard quotient
`Pic(A ×_K A) ⧸ p₁^* Pic(A)` if and only if `L` is primitive. -/
theorem quotient_pullback_mulHom_div_snd_eq_one_iff_isPrimitiveLineBundle
    (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    (QuotientGroup.mk
        (LineBundleClass.pullback (Hom.toSchemeHom (mulHom A)) L *
          (LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A A)) L)⁻¹) :
        LineBundleClass (prod A A).toScheme ⧸
          (LineBundleClass.pullbackHom (Hom.toSchemeHom (prod.fst A A))).range) = 1 ↔
      IsPrimitiveLineBundle A L := by
  rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range, isPrimitiveLineBundle_iff]
  constructor
  · rintro ⟨M, hM⟩
    have hinl := congrArg (LineBundleClass.pullback (Hom.toSchemeHom (prod.inl A A))) hM
    simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp,
      prod.inl_fst, inl_mulHom, prod.inl_snd, Hom.toSchemeHom_id, LineBundleClass.pullback_id,
      pullback_toSchemeHom_one, inv_one, _root_.mul_one] at hinl
    subst hinl
    rw [LineBundleClass.pullbackHom_apply] at hM
    exact eq_mul_of_mul_inv_eq hM.symm
  · intro hL
    exact ⟨L, by rw [LineBundleClass.pullbackHom_apply, hL, mul_inv_cancel_right]⟩

/-- The trivial line-bundle class `1` is primitive on every abelian variety. -/
theorem isPrimitiveLineBundle_one (A : AbelianVariety K) : IsPrimitiveLineBundle A 1 := by simp

namespace IsPrimitiveLineBundle

variable {A B : AbelianVariety K} {L M : LineBundleClass A.toScheme}

/-- Primitive line-bundle classes are closed under multiplication in `Pic(A)`. -/
theorem mul (hL : IsPrimitiveLineBundle A L) (hM : IsPrimitiveLineBundle A M) :
    IsPrimitiveLineBundle A (L * M) := by
  rw [isPrimitiveLineBundle_iff_mumfordCommutator_eq_one] at hL hM ⊢
  rw [mumfordCommutator_mul_bundle, hL, hM, _root_.mul_one]

/-- Primitive line-bundle classes are closed under inversion in `Pic(A)`. -/
theorem inv (hL : IsPrimitiveLineBundle A L) :
    IsPrimitiveLineBundle A L⁻¹ := by
  rw [isPrimitiveLineBundle_iff_mumfordCommutator_eq_one] at hL ⊢
  rw [mumfordCommutator_inv_bundle, hL, inv_one]

/-- Primitive line-bundle classes are closed under integer powers in `Pic(A)`. -/
theorem zpow (hL : IsPrimitiveLineBundle A L) (n : ℤ) :
    IsPrimitiveLineBundle A (L ^ n) := by
  rw [isPrimitiveLineBundle_iff_mumfordCommutator_eq_one] at hL ⊢
  rw [mumfordCommutator_zpow_bundle, hL, one_zpow]

/-- Primitive line-bundle classes are closed under natural powers in `Pic(A)`. -/
theorem pow (hL : IsPrimitiveLineBundle A L) (n : ℕ) : IsPrimitiveLineBundle A (L ^ n) :=
  zpow_natCast L n ▸ hL.zpow n

/-- If `L` is primitive, then `(f * g)^* L = f^* L * g^* L` for all homomorphisms `f, g : B ⟶ A`. -/
theorem pullback_mul (hL : IsPrimitiveLineBundle A L) (f g : B ⟶ A) :
    LineBundleClass.pullback (Hom.toSchemeHom (f * g)) L =
      LineBundleClass.pullback (Hom.toSchemeHom f) L *
        LineBundleClass.pullback (Hom.toSchemeHom g) L := by
  have hcomm : mumfordCommutator L f g = 1 := by
    rw [mumfordCommutator_eq_pullback_universal,
      isPrimitiveLineBundle_iff_mumfordCommutator_eq_one.mp hL, LineBundleClass.pullback_one]
  rw [mumfordCommutator_def, mul_assoc, ← mul_inv_rev,
    mul_comm (LineBundleClass.pullback (Hom.toSchemeHom g) L), mul_inv_eq_one] at hcomm
  exact hcomm

/-- Pulling back a primitive line-bundle class along any homomorphism `φ : B ⟶ A` yields a
primitive line-bundle class on `B`. -/
theorem pullback (hL : IsPrimitiveLineBundle A L) (φ : B ⟶ A) :
    IsPrimitiveLineBundle B (LineBundleClass.pullback (Hom.toSchemeHom φ) L) := by
  rw [isPrimitiveLineBundle_iff, mulHom_def, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp,
    ← Hom.toSchemeHom_comp, ← Hom.toSchemeHom_comp, Hom.mul_comp]
  exact hL.pullback_mul (prod.fst B B ≫ φ) (prod.snd B B ≫ φ)

/-- For a primitive line-bundle class `L ∈ Pic(A)`, pullback `f ↦ f^* L` defines a group
homomorphism `(B ⟶ A) →* LineBundleClass B.toScheme` on homomorphisms of abelian varieties. -/
def pullbackHomMonoidHom (hL : IsPrimitiveLineBundle A L) (B : AbelianVariety K) :
    (B ⟶ A) →* LineBundleClass B.toScheme where
  toFun f := LineBundleClass.pullback (Hom.toSchemeHom f) L
  map_one' := pullback_toSchemeHom_one B A L
  map_mul' := hL.pullback_mul

@[simp, grind =]
theorem pullbackHomMonoidHom_apply (hL : IsPrimitiveLineBundle A L) (B : AbelianVariety K)
    (f : B ⟶ A) :
    hL.pullbackHomMonoidHom B f = LineBundleClass.pullback (Hom.toSchemeHom f) L := by rfl

/-- If `L ∈ Pic(A)` is primitive, then `[n]_A^* L = L ^ n` for every `n : ℤ`. -/
theorem pullback_mulBy (hL : IsPrimitiveLineBundle A L) (n : ℤ) :
    LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) L = L ^ n := by
  rw [mulBy_eq_zpow, ← hL.pullbackHomMonoidHom_apply A, map_zpow,
    hL.pullbackHomMonoidHom_apply A (𝟙 A), Hom.toSchemeHom_id, LineBundleClass.pullback_id]

end IsPrimitiveLineBundle

/-- A line-bundle class `L ∈ Pic(A)` on an abelian variety `A` is **symmetric** if
`[-1]_A^* L = L`. -/
def IsSymmetricLineBundle (A : AbelianVariety K) (L : LineBundleClass A.toScheme) : Prop :=
  LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L = L

theorem isSymmetricLineBundle_def (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    IsSymmetricLineBundle A L =
      (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L = L) := by rfl

@[simp, grind =]
theorem isSymmetricLineBundle_iff {A : AbelianVariety K} {L : LineBundleClass A.toScheme} :
    IsSymmetricLineBundle A L ↔
      LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L = L := Iff.rfl

/-- The trivial line-bundle class `1` is symmetric on every abelian variety. -/
theorem isSymmetricLineBundle_one (A : AbelianVariety K) : IsSymmetricLineBundle A 1 := by simp

namespace IsSymmetricLineBundle

variable {A B : AbelianVariety K} {L M : LineBundleClass A.toScheme}

/-- Symmetric line-bundle classes are closed under multiplication in `Pic(A)`. -/
theorem mul (hL : IsSymmetricLineBundle A L) (hM : IsSymmetricLineBundle A M) :
    IsSymmetricLineBundle A (L * M) := by
  rw [isSymmetricLineBundle_iff] at hL hM ⊢
  rw [LineBundleClass.pullback_mul, hL, hM]

/-- Symmetric line-bundle classes are closed under inversion in `Pic(A)`. -/
theorem inv (hL : IsSymmetricLineBundle A L) :
    IsSymmetricLineBundle A L⁻¹ := by
  rw [isSymmetricLineBundle_iff] at hL ⊢
  rw [LineBundleClass.pullback_inv, hL]

/-- Symmetric line-bundle classes are closed under integer powers in `Pic(A)`. -/
theorem zpow (hL : IsSymmetricLineBundle A L) (n : ℤ) :
    IsSymmetricLineBundle A (L ^ n) := by
  rw [isSymmetricLineBundle_iff] at hL ⊢
  rw [pullback_zpow, hL]

/-- Symmetric line-bundle classes are closed under natural powers in `Pic(A)`. -/
theorem pow (hL : IsSymmetricLineBundle A L) (n : ℕ) : IsSymmetricLineBundle A (L ^ n) :=
  zpow_natCast L n ▸ hL.zpow n

/-- Symmetric line-bundle classes are preserved under pullback along any homomorphism
`φ : B ⟶ A`. -/
theorem pullback (hL : IsSymmetricLineBundle A L) (φ : B ⟶ A) :
    IsSymmetricLineBundle B (LineBundleClass.pullback (Hom.toSchemeHom φ) L) := by
  rw [isSymmetricLineBundle_iff] at hL ⊢
  rw [LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp, mulBy_comp, Hom.toSchemeHom_comp,
    ← LineBundleClass.pullback_comp, hL]

end IsSymmetricLineBundle

/-- A line-bundle class `L ∈ Pic(A)` on an abelian variety `A` is **antisymmetric** if
`[-1]_A^* L = L⁻¹`. -/
def IsAntisymmetricLineBundle (A : AbelianVariety K) (L : LineBundleClass A.toScheme) : Prop :=
  LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L = L⁻¹

theorem isAntisymmetricLineBundle_def (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    IsAntisymmetricLineBundle A L =
      (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L = L⁻¹) := by rfl

@[simp, grind =]
theorem isAntisymmetricLineBundle_iff {A : AbelianVariety K} {L : LineBundleClass A.toScheme} :
    IsAntisymmetricLineBundle A L ↔
      LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L = L⁻¹ := Iff.rfl

/-- The trivial line-bundle class `1` is antisymmetric on every abelian variety. -/
theorem isAntisymmetricLineBundle_one (A : AbelianVariety K) :
    IsAntisymmetricLineBundle A 1 := by simp

namespace IsAntisymmetricLineBundle

variable {A B : AbelianVariety K} {L M : LineBundleClass A.toScheme}

/-- Antisymmetric line-bundle classes are closed under multiplication in `Pic(A)`. -/
theorem mul (hL : IsAntisymmetricLineBundle A L) (hM : IsAntisymmetricLineBundle A M) :
    IsAntisymmetricLineBundle A (L * M) := by
  rw [isAntisymmetricLineBundle_iff] at hL hM ⊢
  rw [LineBundleClass.pullback_mul, hL, hM, mul_inv_rev, mul_comm]

/-- Antisymmetric line-bundle classes are closed under inversion in `Pic(A)`. -/
theorem inv (hL : IsAntisymmetricLineBundle A L) :
    IsAntisymmetricLineBundle A L⁻¹ := by
  rw [isAntisymmetricLineBundle_iff] at hL ⊢
  rw [LineBundleClass.pullback_inv, hL]

/-- Antisymmetric line-bundle classes are closed under integer powers in `Pic(A)`. -/
theorem zpow (hL : IsAntisymmetricLineBundle A L) (n : ℤ) :
    IsAntisymmetricLineBundle A (L ^ n) := by
  rw [isAntisymmetricLineBundle_iff] at hL ⊢
  rw [pullback_zpow, hL, inv_zpow]

/-- Antisymmetric line-bundle classes are closed under natural powers in `Pic(A)`. -/
theorem pow (hL : IsAntisymmetricLineBundle A L) (n : ℕ) : IsAntisymmetricLineBundle A (L ^ n) :=
  zpow_natCast L n ▸ hL.zpow n

/-- Antisymmetric line-bundle classes are preserved under pullback along any homomorphism
`φ : B ⟶ A`. -/
theorem pullback (hL : IsAntisymmetricLineBundle A L) (φ : B ⟶ A) :
    IsAntisymmetricLineBundle B (LineBundleClass.pullback (Hom.toSchemeHom φ) L) := by
  rw [isAntisymmetricLineBundle_iff] at hL ⊢
  rw [LineBundleClass.pullback_comp, ← Hom.toSchemeHom_comp, mulBy_comp, Hom.toSchemeHom_comp,
    ← LineBundleClass.pullback_comp, hL, LineBundleClass.pullback_inv]

end IsAntisymmetricLineBundle

/-- Every primitive line-bundle class `L ∈ Pic(A)` is antisymmetric (`[-1]_A^* L = L⁻¹`). -/
theorem IsPrimitiveLineBundle.isAntisymmetricLineBundle {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : IsPrimitiveLineBundle A L) :
    IsAntisymmetricLineBundle A L := by
  rw [isAntisymmetricLineBundle_iff, hL.pullback_mulBy (-1), zpow_neg_one]

end PrimitiveAndSymmetry

end

end AbelianVariety

end TauCeti.AlgebraicGeometry

end
