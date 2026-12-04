/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Data.ZMod.Divisibility
public import TauCeti.Data.ZMod.Units
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
public import TauCeti.NumberTheory.Padics.ExpLog
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

/-!
# Horizontal Euler System Norm Relations and $p$-Stabilization

Cyclotomic group-ring corestriction, geometric Frobenius operators, squarefree multi-prime
horizontal norm induction, vertical $p$-stabilization, logarithmic Iwasawa `levelLimit` projection,
and unconditional eigenform / $p$-adic realizations (Rubin 2000, Ch. II & App. B; Kato 2004, §13).
-/

public section

open scoped ModularForm

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

/-! ### 1. Cyclotomic Galois Group-Ring Towers and Geometric Frobenius Operators -/

section CyclotomicGroupRing

/-- Level-`m` cyclotomic unit group algebra `R[(ℤ/mℤ)ˣ]` (`def:modulus-tower-frob`). -/
abbrev ModulusTower (R : Type*) [CommSemiring R] (m : ℕ) : Type _ :=
  MonoidAlgebra R (ZMod m)ˣ

/-- Canonical reduction `(ℤ/m'ℤ)ˣ →* (ℤ/mℤ)ˣ` for `m ∣ m'` (`def:modulus-tower-frob`). -/
@[expose] def corUnitsHom {m m' : ℕ} (h : m ∣ m') : (ZMod m')ˣ →* (ZMod m)ˣ :=
  ZMod.unitsMap h

/-- Reducible alias for `corUnitsHom` (`def:modulus-tower-frob`). -/
abbrev unitsCastHom {m m' : ℕ} (h : m ∣ m') : (ZMod m')ˣ →* (ZMod m)ˣ :=
  corUnitsHom h

/-- At `m ∣ m`, unit reduction is the identity (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corUnitsHom_refl (m : ℕ) : corUnitsHom (dvd_refl m) = MonoidHom.id (ZMod m)ˣ :=
  ZMod.unitsMap_self m

/-- Unit reductions compose contravariantly along `m₁ ∣ m₂ ∣ m₃`
(`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corUnitsHom_trans {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃) :
    (corUnitsHom h₁₂).comp (corUnitsHom h₂₃) = corUnitsHom (dvd_trans h₁₂ h₂₃) :=
  ZMod.unitsMap_comp h₁₂ h₂₃

/-- Applied form of `corUnitsHom_trans` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corUnitsHom_trans_apply {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃) (u : (ZMod m₃)ˣ) :
    corUnitsHom h₁₂ (corUnitsHom h₂₃ u) = corUnitsHom (dvd_trans h₁₂ h₂₃) u := by
  rw [← MonoidHom.comp_apply, corUnitsHom_trans]

/-- For nonzero `m'`, `corUnitsHom` is surjective (`prop:cor-group-ring-functorial`). -/
theorem corUnitsHom_surjective {m m' : ℕ} [NeZero m'] (h : m ∣ m') :
    Function.Surjective (corUnitsHom h) :=
  ZMod.unitsMap_surjective h

/-- Group-ring corestriction `ModulusTower R m' →ₐ[R] ModulusTower R m`
(`def:modulus-tower-frob`). -/
@[expose] noncomputable def corGroupRingHom (R : Type*) [CommSemiring R] {m m' : ℕ} (h : m ∣ m') :
    ModulusTower R m' →ₐ[R] ModulusTower R m :=
  MonoidAlgebra.mapDomainAlgHom R R (corUnitsHom h)

/-- `corGroupRingHom` on basis elements (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_single (R : Type*) [CommSemiring R] {m m' : ℕ} (h : m ∣ m')
    (u : (ZMod m')ˣ) (c : R) :
    corGroupRingHom R h (MonoidAlgebra.single u c) = MonoidAlgebra.single (corUnitsHom h u) c := by
  simp [corGroupRingHom]

/-- Reflexivity of `corGroupRingHom` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_refl (R : Type*) [CommSemiring R] (m : ℕ) :
    corGroupRingHom R (dvd_refl m) = AlgHom.id R (ModulusTower R m) := by
  rw [corGroupRingHom, corUnitsHom_refl, MonoidAlgebra.mapDomainAlgHom_id]

/-- Transitivity of `corGroupRingHom` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_trans (R : Type*) [CommSemiring R] {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃) :
    (corGroupRingHom R h₁₂).comp (corGroupRingHom R h₂₃) =
      corGroupRingHom R (dvd_trans h₁₂ h₂₃) := by
  rw [corGroupRingHom, corGroupRingHom, corGroupRingHom,
    ← MonoidAlgebra.mapDomainAlgHom_comp, corUnitsHom_trans]

/-- Applied form of `corGroupRingHom_trans` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_trans_apply (R : Type*) [CommSemiring R] {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃) (x : ModulusTower R m₃) :
    corGroupRingHom R h₁₂ (corGroupRingHom R h₂₃ x) =
      corGroupRingHom R (dvd_trans h₁₂ h₂₃) x := by
  rw [← AlgHom.comp_apply, corGroupRingHom_trans]

/-- Arithmetic Frobenius unit `[ℓ] ∈ (ℤ/mℤ)ˣ` (`def:modulus-tower-frob`). -/
@[expose] def arithFrobUnit (m ℓ : ℕ) (hcop : Nat.Coprime ℓ m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime ℓ hcop

/-- Geometric Frobenius unit `[ℓ]⁻¹ ∈ (ℤ/mℤ)ˣ` (`def:modulus-tower-frob`). -/
@[expose] def geomFrobUnit (m ℓ : ℕ) (hcop : Nat.Coprime ℓ m) : (ZMod m)ˣ :=
  (arithFrobUnit m ℓ hcop)⁻¹

/-- Arithmetic Frobenius group-ring operator in `ModulusTower R m` (`def:modulus-tower-frob`). -/
@[expose] noncomputable def arithFrobElem (R : Type*) [CommSemiring R] (m ℓ : ℕ)
    (hcop : Nat.Coprime ℓ m) : ModulusTower R m :=
  MonoidAlgebra.single (arithFrobUnit m ℓ hcop) 1

/-- Geometric Frobenius group-ring operator in `ModulusTower R m` (`def:modulus-tower-frob`). -/
@[expose] noncomputable def geomFrobElem (R : Type*) [CommSemiring R] (m ℓ : ℕ)
    (hcop : Nat.Coprime ℓ m) : ModulusTower R m :=
  MonoidAlgebra.single (geomFrobUnit m ℓ hcop) 1

/-- Reduction preserves `arithFrobUnit` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corUnitsHom_arithFrobUnit {m m' : ℕ} (h : m ∣ m') (ℓ : ℕ) (hcop : Nat.Coprime ℓ m') :
    corUnitsHom h (arithFrobUnit m' ℓ hcop) = arithFrobUnit m ℓ (hcop.coprime_dvd_right h) :=
  ZMod.unitsMap_unitOfCoprime h hcop

/-- Reduction preserves `geomFrobUnit` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corUnitsHom_geomFrobUnit {m m' : ℕ} (h : m ∣ m') (ℓ : ℕ) (hcop : Nat.Coprime ℓ m') :
    corUnitsHom h (geomFrobUnit m' ℓ hcop) = geomFrobUnit m ℓ (hcop.coprime_dvd_right h) := by
  rw [geomFrobUnit, map_inv, corUnitsHom_arithFrobUnit, geomFrobUnit]

/-- Corestriction preserves `arithFrobElem` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_arithFrobElem (R : Type*) [CommSemiring R] {m m' : ℕ} (h : m ∣ m')
    (ℓ : ℕ) (hcop : Nat.Coprime ℓ m') :
    corGroupRingHom R h (arithFrobElem R m' ℓ hcop) =
      arithFrobElem R m ℓ (hcop.coprime_dvd_right h) := by
  rw [arithFrobElem, corGroupRingHom_single, corUnitsHom_arithFrobUnit, arithFrobElem]

/-- Corestriction preserves `geomFrobElem` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_geomFrobElem (R : Type*) [CommSemiring R] {m m' : ℕ} (h : m ∣ m')
    (ℓ : ℕ) (hcop : Nat.Coprime ℓ m') :
    corGroupRingHom R h (geomFrobElem R m' ℓ hcop) =
      geomFrobElem R m ℓ (hcop.coprime_dvd_right h) := by
  rw [geomFrobElem, corGroupRingHom_single, corUnitsHom_geomFrobUnit, geomFrobElem]

/-- Geometric times arithmetic Frobenius equals `1` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem geomFrobElem_mul_arithFrobElem (R : Type*) [CommSemiring R] (m ℓ : ℕ)
    (hcop : Nat.Coprime ℓ m) :
    geomFrobElem R m ℓ hcop * arithFrobElem R m ℓ hcop = 1 := by
  rw [geomFrobElem, arithFrobElem, MonoidAlgebra.single_mul_single, geomFrobUnit,
    inv_mul_cancel, mul_one, MonoidAlgebra.one_def]

/-- Arithmetic times geometric Frobenius equals `1` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem arithFrobElem_mul_geomFrobElem (R : Type*) [CommSemiring R] (m ℓ : ℕ)
    (hcop : Nat.Coprime ℓ m) :
    arithFrobElem R m ℓ hcop * geomFrobElem R m ℓ hcop = 1 := by
  rw [arithFrobElem, geomFrobElem, MonoidAlgebra.single_mul_single, geomFrobUnit,
    mul_inv_cancel, mul_one, MonoidAlgebra.one_def]

/-- Geometric Frobenius is a unit in `ModulusTower R m` (`prop:cor-group-ring-functorial`). -/
theorem isUnit_geomFrobElem (R : Type*) [CommSemiring R] (m ℓ : ℕ) (hcop : Nat.Coprime ℓ m) :
    IsUnit (geomFrobElem R m ℓ hcop) :=
  IsUnit.of_mul_eq_one (arithFrobElem R m ℓ hcop) (geomFrobElem_mul_arithFrobElem R m ℓ hcop)

/-- Multiplicativity of geometric Frobenius units (`prop:cor-group-ring-functorial`). -/
theorem geomFrobUnit_mul (m ℓ₁ ℓ₂ : ℕ) (h₁ : Nat.Coprime ℓ₁ m) (h₂ : Nat.Coprime ℓ₂ m) :
    geomFrobUnit m (ℓ₁ * ℓ₂) (Nat.coprime_mul_iff_left.mpr ⟨h₁, h₂⟩) =
      geomFrobUnit m ℓ₁ h₁ * geomFrobUnit m ℓ₂ h₂ := by
  rw [geomFrobUnit, arithFrobUnit, ZMod.unitOfCoprime_mul h₁ h₂, mul_inv,
    ← arithFrobUnit, ← arithFrobUnit, ← geomFrobUnit, ← geomFrobUnit]

/-- Multiplicativity of geometric Frobenius elements (`prop:cor-group-ring-functorial`). -/
theorem geomFrobElem_mul (R : Type*) [CommSemiring R] (m ℓ₁ ℓ₂ : ℕ)
    (h₁ : Nat.Coprime ℓ₁ m) (h₂ : Nat.Coprime ℓ₂ m) :
    geomFrobElem R m (ℓ₁ * ℓ₂) (Nat.coprime_mul_iff_left.mpr ⟨h₁, h₂⟩) =
      geomFrobElem R m ℓ₁ h₁ * geomFrobElem R m ℓ₂ h₂ := by
  rw [geomFrobElem, geomFrobElem, geomFrobElem, MonoidAlgebra.single_mul_single,
    mul_one, geomFrobUnit_mul]

/-- Local quadratic Euler factor operator `1 - a(ℓ) • geomFrobElem + b(ℓ) • geomFrobElem ^ 2`
(`def:modulus-tower-frob`). -/
@[expose] noncomputable def eulerFactorElem {R : Type*} [CommRing R] (a b : ℕ → R) (m ℓ : ℕ)
    (hcop : Nat.Coprime ℓ m) : ModulusTower R m :=
  1 - a ℓ • geomFrobElem R m ℓ hcop + b ℓ • geomFrobElem R m ℓ hcop ^ 2

/-- Corestriction preserves `eulerFactorElem` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_eulerFactorElem {R : Type*} [CommRing R] (a b : ℕ → R)
    {m m' : ℕ} (h : m ∣ m') (ℓ : ℕ) (hcop : Nat.Coprime ℓ m') :
    corGroupRingHom R h (eulerFactorElem a b m' ℓ hcop) =
      eulerFactorElem a b m ℓ (hcop.coprime_dvd_right h) := by
  rw [eulerFactorElem, map_add, map_sub, map_one, map_smul, map_smul, map_pow,
    corGroupRingHom_geomFrobElem, eulerFactorElem]

/-- Product of local quadratic Euler factor operators over `r.primeFactors`
(`def:modulus-tower-frob`). -/
@[expose] noncomputable def eulerFactorProd {R : Type*} [CommRing R] (a b : ℕ → R) (m r : ℕ)
    (hcop : Nat.Coprime r m) : ModulusTower R m :=
  ∏ ℓ ∈ r.primeFactors.attach,
    eulerFactorElem a b m ℓ.1 (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ℓ.2))

/-- At `r = 1`, `eulerFactorProd` is `1` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem eulerFactorProd_one {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ) :
    eulerFactorProd a b m 1 (Nat.coprime_one_left m) = 1 := by
  refine Finset.prod_eq_one fun ℓ _ ↦ ?_
  have hmem := ℓ.2
  simp at hmem

/-- At a prime `ℓ`, `eulerFactorProd` equals `eulerFactorElem`
(`prop:cor-group-ring-functorial`). -/
@[simp]
theorem eulerFactorProd_prime {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ m) :
    eulerFactorProd a b m ℓ hcop = eulerFactorElem a b m ℓ hcop := by
  let g : ℕ → ModulusTower R m := fun q ↦
    if hq : Nat.Coprime q m then eulerFactorElem a b m q hq else 0
  have heq : eulerFactorProd a b m ℓ hcop = ∏ q ∈ ℓ.primeFactors, g q := by
    rw [eulerFactorProd, ← Finset.prod_attach (f := g)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have _hqm : Nat.Coprime q.1 m := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors q.2)
    dsimp only [g]
    split_ifs
    rfl
  rw [heq, hℓ.primeFactors, Finset.prod_singleton]
  dsimp only [g]
  split_ifs
  rfl

/-- Corestriction commutes with `eulerFactorProd` (`prop:cor-group-ring-functorial`). -/
@[simp]
theorem corGroupRingHom_eulerFactorProd {R : Type*} [CommRing R] (a b : ℕ → R)
    {m m' : ℕ} (h : m ∣ m') (r : ℕ) (hcop : Nat.Coprime r m') :
    corGroupRingHom R h (eulerFactorProd a b m' r hcop) =
      eulerFactorProd a b m r (hcop.coprime_dvd_right h) := by
  rw [eulerFactorProd, map_prod, eulerFactorProd]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [corGroupRingHom_eulerFactorElem]

/-- Multiplicativity of `eulerFactorProd` on nonzero coprime moduli
(`prop:cor-group-ring-functorial`). -/
theorem eulerFactorProd_mul {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₁₂ : Nat.Coprime r₁ r₂)
    (hcop : Nat.Coprime (r₁ * r₂) m) :
    eulerFactorProd a b m (r₁ * r₂) hcop =
      eulerFactorProd a b m r₁ (Nat.coprime_mul_iff_left.mp hcop).1 *
        eulerFactorProd a b m r₂ (Nat.coprime_mul_iff_left.mp hcop).2 := by
  let g : ℕ → ModulusTower R m := fun q ↦
    if hq : Nat.Coprime q m then eulerFactorElem a b m q hq else 0
  have heq : ∀ (r : ℕ) (hr : Nat.Coprime r m),
      eulerFactorProd a b m r hr = ∏ q ∈ r.primeFactors, g q := by
    intro r hr
    rw [eulerFactorProd, ← Finset.prod_attach (f := g)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have _hqm : Nat.Coprime q.1 m := hr.coprime_dvd_left (Nat.dvd_of_mem_primeFactors q.2)
    dsimp only [g]
    split_ifs
    rfl
  rw [heq (r₁ * r₂) hcop,
    heq r₁ (Nat.coprime_mul_iff_left.mp hcop).1,
    heq r₂ (Nat.coprime_mul_iff_left.mp hcop).2,
    Nat.primeFactors_mul hr₁ hr₂,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hr₁₂)]

end CyclotomicGroupRing

/-! ### 2. Polymorphic Horizontal Euler Systems and Multi-Prime Squarefree Induction -/

section HorizontalEulerTower

/-- A **horizontal `ℓ`-Euler system** (Rubin 2000, Definition 2.1.1; Kato 2004, §13) over `R` and
`ModulusTower R m`-modules `H m` with Galois-semilinear corestriction
(`def:horizontal-euler-system`). -/
structure HorizontalEulerTower (R : Type*) [CommRing R] (H : ℕ → Type*)
    [∀ m, AddCommGroup (H m)] [∀ m, Module R (H m)]
    [∀ m, Module (ModulusTower R m) (H m)]
    [∀ m, IsScalarTower R (ModulusTower R m) (H m)] where
  /-- Bad ramification / conductor level excluded from horizontal norm relations. -/
  badLevel : ℕ
  /-- Linear geometric-Frobenius coefficient `a_ℓ` of the local Euler polynomial. -/
  a : ℕ → R
  /-- Quadratic geometric-Frobenius coefficient `b_ℓ` of the local Euler polynomial. -/
  b : ℕ → R
  /-- Corestriction map `H m' →ₗ[R] H m` for `m ∣ m'`. -/
  cor : ∀ {m m' : ℕ}, m ∣ m' → H m' →ₗ[R] H m
  /-- Corestriction at `m ∣ m` is the identity map. -/
  cor_refl : ∀ m : ℕ, cor (dvd_refl m) = LinearMap.id
  /-- Corestriction is contravariantly functorial along `m₁ ∣ m₂ ∣ m₃`. -/
  cor_trans : ∀ {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃),
    (cor h₁₂).comp (cor h₂₃) = cor (dvd_trans h₁₂ h₂₃)
  /-- Corestriction is Galois-semilinear with respect to `corGroupRingHom`. -/
  cor_smul : ∀ {m m' : ℕ} (h : m ∣ m') (x : ModulusTower R m') (v : H m'),
    cor h (x • v) = corGroupRingHom R h x • cor h v
  /-- The level-`m` Euler system class in `H m`. -/
  z : ∀ m : ℕ, H m
  /-- Horizontal prime norm relation for every prime `ℓ` coprime to `m * badLevel`. -/
  norm_prime : ∀ {m ℓ : ℕ}, ℓ.Prime → (hcop : Nat.Coprime ℓ (m * badLevel)) →
    cor (dvd_mul_right m ℓ) (z (m * ℓ)) =
      eulerFactorElem a b m ℓ (Nat.coprime_mul_iff_right.mp hcop).1 • z m

/-- Canonical alias `HorizontalEulerSystem` for `HorizontalEulerTower`
(`def:horizontal-euler-system`). -/
abbrev HorizontalEulerSystem (R : Type*) [CommRing R] (H : ℕ → Type*)
    [∀ m, AddCommGroup (H m)] [∀ m, Module R (H m)]
    [∀ m, Module (ModulusTower R m) (H m)]
    [∀ m, IsScalarTower R (ModulusTower R m) (H m)] :=
  HorizontalEulerTower R H

section BasicProps

variable {R : Type*} [CommRing R] {H : ℕ → Type*}
  [∀ m, AddCommGroup (H m)] [∀ m, Module R (H m)]
  [∀ m, Module (ModulusTower R m) (H m)]
  [∀ m, IsScalarTower R (ModulusTower R m) (H m)]

/-- Applied reflexivity of corestriction (`def:horizontal-euler-system`). -/
@[simp]
theorem horizontalNorm_cor_refl (E : HorizontalEulerTower R H) (m : ℕ) (v : H m) :
    E.cor (dvd_refl m) v = v := by
  rw [E.cor_refl, LinearMap.id_apply]

/-- Applied transitivity of corestriction (`def:horizontal-euler-system`). -/
@[simp]
theorem horizontalNorm_cor_trans (E : HorizontalEulerTower R H) {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ∣ m₂) (h₂₃ : m₂ ∣ m₃) (v : H m₃) :
    E.cor h₁₂ (E.cor h₂₃ v) = E.cor (dvd_trans h₁₂ h₂₃) v := by
  rw [← LinearMap.comp_apply, E.cor_trans]

/-- Expanded prime norm relation `1 - a_ℓ • geomFrobElem + b_ℓ • geomFrobElem ^ 2` for any prime
`ℓ ∤ m * E.badLevel` (`def:horizontal-euler-system`). -/
theorem horizontalNorm_prime_expanded (E : HorizontalEulerTower R H) {m ℓ : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ℓ ∣ m * E.badLevel) :
    have hcop : Nat.Coprime ℓ (m * E.badLevel) := hℓ.coprime_iff_not_dvd.mpr hndvd
    have hcop_m : Nat.Coprime ℓ m := (Nat.coprime_mul_iff_right.mp hcop).1
    E.cor (dvd_mul_right m ℓ) (E.z (m * ℓ)) =
      (1 - E.a ℓ • geomFrobElem R m ℓ hcop_m + E.b ℓ • geomFrobElem R m ℓ hcop_m ^ 2) • E.z m := by
  intro hcop hcop_m
  rw [E.norm_prime hℓ hcop, eulerFactorElem]

private lemma cor_z_congr (E : HorizontalEulerTower R H) {m m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (h₁ : m ∣ m₁) (h₂ : m ∣ m₂) :
    E.cor h₁ (E.z m₁) = E.cor h₂ (E.z m₂) := by
  subst hm
  rfl

/-- **Multi-prime squarefree horizontal norm compatibility** (`thm:horizontal-norm-squarefree`):
for every squarefree `r` coprime to `m * E.badLevel`, corestricting `E.z (m * r)` from `m * r` to
`m` multiplies `E.z m` by the product of the local Euler factors over all primes dividing `r`. -/
theorem horizontalNorm_squarefree_cor (E : HorizontalEulerTower R H) (m r : ℕ)
    (hr : Squarefree r) (hcop : Nat.Coprime r (m * E.badLevel)) :
    E.cor (dvd_mul_right m r) (E.z (m * r)) =
      eulerFactorProd E.a E.b m r (Nat.coprime_mul_iff_right.mp hcop).1 • E.z m := by
  induction r using Nat.strong_induction_on generalizing m with
  | ind r ih =>
    by_cases hr1 : r = 1
    · subst hr1
      rw [cor_z_congr E (mul_one m) (dvd_mul_right m 1) (dvd_refl m),
        horizontalNorm_cor_refl, eulerFactorProd_one, one_smul]
    · obtain ⟨ℓ, hℓ, r', rfl⟩ : ∃ ℓ, ℓ.Prime ∧ ∃ r', r = ℓ * r' :=
        ⟨r.minFac, Nat.minFac_prime hr1, Nat.minFac_dvd r⟩
      have hr' : Squarefree r' := hr.of_mul_right
      have hr'0 : r' ≠ 0 := hr'.ne_zero
      have hcop_ℓ_r' : Nat.Coprime ℓ r' := Nat.coprime_of_squarefree_mul hr
      have hr'_lt : r' < ℓ * r' := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr'0) hℓ.one_lt
      have hcop_ℓ : Nat.Coprime ℓ (m * E.badLevel) := (Nat.coprime_mul_iff_left.mp hcop).1
      have hcop_r'_mb : Nat.Coprime r' (m * E.badLevel) := (Nat.coprime_mul_iff_left.mp hcop).2
      have hcop_r'_mℓb : Nat.Coprime r' (m * ℓ * E.badLevel) := by
        have h_m : Nat.Coprime r' m := (Nat.coprime_mul_iff_right.mp hcop_r'_mb).1
        have h_b : Nat.Coprime r' E.badLevel := (Nat.coprime_mul_iff_right.mp hcop_r'_mb).2
        exact Nat.coprime_mul_iff_right.mpr
          ⟨Nat.coprime_mul_iff_right.mpr ⟨h_m, hcop_ℓ_r'.symm⟩, h_b⟩
      have hdvd_step : m ∣ m * ℓ * r' :=
        dvd_trans (dvd_mul_right m ℓ) (dvd_mul_right (m * ℓ) r')
      rw [cor_z_congr E (mul_assoc m ℓ r').symm (dvd_mul_right m (ℓ * r')) hdvd_step,
        ← horizontalNorm_cor_trans E (dvd_mul_right m ℓ) (dvd_mul_right (m * ℓ) r'),
        ih r' hr'_lt (m * ℓ) hr' hcop_r'_mℓb,
        E.cor_smul, corGroupRingHom_eulerFactorProd, E.norm_prime hℓ hcop_ℓ, smul_smul,
        mul_comm, ← eulerFactorProd_prime E.a E.b m hℓ,
        ← eulerFactorProd_mul E.a E.b m hℓ.ne_zero hr'0 hcop_ℓ_r']

/-- Scalar multiplication by `c : R` preserves `HorizontalEulerTower`
(`def:horizontal-euler-system`). -/
@[expose] def HorizontalEulerTower.smul (c : R) (E : HorizontalEulerTower R H) :
    HorizontalEulerTower R H where
  badLevel := E.badLevel
  a := E.a
  b := E.b
  cor := E.cor
  cor_refl := E.cor_refl
  cor_trans := E.cor_trans
  cor_smul := E.cor_smul
  z m := c • E.z m
  norm_prime hℓ hcop := by
    rw [map_smul, E.norm_prime hℓ hcop, smul_comm]

end BasicProps

end HorizontalEulerTower

/-! ### 3. Vertical $p$-Stabilization, Sharpness, and the Iwasawa `levelLimit` Bridge -/

section PStabilization

section AbstractStabilization

variable {R : Type*} [CommRing R] {M : ℕ → Type*}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

/-- Kato–Mazur–Tate–Teitelbaum $p$-stabilization formula transforming `z : ∀ n, M n` along
`cor : ∀ n, M (n + 1) →ₗ[R] M n` and degeneracy lift `lift : ∀ n, M n →ₗ[R] M (n + 1)` with unit
root `α : Rˣ` and companion `β = a_p - α` (`def:p-stabilized-system`). -/
@[expose] def pStabilizedClass (a_p : R) (α : Rˣ) (cor : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
    (lift : ∀ n : ℕ, M n →ₗ[R] M (n + 1)) (z : ∀ n : ℕ, M n) : ∀ n : ℕ, M n
  | 0 => (↑α⁻¹ : R) • (cor 0 (z 1) - (a_p - (α : R)) • z 0)
  | n + 1 => ((↑α⁻¹ : R) ^ (n + 1)) • (z (n + 1) - (a_p - (α : R)) • lift n (z n))

/-- Level-`0` unfolding of `pStabilizedClass` (`def:p-stabilized-system`). -/
@[simp]
theorem pStabilizedClass_zero (a_p : R) (α : Rˣ) (cor : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
    (lift : ∀ n : ℕ, M n →ₗ[R] M (n + 1)) (z : ∀ n : ℕ, M n) :
    pStabilizedClass a_p α cor lift z 0 =
      (↑α⁻¹ : R) • (cor 0 (z 1) - (a_p - (α : R)) • z 0) :=
  rfl

/-- Level-`(n + 1)` unfolding of `pStabilizedClass` (`def:p-stabilized-system`). -/
@[simp]
theorem pStabilizedClass_succ (a_p : R) (α : Rˣ) (cor : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
    (lift : ∀ n : ℕ, M n →ₗ[R] M (n + 1)) (z : ∀ n : ℕ, M n) (n : ℕ) :
    pStabilizedClass a_p α cor lift z (n + 1) =
      ((↑α⁻¹ : R) ^ (n + 1)) • (z (n + 1) - (a_p - (α : R)) • lift n (z n)) :=
  rfl

/-- Bottom-step compatibility `cor 0 (z̃ 1) = z̃ 0` holds whenever `cor 0 ∘ lift 0 = id`
(`thm:p-stabilized-norm-compat`). -/
theorem pStabilized_cor_zero_eq (a_p : R) (α : Rˣ) (cor : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
    (lift : ∀ n : ℕ, M n →ₗ[R] M (n + 1))
    (h_sec : ∀ x : M 0, cor 0 (lift 0 x) = x) (z : ∀ n : ℕ, M n) :
    cor 0 (pStabilizedClass a_p α cor lift z 1) = pStabilizedClass a_p α cor lift z 0 := by
  rw [pStabilizedClass_succ, pow_one, map_smul, map_sub, map_smul, h_sec, pStabilizedClass_zero]

/-- **Exact Hecke-polynomial discrepancy identity** (`thm:p-stabilized-norm-compat`):
under `cor (n + 1) (z (n + 2)) = a_p • z (n + 1) - b_p • lift n (z n)` and
`cor (n + 1) ∘ lift (n + 1) = id`, the vertical norm defect at level `n + 1` equals
`-((α⁻¹)^(n + 2) * (α^2 - a_p α + b_p)) • lift n (z n)`. -/
theorem pStabilized_cor_sub_eq (a_p b_p : R) (α : Rˣ) (cor : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
    (lift : ∀ n : ℕ, M n →ₗ[R] M (n + 1)) (z : ∀ n : ℕ, M n) (n : ℕ)
    (h_sec : cor (n + 1) (lift (n + 1) (z (n + 1))) = z (n + 1))
    (h_rec : cor (n + 1) (z (n + 2)) = a_p • z (n + 1) - b_p • lift n (z n)) :
    cor (n + 1) (pStabilizedClass a_p α cor lift z (n + 2)) -
        pStabilizedClass a_p α cor lift z (n + 1) =
      -(((↑α⁻¹ : R) ^ (n + 2) * ((α : R) ^ 2 - a_p * (α : R) + b_p)) • lift n (z n)) := by
  rw [pStabilizedClass_succ, pStabilizedClass_succ, map_smul, map_sub, map_smul, h_sec, h_rec]
  have hα : (↑α⁻¹ : R) * (α : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hpow : (↑α⁻¹ : R) ^ (n + 2) * (α : R) = (↑α⁻¹ : R) ^ (n + 1) := by
    rw [pow_succ, mul_assoc, hα, mul_one]
  have h1 :
      ((↑α⁻¹ : R) ^ (n + 2)) •
          (a_p • z (n + 1) - b_p • lift n (z n) - (a_p - (α : R)) • z (n + 1)) =
        ((↑α⁻¹ : R) ^ (n + 1)) • z (n + 1) -
          ((↑α⁻¹ : R) ^ (n + 2) * b_p) • lift n (z n) := by
    have hz :
        a_p • z (n + 1) - b_p • lift n (z n) - (a_p - (α : R)) • z (n + 1) =
          (α : R) • z (n + 1) - b_p • lift n (z n) := by
      rw [sub_right_comm, ← sub_smul]
      have hsub : a_p - (a_p - (α : R)) = (α : R) := by ring
      rw [hsub]
    rw [hz, smul_sub, smul_smul, smul_smul, hpow]
  have cancel_left : ∀ (a b c : M (n + 1)), a - b - (a - c) = c - b := by
    intro a b c
    abel
  rw [h1, smul_sub, smul_smul, cancel_left, ← sub_smul, ← neg_smul]
  congr 1
  rw [← hpow]
  ring

end AbstractStabilization

/-- A **$p$-stabilized vertical tower** (`def:p-stabilized-system`, Kato 2004, §13.9): `R`-modules
`M n` with downward corestriction `cor n`, upward section `lift n` (`cor_n ∘ lift_n = id`), an
invertible root `α : Rˣ` of `X^2 - a_p X + b_p = 0`, and classes `z n` satisfying the two-step
Hecke recurrence `cor (n + 1) (z (n + 2)) = a_p • z (n + 1) - b_p • lift n (z n)`. -/
structure PStabilizedTower (R : Type*) [CommRing R] (M : ℕ → Type*)
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] where
  /-- Linear $p$-Hecke parameter `ap`. -/
  ap : R
  /-- Quadratic $p$-Hecke parameter `bp = χ(p) p^{k-1}`. -/
  bp : R
  /-- Invertible Dwork/Hecke root `α ∈ Rˣ`. -/
  α : Rˣ
  /-- `α` is a root of the $p$-Hecke polynomial `X^2 - ap X + bp = 0`. -/
  isRoot : (α : R) ^ 2 - ap * (α : R) + bp = 0
  /-- Downward corestriction / $U_p$-trace map `M (n + 1) →ₗ[R] M n`. -/
  cor : ∀ n : ℕ, M (n + 1) →ₗ[R] M n
  /-- Upward $V_p$-degeneracy lift `M n →ₗ[R] M (n + 1)`. -/
  lift : ∀ n : ℕ, M n →ₗ[R] M (n + 1)
  /-- Algebraic identity `U_p ∘ V_p = id`. -/
  cor_lift : ∀ (n : ℕ) (x : M n), cor n (lift n x) = x
  /-- Unstabilized class at vertical level `n`. -/
  z : ∀ n : ℕ, M n
  /-- Two-step Hecke-norm recurrence at all positive levels. -/
  hecke_rec : ∀ n : ℕ, cor (n + 1) (z (n + 2)) = ap • z (n + 1) - bp • lift n (z n)

/-- Canonical alias `PStabilizedSystem` for `PStabilizedTower` (`def:p-stabilized-system`). -/
abbrev PStabilizedSystem (R : Type*) [CommRing R] (M : ℕ → Type*)
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] :=
  PStabilizedTower R M

section StabilizedProps

variable {R : Type*} [CommRing R] {M : ℕ → Type*}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

/-- Companion root `β = ap - α` of a `PStabilizedTower` (`def:p-stabilized-system`). -/
@[expose] def PStabilizedTower.β (S : PStabilizedTower R M) : R :=
  S.ap - (S.α : R)

/-- Vieta's product relation `α * β = bp` in a `PStabilizedTower` (`def:p-stabilized-system`). -/
theorem PStabilizedTower.mul_β (S : PStabilizedTower R M) : (S.α : R) * S.β = S.bp := by
  rw [PStabilizedTower.β]
  linear_combination -S.isRoot

/-- The $p$-stabilized class sequence `z̃ : ∀ n : ℕ, M n` attached to `S : PStabilizedTower R M`
(`def:p-stabilized-system`). -/
@[expose] def PStabilizedTower.stabilized (S : PStabilizedTower R M) (n : ℕ) : M n :=
  pStabilizedClass S.ap S.α S.cor S.lift S.z n

/-- **Two-step Hecke recurrence implies one-step vertical norm compatibility**
(`thm:p-stabilized-norm-compat`): `S.cor n (S.stabilized (n + 1)) = S.stabilized n` for all `n`. -/
@[simp]
theorem pStabilized_cor_eq (S : PStabilizedTower R M) (n : ℕ) :
    S.cor n (S.stabilized (n + 1)) = S.stabilized n := by
  cases n with
  | zero =>
    exact pStabilized_cor_zero_eq S.ap S.α S.cor S.lift (S.cor_lift 0) S.z
  | succ k =>
    have hsub :=
      pStabilized_cor_sub_eq S.ap S.bp S.α S.cor S.lift S.z k
        (S.cor_lift (k + 1) (S.z (k + 1))) (S.hecke_rec k)
    rw [S.isRoot, mul_zero, zero_smul, neg_zero] at hsub
    exact sub_eq_zero.mp hsub

/-- When `cor 0 (z 1) = ap • z 0`, the bottom $p$-stabilized class equals `z 0` on the nose
(`thm:p-stabilized-norm-compat`). -/
theorem pStabilized_zero_eq_of_cor_eq_smul (S : PStabilizedTower R M)
    (h0 : S.cor 0 (S.z 1) = S.ap • S.z 0) :
    S.stabilized 0 = S.z 0 := by
  have hα : (↑S.α⁻¹ : R) * (S.α : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [PStabilizedTower.stabilized, pStabilizedClass_zero, h0, ← sub_smul]
  have hsub : S.ap - (S.ap - (S.α : R)) = (S.α : R) := by ring
  rw [hsub, smul_smul, hα, one_smul]

/-- When `cor 0 (z 1) = (ap - bp) • z 0`, the bottom $p$-stabilized class carries the classical
Euler multiplier `(1 - β) • z 0` (`thm:p-stabilized-norm-compat`). -/
theorem pStabilized_zero_eq_one_sub_beta_smul (S : PStabilizedTower R M)
    (h0 : S.cor 0 (S.z 1) = (S.ap - S.bp) • S.z 0) :
    S.stabilized 0 = (1 - S.β) • S.z 0 := by
  have hα : (↑S.α⁻¹ : R) * (S.α : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [PStabilizedTower.stabilized, pStabilizedClass_zero, h0, ← sub_smul, smul_smul]
  congr 1
  rw [← S.mul_β, PStabilizedTower.β]
  linear_combination (1 - (S.ap - (S.α : R))) * hα

end StabilizedProps

/-! #### Sharpness of the Hecke Characteristic Root Condition -/

/-- Canonical scalar two-step Hecke sequence on `R` starting at `1, a_p`
(`thm:p-stabilized-sharpness`). -/
@[expose] def scalarHeckeSeq {R : Type*} [CommRing R] (a_p b_p : R) : ℕ → R
  | 0 => 1
  | 1 => a_p
  | n + 2 => a_p * scalarHeckeSeq a_p b_p (n + 1) - b_p * scalarHeckeSeq a_p b_p n

/-- `scalarHeckeSeq` satisfies the two-step Hecke recurrence for all `n : ℕ`
(`thm:p-stabilized-sharpness`). -/
theorem scalarHeckeSeq_rec {R : Type*} [CommRing R] (a_p b_p : R) (n : ℕ) :
    scalarHeckeSeq a_p b_p (n + 2) =
      a_p • scalarHeckeSeq a_p b_p (n + 1) - b_p • scalarHeckeSeq a_p b_p n :=
  rfl

/-- **Exact sharpness equivalence for $p$-stabilization** (`thm:p-stabilized-sharpness`):
on `M n = R` with `cor = id`, `lift = id`, and `z = scalarHeckeSeq a_p b_p` (`z_0 = 1`),
`cor_1(z̃_2) = z̃_1` holds iff `α^2 - a_p α + b_p = 0`. -/
theorem pStabilized_scalar_cor_one_eq_iff {R : Type*} [CommRing R] (a_p b_p : R) (α : Rˣ) :
    pStabilizedClass a_p α (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (scalarHeckeSeq a_p b_p) 2 =
      pStabilizedClass a_p α (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (scalarHeckeSeq a_p b_p) 1 ↔
      (α : R) ^ 2 - a_p * (α : R) + b_p = 0 := by
  have hdiff :=
    pStabilized_cor_sub_eq (M := fun _ ↦ R) a_p b_p α
      (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id) (scalarHeckeSeq a_p b_p) 0
      rfl (scalarHeckeSeq_rec a_p b_p 0)
  simp only [LinearMap.id_apply, zero_add, scalarHeckeSeq, smul_eq_mul, mul_one] at hdiff
  rw [← sub_eq_zero, hdiff, neg_eq_zero]
  constructor
  · intro h
    have hmul := congrArg ((α : R) ^ 2 * ·) h
    simp only [mul_zero] at hmul
    have hα : (α : R) * (↑α⁻¹ : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hunit : (α : R) ^ 2 * (↑α⁻¹ : R) ^ 2 = 1 := by
      rw [← mul_pow, hα, one_pow]
    rwa [← mul_assoc, hunit, one_mul] at hmul
  · intro h
    rw [h, mul_zero]

/-- **Sharpness counterexample theorem** (`thm:p-stabilized-sharpness`): if `α ∈ Rˣ` is not a root
of `X^2 - a_p X + b_p = 0`, then `pStabilizedClass` fails vertical norm compatibility `z̃_2 ≠ z̃_1`
on the free rank-one Hecke sequence with `z_0 = 1`. -/
theorem pStabilized_cor_ne_of_not_root {R : Type*} [CommRing R] {a_p b_p : R} {α : Rˣ}
    (hnot : (α : R) ^ 2 - a_p * (α : R) + b_p ≠ 0) :
    pStabilizedClass a_p α (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (scalarHeckeSeq a_p b_p) 2 ≠
      pStabilizedClass a_p α (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (scalarHeckeSeq a_p b_p) 1 :=
  mt (pStabilized_scalar_cor_one_eq_iff a_p b_p α).mp hnot

/-- Explicit numerical counterexample over `ℤ` (`a_p = 3`, `b_p = 2`, non-root unit `α = -1`, where
`(-1)^2 - 3(-1) + 2 = 6 ≠ 0`): `z̃_2 ≠ z̃_1` (`thm:p-stabilized-sharpness`). -/
theorem pStabilized_counterexample_int :
    pStabilizedClass (3 : ℤ) (-1 : ℤˣ) (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (scalarHeckeSeq (3 : ℤ) (2 : ℤ)) 2 ≠
      pStabilizedClass (3 : ℤ) (-1 : ℤˣ) (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (scalarHeckeSeq (3 : ℤ) (2 : ℤ)) 1 := by
  apply pStabilized_cor_ne_of_not_root
  norm_num

/-! #### Bridge to `TauCeti.Iwasawa.levelLimit` and Cyclotomic $\mathbb{Z}_p^\times$ Projection -/

/-- One-step norm compatibility along `levelTransition p O n.le_succ` implies full multi-step
membership in `TauCeti.Iwasawa.levelLimit p O` (`thm:cyclotomic-level-limit-bridge`). -/
theorem mem_levelLimit_of_succ {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    {x : ∀ n : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))}
    (hstep : ∀ n : ℕ, TauCeti.Iwasawa.levelTransition p O n.le_succ (x (n + 1)) = x n) :
    x ∈ TauCeti.Iwasawa.levelLimit p O := by
  rw [TauCeti.Iwasawa.mem_levelLimit]
  intro m n hmn
  induction hmn with
  | refl =>
    simp
  | @step b hmb ih =>
    rw [← TauCeti.Iwasawa.levelTransition_comp_levelTransition p O hmb b.le_succ,
      AlgHom.comp_apply, hstep b, ih]

/-- Every `PStabilizedTower` on `O[ℤ/pⁿℤ]` with corestriction given by `levelTransition` packages
its stabilized family into `TauCeti.Iwasawa.levelLimit p O`
(`thm:cyclotomic-level-limit-bridge`). -/
@[expose]
noncomputable def PStabilizedTower.toLevelLimit {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    (S : PStabilizedTower O (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap) :
    TauCeti.Iwasawa.levelLimit p O :=
  ⟨S.stabilized, mem_levelLimit_of_succ fun n ↦ by
    have h := pStabilized_cor_eq S n
    rwa [hcor n, AlgHom.toLinearMap_apply] at h⟩

/-- Component evaluation of `PStabilizedTower.toLevelLimit`
(`thm:cyclotomic-level-limit-bridge`). -/
@[simp]
theorem PStabilizedTower.coe_toLevelLimit {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    (S : PStabilizedTower O (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))))
    (hcor : ∀ n : ℕ,
      S.cor n = (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap)
    (n : ℕ) :
    (S.toLevelLimit hcor : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) n =
      S.stabilized n :=
  rfl

/-- Logarithmic projection `ℤ_[p]ˣ →* Multiplicative (ℤ/pⁿℤ)` onto the `n`-th `ℤ_p`-layer
(`thm:cyclotomic-level-limit-bridge`). -/
@[expose] noncomputable def padicUnitsGammaProj (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ_[p]ˣ →* Multiplicative (ZMod (p ^ n)) :=
  ((TauCeti.FiniteQuotientTower.padicTower p).q n).toMonoidHom.comp
    ((MonoidHom.snd (ZMod (p ^ TauCeti.padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
      (TauCeti.padicIntUnitsEquivZModUnitsProd p).toMonoidHom)

/-- The kernel of `PadicInt.unitsToZModPow (padicUnitsDepth p + n)` lies inside the kernel of
`padicUnitsGammaProj p n` (`thm:cyclotomic-level-limit-bridge`). -/
theorem ker_unitsToZModPow_le_ker_padicUnitsGammaProj (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (PadicInt.unitsToZModPow (p := p) (TauCeti.padicUnitsDepth p + n)).toMonoidHom.ker ≤
      (padicUnitsGammaProj p n).ker := by
  intro u hu_ker
  set d := TauCeti.padicUnitsDepth p
  have hu : u ∈ TauCeti.unitsPrincipal p (d + n) :=
    TauCeti.unitsToZModPow_eq_one_iff.mp (MonoidHom.mem_ker.mp hu_ker)
  have hd : u ∈ TauCeti.unitsPrincipal p d :=
    TauCeti.unitsPrincipal_antitone p (Nat.le_add_right d n) hu
  have hu_mod : PadicInt.unitsToZModPow d u = 1 :=
    TauCeti.unitsToZModPow_eq_one_iff.mpr hd
  rw [MonoidHom.mem_ker, padicUnitsGammaProj, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change (TauCeti.FiniteQuotientTower.padicTower p).q n
      (TauCeti.padicIntUnitsEquivZModUnitsProd p u).2 = 1
  rw [← TauCeti.FiniteQuotientTower.mem_ker,
    TauCeti.FiniteQuotientTower.mem_ker_padicTower,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def,
    TauCeti.coe_padicIntUnitsEquivZModUnitsProd_apply_snd, hu_mod, map_one, inv_one, one_mul]
  have hnorm_sub : ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ = ‖(u : ℤ_[p]) - 1‖ := by
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
  have hu_norm : ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(d + n : ℤ)) := by
    rw [hnorm_sub]
    exact TauCeti.mem_unitsPrincipal_iff_norm.mp hu
  have hd_norm : ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(d : ℤ)) := by
    rw [hnorm_sub]
    exact TauCeti.mem_unitsPrincipal_iff_norm.mp hd
  have hlog : ‖NormedSpace.log ((u : ℤ_[p]) : ℚ_[p])‖ = ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ :=
    Padic.norm_log TauCeti.one_lt_sub_one_mul_padicUnitsDepth hd_norm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hqd_pos : (0 : ℝ) < (p : ℝ) ^ (-(d : ℤ)) := zpow_pos hp_pos _
  rw [norm_div, hlog, Padic.norm_p_pow, div_le_iff₀ hqd_pos, ← zpow_add₀ hp_pos.ne']
  have hexp : -(n : ℤ) + -(d : ℤ) = -(d + n : ℤ) := by omega
  rwa [hexp]

/-- Canonical logarithmic group homomorphism `(ℤ/p^{d+n}ℤ)ˣ →* Multiplicative (ℤ/pⁿℤ)`
(`d = TauCeti.padicUnitsDepth p`) (`thm:cyclotomic-level-limit-bridge`). -/
@[expose] noncomputable def cyclotomicGammaUnitsHom (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (ZMod (p ^ (TauCeti.padicUnitsDepth p + n)))ˣ →* Multiplicative (ZMod (p ^ n)) :=
  (QuotientGroup.lift
      (PadicInt.unitsToZModPow (p := p) (TauCeti.padicUnitsDepth p + n)).toMonoidHom.ker
      (padicUnitsGammaProj p n)
      (ker_unitsToZModPow_le_ker_padicUnitsGammaProj p n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective
      (PadicInt.unitsToZModPow (p := p) (TauCeti.padicUnitsDepth p + n)).toMonoidHom
      (PadicInt.unitsToZModPow_surjective (TauCeti.padicUnitsDepth p + n))).symm.toMonoidHom

/-- Evaluation of `cyclotomicGammaUnitsHom` on the reduction of `u : ℤ_[p]ˣ`
(`thm:cyclotomic-level-limit-bridge`). -/
@[simp]
theorem cyclotomicGammaUnitsHom_unitsToZModPow (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℤ_[p]ˣ) :
    cyclotomicGammaUnitsHom p n
        (PadicInt.unitsToZModPow (TauCeti.padicUnitsDepth p + n) u) =
      (TauCeti.FiniteQuotientTower.padicTower p).q n
        (TauCeti.padicIntUnitsEquivZModUnitsProd p u).2 := by
  rw [cyclotomicGammaUnitsHom, MonoidHom.comp_apply]
  have hsymm :
      (QuotientGroup.quotientKerEquivOfSurjective
          (PadicInt.unitsToZModPow (p := p) (TauCeti.padicUnitsDepth p + n)).toMonoidHom
          (PadicInt.unitsToZModPow_surjective (TauCeti.padicUnitsDepth p + n))).symm
        (PadicInt.unitsToZModPow (TauCeti.padicUnitsDepth p + n) u) =
        QuotientGroup.mk u := by
    apply (QuotientGroup.quotientKerEquivOfSurjective
      (PadicInt.unitsToZModPow (p := p) (TauCeti.padicUnitsDepth p + n)).toMonoidHom
      (PadicInt.unitsToZModPow_surjective (TauCeti.padicUnitsDepth p + n))).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [MulEquiv.coe_toMonoidHom, hsymm, QuotientGroup.lift_mk]
  rfl

/-- `cyclotomicGammaUnitsHom` sends `padicUnitsGenerator p` to `Multiplicative.ofAdd 1`
(`thm:cyclotomic-level-limit-bridge`). -/
theorem cyclotomicGammaUnitsHom_padicUnitsGenerator (p : ℕ) [Fact p.Prime] (n : ℕ) :
    cyclotomicGammaUnitsHom p n
        (PadicInt.unitsToZModPow (TauCeti.padicUnitsDepth p + n)
          (TauCeti.padicUnitsGenerator p)) =
      Multiplicative.ofAdd (1 : ZMod (p ^ n)) := by
  rw [cyclotomicGammaUnitsHom_unitsToZModPow,
    TauCeti.padicIntUnitsEquivZModUnitsProd_padicUnitsGenerator,
    TauCeti.FiniteQuotientTower.padicTower_q_ofAdd, map_one]

/-- Compatibility of `cyclotomicGammaUnitsHom` with `corUnitsHom` and `padicTower`
(`thm:cyclotomic-level-limit-bridge`). -/
theorem padicTower_t_cyclotomicGammaUnitsHom (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    (x : (ZMod (p ^ (TauCeti.padicUnitsDepth p + n)))ˣ) :
    (TauCeti.FiniteQuotientTower.padicTower p).t h (cyclotomicGammaUnitsHom p n x) =
      cyclotomicGammaUnitsHom p m
        (corUnitsHom (pow_dvd_pow p (Nat.add_le_add_left h (TauCeti.padicUnitsDepth p))) x) := by
  obtain ⟨u, rfl⟩ :=
    PadicInt.unitsToZModPow_surjective (p := p) (TauCeti.padicUnitsDepth p + n) x
  have hred :=
    (TauCeti.FiniteQuotientTower.unitTower p).t_q
      (Nat.add_le_add_left h (TauCeti.padicUnitsDepth p)) u
  simp only [TauCeti.FiniteQuotientTower.unitTower_t,
    TauCeti.FiniteQuotientTower.unitTower_q] at hred
  change (TauCeti.FiniteQuotientTower.padicTower p).t h _ =
    cyclotomicGammaUnitsHom p m
      (ZMod.unitsMap (pow_dvd_pow p (Nat.add_le_add_left h (TauCeti.padicUnitsDepth p))) _)
  rw [cyclotomicGammaUnitsHom_unitsToZModPow, hred, cyclotomicGammaUnitsHom_unitsToZModPow]
  exact (TauCeti.FiniteQuotientTower.padicTower p).t_q h
    (TauCeti.padicIntUnitsEquivZModUnitsProd p u).2

/-- Group-ring $O$-algebra projection from `ModulusTower O (p ^ (padicUnitsDepth p + n))` to
`O[ℤ/pⁿℤ]` (`thm:cyclotomic-level-limit-bridge`). -/
@[expose]
noncomputable def cyclotomicGammaAlgHom (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] (n : ℕ) :
    ModulusTower O (p ^ (TauCeti.padicUnitsDepth p + n)) →ₐ[O]
      MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  MonoidAlgebra.mapDomainAlgHom O O (cyclotomicGammaUnitsHom p n)

/-- `cyclotomicGammaAlgHom` intertwines `corGroupRingHom` with `TauCeti.Iwasawa.levelTransition`
(`thm:cyclotomic-level-limit-bridge`). -/
theorem levelTransition_cyclotomicGammaAlgHom (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O]
    {m n : ℕ} (h : m ≤ n) (z : ModulusTower O (p ^ (TauCeti.padicUnitsDepth p + n))) :
    TauCeti.Iwasawa.levelTransition p O h (cyclotomicGammaAlgHom p O n z) =
      cyclotomicGammaAlgHom p O m
        (corGroupRingHom O
          (pow_dvd_pow p (Nat.add_le_add_left h (TauCeti.padicUnitsDepth p))) z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single u c =>
    simp only [cyclotomicGammaAlgHom, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, TauCeti.Iwasawa.levelTransition_single,
      corGroupRingHom_single, padicTower_t_cyclotomicGammaUnitsHom]

/-- Maps any `corGroupRingHom`-compatible sequence along `ℤ_pˣ` congruence levels into
`TauCeti.Iwasawa.levelLimit p O` (`thm:cyclotomic-level-limit-bridge`). -/
@[expose]
noncomputable def cyclotomicTowerToLevelLimit (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O]
    (z : ∀ n : ℕ, ModulusTower O (p ^ (TauCeti.padicUnitsDepth p + n)))
    (hcompat : ∀ n : ℕ,
      corGroupRingHom O
        (pow_dvd_pow p (Nat.add_le_add_left n.le_succ (TauCeti.padicUnitsDepth p)))
        (z (n + 1)) = z n) :
    TauCeti.Iwasawa.levelLimit p O :=
  ⟨fun n ↦ cyclotomicGammaAlgHom p O n (z n),
    mem_levelLimit_of_succ fun n ↦ by rw [levelTransition_cyclotomicGammaAlgHom, hcompat n]⟩

end PStabilization

/-! ### 4. Concrete Unconditional Realizations on `Eigenform N k` and `levelLimit p ℤ_[p]` -/

section ConcreteProducers

/-- Ramification-split geometric Frobenius unit in `(ℤ/mℤ)ˣ` for `m ≠ 0` and prime `p`
(`thm:eigenform-stickelberger-system`). -/
@[expose]
noncomputable def splitGeomFrobUnit {m : ℕ} (hm : m ≠ 0) {p : ℕ} (hp : p.Prime) : (ZMod m)ˣ :=
  (ZMod.unitsEquivPi hm).symm fun q ↦
    if hqp : q.1 = p then 1
    else
      geomFrobUnit (q.1 ^ m.factorization q.1) p
        (((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors q.2)).mpr
          (Ne.symm hqp)).pow_right (m.factorization q.1))

private lemma unitsMap_prime_pow_splitGeomFrobUnit {m : ℕ} (hm : m ≠ 0) {p : ℕ} (hp : p.Prime)
    {q r : ℕ} (hq : q.Prime) (hr : r ≠ 0) (hqrm : q ^ r ∣ m) :
    ZMod.unitsMap hqrm (splitGeomFrobUnit hm hp) =
      if hqp : q = p then 1
      else
        geomFrobUnit (q ^ r) p
          (((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)).pow_right r) := by
  have hqdvd : q ∣ m := dvd_trans (dvd_pow_self q hr) hqrm
  have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hm⟩
  have hdiv : q ^ r ∣ q ^ m.factorization q :=
    pow_dvd_pow q ((hq.pow_dvd_iff_le_factorization hm).mp hqrm)
  have hcomp :
      ZMod.unitsMap hqrm (splitGeomFrobUnit hm hp) =
        ZMod.unitsMap hdiv (ZMod.unitsMap (Nat.ordProj_dvd m q) (splitGeomFrobUnit hm hp)) := by
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
  rw [hcomp]
  have heval :=
    ZMod.unitsMap_unitsEquivPi_symm hm
      (fun q' ↦
        if hqp : q'.1 = p then 1
        else
          geomFrobUnit (q'.1 ^ m.factorization q'.1) p
            (((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors q'.2)).mpr
              (Ne.symm hqp)).pow_right (m.factorization q'.1)))
      ⟨q, hqm⟩
  change ZMod.unitsMap hdiv (ZMod.unitsMap (Nat.ordProj_dvd m q) (splitGeomFrobUnit hm hp)) = _
  rw [splitGeomFrobUnit, heval]
  split_ifs with hqp
  · simp
  · exact corUnitsHom_geomFrobUnit hdiv p _

/-- Reducing `splitGeomFrobUnit` from `m * ℓ` to `m` at any prime `p` (`ℓ` prime) leaves
`splitGeomFrobUnit` invariant (`thm:eigenform-stickelberger-system`). -/
theorem corUnitsHom_splitGeomFrobUnit_of_ne {m ℓ p : ℕ} (hm : m ≠ 0) (hℓ : ℓ.Prime)
    (hp : p.Prime) :
    corUnitsHom (dvd_mul_right m ℓ) (splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hp) =
      splitGeomFrobUnit hm hp := by
  refine ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd fun q r hq hr hqrm ↦ ?_
  have hqrmℓ : q ^ r ∣ m * ℓ := dvd_trans hqrm (dvd_mul_right m ℓ)
  have hcomp :
      ZMod.unitsMap hqrm
          (corUnitsHom (dvd_mul_right m ℓ)
            (splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hp)) =
        ZMod.unitsMap hqrmℓ (splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hp) := by
    rw [corUnitsHom, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
  rw [hcomp,
    unitsMap_prime_pow_splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hp hq hr hqrmℓ,
    unitsMap_prime_pow_splitGeomFrobUnit hm hp hq hr hqrm]

/-- Reducing `splitGeomFrobUnit` at `p = ℓ` from `m * ℓ` to `m` yields `geomFrobUnit m ℓ hcop`
(`thm:eigenform-stickelberger-system`). -/
theorem corUnitsHom_splitGeomFrobUnit_self {m ℓ : ℕ} (hm : m ≠ 0) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ m) :
    corUnitsHom (dvd_mul_right m ℓ) (splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hℓ) =
      geomFrobUnit m ℓ hcop := by
  refine ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd fun q r hq hr hqrm ↦ ?_
  have hqrmℓ : q ^ r ∣ m * ℓ := dvd_trans hqrm (dvd_mul_right m ℓ)
  have hcomp :
      ZMod.unitsMap hqrm
          (corUnitsHom (dvd_mul_right m ℓ)
            (splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hℓ)) =
        ZMod.unitsMap hqrmℓ (splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hℓ) := by
    rw [corUnitsHom, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
  have hqdvd : q ∣ m := dvd_trans (dvd_pow_self q hr) hqrm
  have hqℓ : q ≠ ℓ := by
    rintro rfl
    have hg : q ∣ Nat.gcd q m := Nat.dvd_gcd (dvd_refl q) hqdvd
    rw [hcop.gcd_eq_one] at hg
    exact hℓ.ne_one (Nat.eq_one_of_dvd_one hg)
  rw [hcomp,
    unitsMap_prime_pow_splitGeomFrobUnit (mul_ne_zero hm hℓ.ne_zero) hℓ hq hr hqrmℓ]
  split_ifs with h_eq
  · exact absurd h_eq hqℓ
  · exact (corUnitsHom_geomFrobUnit hqrm ℓ hcop).symm

/-- Universal group-ring Stickelberger Euler-factor product in `ModulusTower R m`
(`thm:eigenform-stickelberger-system`). -/
@[expose] noncomputable def horizontalStickelbergerClass (R : Type*) [CommRing R] (a b : ℕ → R)
    (badLevel m : ℕ) : ModulusTower R m :=
  ∏ p ∈ (m.primeFactors.filter fun p ↦ Nat.Coprime p badLevel).attach,
    (1 - a p.1 • MonoidAlgebra.single
          (splitGeomFrobUnit
            (Nat.mem_primeFactors.mp (Finset.mem_of_mem_filter _ p.2)).2.2
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter _ p.2))) 1 +
      b p.1 • MonoidAlgebra.single
          (splitGeomFrobUnit
            (Nat.mem_primeFactors.mp (Finset.mem_of_mem_filter _ p.2)).2.2
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter _ p.2))) 1 ^ 2)

/-- At `m = 1`, `horizontalStickelbergerClass` equals `1` (`thm:eigenform-stickelberger-system`). -/
@[simp]
theorem horizontalStickelbergerClass_one (R : Type*) [CommRing R] (a b : ℕ → R)
    (badLevel : ℕ) :
    horizontalStickelbergerClass R a b badLevel 1 = 1 := by
  refine Finset.prod_eq_one fun p _ ↦ ?_
  have hmem := p.2
  simp at hmem

/-- Horizontal prime norm relation for `horizontalStickelbergerClass`
(`thm:eigenform-stickelberger-system`). -/
theorem corGroupRingHom_horizontalStickelbergerClass_mul_prime (R : Type*) [CommRing R]
    (a b : ℕ → R) (badLevel : ℕ) {m ℓ : ℕ} (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ (m * badLevel)) :
    corGroupRingHom R (dvd_mul_right m ℓ)
        (horizontalStickelbergerClass R a b badLevel (m * ℓ)) =
      eulerFactorElem a b m ℓ (Nat.coprime_mul_iff_right.mp hcop).1 *
        horizontalStickelbergerClass R a b badLevel m := by
  have hcop_m : Nat.Coprime ℓ m := (Nat.coprime_mul_iff_right.mp hcop).1
  have _hcop_b : Nat.Coprime ℓ badLevel := (Nat.coprime_mul_iff_right.mp hcop).2
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hℓ.ne_one ((Nat.coprime_zero_right ℓ).mp hcop_m)
  have hmℓ0 : m * ℓ ≠ 0 := mul_ne_zero hm0 hℓ.ne_zero
  let term (M : ℕ) (hM : M ≠ 0) (p : ℕ) : ModulusTower R M :=
    if hp : p.Prime then
      1 - a p • MonoidAlgebra.single (splitGeomFrobUnit hM hp) 1 +
        b p • MonoidAlgebra.single (splitGeomFrobUnit hM hp) 1 ^ 2
    else 1
  have h_eq_prod : ∀ (M : ℕ) (hM : M ≠ 0),
      horizontalStickelbergerClass R a b badLevel M =
        ∏ p ∈ M.primeFactors.filter (fun p ↦ Nat.Coprime p badLevel), term M hM p := by
    intro M hM
    rw [horizontalStickelbergerClass, ← Finset.prod_attach (f := term M hM)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have _hp : p.1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter _ p.2)
    dsimp only [term]
    split_ifs
    rfl
  have hfilter :
      (m * ℓ).primeFactors.filter (fun p ↦ Nat.Coprime p badLevel) =
        insert ℓ (m.primeFactors.filter fun p ↦ Nat.Coprime p badLevel) := by
    rw [Nat.primeFactors_mul hm0 hℓ.ne_zero, hℓ.primeFactors, Finset.filter_union,
      Finset.filter_singleton]
    split_ifs
    rw [Finset.union_comm, Finset.singleton_union]
  have hnotmem : ℓ ∉ m.primeFactors.filter (fun p ↦ Nat.Coprime p badLevel) := by
    intro hmem
    have hdvd : ℓ ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_filter _ hmem)
    have hg : ℓ ∣ Nat.gcd ℓ m := Nat.dvd_gcd (dvd_refl ℓ) hdvd
    rw [hcop_m.gcd_eq_one] at hg
    exact hℓ.ne_one (Nat.eq_one_of_dvd_one hg)
  rw [h_eq_prod (m * ℓ) hmℓ0, h_eq_prod m hm0, hfilter, Finset.prod_insert hnotmem, map_mul]
  congr 1
  · dsimp only [term]
    split_ifs
    rw [map_add, map_sub, map_one, map_smul, map_smul, map_pow, corGroupRingHom_single,
      corUnitsHom_splitGeomFrobUnit_self hm0 hℓ hcop_m, eulerFactorElem, geomFrobElem]
  · rw [map_prod]
    refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
    have hp_pf : p ∈ m.primeFactors := Finset.mem_of_mem_filter _ hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    dsimp only [term]
    split_ifs
    rw [map_add, map_sub, map_one, map_smul, map_smul, map_pow, corGroupRingHom_single,
      corUnitsHom_splitGeomFrobUnit_of_ne hm0 hℓ hp]

/-- Universal `HorizontalEulerTower` in `ModulusTower R m`
(`thm:eigenform-stickelberger-system`). -/
@[expose] noncomputable def horizontalStickelbergerTower (R : Type*) [CommRing R] (a b : ℕ → R)
    (badLevel : ℕ) : HorizontalEulerTower R (fun m ↦ ModulusTower R m) where
  badLevel := badLevel
  a := a
  b := b
  cor h := (corGroupRingHom R h).toLinearMap
  cor_refl _ := by
    ext
    simp
  cor_trans _ _ := by
    ext
    simp
  cor_smul _ _ _ := by simp [smul_eq_mul]
  z := horizontalStickelbergerClass R a b badLevel
  norm_prime hℓ hcop := by
    simpa [smul_eq_mul] using
      corGroupRingHom_horizontalStickelbergerClass_mul_prime R a b badLevel hℓ hcop

section EigenformSystem

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Twisted Hecke eigenvalue `a_n(f) * n^{-j}` of `f : HeckeRing.GL2.Eigenform N k`
(`thm:eigenform-stickelberger-system`). -/
@[expose] noncomputable def eigenformHeckeCoeff (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f.eigenvalue ⟨n + 1, Nat.succ_pos n⟩ * ((n + 1 : ℕ) : ℂ) ^ (-j)

/-- Twisted nebentypus scalar `χ_f(n) * n^{k - 1 - 2j}` (`thm:eigenform-stickelberger-system`). -/
@[expose]
noncomputable def eigenformNebentypusCoeff (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) (n : ℕ) : ℂ :=
  (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) n * (n : ℂ) ^ (k - 1 - 2 * j)

/-- Evaluation of `eigenformHeckeCoeff` on `n : ℕ+` (`thm:eigenform-stickelberger-system`). -/
@[simp]
theorem eigenformHeckeCoeff_pnat (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) (n : ℕ+) :
    eigenformHeckeCoeff f j n.val = f.eigenvalue n * (n.val : ℂ) ^ (-j) := by
  obtain ⟨m, hm⟩ := n
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m => rfl

/-- At `n = 1`, `eigenformHeckeCoeff f j 1 = 1` (`thm:eigenform-stickelberger-system`). -/
@[simp]
theorem eigenformHeckeCoeff_one (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) :
    eigenformHeckeCoeff f j 1 = 1 := by
  simpa using eigenformHeckeCoeff_pnat f j 1

/-- Coprime multiplicativity of `eigenformHeckeCoeff`, proved from `Eigenform.eigenvalue_mul`
(`thm:eigenform-stickelberger-system`). -/
theorem eigenformHeckeCoeff_mul (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    eigenformHeckeCoeff f j (m * n) =
      eigenformHeckeCoeff f j m * eigenformHeckeCoeff f j n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [eigenformHeckeCoeff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eigenformHeckeCoeff]
  let mp : ℕ+ := ⟨m, hm⟩
  let np : ℕ+ := ⟨n, hn⟩
  have hcop_pnat : Nat.Coprime mp.val np.val := hmn
  have hcoe : m * n = (mp * np).val := rfl
  rw [hcoe, eigenformHeckeCoeff_pnat f j (mp * np),
    show m = mp.val from rfl, show n = np.val from rfl,
    eigenformHeckeCoeff_pnat f j mp, eigenformHeckeCoeff_pnat f j np,
    f.eigenvalue_mul hcop_pnat, PNat.mul_coe, Nat.cast_mul, mul_zpow]
  ring

/-- Prime-power two-step Hecke recurrence for `eigenformHeckeCoeff`, proved from
`Eigenform.eigenvalue_prime_pow_add_two` (`thm:eigenform-stickelberger-system`). -/
theorem eigenformHeckeCoeff_prime_pow_add_two (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    eigenformHeckeCoeff f j (p ^ (r + 2)) =
      eigenformHeckeCoeff f j p * eigenformHeckeCoeff f j (p ^ (r + 1)) -
        eigenformNebentypusCoeff f j p * eigenformHeckeCoeff f j (p ^ r) := by
  let pp : ℕ+ := ⟨p, hp.pos⟩
  have hp_pnat : (pp : ℕ).Prime := hp
  have hp0 : (pp.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : ∀ t : ℕ, p ^ t = (pp ^ t).val := fun _ ↦ (PNat.pow_coe pp _).symm
  rw [hpow (r + 2), hpow (r + 1), hpow r, show p = pp.val from rfl,
    eigenformHeckeCoeff_pnat f j (pp ^ (r + 2)), eigenformHeckeCoeff_pnat f j pp,
    eigenformHeckeCoeff_pnat f j (pp ^ (r + 1)), eigenformHeckeCoeff_pnat f j (pp ^ r),
    f.eigenvalue_prime_pow_add_two hp_pnat r, eigenformNebentypusCoeff]
  simp only [PNat.pow_coe, Nat.cast_pow]
  have hz1 : ((pp.val : ℂ) ^ (r + 2)) ^ (-j) =
      (pp.val : ℂ) ^ (-j) * ((pp.val : ℂ) ^ (r + 1)) ^ (-j) := by
    rw [pow_succ', mul_zpow]
  have hz2 : ((pp.val : ℂ) ^ (r + 2)) ^ (-j) =
      (pp.val : ℂ) ^ (-2 * j) * ((pp.val : ℂ) ^ r) ^ (-j) := by
    have hsplit : (pp.val : ℂ) ^ (r + 2) = (pp.val : ℂ) ^ 2 * (pp.val : ℂ) ^ r := by ring
    rw [hsplit, mul_zpow, ← zpow_natCast (pp.val : ℂ) 2, ← zpow_mul]
    congr 2
    omega
  have hz3 : (pp.val : ℂ) ^ (k - 1 - 2 * j) =
      (pp.val : ℂ) ^ (k - 1) * (pp.val : ℂ) ^ (-2 * j) := by
    rw [sub_eq_add_neg (k - 1) (2 * j), neg_mul, zpow_add₀ hp0]
  rw [sub_mul, hz1]
  congr 1
  · ring
  · rw [← hz1, hz2, hz3]
    ring

/-- **Eigenform Stickelberger–Fourier horizontal class** in `ModulusTower ℂ m`
(`thm:eigenform-stickelberger-system`). -/
@[expose] noncomputable def eigenformStickelbergerClass (f : HeckeRing.GL2.Eigenform N k) (j : ℤ)
    (m : ℕ) : ModulusTower ℂ m :=
  horizontalStickelbergerClass ℂ (eigenformHeckeCoeff f j) (eigenformNebentypusCoeff f j) N m

/-- Unconditional `HorizontalEulerTower` attached to `f : HeckeRing.GL2.Eigenform N k` and `j : ℤ`
(`thm:eigenform-stickelberger-system`). -/
@[expose] noncomputable def eigenformHorizontalTower (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) :
    HorizontalEulerTower ℂ (fun m ↦ ModulusTower ℂ m) :=
  horizontalStickelbergerTower ℂ (eigenformHeckeCoeff f j) (eigenformNebentypusCoeff f j) N

/-- At `m = 1`, `eigenformStickelbergerClass f j 1 = 1` (`thm:eigenform-stickelberger-system`). -/
@[simp]
theorem eigenformStickelbergerClass_one (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) :
    eigenformStickelbergerClass f j 1 = 1 :=
  horizontalStickelbergerClass_one ℂ _ _ N

/-- Nonvanishing of `eigenformStickelbergerClass f j 1 ≠ 0`
(`thm:eigenform-stickelberger-system`). -/
theorem eigenformStickelbergerClass_one_ne_zero (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) :
    eigenformStickelbergerClass f j 1 ≠ 0 := by
  rw [eigenformStickelbergerClass_one]
  exact one_ne_zero

/-- **Explicit prime horizontal norm relation for `eigenformStickelbergerClass`**
(`thm:eigenform-stickelberger-system`). -/
theorem corGroupRingHom_eigenformStickelbergerClass_mul_prime (f : HeckeRing.GL2.Eigenform N k)
    (j : ℤ) {m ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ (m * N)) :
    corGroupRingHom ℂ (dvd_mul_right m ℓ) (eigenformStickelbergerClass f j (m * ℓ)) =
      (1 - (f.eigenvalue ⟨ℓ, hℓ.pos⟩ * (ℓ : ℂ) ^ (-j)) •
            geomFrobElem ℂ m ℓ (Nat.coprime_mul_iff_right.mp hcop).1 +
          ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1 - 2 * j)) •
            geomFrobElem ℂ m ℓ (Nat.coprime_mul_iff_right.mp hcop).1 ^ 2) *
        eigenformStickelbergerClass f j m := by
  have h :=
    corGroupRingHom_horizontalStickelbergerClass_mul_prime ℂ
      (eigenformHeckeCoeff f j) (eigenformNebentypusCoeff f j) N hℓ hcop
  have heval : eigenformHeckeCoeff f j ℓ = f.eigenvalue ⟨ℓ, hℓ.pos⟩ * (ℓ : ℂ) ^ (-j) :=
    eigenformHeckeCoeff_pnat f j ⟨ℓ, hℓ.pos⟩
  refine h.trans ?_
  dsimp only [eigenformStickelbergerClass, eulerFactorElem, eigenformNebentypusCoeff]
  exact congrArg (· * horizontalStickelbergerClass ℂ _ _ N m)
    (congrArg (· + _ • geomFrobElem ℂ m ℓ (Nat.coprime_mul_iff_right.mp hcop).1 ^ 2)
      (congrArg (1 - ·)
        (congrArg (· • geomFrobElem ℂ m ℓ (Nat.coprime_mul_iff_right.mp hcop).1) heval)))

/-- Squarefree multi-prime horizontal norm relation for `eigenformStickelbergerClass`
(`thm:eigenform-stickelberger-system`). -/
theorem corGroupRingHom_eigenformStickelbergerClass_mul_squarefree
    (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) {m r : ℕ} (hr : Squarefree r)
    (hcop : Nat.Coprime r (m * N)) :
    corGroupRingHom ℂ (dvd_mul_right m r) (eigenformStickelbergerClass f j (m * r)) =
      eulerFactorProd (eigenformHeckeCoeff f j) (eigenformNebentypusCoeff f j) m r
        (Nat.coprime_mul_iff_right.mp hcop).1 *
        eigenformStickelbergerClass f j m := by
  simpa [eigenformHorizontalTower, eigenformStickelbergerClass, horizontalStickelbergerTower,
    smul_eq_mul] using
    horizontalNorm_squarefree_cor (eigenformHorizontalTower f j) m r hr hcop

/-- `PStabilizedTower` built from the prime-power Hecke eigenvalues of `f`
(`thm:eigenform-stickelberger-system`). -/
@[expose]
noncomputable def eigenformPrimePowerTower (f : HeckeRing.GL2.Eigenform N k) (j : ℤ) {p : ℕ}
    (hp : p.Prime) (α : ℂˣ)
    (hroot : (α : ℂ) ^ 2 - eigenformHeckeCoeff f j p * (α : ℂ) +
      eigenformNebentypusCoeff f j p = 0) :
    PStabilizedTower ℂ (fun _ ↦ ℂ) where
  ap := eigenformHeckeCoeff f j p
  bp := eigenformNebentypusCoeff f j p
  α := α
  isRoot := hroot
  cor _ := LinearMap.id
  lift _ := LinearMap.id
  cor_lift _ _ := rfl
  z n := eigenformHeckeCoeff f j (p ^ n)
  hecke_rec n := by
    simpa [smul_eq_mul] using eigenformHeckeCoeff_prime_pow_add_two f j hp n

/-- Every stabilized level of `eigenformPrimePowerTower` equals `1`
(`thm:eigenform-stickelberger-system`). -/
theorem eigenformPrimePowerTower_stabilized_eq_one (f : HeckeRing.GL2.Eigenform N k) (j : ℤ)
    {p : ℕ} (hp : p.Prime) (α : ℂˣ)
    (hroot : (α : ℂ) ^ 2 - eigenformHeckeCoeff f j p * (α : ℂ) +
      eigenformNebentypusCoeff f j p = 0)
    (n : ℕ) :
    (eigenformPrimePowerTower f j hp α hroot).stabilized n = 1 := by
  induction n with
  | zero =>
    have h0 :
        (eigenformPrimePowerTower f j hp α hroot).cor 0
          ((eigenformPrimePowerTower f j hp α hroot).z 1) =
        (eigenformPrimePowerTower f j hp α hroot).ap •
          (eigenformPrimePowerTower f j hp α hroot).z 0 := by
      simp [eigenformPrimePowerTower]
    rw [pStabilized_zero_eq_of_cor_eq_smul _ h0]
    simp [eigenformPrimePowerTower]
  | succ m ih =>
    have hstep := pStabilized_cor_eq (eigenformPrimePowerTower f j hp α hroot) m
    change (eigenformPrimePowerTower f j hp α hroot).stabilized (m + 1) =
      (eigenformPrimePowerTower f j hp α hroot).stabilized m at hstep
    exact hstep.trans ih

end EigenformSystem

/-! #### Concrete Eigenform Instantiations 1A & 1B: Ramanujan's $\Delta$ at $j = 0$ and $j = 6$ -/

/-- Untwisted (`j = 0`) horizontal Euler system for Ramanujan's discriminant
`TauCeti.discriminantEigenform` (`cor:discriminant-euler-systems`). -/
@[expose] noncomputable def discriminantHorizontalTower :
    HorizontalEulerTower ℂ (fun m ↦ ModulusTower ℂ m) :=
  eigenformHorizontalTower TauCeti.discriminantEigenform 0

/-- Central critical twist (`j = 6`) horizontal Euler system for `TauCeti.discriminantEigenform`
(`cor:discriminant-euler-systems`). -/
@[expose] noncomputable def discriminantCentralHorizontalTower :
    HorizontalEulerTower ℂ (fun m ↦ ModulusTower ℂ m) :=
  eigenformHorizontalTower TauCeti.discriminantEigenform 6

/-- Nonvanishing of `discriminantHorizontalTower.z 1` (`cor:discriminant-euler-systems`). -/
theorem discriminantHorizontalTower_z_one_ne_zero :
    discriminantHorizontalTower.z 1 ≠ 0 :=
  eigenformStickelbergerClass_one_ne_zero TauCeti.discriminantEigenform 0

/-- Nonvanishing of `discriminantCentralHorizontalTower.z 1` (`cor:discriminant-euler-systems`). -/
theorem discriminantCentralHorizontalTower_z_one_ne_zero :
    discriminantCentralHorizontalTower.z 1 ≠ 0 :=
  eigenformStickelbergerClass_one_ne_zero TauCeti.discriminantEigenform 6

private lemma discriminantEigenform_eigenvalue_two (hpos : 0 < 2) :
    TauCeti.discriminantEigenform.eigenvalue ⟨2, hpos⟩ = (-24 : ℂ) :=
  (TauCeti.discriminantEigenform_eigenvalue_eq_qExpansion_coeff ⟨2, hpos⟩).trans
    TauCeti.ModularForm.discriminant_qExpansion_coeff_two

private lemma discriminant_eigenformHeckeCoeff_two (j : ℤ) :
    eigenformHeckeCoeff TauCeti.discriminantEigenform j 2 =
      (-24 : ℂ) * ((2 : ℕ) : ℂ) ^ (-j) :=
  congrArg (· * ((2 : ℕ) : ℂ) ^ (-j))
    (discriminantEigenform_eigenvalue_two (Nat.succ_pos 1))

/-- Explicit prime-`2` horizontal norm relation for `discriminantHorizontalTower` using
`τ(2) = -24` and `2^{11} = 2048` (`cor:discriminant-euler-systems`). -/
theorem corGroupRingHom_discriminant_mul_two {m : ℕ} (hcop : Nat.Coprime 2 m) :
    corGroupRingHom ℂ (dvd_mul_right m 2)
        (eigenformStickelbergerClass TauCeti.discriminantEigenform 0 (m * 2)) =
      (1 + (24 : ℂ) • geomFrobElem ℂ m 2 hcop +
          (2048 : ℂ) • geomFrobElem ℂ m 2 hcop ^ 2) *
        eigenformStickelbergerClass TauCeti.discriminantEigenform 0 m := by
  have hcop1 : Nat.Coprime 2 (m * 1) := by simpa using hcop
  have h :=
    corGroupRingHom_horizontalStickelbergerClass_mul_prime ℂ
      (eigenformHeckeCoeff TauCeti.discriminantEigenform 0)
      (eigenformNebentypusCoeff TauCeti.discriminantEigenform 0) 1 Nat.prime_two hcop1
  have hchi2 :
      eigenformNebentypusCoeff TauCeti.discriminantEigenform 0 2 = (2048 : ℂ) := by
    rw [eigenformNebentypusCoeff, Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one]
    norm_num
  have ha2 : eigenformHeckeCoeff TauCeti.discriminantEigenform 0 2 = (-24 : ℂ) := by
    rw [discriminant_eigenformHeckeCoeff_two 0]
    norm_num
  rw [eigenformStickelbergerClass, eigenformStickelbergerClass, h, eulerFactorElem, ha2, hchi2,
    neg_smul, sub_neg_eq_add]

/-- `discriminantHorizontalTower` and `discriminantCentralHorizontalTower` have distinct Euler
coefficients at `ℓ = 2` (`-24 ≠ -3/8`) (`cor:discriminant-euler-systems`). -/
theorem discriminantCentral_a_two_ne_untwisted :
    discriminantCentralHorizontalTower.a 2 ≠ discriminantHorizontalTower.a 2 := by
  change eigenformHeckeCoeff TauCeti.discriminantEigenform 6 2 ≠
    eigenformHeckeCoeff TauCeti.discriminantEigenform 0 2
  rw [discriminant_eigenformHeckeCoeff_two 6, discriminant_eigenformHeckeCoeff_two 0]
  norm_num

/-! #### Producer 2: Concrete $\mathbb{Z}_p$ Group-Ring $p$-Stabilized Tower in `levelLimit` -/

/-- Canonical $O$-linear section `O[ℤ/pⁿℤ] →ₗ[O] O[ℤ/p^{n+1}ℤ]` of `levelTransition`
(`thm:padic-p-stabilized-producer`). -/
@[expose] noncomputable def padicLevelLift (p : ℕ) (O : Type*) [CommRing O] (n : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) →ₗ[O]
      MonoidAlgebra O (Multiplicative (ZMod (p ^ (n + 1)))) :=
  MonoidAlgebra.mapDomainLinearMap O O fun g ↦
    Multiplicative.ofAdd ((ZMod.val (Multiplicative.toAdd g) : ℕ) : ZMod (p ^ (n + 1)))

/-- `padicLevelLift` is a right inverse to `TauCeti.Iwasawa.levelTransition p O n.le_succ`
(`thm:padic-p-stabilized-producer`). -/
@[simp]
theorem levelTransition_padicLevelLift (p : ℕ) [hp : Fact p.Prime] (O : Type*) [CommRing O]
    (n : ℕ) (x : MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) :
    TauCeti.Iwasawa.levelTransition p O n.le_succ (padicLevelLift p O n x) = x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g c =>
    rw [padicLevelLift, MonoidAlgebra.mapDomainLinearMap_single,
      TauCeti.Iwasawa.levelTransition_single]
    congr 1
    apply Multiplicative.toAdd.injective
    rw [TauCeti.FiniteQuotientTower.padicTower_t_apply, toAdd_ofAdd,
      ZMod.cast_natCast (pow_dvd_pow p n.le_succ), ZMod.natCast_zmod_val]

/-- Reconstructs an unstabilized two-step Hecke sequence in `O[ℤ/pⁿℤ]` from `x ∈ levelLimit p O`
(`thm:padic-p-stabilized-producer`). -/
@[expose] noncomputable def padicUnstabilizedSeq (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    (α : Oˣ) (β : O) (x : TauCeti.Iwasawa.levelLimit p O) :
    ∀ n : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))
  | 0 => (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) 0
  | n + 1 =>
      ((α : O) ^ (n + 1)) •
          (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) (n + 1) +
        β • padicLevelLift p O n (padicUnstabilizedSeq p α β x n)

@[simp]
private lemma padicUnstabilizedSeq_zero (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    (α : Oˣ) (β : O) (x : TauCeti.Iwasawa.levelLimit p O) :
    padicUnstabilizedSeq p α β x 0 =
      (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) 0 :=
  rfl

@[simp]
private lemma padicUnstabilizedSeq_succ (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    (α : Oˣ) (β : O) (x : TauCeti.Iwasawa.levelLimit p O) (n : ℕ) :
    padicUnstabilizedSeq p α β x (n + 1) =
      ((α : O) ^ (n + 1)) •
          (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) (n + 1) +
        β • padicLevelLift p O n (padicUnstabilizedSeq p α β x n) :=
  rfl

/-- Concrete `PStabilizedTower` on `O[ℤ/pⁿℤ]` attached to `x ∈ levelLimit p O`, `α : Oˣ`, `β : O`
(`thm:padic-p-stabilized-producer`). -/
@[expose]
noncomputable def padicOrdinaryStabilizedTower (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    (α : Oˣ) (β : O) (x : TauCeti.Iwasawa.levelLimit p O) :
    PStabilizedTower O (fun n ↦ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) where
  ap := (α : O) + β
  bp := (α : O) * β
  α := α
  isRoot := by ring
  cor n := (TauCeti.Iwasawa.levelTransition p O n.le_succ).toLinearMap
  lift n := padicLevelLift p O n
  cor_lift n y := levelTransition_padicLevelLift p O n y
  z := padicUnstabilizedSeq p α β x
  hecke_rec n := by
    have hx := (TauCeti.Iwasawa.mem_levelLimit.mp x.2) (n + 1).le_succ
    change TauCeti.Iwasawa.levelTransition p O (n + 1).le_succ
        (padicUnstabilizedSeq p α β x ((n + 1) + 1)) = _
    rw [padicUnstabilizedSeq_succ, map_add, map_smul, map_smul, hx,
      levelTransition_padicLevelLift, padicUnstabilizedSeq_succ]
    set x1 := (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) (n + 1)
    set zn := padicLevelLift p O n (padicUnstabilizedSeq p α β x n)
    have hpow : (α : O) ^ (n + 1 + 1) = (α : O) * (α : O) ^ (n + 1) := pow_succ' (α : O) (n + 1)
    rw [hpow, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    abel

/-- `padicOrdinaryStabilizedTower p α β x` stabilizes back to `x` at every level `n : ℕ`
(`thm:padic-p-stabilized-producer`). -/
@[simp]
theorem padicOrdinaryStabilizedTower_stabilized_eq (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    (α : Oˣ) (β : O) (x : TauCeti.Iwasawa.levelLimit p O) (n : ℕ) :
    (padicOrdinaryStabilizedTower p α β x).stabilized n =
      (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) n := by
  have hα : (↑α⁻¹ : O) * (α : O) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hsub : (α : O) + β - (α : O) = β := by ring
  cases n with
  | zero =>
    have hx0 := (TauCeti.Iwasawa.mem_levelLimit.mp x.2) (Nat.zero_le 1)
    rw [PStabilizedTower.stabilized, pStabilizedClass_zero]
    dsimp only [padicOrdinaryStabilizedTower, AlgHom.toLinearMap_apply]
    have h1 :
        padicUnstabilizedSeq p α β x 1 =
          (α : O) • (x : ∀ k : ℕ, MonoidAlgebra O (Multiplicative (ZMod (p ^ k)))) 1 +
            β • padicLevelLift p O 0 (padicUnstabilizedSeq p α β x 0) := by
      simp
    rw [h1, map_add, map_smul, map_smul, hx0, levelTransition_padicLevelLift,
      padicUnstabilizedSeq_zero, hsub, add_sub_cancel_right, smul_smul, hα, one_smul]
  | succ k =>
    rw [PStabilizedTower.stabilized, pStabilizedClass_succ]
    dsimp only [padicOrdinaryStabilizedTower]
    rw [padicUnstabilizedSeq_succ, hsub, add_sub_cancel_right, smul_smul, ← mul_pow,
      hα, one_pow, one_smul]

/-- Canonical topological generator family `n ↦ [1 mod pⁿ]` in `TauCeti.Iwasawa.levelLimit p O`
(`thm:padic-p-stabilized-producer`). -/
@[expose]
noncomputable def padicGeneratorLevelLimit (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] :
    TauCeti.Iwasawa.levelLimit p O :=
  ⟨fun n ↦ MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (p ^ n))) 1,
    mem_levelLimit_of_succ fun n ↦ by
      simpa using TauCeti.Iwasawa.levelTransition_single_ofAdd_natCast p O n.le_succ 1 (1 : O)⟩

/-- Explicit $p$-adic ordinary unit `1 + p ∈ ℤ_[p]ˣ` (`thm:padic-p-stabilized-producer`). -/
@[expose] noncomputable def padicOneAddPUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit

/-- Concrete non-zero `PStabilizedTower` over `ℤ_[p]` for every prime `p` (`α = 1 + p ∈ ℤ_[p]ˣ`,
`β = p`, `a_p = 1 + 2p`, `b_p = p(1 + p)`) (`thm:padic-p-stabilized-producer`). -/
@[expose] noncomputable def padicCanonicalStabilizedTower (p : ℕ) [Fact p.Prime] :
    PStabilizedTower ℤ_[p] (fun n ↦ MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))) :=
  padicOrdinaryStabilizedTower p (padicOneAddPUnit p) (p : ℤ_[p])
    (padicGeneratorLevelLimit p ℤ_[p])

/-- Stabilized element in `TauCeti.Iwasawa.levelLimit p ℤ_[p]` attached to
`padicCanonicalStabilizedTower p` (`thm:padic-p-stabilized-producer`). -/
@[expose] noncomputable def padicCanonicalLevelLimitElem (p : ℕ) [Fact p.Prime] :
    TauCeti.Iwasawa.levelLimit p ℤ_[p] :=
  (padicCanonicalStabilizedTower p).toLevelLimit fun _ ↦ rfl

/-- Explicit binder-free odd-prime `PStabilizedTower` over `ℤ_[3]` (`α = 4 ∈ ℤ_[3]ˣ`, `β = 3`,
`a_3 = 7`, `b_3 = 12`) (`thm:padic-p-stabilized-producer`). -/
@[expose] noncomputable def padicThreeStabilizedTower :
    PStabilizedTower ℤ_[3] (fun n ↦ MonoidAlgebra ℤ_[3] (Multiplicative (ZMod (3 ^ n)))) :=
  padicCanonicalStabilizedTower 3

/-- Every stabilized level of `padicCanonicalStabilizedTower p` is non-zero
(`thm:padic-p-stabilized-producer`). -/
theorem padicCanonicalStabilizedTower_stabilized_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCanonicalStabilizedTower p).stabilized n ≠ 0 := by
  rw [padicCanonicalStabilizedTower, padicOrdinaryStabilizedTower_stabilized_eq]
  change MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (p ^ n))) (1 : ℤ_[p]) ≠ 0
  simp

/-- Unconditional non-vanishing of `padicThreeStabilizedTower` (and `padicCanonicalLevelLimitElem 3`
in `TauCeti.Iwasawa.levelLimit 3 ℤ_[3]`) with zero `Fact` binders
(`thm:padic-p-stabilized-producer`). -/
theorem padicThreeStabilizedTower_bottom_ne_zero :
    padicThreeStabilizedTower.stabilized 0 ≠ 0 ∧
      (padicCanonicalLevelLimitElem 3 :
        ∀ n : ℕ, MonoidAlgebra ℤ_[3] (Multiplicative (ZMod (3 ^ n)))) ≠ 0 := by
  refine ⟨padicCanonicalStabilizedTower_stabilized_ne_zero 3 0, fun h0 ↦ ?_⟩
  exact padicCanonicalStabilizedTower_stabilized_ne_zero 3 0 (congrFun h0 0)

end ConcreteProducers

end PaperLib.NumberTheory.Iwasawa.KatoSelmer
