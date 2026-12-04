/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Lattice

import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.Lattice
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.AbelianLayer
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.GaloisMaps
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Hom
import TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.CongruenceQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat

/-!
# Ray-Modulus Distributive Lattice and Class-Formation Inflation Bridge

This module develops the order-theoretic, multiplicative, and cohomological bridges connecting
the divisibility lattice of moduli of a number field `K` to ray class groups, ray class fields,
and the fixed-module / inflation / restriction calculus of abstract class formations.

## Main definitions

* `NumberTheory.HerbrandRayInterop.modulusDistribLattice`: the explicit distributive lattice
  structure on `Modulus K` under divisibility, with infimum `Modulus.gcd` and supremum
  `Modulus.lcm`.
* `NumberTheory.HerbrandRayInterop.modulusOrderBot`: the bottom element `Modulus.one K` for the
  divisibility lattice on `Modulus K`.
* `NumberTheory.HerbrandRayInterop.modulusMul` and
  `NumberTheory.HerbrandRayInterop.modulusCommMonoid`: the componentwise multiplication of moduli
  (ideal product on finite parts, union on infinite parts) forming a commutative monoid with
  identity `Modulus.one K`.
* `NumberTheory.HerbrandRayInterop.rayClassNormalLayer`: the finite normal layer
  `V_m ◁ TauCeti.AbsoluteGaloisGroup K` attached by global class field theory to the ray class
  field of a modulus `m`.

## Main results

* `NumberTheory.HerbrandRayInterop.modulus_eq_of_forall_exponent_eq` and
  `NumberTheory.HerbrandRayInterop.modulus_dvd_iff_exponent_le`: prime-exponent extensionality
  and divisibility characterization for moduli.
* `NumberTheory.HerbrandRayInterop.rayModulus_lattice_divisibilityOrder`: complete
  characterization of the divisibility distributive lattice `(Modulus K, ∣, gcd, lcm, one)`,
  including both universal properties and both distributivity laws.
* `NumberTheory.HerbrandRayInterop.modulus_gcd_mul_lcm`: the Dedekind-domain product identity
  `gcd m n * lcm m n = m * n` for moduli.
* `NumberTheory.HerbrandRayInterop.rayModulus_support_sup_inf`: compatibility of the modulus
  lattice operations `lcm` and `gcd` with supports, prime exponents, congruence subgroups,
  prime-to subgroups, integral prime-to ideal monoids, and the commuting ray-class transition
  diamond.
* `NumberTheory.HerbrandRayInterop.rayClassField_gcd_eq_inf`,
  `NumberTheory.HerbrandRayInterop.rayClassField_sup_le_lcm`,
  `NumberTheory.HerbrandRayInterop.rayClassNormalLayer_cohomologyInfl_diamond`, and
  `NumberTheory.HerbrandRayInterop.rayClassNormalLayer_galHom_diamond`: lattice behavior of ray
  class fields and commuting Galois / cohomology-inflation diamonds on ray-class normal layers.
* `NumberTheory.HerbrandRayInterop.formation_fixedModule_galoisInflation` and
  `NumberTheory.HerbrandRayInterop.formation_fixedModule_galoisRestriction`: compatibility of
  formation fixed-point levels, Galois-invariant identifications, degree-0 and degree-2 inflation
  and restriction maps, and norm subgroups along `LayerRefinement` and `LayerRestriction`.
* `NumberTheory.HerbrandRayInterop.exists_nontrivial_rat_modulus_lattice_witness` and
  `NumberTheory.HerbrandRayInterop.exists_nontrivial_formation_refinement_witness`: concrete
  non-vacuity witnesses over `ℚ` using rational ray moduli and `globalFormation ℚ`.

All proofs use standard Lean axioms only.
-/

public section

namespace NumberTheory.HerbrandRayInterop

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

attribute [local instance] Classical.decEq

/-! ### Section 1: Divisibility order, exponent extensionality, and distributive lattice -/

section ModulusLattice

variable {K : Type*} [Field K] [NumberField K]

/-- Two moduli with the same prime exponents at every finite place and the same real places are
equal. -/
theorem modulus_eq_of_forall_exponent_eq {m n : Modulus K}
    (hexp : ∀ v : HeightOneSpectrum (𝓞 K), m.exponent v = n.exponent v)
    (hinf : m.infinitePart = n.infinitePart) : m = n := by
  apply Modulus.ext _ hinf
  apply le_antisymm
  · intro y hy
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent n fun v _ ↦ ?_
    rw [← hexp v]
    exact Ideal.le_of_dvd (Modulus.pow_exponent_dvd_finitePart m v) hy
  · intro y hy
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent m fun v _ ↦ ?_
    rw [hexp v]
    exact Ideal.le_of_dvd (Modulus.pow_exponent_dvd_finitePart n v) hy

/-- Equality of moduli is equivalent to equality of all prime exponents and of infinite parts. -/
theorem modulus_eq_iff_exponent_eq {m n : Modulus K} :
    m = n ↔
      (∀ v : HeightOneSpectrum (𝓞 K), m.exponent v = n.exponent v) ∧
        m.infinitePart = n.infinitePart :=
  ⟨fun h ↦ h ▸ ⟨fun _ ↦ rfl, rfl⟩, fun ⟨he, hi⟩ ↦ modulus_eq_of_forall_exponent_eq he hi⟩

/-- Divisibility of moduli is equivalent to pointwise inequality of prime exponents together with
inclusion of infinite parts. -/
theorem modulus_dvd_iff_exponent_le {m n : Modulus K} :
    m ∣ n ↔
      (∀ v : HeightOneSpectrum (𝓞 K), m.exponent v ≤ n.exponent v) ∧
        m.infinitePart ⊆ n.infinitePart := by
  constructor
  · intro h
    exact ⟨Modulus.exponent_mono h, (Modulus.dvd_iff.mp h).2⟩
  · rintro ⟨hexp, hinf⟩
    refine Modulus.dvd_iff.mpr ⟨Ideal.dvd_iff_le.mpr ?_, hinf⟩
    intro y hy
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent m fun v _ ↦ ?_
    have hmem : y ∈ v.asIdeal ^ n.exponent v :=
      Ideal.le_of_dvd (Modulus.pow_exponent_dvd_finitePart n v) hy
    exact Ideal.pow_le_pow_right (hexp v) hmem

/-- `Modulus.gcd` distributes over `Modulus.lcm` on the right. -/
theorem modulus_gcd_lcm_distrib (m n p : Modulus K) :
    Modulus.gcd (Modulus.lcm m n) p =
      Modulus.lcm (Modulus.gcd m p) (Modulus.gcd n p) := by
  refine modulus_eq_of_forall_exponent_eq (fun v ↦ ?_) ?_
  · simp only [Modulus.exponent_gcd, Modulus.exponent_lcm]
    exact min_max_distrib_right (m.exponent v) (n.exponent v) (p.exponent v)
  · simp only [Modulus.gcd_infinitePart, Modulus.lcm_infinitePart]
    exact Finset.union_inter_distrib_right m.infinitePart n.infinitePart p.infinitePart

/-- `Modulus.lcm` distributes over `Modulus.gcd` on the right. -/
theorem modulus_lcm_gcd_distrib (m n p : Modulus K) :
    Modulus.lcm (Modulus.gcd m n) p =
      Modulus.gcd (Modulus.lcm m p) (Modulus.lcm n p) := by
  refine modulus_eq_of_forall_exponent_eq (fun v ↦ ?_) ?_
  · simp only [Modulus.exponent_lcm, Modulus.exponent_gcd]
    exact max_min_distrib_right (m.exponent v) (n.exponent v) (p.exponent v)
  · simp only [Modulus.lcm_infinitePart, Modulus.gcd_infinitePart]
    exact Finset.inter_union_distrib_right m.infinitePart n.infinitePart p.infinitePart

/-- `Modulus.gcd` distributes over `Modulus.lcm` on the left. -/
theorem modulus_gcd_lcm_distrib_left (m n p : Modulus K) :
    Modulus.gcd m (Modulus.lcm n p) =
      Modulus.lcm (Modulus.gcd m n) (Modulus.gcd m p) := by
  rw [Modulus.gcd_comm, modulus_gcd_lcm_distrib, Modulus.gcd_comm n m, Modulus.gcd_comm p m]

/-- `Modulus.lcm` distributes over `Modulus.gcd` on the left. -/
theorem modulus_lcm_gcd_distrib_left (m n p : Modulus K) :
    Modulus.lcm m (Modulus.gcd n p) =
      Modulus.gcd (Modulus.lcm m n) (Modulus.lcm m p) := by
  rw [Modulus.lcm_comm, modulus_lcm_gcd_distrib, Modulus.lcm_comm n m, Modulus.lcm_comm p m]

/-- Absorption law: `gcd m (lcm m n) = m`. -/
@[simp]
theorem modulus_gcd_lcm_self (m n : Modulus K) :
    Modulus.gcd m (Modulus.lcm m n) = m :=
  Modulus.dvd_antisymm (Modulus.gcd_dvd_left m _)
    (Modulus.dvd_gcd (Modulus.dvd_refl m) (Modulus.dvd_lcm_left m n))

/-- Absorption law: `lcm m (gcd m n) = m`. -/
@[simp]
theorem modulus_lcm_gcd_self (m n : Modulus K) :
    Modulus.lcm m (Modulus.gcd m n) = m :=
  Modulus.dvd_antisymm (Modulus.lcm_dvd (Modulus.dvd_refl m) (Modulus.gcd_dvd_left m n))
    (Modulus.dvd_lcm_left m _)

/-- `gcd m n = m` if and only if `m ∣ n`. -/
theorem modulus_gcd_eq_left_iff {m n : Modulus K} :
    Modulus.gcd m n = m ↔ m ∣ n :=
  ⟨fun h ↦ h ▸ Modulus.gcd_dvd_right m n,
    fun h ↦ Modulus.dvd_antisymm (Modulus.gcd_dvd_left m n)
      (Modulus.dvd_gcd (Modulus.dvd_refl m) h)⟩

/-- `lcm m n = n` if and only if `m ∣ n`. -/
theorem modulus_lcm_eq_right_iff {m n : Modulus K} :
    Modulus.lcm m n = n ↔ m ∣ n :=
  ⟨fun h ↦ h ▸ Modulus.dvd_lcm_left m n,
    fun h ↦ Modulus.dvd_antisymm (Modulus.lcm_dvd h (Modulus.dvd_refl n))
      (Modulus.dvd_lcm_right m n)⟩

end ModulusLattice

section ModulusLatticeDefs

variable (K : Type*) [Field K] [NumberField K]

/-- Explicit distributive lattice structure on `Modulus K` ordered by divisibility, with infimum
`Modulus.gcd` and supremum `Modulus.lcm`. Defined explicitly rather than as a global instance to
avoid polluting downstream `LE`/`Lattice` typeclass synthesis on `Modulus K`. -/
@[instance_reducible]
noncomputable def modulusDistribLattice :
    DistribLattice (Modulus K) where
  le m n := m ∣ n
  le_refl := Modulus.dvd_refl
  le_trans _ _ _ := Modulus.dvd_trans
  le_antisymm _ _ := Modulus.dvd_antisymm
  sup := Modulus.lcm
  le_sup_left := Modulus.dvd_lcm_left
  le_sup_right := Modulus.dvd_lcm_right
  sup_le _ _ _ := Modulus.lcm_dvd
  inf := Modulus.gcd
  inf_le_left := Modulus.gcd_dvd_left
  inf_le_right := Modulus.gcd_dvd_right
  le_inf _ _ _ := Modulus.dvd_gcd
  le_sup_inf m n p := by
    change Modulus.gcd (Modulus.lcm m n) (Modulus.lcm m p) ∣ Modulus.lcm m (Modulus.gcd n p)
    rw [← modulus_lcm_gcd_distrib_left]

/-- Explicit bottom-element structure for `modulusDistribLattice K`, with bottom `Modulus.one K`. -/
@[instance_reducible]
noncomputable def modulusOrderBot :
    @OrderBot (Modulus K) (modulusDistribLattice K).toLE :=
  let _ : LE (Modulus K) := (modulusDistribLattice K).toLE
  { bot := Modulus.one K
    bot_le := fun m ↦ by
      rw [modulusDistribLattice]
      exact Modulus.one_dvd m }

end ModulusLatticeDefs

section ModulusLatticeAPI

variable {K : Type*} [Field K] [NumberField K]

@[simp]
theorem modulusDistribLattice_le (m n : Modulus K) :
    (modulusDistribLattice K).le m n ↔ m ∣ n := by
  rw [modulusDistribLattice]
  exact Iff.rfl

@[simp]
theorem modulusDistribLattice_inf (m n : Modulus K) :
    (modulusDistribLattice K).inf m n = Modulus.gcd m n := by
  rw [modulusDistribLattice]
  rfl

@[simp]
theorem modulusDistribLattice_sup (m n : Modulus K) :
    (modulusDistribLattice K).sup m n = Modulus.lcm m n := by
  rw [modulusDistribLattice]
  rfl

@[simp]
theorem modulusOrderBot_bot :
    (modulusOrderBot K).bot = Modulus.one K := by
  rw [modulusOrderBot]
  rfl

/-- **Divisibility distributive lattice theorem for ray moduli**: under divisibility `(· ∣ ·)`,
`Modulus K` forms a bounded-below distributive lattice with infimum `Modulus.gcd`, supremum
`Modulus.lcm`, and bottom element `Modulus.one K`, satisfying both universal properties and both
distributivity laws. -/
theorem rayModulus_lattice_divisibilityOrder (m n p : Modulus K) :
    (((modulusDistribLattice K).le m n ↔ m ∣ n) ∧
      ((modulusDistribLattice K).inf m n = Modulus.gcd m n) ∧
      ((modulusDistribLattice K).sup m n = Modulus.lcm m n) ∧
      ((modulusOrderBot K).bot = Modulus.one K)) ∧
      (p ∣ Modulus.gcd m n ↔ p ∣ m ∧ p ∣ n) ∧
      (Modulus.lcm m n ∣ p ↔ m ∣ p ∧ n ∣ p) ∧
      Modulus.gcd (Modulus.lcm m n) p = Modulus.lcm (Modulus.gcd m p) (Modulus.gcd n p) ∧
      Modulus.lcm (Modulus.gcd m n) p = Modulus.gcd (Modulus.lcm m p) (Modulus.lcm n p) :=
  ⟨⟨modulusDistribLattice_le m n, modulusDistribLattice_inf m n,
      modulusDistribLattice_sup m n, modulusOrderBot_bot⟩,
    Modulus.dvd_gcd_iff, Modulus.lcm_dvd_iff,
    modulus_gcd_lcm_distrib m n p, modulus_lcm_gcd_distrib m n p⟩

/-- Componentwise multiplication of moduli: ideal product on finite parts and union on infinite
parts. -/
noncomputable def modulusMul (m n : Modulus K) : Modulus K where
  finitePart := m.finitePart * n.finitePart
  finitePart_ne_bot := mul_ne_zero m.finitePart_ne_bot n.finitePart_ne_bot
  infinitePart := m.infinitePart ∪ n.infinitePart

@[simp]
theorem modulusMul_finitePart (m n : Modulus K) :
    (modulusMul m n).finitePart = m.finitePart * n.finitePart := by
  rw [modulusMul]

@[simp]
theorem modulusMul_infinitePart (m n : Modulus K) :
    (modulusMul m n).infinitePart = m.infinitePart ∪ n.infinitePart := by
  rw [modulusMul]

/-- Prime exponents are additive under `modulusMul`. -/
@[simp]
theorem exponent_modulusMul (m n : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    (modulusMul m n).exponent v = m.exponent v + n.exponent v := by
  simp only [Modulus.exponent_def, modulusMul_finitePart]
  rw [← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr m.finitePart_ne_bot)
      (Associates.mk_ne_zero.mpr n.finitePart_ne_bot) v.associates_irreducible]

/-- The support of a product of moduli is the union of their supports. -/
@[simp]
theorem support_modulusMul (m n : Modulus K) :
    (modulusMul m n).support = m.support ∪ n.support := by
  ext v
  simp only [Modulus.mem_support_iff_exponent_ne_zero, exponent_modulusMul, Finset.mem_union]
  omega

/-- Every left factor divides a product of moduli. -/
theorem dvd_modulusMul_left (m n : Modulus K) : m ∣ modulusMul m n := by
  refine modulus_dvd_iff_exponent_le.mpr ⟨fun v ↦ ?_, ?_⟩
  · rw [exponent_modulusMul]
    exact Nat.le_add_right _ _
  · rw [modulusMul_infinitePart]
    exact Finset.subset_union_left

/-- Every right factor divides a product of moduli. -/
theorem dvd_modulusMul_right (m n : Modulus K) : n ∣ modulusMul m n := by
  refine modulus_dvd_iff_exponent_le.mpr ⟨fun v ↦ ?_, ?_⟩
  · rw [exponent_modulusMul]
    exact Nat.le_add_left _ _
  · rw [modulusMul_infinitePart]
    exact Finset.subset_union_right

/-- The least common multiple divides the modulus product. -/
theorem lcm_dvd_modulusMul (m n : Modulus K) : Modulus.lcm m n ∣ modulusMul m n :=
  Modulus.lcm_dvd (dvd_modulusMul_left m n) (dvd_modulusMul_right m n)

/-- **Dedekind-domain product identity for moduli**: `gcd m n * lcm m n = m * n`. -/
theorem modulus_gcd_mul_lcm (m n : Modulus K) :
    modulusMul (Modulus.gcd m n) (Modulus.lcm m n) = modulusMul m n := by
  refine modulus_eq_of_forall_exponent_eq (fun v ↦ ?_) ?_
  · simp only [exponent_modulusMul, Modulus.exponent_gcd, Modulus.exponent_lcm]
    exact min_add_max (m.exponent v) (n.exponent v)
  · simp only [modulusMul_infinitePart, Modulus.gcd_infinitePart, Modulus.lcm_infinitePart]
    ext w
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto

private lemma modulusMul_assoc (m n p : Modulus K) :
    modulusMul (modulusMul m n) p = modulusMul m (modulusMul n p) := by
  apply Modulus.ext
  · simp only [modulusMul_finitePart, mul_assoc]
  · simp only [modulusMul_infinitePart, Finset.union_assoc]

private lemma modulusMul_one_mul (m : Modulus K) :
    modulusMul (Modulus.one K) m = m := by
  apply Modulus.ext
  · simp only [modulusMul_finitePart, Modulus.one_finitePart, Ideal.top_mul]
  · simp only [modulusMul_infinitePart, Modulus.one_infinitePart, Finset.empty_union]

private lemma modulusMul_mul_one (m : Modulus K) :
    modulusMul m (Modulus.one K) = m := by
  apply Modulus.ext
  · simp only [modulusMul_finitePart, Modulus.one_finitePart, Ideal.mul_top]
  · simp only [modulusMul_infinitePart, Modulus.one_infinitePart, Finset.union_empty]

private lemma modulusMul_comm (m n : Modulus K) :
    modulusMul m n = modulusMul n m := by
  apply Modulus.ext
  · simp only [modulusMul_finitePart, mul_comm]
  · simp only [modulusMul_infinitePart, Finset.union_comm]

end ModulusLatticeAPI

section ModulusCommMonoidDef

variable (K : Type*) [Field K] [NumberField K]

/-- Explicit commutative monoid structure on `Modulus K` with multiplication `modulusMul` and
identity `Modulus.one K`. -/
@[instance_reducible]
noncomputable def modulusCommMonoid :
    CommMonoid (Modulus K) where
  mul := modulusMul
  one := Modulus.one K
  mul_assoc := modulusMul_assoc
  one_mul := modulusMul_one_mul
  mul_one := modulusMul_mul_one
  mul_comm := modulusMul_comm

end ModulusCommMonoidDef

/-! ### Section 2: Support, prime-to subgroups, congruence subgroups, and ray-class diamond -/

section SupportAndRayClass

variable {K : Type*} [Field K] [NumberField K]

/-- A modulus has empty finite support if and only if its finite part is the unit ideal. -/
theorem support_eq_empty_iff (m : Modulus K) : m.support = ∅ ↔ m.finitePart = ⊤ := by
  constructor
  · intro h
    refine le_antisymm le_top ?_
    intro y _
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent m fun v hv ↦ ?_
    exfalso
    have hmem : v ∈ m.support := (Modulus.mem_support_iff m v).mpr hv
    rw [h] at hmem
    exact Finset.notMem_empty v hmem
  · intro h
    ext v
    rw [Modulus.mem_support_iff, h, ← Ideal.one_eq_top]
    simpa only [Finset.notMem_empty, iff_false] using v.prime.not_dvd_one

/-- The prime-to subgroup of `lcm m n` is the intersection of the prime-to subgroups of `m` and
`n`. -/
@[simp]
theorem primeToSubgroup_lcm (m n : Modulus K) :
    primeToSubgroup (Modulus.lcm m n) = primeToSubgroup m ⊓ primeToSubgroup n := by
  ext x
  simp only [Subgroup.mem_inf, mem_primeToSubgroup, ← Modulus.mem_support_iff,
    Modulus.support_lcm, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩,
    fun ⟨hm, hn⟩ v hv ↦ hv.elim (hm v) (hn v)⟩

/-- The integral ideals prime to `lcm m n` are precisely those prime to both `m` and `n`. -/
@[simp]
theorem integralIdealsPrimeTo_lcm (m n : Modulus K) :
    integralIdealsPrimeTo (Modulus.lcm m n) =
      integralIdealsPrimeTo m ⊓ integralIdealsPrimeTo n := by
  ext I
  simp only [Submonoid.mem_inf, Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
    Modulus.support_lcm, Finset.mem_union]
  constructor
  · rintro ⟨hI, h⟩
    exact ⟨⟨hI, fun v hv ↦ h v (Or.inl hv)⟩, ⟨hI, fun v hv ↦ h v (Or.inr hv)⟩⟩
  · rintro ⟨⟨hI, hm⟩, ⟨_, hn⟩⟩
    exact ⟨hI, fun v hv ↦ hv.elim (hm v) (hn v)⟩

/-- The integer units congruent to one modulo `lcm m n` are the intersection of those congruent
modulo `m` and modulo `n`. -/
@[simp]
theorem unitsCongruenceSubgroup_lcm (m n : Modulus K) :
    unitsCongruenceSubgroup (Modulus.lcm m n) =
      unitsCongruenceSubgroup m ⊓ unitsCongruenceSubgroup n := by
  ext u
  simp only [Subgroup.mem_inf, mem_unitsCongruenceSubgroup, Modulus.isCongrOne_lcm_iff]

/-- Both congruence subgroups `congruenceSubgroup m` and `congruenceSubgroup n` lie inside
`congruenceSubgroup (gcd m n)`. -/
theorem congruenceSubgroup_sup_le_gcd (m n : Modulus K) :
    congruenceSubgroup m ⊔ congruenceSubgroup n ≤ congruenceSubgroup (Modulus.gcd m n) :=
  sup_le (congruenceSubgroup_antitone (Modulus.gcd_dvd_left m n))
    (congruenceSubgroup_antitone (Modulus.gcd_dvd_right m n))

/-- Both prime-to subgroups lie inside `primeToSubgroup (gcd m n)`. -/
theorem primeToSubgroup_sup_le_gcd (m n : Modulus K) :
    primeToSubgroup m ⊔ primeToSubgroup n ≤ primeToSubgroup (Modulus.gcd m n) :=
  sup_le (primeToSubgroup_le_of_dvd (Modulus.dvd_iff.mp (Modulus.gcd_dvd_left m n)).1)
    (primeToSubgroup_le_of_dvd (Modulus.dvd_iff.mp (Modulus.gcd_dvd_right m n)).1)

/-- The ray-class transition maps commute around the `(gcd m n, m, n, lcm m n)` lattice diamond. -/
theorem classMap_gcd_lcm_diamond (m n : Modulus K) :
    (classMap (Modulus.gcd_dvd_left m n)).comp (classMap (Modulus.dvd_lcm_left m n)) =
      (classMap (Modulus.gcd_dvd_right m n)).comp (classMap (Modulus.dvd_lcm_right m n)) := by
  rw [classMap_comp_classMap, classMap_comp_classMap]

/-- Pointwise form of the ray-class transition diamond across `gcd` and `lcm`. -/
theorem classMap_gcd_lcm_diamond_apply (m n : Modulus K) (c : RayClassGroup (Modulus.lcm m n)) :
    classMap (Modulus.gcd_dvd_left m n) (classMap (Modulus.dvd_lcm_left m n) c) =
      classMap (Modulus.gcd_dvd_right m n) (classMap (Modulus.dvd_lcm_right m n) c) :=
  DFunLike.congr_fun (classMap_gcd_lcm_diamond m n) c

/-- Transition maps commute with the natural projection to the ordinary ideal class group. -/
theorem rayClassToClassGroup_comp_classMap {m n : Modulus K} (h : m ∣ n) :
    (rayClassToClassGroup m).comp (classMap h) = rayClassToClassGroup n := by
  rw [rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap m,
    rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap n, MonoidHom.comp_assoc,
    classMap_comp_classMap]

/-- The ray-class transition map from `lcm m n` to `m` is surjective. -/
theorem classMap_lcm_surjective_left (m n : Modulus K) :
    Function.Surjective (classMap (Modulus.dvd_lcm_left m n)) :=
  classMap_surjective (Modulus.dvd_lcm_left m n)

/-- The ray-class transition map from `lcm m n` to `n` is surjective. -/
theorem classMap_lcm_surjective_right (m n : Modulus K) :
    Function.Surjective (classMap (Modulus.dvd_lcm_right m n)) :=
  classMap_surjective (Modulus.dvd_lcm_right m n)

/-- The relative index of `congruenceSubgroup m` in `primeToSubgroup m` factors through the
residue-and-sign quotient. -/
theorem card_residueSign_eq_relIndex (m : Modulus K) :
    (congruenceSubgroup m).relIndex (primeToSubgroup m) =
      Nat.card (𝓞 K ⧸ m.finitePart)ˣ * 2 ^ m.infinitePart.card :=
  relIndex_congruenceSubgroup m

/-- **Support, exponent, subgroup, and ray-class compatibility on the modulus lattice**:
`Modulus.lcm` and `Modulus.gcd` map supports to union and intersection, prime exponents to `max`
and `min`, turn `lcm` into intersections of congruence, prime-to, and integral prime-to
substructures, and satisfy the commuting ray-class transition diamond. -/
theorem rayModulus_support_sup_inf (m n : Modulus K) :
    (Modulus.lcm m n).support = m.support ∪ n.support ∧
      (Modulus.gcd m n).support = m.support ∩ n.support ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        (Modulus.lcm m n).exponent v = max (m.exponent v) (n.exponent v) ∧
        (Modulus.gcd m n).exponent v = min (m.exponent v) (n.exponent v)) ∧
      congruenceSubgroup (Modulus.lcm m n) = congruenceSubgroup m ⊓ congruenceSubgroup n ∧
      primeToSubgroup (Modulus.lcm m n) = primeToSubgroup m ⊓ primeToSubgroup n ∧
      integralIdealsPrimeTo (Modulus.lcm m n) =
        integralIdealsPrimeTo m ⊓ integralIdealsPrimeTo n ∧
      (classMap (Modulus.gcd_dvd_left m n)).comp (classMap (Modulus.dvd_lcm_left m n)) =
        (classMap (Modulus.gcd_dvd_right m n)).comp (classMap (Modulus.dvd_lcm_right m n)) :=
  ⟨Modulus.support_lcm m n, Modulus.support_gcd m n,
    fun v ↦ ⟨Modulus.exponent_lcm m n v, Modulus.exponent_gcd m n v⟩,
    congruenceSubgroup_lcm m n, primeToSubgroup_lcm m n,
    integralIdealsPrimeTo_lcm m n, classMap_gcd_lcm_diamond m n⟩

end SupportAndRayClass

/-! ### Section 3: Ray class fields and global normal-layer functoriality -/

section RayClassFieldLattice

variable {K : Type} [Field K] [NumberField K]

/-- The idele-class ray subgroup of `lcm m n` is contained in the intersection of those of `m`
and `n`. -/
theorem raySubgroup_lcm_le (m n : Modulus K) :
    raySubgroup (Modulus.lcm m n) ≤ raySubgroup m ⊓ raySubgroup n :=
  le_inf (raySubgroup_antitone (Modulus.dvd_lcm_left m n))
    (raySubgroup_antitone (Modulus.dvd_lcm_right m n))

/-- The bundled ray norm subgroup sends `gcd` to supremum in `GlobalNormSubgroups K`. -/
theorem rayNormSubgroup_gcd (m n : Modulus K) :
    (rayNormSubgroup (Modulus.gcd m n)).1.toSubgroup =
      (rayNormSubgroup m).1.toSubgroup ⊔ (rayNormSubgroup n).1.toSubgroup := by
  simpa only [rayNormSubgroup_toSubgroup] using raySubgroup_gcd m n

/-- The open normal subgroup attached to `gcd m n` by global class field theory is the supremum
of the open normal subgroups attached to `m` and `n`. -/
theorem globalClassField_rayNormSubgroup_gcd (m n : Modulus K) :
    (globalClassField (rayNormSubgroup (Modulus.gcd m n))).1 =
      (globalClassField (rayNormSubgroup m)).1 ⊔ (globalClassField (rayNormSubgroup n)).1 := by
  set Vm := (globalClassField (rayNormSubgroup m)).1
  set Vn := (globalClassField (rayNormSubgroup n)).1
  set Vg := (globalClassField (rayNormSubgroup (Modulus.gcd m n))).1
  have hml : Vm ≤ Vg :=
    (globalClassField_le_iff _ _).mp
      (rayNormSubgroup_le_rayNormSubgroup_iff.mpr (raySubgroup_antitone (Modulus.gcd_dvd_left m n)))
  have hnl : Vn ≤ Vg :=
    (globalClassField_le_iff _ _).mp
      (rayNormSubgroup_le_rayNormSubgroup_iff.mpr
        (raySubgroup_antitone (Modulus.gcd_dvd_right m n)))
  apply le_antisymm _ (sup_le hml hnl)
  let W : AbelianLayer (AbsoluteGaloisGroup K) :=
    ⟨Vm ⊔ Vn, (globalClassField (rayNormSubgroup m)).2.mono le_sup_left⟩
  have hW_eq : globalClassField (globalNormOpenSubgroup K W.1) = W :=
    (globalClassField_eq_iff (globalNormOpenSubgroup K W.1) W).mpr
      (globalNormOpenSubgroup_toSubgroup W.1).symm
  have hW_top : (globalClassField (globalNormOpenSubgroup K W.1)).1 = Vm ⊔ Vn :=
    congrArg Subtype.val hW_eq
  have hWm : rayNormSubgroup m ≤ globalNormOpenSubgroup K W.1 :=
    (globalClassField_le_iff _ _).mpr (hW_top.symm ▸ le_sup_left)
  have hWn : rayNormSubgroup n ≤ globalNormOpenSubgroup K W.1 :=
    (globalClassField_le_iff _ _).mpr (hW_top.symm ▸ le_sup_right)
  have hWg : rayNormSubgroup (Modulus.gcd m n) ≤ globalNormOpenSubgroup K W.1 := by
    have hsub : (rayNormSubgroup (Modulus.gcd m n)).1.toSubgroup ≤
        (globalNormOpenSubgroup K W.1).1.toSubgroup := by
      rw [rayNormSubgroup_gcd]
      exact sup_le hWm hWn
    exact hsub
  have hle : Vg ≤ (globalClassField (globalNormOpenSubgroup K W.1)).1 :=
    (globalClassField_le_iff _ _).mp hWg
  rwa [hW_top] at hle

/-- **Intersection law for ray class fields**: the ray class field of `gcd m n` is the
intersection of the ray class fields of `m` and `n`. -/
theorem rayClassField_gcd_eq_inf (m n : Modulus K) :
    rayClassField (Modulus.gcd m n) = rayClassField m ⊓ rayClassField n := by
  ext x
  rw [IntermediateField.mem_inf, rayClassField_def, rayClassField_def, rayClassField_def,
    globalClassField_rayNormSubgroup_gcd, mem_classField, mem_classField, mem_classField]
  set Vm := (globalClassField (rayNormSubgroup m)).1
  set Vn := (globalClassField (rayNormSubgroup n)).1
  constructor
  · intro hx
    exact ⟨fun σ hσ ↦ hx σ (IsConcreteLE.le_iff.mp le_sup_left hσ),
      fun σ hσ ↦ hx σ (IsConcreteLE.le_iff.mp le_sup_right hσ)⟩
  · rintro ⟨hm, hn⟩ σ hσ
    have hle : Vm.toSubgroup ⊔ Vn.toSubgroup ≤ MulAction.stabilizer (AbsoluteGaloisGroup K) x :=
      sup_le (fun g hg ↦ hm g hg) (fun g hg ↦ hn g hg)
    exact hle hσ

/-- The compositum of the ray class fields of `m` and `n` is contained in the ray class field
of `lcm m n`. -/
theorem rayClassField_sup_le_lcm (m n : Modulus K) :
    rayClassField m ⊔ rayClassField n ≤ rayClassField (Modulus.lcm m n) :=
  sup_le (rayClassField_mono (Modulus.dvd_lcm_left m n))
    (rayClassField_mono (Modulus.dvd_lcm_right m n))

/-- The finite normal layer `V_m ◁ AbsoluteGaloisGroup K` corresponding to the ray class field
of a modulus `m`. -/
noncomputable def rayClassNormalLayer (m : Modulus K) :
    NormalLayer (AbsoluteGaloisGroup K) :=
  NormalLayer.ofOpenNormal (globalClassField (rayNormSubgroup m)).1

@[simp]
theorem rayClassNormalLayer_ground (m : Modulus K) :
    (rayClassNormalLayer m).ground = ⊤ := by
  rw [rayClassNormalLayer]
  exact NormalLayer.ground_ofOpenNormal _

@[simp]
theorem rayClassNormalLayer_top (m : Modulus K) :
    (rayClassNormalLayer m).top = (globalClassField (rayNormSubgroup m)).1.toOpenSubgroup := by
  rw [rayClassNormalLayer]
  exact NormalLayer.top_ofOpenNormal _

/-- The degree of the ray-class normal layer equals the order of the ray class group. -/
theorem rayClassNormalLayer_degree (m : Modulus K) :
    (rayClassNormalLayer m).degree = Nat.card (RayClassGroup m) := by
  have h1 := globalClassField_index (rayNormSubgroup m)
  rw [rayNormSubgroup_toSubgroup] at h1
  rw [rayClassNormalLayer, ← h1]
  have hker := ker_rayClassQuotient m
  have hsurj := rayClassQuotient_surjective m
  let e : IdeleClassGroup (𝓞 K) K ⧸ raySubgroup m ≃* RayClassGroup m :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (rayClassQuotient m) hsurj)
  exact Nat.card_congr e.toEquiv

/-- Divisibility `m ∣ n` of moduli induces a `LayerRefinement` of their ray-class normal
layers. -/
theorem rayClassLayerRefinement {m n : Modulus K} (h : m ∣ n) :
    LayerRefinement (rayClassNormalLayer m) (rayClassNormalLayer n) := by
  rw [rayClassNormalLayer, rayClassNormalLayer]
  refine LayerRefinement.ofOpenNormal ?_
  exact (globalClassField_le_iff (rayNormSubgroup n) (rayNormSubgroup m)).mp
    (rayNormSubgroup_le_rayNormSubgroup_iff.mpr (raySubgroup_antitone h))

/-- Cohomology inflation on the ray-class normal layers commutes around the `(gcd, m, n, lcm)`
diamond for every formation on `AbsoluteGaloisGroup K` and every degree `k`. -/
theorem rayClassNormalLayer_cohomologyInfl_diamond
    (F : Formation (AbsoluteGaloisGroup K)) (m n : Modulus K) (k : ℕ) :
    (rayClassLayerRefinement (Modulus.gcd_dvd_left m n)).cohomologyInfl F k ≫
        (rayClassLayerRefinement (Modulus.dvd_lcm_left m n)).cohomologyInfl F k =
      (rayClassLayerRefinement (Modulus.gcd_dvd_right m n)).cohomologyInfl F k ≫
        (rayClassLayerRefinement (Modulus.dvd_lcm_right m n)).cohomologyInfl F k := by
  rw [← LayerRefinement.cohomologyInfl_trans, ← LayerRefinement.cohomologyInfl_trans]

/-- Galois quotient homomorphisms on the ray-class normal layers commute around the
`(gcd, m, n, lcm)` diamond. -/
theorem rayClassNormalLayer_galHom_diamond (m n : Modulus K) :
    (rayClassLayerRefinement (Modulus.gcd_dvd_left m n)).galHom.comp
        (rayClassLayerRefinement (Modulus.dvd_lcm_left m n)).galHom =
      (rayClassLayerRefinement (Modulus.gcd_dvd_right m n)).galHom.comp
        (rayClassLayerRefinement (Modulus.dvd_lcm_right m n)).galHom := by
  rw [← LayerRefinement.galHom_trans, ← LayerRefinement.galHom_trans]

end RayClassFieldLattice

/-! ### Section 4: Formation fixed-module and Galois inflation / restriction bridge -/

section FormationBridge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The degree-0 continuous cohomology identification `F.levelEquivH0` agrees with the Galois
invariants identification `L.groundLevelEquiv F` on underlying elements of the formation module. -/
theorem levelEquivH0_eq_groundLevelEquiv_symm_coe (F : Formation G) (L : NormalLayer G)
    (x : F.level L.ground) :
    (F.levelEquivH0 L.ground x : F.toRep.V) =
      (((L.groundLevelEquiv F).symm x : (L.rep F).ρ.invariants) : F.toRep.V) := by
  rw [Formation.levelEquivH0_apply_coe, NormalLayer.groundLevelEquiv_symm_apply_coe]

/-- Across a `LayerRefinement`, `groundEquiv` preserves underlying elements under `levelEquivH0`. -/
theorem groundEquiv_levelEquivH0_coe (F : Formation G) {old new : NormalLayer G}
    (T : LayerRefinement old new) (x : F.level old.ground) :
    (F.levelEquivH0 new.ground (T.groundEquiv F x) : F.toRep.V) =
      (F.levelEquivH0 old.ground x : F.toRep.V) := by
  rw [Formation.levelEquivH0_apply_coe, Formation.levelEquivH0_apply_coe,
    LayerRefinement.groundEquiv_apply_coe]

/-- Across a `LayerRestriction`, `groundInclusion` preserves underlying elements under
`levelEquivH0`. -/
theorem groundInclusion_levelEquivH0_coe (F : Formation G) {small big : NormalLayer G}
    (R : LayerRestriction small big) (x : F.level big.ground) :
    (F.levelEquivH0 small.ground (R.groundInclusion F x) : F.toRep.V) =
      (F.levelEquivH0 big.ground x : F.toRep.V) := by
  rw [Formation.levelEquivH0_apply_coe, Formation.levelEquivH0_apply_coe,
    LayerRestriction.groundInclusion_apply_coe]

/-- **Formation fixed-module and Galois inflation bridge**: across any `LayerRefinement old new`
of finite normal layers of a formation `F` with discrete coefficient dictionary `e : M ≃+ A`,
the ground-level equivalence preserves `H⁰` elements, intertwines degree-0 inflation with
`groundLevelEquiv`, intertwines degree-2 inflation with continuous cohomology inflation
`explicitInfl2`, surjects Galois groups, and carries the new norm subgroup inside the image of
the old norm subgroup. -/
theorem formation_fixedModule_galoisInflation
    (F : Formation G) {old new : NormalLayer G} (T : LayerRefinement old new)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
    (e : M ≃+ F.toRep.V) (he : ∀ (g : G) (x : M), e (g • x) = F.toRep.ρ g (e x)) :
    (∀ x : F.level old.ground,
      (F.levelEquivH0 new.ground (T.groundEquiv F x) : F.toRep.V) =
        (F.levelEquivH0 old.ground x : F.toRep.V)) ∧
    (∀ x : old.H F 0,
      new.groundLevelEquiv F
        ((groupCohomology.H0Iso (new.rep F)).hom.hom (T.cohomologyInfl F 0 x)) =
      T.groundEquiv F
        (old.groundLevelEquiv F ((groupCohomology.H0Iso (old.rep F)).hom.hom x))) ∧
    (∀ x : old.H F 2,
      new.explicitInfl2 e he (T.cohomologyInfl F 2 x) =
        explicitMap2 old.ground.toSubgroup M new.ground.toSubgroup M
          (TauCeti.ContinuousMonoidHom.subgroupInclusion T.same_ground_toSubgroup.ge)
          (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
          (old.explicitInfl2 e he x)) ∧
    Function.Surjective T.galHom ∧
    new.normSubgroup F ≤ (old.normSubgroup F).map (T.groundEquiv F).toLinearMap :=
  ⟨groundEquiv_levelEquivH0_coe F T,
    T.groundLevelEquiv_cohomologyInfl_zero_apply F,
    NormalLayer.explicitInfl2_cohomologyInfl e he T,
    T.galHom_surjective,
    T.normSubgroup_le_map F⟩

/-- **Formation fixed-module and Galois restriction bridge**: across any `LayerRestriction small
big` of finite normal layers, the ground-level inclusion preserves `H⁰` elements, intertwines
degree-0 restriction with `groundLevelEquiv`, intertwines degree-2 restriction with continuous
cohomology inflation `explicitInfl2`, and embeds the smaller Galois group into the larger one. -/
theorem formation_fixedModule_galoisRestriction
    (F : Formation G) {small big : NormalLayer G} (R : LayerRestriction small big)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
    (e : M ≃+ F.toRep.V) (he : ∀ (g : G) (x : M), e (g • x) = F.toRep.ρ g (e x)) :
    (∀ x : F.level big.ground,
      (F.levelEquivH0 small.ground (R.groundInclusion F x) : F.toRep.V) =
        (F.levelEquivH0 big.ground x : F.toRep.V)) ∧
    (∀ x : big.H F 0,
      small.groundLevelEquiv F
        ((groupCohomology.H0Iso (small.rep F)).hom.hom (R.cohomologyRes F 0 x)) =
      R.groundInclusion F
        (big.groundLevelEquiv F ((groupCohomology.H0Iso (big.rep F)).hom.hom x))) ∧
    (∀ x : big.H F 2,
      small.explicitInfl2 e he (R.cohomologyRes F 2 x) =
        explicitMap2 big.ground.toSubgroup M small.ground.toSubgroup M
          (TauCeti.ContinuousMonoidHom.subgroupInclusion R.ground_toSubgroup_le)
          (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
          (big.explicitInfl2 e he x)) ∧
    Function.Injective R.galHom :=
  ⟨groundInclusion_levelEquivH0_coe F R,
    R.groundLevelEquiv_cohomologyRes_zero_apply F,
    NormalLayer.explicitInfl2_cohomologyRes e he R,
    R.galHom_injective⟩

/-- Inflation and restriction commute in every cohomology degree along a compatible square of
normal layers. -/
theorem formation_cohomologyInfl_res_commute
    (F : Formation G) {small big small' big' : NormalLayer G}
    (R : LayerRestriction small big) (R' : LayerRestriction small' big')
    (T : LayerRefinement big big') (T' : LayerRefinement small small') (n : ℕ) :
    T.cohomologyInfl F n ≫ R'.cohomologyRes F n =
      R.cohomologyRes F n ≫ T'.cohomologyInfl F n :=
  R.cohomologyInfl_comp_cohomologyRes R' T T' F n

/-- Functoriality of degree-2 continuous inflation along a tower of layer refinements. -/
theorem explicitInfl2_cohomologyInfl_tower
    (F : Formation G) {a b c : NormalLayer G}
    (T : LayerRefinement a b) (T' : LayerRefinement b c)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
    (e : M ≃+ F.toRep.V) (he : ∀ (g : G) (x : M), e (g • x) = F.toRep.ρ g (e x))
    (x : a.H F 2) :
    c.explicitInfl2 e he (T'.cohomologyInfl F 2 (T.cohomologyInfl F 2 x)) =
      explicitMap2 a.ground.toSubgroup M c.ground.toSubgroup M
        (TauCeti.ContinuousMonoidHom.subgroupInclusion (T.trans T').same_ground_toSubgroup.ge)
        (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
        (a.explicitInfl2 e he x) := by
  have hcomp : T'.cohomologyInfl F 2 (T.cohomologyInfl F 2 x) =
      (T.trans T').cohomologyInfl F 2 x := by
    rw [LayerRefinement.cohomologyInfl_trans T T' F 2]
    rfl
  rw [hcomp]
  exact NormalLayer.explicitInfl2_cohomologyInfl e he (T.trans T') x

/-- In a class formation, refinement scales the fundamental class by the relative degree,
respects Artin character cups, and factors the Artin map through the Galois quotient. -/
theorem classFormation_refinement_compatibility
    {F : Formation G} (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    T.cohomologyInfl F 2 (cf.fundamentalClass old) =
      T.relativeDegree • cf.fundamentalClass new ∧
    (∀ a : F.level old.ground,
      cf.artinMap old a = T.quotientHom (cf.artinMap new (T.groundEquiv F a))) ∧
    (∀ (a : F.level old.ground) (χ : Additive (Group.Abelianization old.Gal) →+ AddCircle (1 : ℚ)),
      T.cohomologyInfl F 2 (old.artinCharacterCup F a χ) =
        new.artinCharacterCup F (T.groundEquiv F a) (χ.comp T.quotientHom)) ∧
    Function.Surjective T.quotientHom :=
  ⟨cf.fundamentalClass_infl T,
    cf.artinMap_quotient T,
    T.cohomologyInfl_artinCharacterCup F,
    T.quotientHom_surjective⟩

/-- For any open normal subgroup `V` of `G` and any class formation `cf`, passing from `V` to its
maximal abelian quotient layer leaves the formation norm subgroup invariant, while a morphism of
formations respects layer norms and Galois invariants. -/
theorem formation_normSubgroup_maximalAbelian_and_repMap
    {F F' : Formation G} (cf : ClassFormation F) (V : OpenNormalSubgroup G)
    (φ : F.toRep ⟶ F'.toRep) :
    F.normSubgroup V.maximalAbelianLayer = F.normSubgroup V ∧
    (∀ x : F.level (NormalLayer.ofOpenNormal V).top,
      (NormalLayer.ofOpenNormal V).norm F' ((NormalLayer.ofOpenNormal V).repMap φ |>.hom x) =
        ((NormalLayer.ofOpenNormal V).repMapLayerHom φ).groundMap
          ((NormalLayer.ofOpenNormal V).norm F x)) := by
  refine ⟨cf.normSubgroup_maximalAbelianLayer V, fun x ↦ ?_⟩
  have h := ((NormalLayer.ofOpenNormal V).repMapLayerHom φ).norm_coeffMap x
  simpa [NormalLayer.repMapLayerHom_coeffMap] using h

end FormationBridge

/-! ### Section 5: Concrete non-vacuity witnesses over `ℚ` -/

section NonVacuityWitnesses

private lemma ratFiniteModulus_gcd_5_8 :
    Modulus.gcd (ratFiniteModulus 5 (by norm_num)) (ratFiniteModulus 8 (by norm_num)) =
      Modulus.one ℚ := by
  apply Modulus.ext
  · rw [Modulus.gcd_finitePart, ratFiniteModulus_finitePart, ratFiniteModulus_finitePart,
      Modulus.one_finitePart, Ideal.eq_top_iff_one]
    have h5 : (5 : 𝓞 ℚ) ∈ Ideal.span {(5 : 𝓞 ℚ)} ⊔ Ideal.span {(8 : 𝓞 ℚ)} :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have h8 : (8 : 𝓞 ℚ) ∈ Ideal.span {(5 : 𝓞 ℚ)} ⊔ Ideal.span {(8 : 𝓞 ℚ)} :=
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have h1 : (2 : 𝓞 ℚ) * (8 : 𝓞 ℚ) - (3 : 𝓞 ℚ) * (5 : 𝓞 ℚ) = 1 := by norm_num
    rw [← h1]
    exact Submodule.sub_mem _ (Ideal.mul_mem_left _ 2 h8) (Ideal.mul_mem_left _ 3 h5)
  · simp [Modulus.gcd_infinitePart, ratFiniteModulus_infinitePart]

private lemma ratFiniteModulus_lcm_5_8 :
    Modulus.lcm (ratFiniteModulus 5 (by norm_num)) (ratFiniteModulus 8 (by norm_num)) =
      ratFiniteModulus 40 (by norm_num) := by
  have hmul :
      ((ratFiniteModulus 5 (by norm_num)).finitePart ⊔
          (ratFiniteModulus 8 (by norm_num)).finitePart) *
        ((ratFiniteModulus 5 (by norm_num)).finitePart ⊓
          (ratFiniteModulus 8 (by norm_num)).finitePart) =
        (ratFiniteModulus 5 (by norm_num)).finitePart *
          (ratFiniteModulus 8 (by norm_num)).finitePart :=
    Ideal.sup_mul_inf _ _
  have hgcd : (ratFiniteModulus 5 (by norm_num)).finitePart ⊔
      (ratFiniteModulus 8 (by norm_num)).finitePart = ⊤ := by
    rw [← Modulus.gcd_finitePart, ratFiniteModulus_gcd_5_8, Modulus.one_finitePart]
  rw [hgcd, Ideal.top_mul, ratFiniteModulus_finitePart, ratFiniteModulus_finitePart,
    Ideal.span_singleton_mul_span_singleton] at hmul
  apply Modulus.ext
  · rw [Modulus.lcm_finitePart, ratFiniteModulus_finitePart, ratFiniteModulus_finitePart, hmul,
      ratFiniteModulus_finitePart]
    norm_num
  · simp [Modulus.lcm_infinitePart, ratFiniteModulus_infinitePart]

/-- **Concrete rational modulus lattice witness**: over `ℚ`, the finite moduli `(5)` and `(8)`
are distinct and coprime (`gcd = 1`), their least common multiple is `(40)`, and their ray class
groups have orders `2`, `2`, and `8` respectively. -/
theorem exists_nontrivial_rat_modulus_lattice_witness :
    ∃ m n : Modulus ℚ,
      m ≠ n ∧
      Modulus.gcd m n = Modulus.one ℚ ∧
      Modulus.lcm m n ≠ m ∧
      Modulus.lcm m n ≠ n ∧
      Nat.card (RayClassGroup m) = 2 ∧
      Nat.card (RayClassGroup n) = 2 ∧
      Nat.card (RayClassGroup (Modulus.lcm m n)) = 8 := by
  refine ⟨ratFiniteModulus 5 (by norm_num), ratFiniteModulus 8 (by norm_num), ?_,
    ratFiniteModulus_gcd_5_8, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : (ratFiniteModulus 5 (by norm_num)).finitePart =
        (ratFiniteModulus 8 (by norm_num)).finitePart := congrArg Modulus.finitePart h
    have hmem : ((5 : ℕ) : 𝓞 ℚ) ∈ Ideal.span {((8 : ℕ) : 𝓞 ℚ)} := by
      rw [← ratFiniteModulus_finitePart 8 (by norm_num), ← h2, ratFiniteModulus_finitePart]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hrat : (5 : ℤ) = 8 * Rat.ringOfIntegersEquiv c := by
      have hc' := congrArg Rat.ringOfIntegersEquiv hc
      rw [map_mul, map_natCast, map_natCast] at hc'
      simpa using hc'
    omega
  · intro h
    rw [ratFiniteModulus_lcm_5_8] at h
    have hcard := congrArg (fun x ↦ Nat.card (RayClassGroup x)) h
    have h40 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 40) (hn := by norm_num)
      (by norm_num)
    have h5 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 5) (hn := by norm_num)
      (by norm_num)
    have hp40 : Nat.totient 40 = 16 := by decide
    have hp5 : Nat.totient 5 = 4 := by decide
    omega
  · intro h
    rw [ratFiniteModulus_lcm_5_8] at h
    have hcard := congrArg (fun x ↦ Nat.card (RayClassGroup x)) h
    have h40 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 40) (hn := by norm_num)
      (by norm_num)
    have h8 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 8) (hn := by norm_num)
      (by norm_num)
    have hp40 : Nat.totient 40 = 16 := by decide
    have hp8 : Nat.totient 8 = 4 := by decide
    omega
  · have h5 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 5) (hn := by norm_num)
      (by norm_num)
    have hp5 : Nat.totient 5 = 4 := by decide
    omega
  · have h8 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 8) (hn := by norm_num)
      (by norm_num)
    have hp8 : Nat.totient 8 = 4 := by decide
    omega
  · rw [ratFiniteModulus_lcm_5_8]
    have h40 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 40) (hn := by norm_num)
      (by norm_num)
    have hp40 : Nat.totient 40 = 16 := by decide
    omega

/-- **Concrete global formation and layer-refinement witness over `ℚ`**: the ray-class normal
layers for the rational finite moduli `(5)` and `(40)` form a genuine non-trivial refinement
`T : LayerRefinement old new` of degrees `2` and `8` (relative degree `4`) on `globalFormation ℚ`,
satisfying the global invariant inflation identity. -/
theorem exists_nontrivial_formation_refinement_witness :
    ∃ (old new : NormalLayer (AbsoluteGaloisGroup ℚ)) (T : LayerRefinement old new),
      old.degree = 2 ∧
      new.degree = 8 ∧
      T.relativeDegree = 4 ∧
      (∀ x : old.H (globalFormation ℚ) 2,
        (globalClassFormation ℚ).inv new (T.cohomologyInfl (globalFormation ℚ) 2 x) =
          (globalClassFormation ℚ).inv old x) := by
  have hdvd : ratFiniteModulus 5 (by norm_num) ∣ ratFiniteModulus 40 (by norm_num) := by
    rw [← ratFiniteModulus_lcm_5_8]
    exact Modulus.dvd_lcm_left _ _
  let old := rayClassNormalLayer (ratFiniteModulus 5 (by norm_num))
  let new := rayClassNormalLayer (ratFiniteModulus 40 (by norm_num))
  have T : LayerRefinement old new := rayClassLayerRefinement hdvd
  have hdeg_old : old.degree = 2 := by
    rw [rayClassNormalLayer_degree]
    have h5 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 5) (hn := by norm_num)
      (by norm_num)
    have hp5 : Nat.totient 5 = 4 := by decide
    omega
  have hdeg_new : new.degree = 8 := by
    rw [rayClassNormalLayer_degree]
    have h40 := two_mul_card_rayClassGroup_ratFiniteModulus (n := 40) (hn := by norm_num)
      (by norm_num)
    have hp40 : Nat.totient 40 = 16 := by decide
    omega
  have hrel : T.relativeDegree = 4 := by
    have hmul := T.degree_mul_relativeDegree
    rw [hdeg_old, hdeg_new] at hmul
    omega
  refine ⟨old, new, T, hdeg_old, hdeg_new, hrel, fun x ↦ ?_⟩
  rw [globalClassFormation_inv, globalClassFormation_inv]
  exact globalInv_infl T x

end NonVacuityWitnesses

end NumberTheory.HerbrandRayInterop
