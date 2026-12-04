module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.RingTheory.IntegralDomain

/-!
# Group Exponent Attainment, Extension Divisibility, and Levi–van der Waerden's Theorem

This module provides a self-contained foundation for multiplicative group exponents, finite abelian
exponent attainment, cyclicity of finite subgroups of unit groups of integral domains and fields,
exponent divisibility and preservation laws under extensions and homomorphisms, commutativity of
exponent-two groups, and Levi–van der Waerden's theorem for Burnside groups of exponent three,
proved entirely under standard Lean axioms.

## Main declarations

- **Finite abelian exponent attainment and domain-unit cyclicity**:
  `abelian_exists_orderOf_eq_exponent`, `abelian_exists_orderOf_eq_exponent_of_isMulCommutative`,
  `abelian_exponent_eq_iSup_orderOf`, `abelian_exponent_eq_max'_orderOf`,
  `finiteAbelian_isCyclic_iff_exponent_eq_card`,
  `finiteAbelian_isCyclic_iff_exponent_eq_card_of_isMulCommutative`,
  `finiteSubgroup_units_isCyclic_of_isDomain`, `finiteSubgroup_field_isCyclic`,
  `finiteSubgroup_field_mul_isCyclic`, `finite_units_isCyclic_of_isDomain`.
- **Exponent preservation, extension divisibility, and exponent-two commutativity**:
  `HasExponentDividing`, `hasExponentDividing_def`, `hasExponentDividing_iff`,
  `hasExponentDividing_iff_exponent_dvd`, `exponent_dvd_iff_forall_pow_eq_one`,
  `exponent_dvd_of_injective`, `exponent_subgroup_dvd`, `exponent_dvd_of_surjective`,
  `exponent_quotient_dvd`, `exponent_eq_of_mulEquiv`, `exponent_prod_eq_lcm`,
  `exponent_pi_eq_lcm`, `exponent_dvd_natCard`, `exponent_subsingleton_eq_one`,
  `exponent_eq_one_iff_subsingleton`, `exponent_extension_dvd_mul`, `exponent_exact_dvd_mul`,
  `exponent_dvd_two_isMulCommutative`, `exponent_eq_two_isMulCommutative`.
- **Levi–van der Waerden's theorem for Burnside groups of exponent $3$**:
  `burnsideExponentThree_commute_conj`, `burnsideExponentThree_commute_sq_conj`,
  `burnsideExponentThree_twoEngel_left`, `burnsideExponentThree_twoEngel_right`,
  `burnsideExponentThree_commutator_rotate`, `burnsideExponentThree_tripleCommutator_pow_three`,
  `burnsideExponentThree_tripleCommutator_mem_center`,
  `burnsideExponentThree_lowerCentralSeries_three_eq_bot`,
  `burnsideExponentThree_nilpotencyClass_le_three`,
  `burnsideExponentThree_nilpotentClassThree`,
  `burnsideExponentThree_nilpotentClassThree_of_exponent_eq_three`,
  `nilpotent_finite_of_fg_isMulTorsion`, `burnsideExponentThree_finite_of_fg`,
  `burnsideExponentThree_finite_of_fg_exponent_eq_three`.
- **Non-vacuity and sharpness witnesses**:
  `exponent_witness_multiplicative_zmod_six`, `exponent_witness_klein_four`,
  `exponent_witness_perm_fin_three`, `exponent_witness_heisenberg_zmod_three`,
  `exponent_witness_zmod_seven_units`.
-/

public section

namespace GroupTheory.ExponentSpectrumSpan

open Subgroup
open scoped commutatorElement

/-! ### 1. Bounded Exponent Predicate and Elementary Preservation Laws -/

section BoundedExponent

variable {M M₁ M₂ G : Type*} [Monoid M] [Monoid M₁] [Monoid M₂] [Group G]

variable (M) in
/-- A monoid `M` has exponent dividing `n : ℕ` if every element `g : M` satisfies `g ^ n = 1`. -/
@[expose] def HasExponentDividing (n : ℕ) : Prop :=
  ∀ g : M, g ^ n = 1

variable (M) in
/-- Definitional equation for `HasExponentDividing`. -/
theorem hasExponentDividing_def (n : ℕ) :
    HasExponentDividing M n = (∀ g : M, g ^ n = 1) :=
  rfl

/-- Membership-style characterization of `HasExponentDividing`. -/
@[simp, grind =]
theorem hasExponentDividing_iff (n : ℕ) :
    HasExponentDividing M n ↔ ∀ g : M, g ^ n = 1 :=
  Iff.rfl

/-- `HasExponentDividing M n` holds if and only if `Monoid.exponent M ∣ n`. -/
theorem hasExponentDividing_iff_exponent_dvd (n : ℕ) :
    HasExponentDividing M n ↔ Monoid.exponent M ∣ n :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.symm

/-- Every monoid has exponent dividing `Monoid.exponent M`. -/
theorem hasExponentDividing_exponent (N : Type*) [Monoid N] :
    HasExponentDividing N (Monoid.exponent N) :=
  Monoid.pow_exponent_eq_one

/-- `HasExponentDividing` is invariant under multiplicative isomorphisms. -/
theorem hasExponentDividing_congr (e : M₁ ≃* M₂) (n : ℕ) :
    HasExponentDividing M₁ n ↔ HasExponentDividing M₂ n := by
  simp only [hasExponentDividing_iff_exponent_dvd, Monoid.exponent_eq_of_mulEquiv e]

/-- `HasExponentDividing` transfers to subgroups. -/
theorem hasExponentDividing_subgroup {n : ℕ} (h : HasExponentDividing G n) (H : Subgroup G) :
    HasExponentDividing H n :=
  fun x ↦ Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using h (x : G))

/-- `HasExponentDividing` descends to quotients by normal subgroups. -/
theorem hasExponentDividing_quotient {n : ℕ} (h : HasExponentDividing G n)
    (N : Subgroup G) [N.Normal] :
    HasExponentDividing (G ⧸ N) n := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, h g, QuotientGroup.mk_one]

/-- `HasExponentDividing` on a binary direct product `M₁ × M₂` holds iff it holds on both
factors. -/
theorem hasExponentDividing_prod_iff (n : ℕ) :
    HasExponentDividing (M₁ × M₂) n ↔ HasExponentDividing M₁ n ∧ HasExponentDividing M₂ n := by
  simp only [hasExponentDividing_iff, Prod.forall, Prod.pow_mk, Prod.mk_eq_one]
  exact ⟨fun h ↦ ⟨fun a ↦ (h a 1).1, fun b ↦ (h 1 b).2⟩, fun ⟨h1, h2⟩ a b ↦ ⟨h1 a, h2 b⟩⟩

/-- `HasExponentDividing` on an indexed product `∀ i, F i` holds iff it holds on every factor. -/
theorem hasExponentDividing_pi_iff {ι : Type*} (F : ι → Type*) [∀ i, Monoid (F i)] (n : ℕ) :
    HasExponentDividing (∀ i, F i) n ↔ ∀ i, HasExponentDividing (F i) n := by
  classical
  simp only [hasExponentDividing_iff, funext_iff, Pi.pow_apply, Pi.one_apply]
  refine ⟨fun h i x ↦ ?_, fun h f i ↦ h i (f i)⟩
  simpa only [Pi.mulSingle_eq_same] using h (Pi.mulSingle i x) i

/-- `HasExponentDividing M 1` holds if and only if `Subsingleton M`. -/
theorem hasExponentDividing_one_iff :
    HasExponentDividing M 1 ↔ Subsingleton M := by
  simp only [hasExponentDividing_iff, pow_one]
  exact ⟨fun h ↦ ⟨fun x y ↦ (h x).trans (h y).symm⟩, fun _ x ↦ Subsingleton.elim x 1⟩

end BoundedExponent

/-! ### 2. Finite Abelian Exponent Attainment and Domain-Unit Cyclicity -/

section AbelianAttainment

/-- Every finite abelian group `G` contains an element whose multiplicative order equals
`Monoid.exponent G`. -/
theorem abelian_exists_orderOf_eq_exponent (G : Type*) [CommGroup G] [Finite G] :
    ∃ g : G, orderOf g = Monoid.exponent G :=
  Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite

/-- Variant of `abelian_exists_orderOf_eq_exponent` for a finite group `G` equipped with
`[IsMulCommutative G]`. -/
theorem abelian_exists_orderOf_eq_exponent_of_isMulCommutative
    (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    ∃ g : G, orderOf g = Monoid.exponent G := by
  let acg : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  exact @abelian_exists_orderOf_eq_exponent G acg ‹_›

/-- In a finite abelian group `G`, `Monoid.exponent G = ⨆ g : G, orderOf g`. -/
theorem abelian_exponent_eq_iSup_orderOf (G : Type*) [CommGroup G] [Finite G] :
    Monoid.exponent G = ⨆ g : G, orderOf g :=
  Monoid.exponent_eq_iSup_orderOf orderOf_pos

/-- In a finite abelian group `G` equipped with `Fintype G`, `Monoid.exponent G` equals the
maximum of element orders over `Finset.univ`. -/
theorem abelian_exponent_eq_max'_orderOf (G : Type*) [CommGroup G] [Fintype G] :
    Monoid.exponent G = ((Finset.univ : Finset G).image orderOf).max' ⟨1, by simp⟩ :=
  Monoid.exponent_eq_max'_orderOf

/-- A finite abelian group `G` is cyclic if and only if `Monoid.exponent G = Nat.card G`. -/
theorem finiteAbelian_isCyclic_iff_exponent_eq_card (G : Type*) [CommGroup G] [Finite G] :
    IsCyclic G ↔ Monoid.exponent G = Nat.card G :=
  IsCyclic.iff_exponent_eq_card

/-- Variant of `finiteAbelian_isCyclic_iff_exponent_eq_card` for a finite group `G` equipped with
`[IsMulCommutative G]`. -/
theorem finiteAbelian_isCyclic_iff_exponent_eq_card_of_isMulCommutative
    (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    IsCyclic G ↔ Monoid.exponent G = Nat.card G := by
  let acg : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  exact @finiteAbelian_isCyclic_iff_exponent_eq_card G acg ‹_›

/-- Every finite multiplicative subgroup `H` of the unit group `Rˣ` of an integral domain `R`
is cyclic. -/
theorem finiteSubgroup_units_isCyclic_of_isDomain
    (R : Type*) [CommRing R] [IsDomain R] (H : Subgroup Rˣ) [Finite H] :
    IsCyclic H :=
  isCyclic_subgroup_units H

/-- The unit group `Rˣ` of an integral domain `R` with finite unit group is cyclic. -/
theorem finite_units_isCyclic_of_isDomain (R : Type*) [CommRing R] [IsDomain R] [Finite Rˣ] :
    IsCyclic Rˣ :=
  inferInstance

/-- Every finite multiplicative subgroup `H` of the unit group `Kˣ` of a field `K` is cyclic. -/
theorem finiteSubgroup_field_isCyclic
    (K : Type*) [Field K] (H : Subgroup Kˣ) [Finite H] :
    IsCyclic H :=
  finiteSubgroup_units_isCyclic_of_isDomain K H

/-- Every finite multiplicative subgroup of a field `K` embedded via an injective monoid
homomorphism into `K` is cyclic. -/
theorem finiteSubgroup_field_mul_isCyclic
    (K G : Type*) [Field K] [Group G] [Finite G] (f : G →* K) (hf : Function.Injective f) :
    IsCyclic G :=
  isCyclic_of_injective_ringHom f hf

end AbelianAttainment

/-! ### 3. Exponent Divisibility, Product Laws, Extensions, and Exponent-Two Groups -/

section ExponentLaws

/-- Characterizes `Monoid.exponent M ∣ n` via `g ^ n = 1` for all `g : M`. -/
theorem exponent_dvd_iff_forall_pow_eq_one (M : Type*) [Monoid M] {n : ℕ} :
    Monoid.exponent M ∣ n ↔ ∀ g : M, g ^ n = 1 :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one

/-- Characterization of exponent `1` via triviality (`Subsingleton M`). -/
theorem exponent_eq_one_iff_subsingleton (M : Type*) [Monoid M] :
    Monoid.exponent M = 1 ↔ Subsingleton M :=
  Monoid.exp_eq_one_iff

/-- A trivial monoid has exponent `1`. -/
theorem exponent_subsingleton_eq_one (M : Type*) [Monoid M] [Subsingleton M] :
    Monoid.exponent M = 1 :=
  Monoid.exp_eq_one_of_subsingleton

/-- An injective monoid homomorphism `f : M₁ →* M₂` induces
`Monoid.exponent M₁ ∣ Monoid.exponent M₂`. -/
theorem exponent_dvd_of_injective {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (f : M₁ →* M₂) (hf : Function.Injective f) :
    Monoid.exponent M₁ ∣ Monoid.exponent M₂ :=
  Monoid.exponent_dvd_of_monoidHom f hf

/-- The exponent of any subgroup `H ≤ G` divides the exponent of `G`. -/
theorem exponent_subgroup_dvd {G : Type*} [Group G] (H : Subgroup G) :
    Monoid.exponent H ∣ Monoid.exponent G :=
  exponent_dvd_of_injective H.subtype H.subtype_injective

/-- A surjective monoid homomorphism `f : M₁ →* M₂` induces
`Monoid.exponent M₂ ∣ Monoid.exponent M₁`. -/
theorem exponent_dvd_of_surjective {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (f : M₁ →* M₂) (hf : Function.Surjective f) :
    Monoid.exponent M₂ ∣ Monoid.exponent M₁ :=
  MonoidHom.exponent_dvd hf

/-- For a normal subgroup `N ≤ G`, `Monoid.exponent (G ⧸ N)` divides `Monoid.exponent G`. -/
theorem exponent_quotient_dvd {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Monoid.exponent (G ⧸ N) ∣ Monoid.exponent G :=
  Group.exponent_quotient_dvd N

/-- Multiplicative isomorphisms preserve the monoid exponent. -/
theorem exponent_eq_of_mulEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) :
    Monoid.exponent M₁ = Monoid.exponent M₂ :=
  Monoid.exponent_eq_of_mulEquiv e

/-- The exponent of a binary direct product `M₁ × M₂` equals
`Nat.lcm (Monoid.exponent M₁) (Monoid.exponent M₂)`. -/
theorem exponent_prod_eq_lcm (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    Monoid.exponent (M₁ × M₂) = Nat.lcm (Monoid.exponent M₁) (Monoid.exponent M₂) :=
  Monoid.exponent_prod

/-- The exponent of a finite indexed direct product `∀ i, M i` equals the `Finset.lcm`
of the factor exponents. -/
theorem exponent_pi_eq_lcm {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, Monoid (M i)] :
    Monoid.exponent (∀ i, M i) = Finset.univ.lcm (fun i ↦ Monoid.exponent (M i)) :=
  Monoid.exponent_pi

/-- For every group `G`, `Monoid.exponent G` divides `Nat.card G`. -/
theorem exponent_dvd_natCard (G : Type*) [Group G] :
    Monoid.exponent G ∣ Nat.card G :=
  Group.exponent_dvd_nat_card

/-- For a group `G` and a normal subgroup `N : Subgroup G`,
`Monoid.exponent G ∣ Monoid.exponent N * Monoid.exponent (G ⧸ N)`. -/
theorem exponent_extension_dvd_mul {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Monoid.exponent G ∣ Monoid.exponent N * Monoid.exponent (G ⧸ N) := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro g
  have hq : ((g ^ Monoid.exponent (G ⧸ N) : G) : G ⧸ N) = 1 := by
    rw [QuotientGroup.mk_pow]
    exact Monoid.pow_exponent_eq_one (g : G ⧸ N)
  have hmem : g ^ Monoid.exponent (G ⧸ N) ∈ N := (QuotientGroup.eq_one_iff _).mp hq
  rw [mul_comm, pow_mul]
  exact Subgroup.pow_exponent_eq_one hmem

/-- Short-exact-sequence version of `exponent_extension_dvd_mul`: if
`1 → N →[f] E →[g] Q → 1` is exact with `Injective f`, `Surjective g`, and `f.range = g.ker`,
then `Monoid.exponent E ∣ Monoid.exponent N * Monoid.exponent Q`. -/
theorem exponent_exact_dvd_mul {N E Q : Type*} [Group N] [Group E] [Group Q]
    (f : N →* E) (g : E →* Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : f.range = g.ker) :
    Monoid.exponent E ∣ Monoid.exponent N * Monoid.exponent Q := by
  have hN : Monoid.exponent f.range = Monoid.exponent N :=
    (exponent_eq_of_mulEquiv (MonoidHom.ofInjective hf)).symm
  have hQ : Monoid.exponent (E ⧸ g.ker) = Monoid.exponent Q :=
    exponent_eq_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective g hg)
  have hdvd_ker : Monoid.exponent g.ker ∣ Monoid.exponent N := by
    rw [← hN]
    exact exponent_dvd_of_injective
      (Subgroup.inclusion hex.ge) (Subgroup.inclusion_injective hex.ge)
  have hext := exponent_extension_dvd_mul g.ker
  rw [hQ] at hext
  exact hext.trans (mul_dvd_mul_right hdvd_ker _)

/-- Every group `G` in which `g ^ 2 = 1` for all `g : G` is commutative. -/
theorem exponent_dvd_two_isMulCommutative (G : Type*) [Group G] (h : ∀ g : G, g ^ 2 = 1) :
    IsMulCommutative G := by
  refine ⟨⟨fun a b ↦ (Commute.of_orderOf_dvd_two (fun g ↦ ?_) a b).eq⟩⟩
  exact orderOf_dvd_of_pow_eq_one (h g)

/-- Every group `G` of exponent `2` is commutative. -/
theorem exponent_eq_two_isMulCommutative (G : Type*) [Group G] (hG : Monoid.exponent G = 2) :
    IsMulCommutative G :=
  exponent_dvd_two_isMulCommutative G fun g ↦ hG ▸ Monoid.pow_exponent_eq_one g

end ExponentLaws

/-! ### 4. Levi–van der Waerden's Theorem for Burnside Groups of Exponent Three -/

section BurnsideExponentThree

private lemma pow_three_inv_eq_sq {G : Type*} [Group G] (h3 : ∀ x : G, x ^ 3 = 1) (x : G) :
    x⁻¹ = x ^ 2 := by
  apply inv_eq_of_mul_eq_one_left
  simpa [pow_succ] using h3 x

private lemma pow_three_sq_eq_inv {G : Type*} [Group G] (h3 : ∀ x : G, x ^ 3 = 1) (x : G) :
    x ^ 2 = x⁻¹ :=
  (pow_three_inv_eq_sq h3 x).symm

/-- In a group `G` of exponent dividing `3`, every element `x` commutes with every conjugate
`y * x * y⁻¹`. -/
theorem burnsideExponentThree_commute_conj {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    Commute x (y * x * y⁻¹) := by
  have hxy : x * y * x = y⁻¹ * x⁻¹ * y⁻¹ := by
    have hpow := h3 (x * y)
    rw [pow_three] at hpow
    have hmul : (x * y * x) * (y * x * y) = 1 := by
      simpa only [mul_assoc] using hpow
    have hinv : y⁻¹ * x⁻¹ * y⁻¹ = (y * x * y)⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [hinv]
    exact eq_inv_of_mul_eq_one_left hmul
  have hxy' : x * y⁻¹ * x = y * x⁻¹ * y := by
    have hpow := h3 (x * y⁻¹)
    rw [pow_three] at hpow
    have hmul : (x * y⁻¹ * x) * (y⁻¹ * x * y⁻¹) = 1 := by
      simpa only [mul_assoc] using hpow
    have hinv : y * x⁻¹ * y = (y⁻¹ * x * y⁻¹)⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv]
    exact eq_inv_of_mul_eq_one_left hmul
  have hy2 : y⁻¹ * y⁻¹ = y := by
    rw [← pow_two, pow_three_sq_eq_inv h3 y⁻¹, inv_inv]
  have hy2' : y * y = y⁻¹ := by
    rw [← pow_two, pow_three_sq_eq_inv h3 y]
  rw [commute_iff_eq]
  calc
    x * (y * x * y⁻¹) = (x * y * x) * y⁻¹ := by simp only [mul_assoc]
    _ = (y⁻¹ * x⁻¹ * y⁻¹) * y⁻¹ := by rw [hxy]
    _ = y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) := by simp only [mul_assoc]
    _ = y⁻¹ * x⁻¹ * y := by rw [hy2]
    _ = (y * y) * x⁻¹ * y := by rw [hy2']
    _ = y * (y * x⁻¹ * y) := by simp only [mul_assoc]
    _ = y * (x * y⁻¹ * x) := by rw [hxy']
    _ = (y * x * y⁻¹) * x := by simp only [mul_assoc]

/-- Left $2$-Engel identity in a group of exponent dividing `3`: `[x, [x, y]] = 1`. -/
theorem burnsideExponentThree_twoEngel_left {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    ⁅x, ⁅x, y⁆⁆ = 1 := by
  have hcomm : Commute x (y * x * y⁻¹) := burnsideExponentThree_commute_conj h3 x y
  have hcomm_inv : Commute x (y * x * y⁻¹)⁻¹ := hcomm.inv_right
  have hcomm' : Commute x (x * (y * x * y⁻¹)⁻¹) :=
    (Commute.refl x).mul_right hcomm_inv
  have hcomm_eq : Commute x ⁅x, y⁆ := by
    simpa only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc] using hcomm'
  exact commutatorElement_eq_one_iff_commute.mpr hcomm_eq

/-- Right $2$-Engel identity in a group of exponent dividing `3`: `[[x, y], y] = 1`. -/
theorem burnsideExponentThree_twoEngel_right {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    ⁅⁅x, y⁆, y⁆ = 1 := by
  have hcomm : Commute y (x * y * x⁻¹) := burnsideExponentThree_commute_conj h3 y x
  have hcomm' : Commute y ((x * y * x⁻¹) * y⁻¹) :=
    hcomm.mul_right (Commute.inv_right (Commute.refl y))
  have hcomm_eq : Commute ⁅x, y⁆ y := by
    simpa only [commutatorElement_def, mul_assoc] using hcomm'.symm
  exact commutatorElement_eq_one_iff_commute.mpr hcomm_eq

/-- Conjugate-commutativity form of Levi's lemma: in a group of exponent dividing `3`,
`x` commutes with `y * x * y⁻¹` and `y⁻¹ * x * y`. -/
theorem burnsideExponentThree_commute_sq_conj {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    Commute x (y⁻¹ * x * y) := by
  simpa only [inv_inv] using burnsideExponentThree_commute_conj h3 x y⁻¹

private lemma commutatorElement_mem_normalClosure_left {G : Type*} [Group G] {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (g : G) :
    ⁅a, g⁆ ∈ Subgroup.normalClosure ({x} : Set G) := by
  have hnorm : (Subgroup.normalClosure ({x} : Set G)).Normal := inferInstance
  simpa only [commutatorElement_def, mul_assoc] using
    mul_mem ha (hnorm.conj_mem a⁻¹ (inv_mem ha) g)

private lemma twoEngel_commute_commutatorElement_right {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (x y : G) :
    Commute ⁅x, y⁆ y :=
  commutatorElement_eq_one_iff_commute.mp (h2 x y)

private lemma twoEngel_isMulCommutative_normalClosure_singleton {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (x : G) :
    IsMulCommutative ↥(Subgroup.normalClosure ({x} : Set G)) := by
  refine Subgroup.isMulCommutative_closure fun a ha b hb _ ↦ ?_
  obtain ⟨u, hu, ⟨g, rfl⟩⟩ := by
    simpa only [Group.mem_conjugatesOfSet_iff, Set.mem_singleton_iff, isConj_iff] using ha
  obtain ⟨v, hv, ⟨h, rfl⟩⟩ := by
    simpa only [Group.mem_conjugatesOfSet_iff, Set.mem_singleton_iff, isConj_iff] using hb
  rw [hu, hv]
  have h1 : Commute x (g⁻¹ * h * x * (g⁻¹ * h)⁻¹) := by
    have hcomm :=
      ((twoEngel_commute_commutatorElement_right h2 (g⁻¹ * h) x).mul_left (Commute.refl x)).symm
    rwa [← conj_eq_commutatorElement_mul, MulAut.conj_apply] at hcomm
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc, mul_inv_cancel_left,
    mul_inv_rev, inv_inv, mul_inv_cancel, mul_one] using h1.map (MulAut.conj g).toMonoidHom

private lemma twoEngel_commute_of_mem_normalClosure_singleton {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a b : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G))
    (hb : b ∈ Subgroup.normalClosure ({x} : Set G)) : Commute a b := by
  have _ : IsMulCommutative ↥(Subgroup.normalClosure ({x} : Set G)) :=
    twoEngel_isMulCommutative_normalClosure_singleton h2 x
  exact congrArg Subtype.val
    (mul_comm' (⟨a, ha⟩ : ↥(Subgroup.normalClosure ({x} : Set G))) ⟨b, hb⟩)

private lemma twoEngel_commutatorElement_mul_left_of_mem_normalClosure {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a b : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G))
    (hb : b ∈ Subgroup.normalClosure ({x} : Set G)) (g : G) :
    ⁅a * b, g⁆ = ⁅a, g⁆ * ⁅b, g⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    (twoEngel_commute_of_mem_normalClosure_singleton h2 ha
      (commutatorElement_mem_normalClosure_left hb g)).eq,
    mul_inv_cancel_right]
  exact (twoEngel_commute_of_mem_normalClosure_singleton h2
    (commutatorElement_mem_normalClosure_left hb g)
    (commutatorElement_mem_normalClosure_left ha g)).eq

private lemma twoEngel_commutatorElement_inv_left_of_mem_normalClosure {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (g : G) :
    ⁅a⁻¹, g⁆ = ⁅a, g⁆⁻¹ := by
  apply mul_left_cancel (a := ⁅a, g⁆)
  rw [mul_inv_cancel,
    ← twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 ha (inv_mem ha) g,
    mul_inv_cancel, commutatorElement_one_left]

private lemma twoEngel_commutatorElement_mul_right_of_mem_normalClosure {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅a, y * z⁆ = ⁅a, y⁆ * ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ := by
  have haz := commutatorElement_mem_normalClosure_left ha z
  have hconj : y * ⁅a, z⁆ * y⁻¹ = ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ := by
    calc y * ⁅a, z⁆ * y⁻¹
      _ = MulAut.conj y ⁅a, z⁆ := rfl
      _ = ⁅y, ⁅a, z⁆⁆ * ⁅a, z⁆ := conj_eq_commutatorElement_mul
      _ = ⁅⁅a, z⁆, y⁆⁻¹ * ⁅a, z⁆ := by rw [commutatorElement_inv]
      _ = ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ :=
        (twoEngel_commute_of_mem_normalClosure_singleton h2
          (inv_mem (commutatorElement_mem_normalClosure_left haz y)) haz).eq
  calc ⁅a, y * z⁆
    _ = ⁅a, y⁆ * (y * ⁅a, z⁆ * y⁻¹) := by
      simp only [commutatorElement_mul_right_eq_mul_conj, mul_assoc]
    _ = ⁅a, y⁆ * ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ := by rw [hconj, ← mul_assoc]

private lemma twoEngel_expand {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅⁅a, y⁆, z⁆ * ⁅⁅⁅a, y⁆, z⁆, y⁆⁻¹ * ⁅⁅a, z⁆, y⁆ *
      (⁅⁅⁅⁅a, z⁆, y⁆, z⁆, y⁆ * ⁅⁅⁅a, z⁆, y⁆, z⁆⁻¹) = 1 := by
  have hay := commutatorElement_mem_normalClosure_left ha y
  have haz := commutatorElement_mem_normalClosure_left ha z
  have hazy := commutatorElement_mem_normalClosure_left haz y
  have h1 : ⁅⁅a, y * z⁆, y * z⁆ = 1 := h2 a (y * z)
  rw [twoEngel_commutatorElement_mul_right_of_mem_normalClosure h2 ha y z,
    twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 (mul_mem hay haz) (inv_mem hazy)
      (y * z),
    twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 hay haz (y * z),
    twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hazy (y * z),
    twoEngel_commutatorElement_mul_right_of_mem_normalClosure h2 hay y z,
    twoEngel_commutatorElement_mul_right_of_mem_normalClosure h2 haz y z,
    twoEngel_commutatorElement_mul_right_of_mem_normalClosure h2 hazy y z] at h1
  have hyy : ∀ w : G, ⁅⁅w, y⁆, y⁆ = 1 := fun w ↦ h2 w y
  have hzz : ∀ w : G, ⁅⁅w, z⁆, z⁆ = 1 := fun w ↦ h2 w z
  simpa only [hyy, hzz, commutatorElement_one_left, inv_one, one_mul, mul_one,
    mul_inv_rev, inv_inv] using h1

private lemma twoEngel_commutatorElement_triple_sandwich {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅⁅⁅a, y⁆, z⁆, y⁆ = 1 := by
  have hyy : ∀ w : G, ⁅⁅w, y⁆, y⁆ = 1 := fun w ↦ h2 w y
  have hzz : ∀ w : G, ⁅⁅w, z⁆, z⁆ = 1 := fun w ↦ h2 w z
  have h_apply_y : ∀ {b : G} (_ : b ∈ Subgroup.normalClosure ({x} : Set G)),
      ⁅⁅⁅b, y⁆, z⁆, y⁆ * ⁅⁅⁅⁅b, z⁆, y⁆, z⁆, y⁆⁻¹ = 1 := by
    intro b hb
    have hbyz := commutatorElement_mem_normalClosure_left
      (commutatorElement_mem_normalClosure_left hb y) z
    have hbzy := commutatorElement_mem_normalClosure_left
      (commutatorElement_mem_normalClosure_left hb z) y
    have hbyzy := commutatorElement_mem_normalClosure_left hbyz y
    have hbzyz := commutatorElement_mem_normalClosure_left hbzy z
    have hbzyzy := commutatorElement_mem_normalClosure_left hbzyz y
    have hexp := congrArg (fun u ↦ ⁅u, y⁆) (twoEngel_expand h2 hb y z)
    rw [commutatorElement_one_left,
      twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2
        (mul_mem (mul_mem hbyz (inv_mem hbyzy)) hbzy) (mul_mem hbzyzy (inv_mem hbzyz)) y,
      twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2
        (mul_mem hbyz (inv_mem hbyzy)) hbzy y,
      twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 hbyz (inv_mem hbyzy) y,
      twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hbyzy y,
      twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 hbzyzy (inv_mem hbzyz) y,
      twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hbzyz y] at hexp
    simpa only [hyy, mul_one, one_mul, inv_one] using hexp
  have h4 := h_apply_y (commutatorElement_mem_normalClosure_left ha z)
  rw [hzz a, commutatorElement_one_left, commutatorElement_one_left, commutatorElement_one_left,
    inv_one, mul_one] at h4
  simpa only [h4, inv_one, mul_one] using h_apply_y ha

private lemma twoEngel_commutatorElement_anticomm_of_mem_normalClosure {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅⁅a, y⁆, z⁆ * ⁅⁅a, z⁆, y⁆ = 1 := by
  have hexp := twoEngel_expand h2 ha y z
  rw [twoEngel_commutatorElement_triple_sandwich h2 ha y z,
    twoEngel_commutatorElement_triple_sandwich h2 ha z y,
    commutatorElement_one_left, inv_one, mul_one, mul_one, mul_one] at hexp
  exact hexp

private lemma twoEngel_commutatorElement_rotate {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅b, c⁆, a⁆ := by
  have hrot : ∀ x y z : G, ⁅⁅x, y⁆, z⁆ = ⁅⁅z, x⁆, y⁆ := fun x y z ↦ by
    have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton x)
    have hxz := commutatorElement_mem_normalClosure_left hx z
    rw [mul_eq_one_iff_eq_inv.mp
        (twoEngel_commutatorElement_anticomm_of_mem_normalClosure h2 hx y z),
      ← twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hxz y, commutatorElement_inv]
  rw [hrot a b c, hrot c a b]

private lemma twoEngel_commutatorElement_quadruple_sq {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (x w z y : G) :
    ⁅⁅⁅x, w⁆, z⁆, y⁆ ^ 2 = 1 := by
  have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
    Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hxw := commutatorElement_mem_normalClosure_left hx w
  have hxwz := commutatorElement_mem_normalClosure_left hxw z
  have hxy := commutatorElement_mem_normalClosure_left hx y
  have hxz := commutatorElement_mem_normalClosure_left hx z
  have hxzy := commutatorElement_mem_normalClosure_left hxz y
  have hanti := twoEngel_commutatorElement_anticomm_of_mem_normalClosure h2 hx (y * z) w
  rw [twoEngel_commutatorElement_mul_right_of_mem_normalClosure h2 hx y z,
    twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 (mul_mem hxy hxz) (inv_mem hxzy) w,
    twoEngel_commutatorElement_mul_left_of_mem_normalClosure h2 hxy hxz w,
    twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hxzy w,
    twoEngel_commutatorElement_mul_right_of_mem_normalClosure h2 hxw y z] at hanti
  have heq_quad : ⁅⁅⁅x, z⁆, y⁆, w⁆ = ⁅⁅⁅x, w⁆, z⁆, y⁆ := by
    rw [mul_eq_one_iff_eq_inv.mp
        (twoEngel_commutatorElement_anticomm_of_mem_normalClosure h2 hxz y w),
      mul_eq_one_iff_eq_inv.mp
        (twoEngel_commutatorElement_anticomm_of_mem_normalClosure h2 hx z w),
      twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hxwz y, inv_inv]
  rw [heq_quad] at hanti
  have hxzw := commutatorElement_mem_normalClosure_left hxz w
  have hxwy := commutatorElement_mem_normalClosure_left hxw y
  have hxwzy := commutatorElement_mem_normalClosure_left hxwz y
  have hcomm1 := (twoEngel_commute_of_mem_normalClosure_singleton h2 hxzw hxwy).eq
  have hcomm2 := (twoEngel_commute_of_mem_normalClosure_singleton h2 (inv_mem hxwzy) hxwy).eq
  have hcomm4 := (twoEngel_commute_of_mem_normalClosure_singleton h2 (inv_mem hxwzy) hxwz).eq
  have hrearr : ⁅⁅x, y⁆, w⁆ * ⁅⁅x, z⁆, w⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ *
      (⁅⁅x, w⁆, y⁆ * ⁅⁅x, w⁆, z⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹) =
      (⁅⁅x, y⁆, w⁆ * ⁅⁅x, w⁆, y⁆) * (⁅⁅x, z⁆, w⁆ * ⁅⁅x, w⁆, z⁆) * (⁅⁅⁅x, w⁆, z⁆, y⁆ ^ 2)⁻¹ := by
    rw [sq, mul_inv_rev]
    calc ⁅⁅x, y⁆, w⁆ * ⁅⁅x, z⁆, w⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ *
          (⁅⁅x, w⁆, y⁆ * ⁅⁅x, w⁆, z⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹)
      _ = ⁅⁅x, y⁆, w⁆ * ⁅⁅x, z⁆, w⁆ * (⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ * ⁅⁅x, w⁆, y⁆) *
          ⁅⁅x, w⁆, z⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ := by simp only [mul_assoc]
      _ = ⁅⁅x, y⁆, w⁆ * (⁅⁅x, z⁆, w⁆ * ⁅⁅x, w⁆, y⁆) *
          (⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ * ⁅⁅x, w⁆, z⁆) * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ := by
        rw [hcomm2]; simp only [mul_assoc]
      _ = (⁅⁅x, y⁆, w⁆ * ⁅⁅x, w⁆, y⁆) * (⁅⁅x, z⁆, w⁆ * ⁅⁅x, w⁆, z⁆) *
          (⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹) := by
        rw [hcomm1, hcomm4]; simp only [mul_assoc]
  rwa [hrearr, twoEngel_commutatorElement_anticomm_of_mem_normalClosure h2 hx y w,
    twoEngel_commutatorElement_anticomm_of_mem_normalClosure h2 hx z w,
    one_mul, one_mul, inv_eq_one] at hanti

private lemma twoEngel_commutatorElement_pow_three {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ^ 3 = 1 := by
  have hterm : ∀ x y z : G, x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹ = ⁅⁅x, y⁆, z⁆⁻¹ := fun x y z ↦ by
    have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton x)
    have hxy := commutatorElement_mem_normalClosure_left hx y
    rw [twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hx y,
      twoEngel_commutatorElement_inv_left_of_mem_normalClosure h2 hxy z,
      (twoEngel_commute_of_mem_normalClosure_singleton h2 hx
        (inv_mem (commutatorElement_mem_normalClosure_left hxy z))).eq,
      mul_inv_cancel_right]
  have hhw' :
      (a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹) * (c * ⁅⁅c⁻¹, a⁆, b⁆ * c⁻¹) *
        (b * ⁅⁅b⁻¹, c⁆, a⁆ * b⁻¹) = 1 := by
    simpa only [mul_assoc] using conj_commutatorElement_left_commutatorElement_mul a b c
  rw [hterm a b c, hterm c a b, hterm b c a] at hhw'
  have hbc := (twoEngel_commutatorElement_rotate h2 a b c).symm
  have hca : ⁅⁅c, a⁆, b⁆ = ⁅⁅a, b⁆, c⁆ := by
    rw [← twoEngel_commutatorElement_rotate h2 b c a, hbc]
  rw [hca, hbc] at hhw'
  refine inv_eq_one.mp ?_
  rw [pow_three, mul_inv_rev, mul_inv_rev]
  exact hhw'

private lemma twoEngel_commutatorElement_mem_center {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro d
  suffices h : ⁅⁅⁅a, b⁆, c⁆, d⁆ = 1 from (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  have hsq := twoEngel_commutatorElement_quadruple_sq h2 a b c d
  have hcube := twoEngel_commutatorElement_pow_three h2 ⁅a, b⁆ c d
  calc ⁅⁅⁅a, b⁆, c⁆, d⁆
    _ = ⁅⁅⁅a, b⁆, c⁆, d⁆ ^ (1 + 2) * (⁅⁅⁅a, b⁆, c⁆, d⁆ ^ 2)⁻¹ := by
      rw [pow_add, pow_one, mul_inv_cancel_right]
    _ = 1 := by rw [hcube, hsq, inv_one, mul_one]

private lemma twoEngel_lowerCentralSeries_three_eq_bot {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  refine Subgroup.lowerCentralSeries_succ_eq_bot _ ?_
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
    _root_.commutator_def, Subgroup.commutator_le]
  rintro x hx y -
  refine Subgroup.closure_induction (fun _ ⟨a, _, b, _, h⟩ ↦
      h ▸ twoEngel_commutatorElement_mem_center h2 a b y)
    (by rw [commutatorElement_one_left]; exact one_mem _)
    (fun u v _ _ ihu ihv ↦ ?_) (fun u _ ihu ↦ ?_) hx
  · rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp ihv u,
      mul_inv_cancel_right]
    exact mul_mem ihv ihu
  · have hcent : ⁅u, y⁆⁻¹ ∈ Subgroup.center G := inv_mem ihu
    rw [commutatorElement_inv_left, ← commutatorElement_inv u y,
      Subgroup.mem_center_iff.mp hcent u⁻¹, inv_mul_cancel_right]
    exact hcent

private lemma twoEngel_isNilpotent {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) :
    Group.IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, twoEngel_lowerCentralSeries_three_eq_bot h2⟩

private lemma twoEngel_nilpotencyClass_le_three {G : Type*} [Group G]
    (h2 : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) :
    Group.nilpotencyClass G ≤ 3 := by
  have _ : Group.IsNilpotent G := twoEngel_isNilpotent h2
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (twoEngel_lowerCentralSeries_three_eq_bot h2)

/-- Cyclic invariance of triple commutators in a group of exponent dividing `3`:
`[[a, b], c] = [[b, c], a]`. -/
theorem burnsideExponentThree_commutator_rotate {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅b, c⁆, a⁆ :=
  twoEngel_commutatorElement_rotate (burnsideExponentThree_twoEngel_right h3) a b c

/-- Every triple commutator `[[a, b], c]` in a group of exponent dividing `3` lies in the
center `Subgroup.center G`. -/
theorem burnsideExponentThree_tripleCommutator_mem_center {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center G :=
  twoEngel_commutatorElement_mem_center (burnsideExponentThree_twoEngel_right h3) a b c

/-- Every triple commutator `[[a, b], c]` in a group of exponent dividing `3` satisfies
`[[a, b], c] ^ 3 = 1`. -/
theorem burnsideExponentThree_tripleCommutator_pow_three {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ^ 3 = 1 :=
  h3 _

/-- In a group `G` of exponent dividing `3`, the third term of the lower central series vanishes:
`(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥`. -/
theorem burnsideExponentThree_lowerCentralSeries_three_eq_bot {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ :=
  twoEngel_lowerCentralSeries_three_eq_bot (burnsideExponentThree_twoEngel_right h3)

/-- Every group `G` of exponent dividing `3` is nilpotent of nilpotency class at most `3`. -/
theorem burnsideExponentThree_nilpotencyClass_le_three {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) :
    Group.nilpotencyClass G ≤ 3 :=
  twoEngel_nilpotencyClass_le_three (burnsideExponentThree_twoEngel_right h3)

/-- **Levi–van der Waerden theorem (nilpotency and class-$3$ part)**: every group `G` satisfying
`∀ x : G, x ^ 3 = 1` is nilpotent (`Group.IsNilpotent G`), has nilpotency class at most `3`,
satisfies `(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥`, and satisfies `[x, [x, y]] = 1` and
`[[x, y], y] = 1` for all `x, y : G`. -/
theorem burnsideExponentThree_nilpotentClassThree (G : Type*) [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) :
    Group.IsNilpotent G ∧
    Group.nilpotencyClass G ≤ 3 ∧
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ∧
    (∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1 ∧ ⁅⁅x, y⁆, y⁆ = 1) := by
  have h2 := burnsideExponentThree_twoEngel_right h3
  exact ⟨twoEngel_isNilpotent h2,
    twoEngel_nilpotencyClass_le_three h2,
    twoEngel_lowerCentralSeries_three_eq_bot h2,
    fun x y ↦ ⟨burnsideExponentThree_twoEngel_left h3 x y, h2 x y⟩⟩

/-- Corollary of `burnsideExponentThree_nilpotentClassThree` stated for `Monoid.exponent G = 3`. -/
theorem burnsideExponentThree_nilpotentClassThree_of_exponent_eq_three (G : Type*) [Group G]
    (hG : Monoid.exponent G = 3) :
    Group.IsNilpotent G ∧
    Group.nilpotencyClass G ≤ 3 ∧
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ∧
    (∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1 ∧ ⁅⁅x, y⁆, y⁆ = 1) :=
  burnsideExponentThree_nilpotentClassThree G fun x ↦ hG ▸ Monoid.pow_exponent_eq_one x

private lemma finite_of_fg_nilpotent_aux (c : ℕ) :
    ∀ (G : Type*) [Group G] [Group.IsNilpotent G],
      Group.nilpotencyClass G ≤ c → Group.FG G → (∀ x : G, IsOfFinOrder x) → Finite G := by
  induction c with
  | zero =>
    intro G _ _ hcl _ _
    have hbot : (⊤ : Subgroup G) = ⊥ :=
      Subgroup.lowerCentralSeries_zero (⊤ : Subgroup G) ▸
        (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl)
    have _ : Subsingleton G := ⟨fun x y ↦
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top y)).symm⟩
    infer_instance
  | succ c ih =>
    intro G _ _ hcl hfg htor
    let Z := Subgroup.center G
    have hQ_cl : Group.nilpotencyClass (G ⧸ Z) ≤ c := by
      have hcl' : Group.nilpotencyClass G - 1 ≤ c := Nat.sub_le_iff_le_add.mpr hcl
      simpa only [Z, Group.nilpotencyClass_quotient_center] using hcl'
    have hQ_fg : Group.FG (G ⧸ Z) := QuotientGroup.fg Z
    have hQ_tor : ∀ q : G ⧸ Z, IsOfFinOrder q := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact MonoidHom.isOfFinOrder (QuotientGroup.mk' Z) (htor g)
    have hQ_fin : Finite (G ⧸ Z) := ih (G ⧸ Z) hQ_cl hQ_fg hQ_tor
    have hZ_fi : Z.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hZ_fg : Group.FG Z := Z.fg_of_index_ne_zero
    let acg : CommGroup Z :=
      { (inferInstance : Group Z) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }
    have hZ_tor : IsMulTorsion Z := fun a ↦ Submonoid.isOfFinOrder_coe.mp (htor a.1)
    have hZ_fin : Finite Z := @CommGroup.finite_of_fg_isMulTorsion Z acg hZ_fg hZ_tor
    exact Finite.of_subgroup_quotient Z

/-- Every finitely generated nilpotent torsion group is finite. -/
theorem nilpotent_finite_of_fg_isMulTorsion (G : Type*) [Group G] [Group.FG G]
    [Group.IsNilpotent G] (htor : ∀ x : G, IsOfFinOrder x) :
    Finite G :=
  finite_of_fg_nilpotent_aux (Group.nilpotencyClass G) G le_rfl inferInstance htor

/-- **Burnside's finiteness theorem for exponent $3$ (Levi–van der Waerden)**: every finitely
generated group `G` satisfying `∀ x : G, x ^ 3 = 1` is finite. -/
theorem burnsideExponentThree_finite_of_fg (G : Type*) [Group G] [Group.FG G]
    (h3 : ∀ x : G, x ^ 3 = 1) :
    Finite G := by
  have hnil := (burnsideExponentThree_nilpotentClassThree G h3).1
  exact nilpotent_finite_of_fg_isMulTorsion G fun x ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, h3 x⟩

/-- Corollary of `burnsideExponentThree_finite_of_fg` stated for `Monoid.exponent G = 3`. -/
theorem burnsideExponentThree_finite_of_fg_exponent_eq_three (G : Type*) [Group G] [Group.FG G]
    (hG : Monoid.exponent G = 3) :
    Finite G :=
  burnsideExponentThree_finite_of_fg G fun x ↦ hG ▸ Monoid.pow_exponent_eq_one x

end BurnsideExponentThree

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Witness 1 (`Multiplicative (ZMod 6)`): a finite cyclic group of order `6` and exponent `6`,
realizing `finiteAbelian_isCyclic_iff_exponent_eq_card` and `abelian_exists_orderOf_eq_exponent`. -/
theorem exponent_witness_multiplicative_zmod_six :
    IsCyclic (Multiplicative (ZMod 6)) ∧
    Monoid.exponent (Multiplicative (ZMod 6)) = 6 ∧
    Nat.card (Multiplicative (ZMod 6)) = 6 ∧
    ∃ g : Multiplicative (ZMod 6),
      orderOf g = Monoid.exponent (Multiplicative (ZMod 6)) := by
  have hcyc : IsCyclic (Multiplicative (ZMod 6)) := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hexp : Monoid.exponent (Multiplicative (ZMod 6)) = 6 := by
    have hiff := (finiteAbelian_isCyclic_iff_exponent_eq_card (Multiplicative (ZMod 6))).mp hcyc
    exact hiff.trans hcard
  exact ⟨hcyc, hexp, hcard, abelian_exists_orderOf_eq_exponent (Multiplicative (ZMod 6))⟩

/-- Witness 2 (`Multiplicative (ZMod 2 × ZMod 2)`): a finite abelian non-cyclic group of order
`4` and exponent `2`, illustrating `Monoid.exponent G < Nat.card G` and exponent-two
commutativity. -/
theorem exponent_witness_klein_four :
    IsMulCommutative (Multiplicative (ZMod 2 × ZMod 2)) ∧
    ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) ∧
    Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) = 2 ∧
    Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
  have hcomm : IsMulCommutative (Multiplicative (ZMod 2 × ZMod 2)) := inferInstance
  have hexp : Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
    rw [Monoid.exponent_multiplicative, AddMonoid.exponent_prod]
    simp only [ZMod.exponent]
    decide
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hnc : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
    rw [finiteAbelian_isCyclic_iff_exponent_eq_card, hexp, hcard]
    decide
  exact ⟨hcomm, hnc, hexp, hcard⟩

/-- Witness 3 (`Equiv.Perm (Fin 3)`): a non-abelian finite group with
`Monoid.exponent (Equiv.Perm (Fin 3)) = 6 = Nat.card (Equiv.Perm (Fin 3))`, showing that
commutativity is essential in `finiteAbelian_isCyclic_iff_exponent_eq_card` and witnessing
equality in `exponent_extension_dvd_mul` for a normal cyclic subgroup of order `3`. -/
theorem exponent_witness_perm_fin_three :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
    ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
    Monoid.exponent (Equiv.Perm (Fin 3)) = 6 ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    ∃ (N : Subgroup (Equiv.Perm (Fin 3))) (_ : N.Normal),
      Monoid.exponent N * Monoid.exponent (Equiv.Perm (Fin 3) ⧸ N) =
        Monoid.exponent (Equiv.Perm (Fin 3)) := by
  have hnc_comm : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro h
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by decide
    exact hne (h.is_comm.comm _ _)
  have hnc_cyc : ¬ IsCyclic (Equiv.Perm (Fin 3)) := fun h ↦
    hnc_comm IsCyclic.isMulCommutative
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have h2_ord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
    refine orderOf_eq_prime ?_ (by decide)
    decide
  have h3_ord : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 := by
    refine orderOf_eq_prime ?_ (by decide)
    decide
  have hexp : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
    have hd2 : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
      have h := Monoid.order_dvd_exponent (Equiv.swap (0 : Fin 3) 1)
      rwa [h2_ord] at h
    have hd3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
      have h := Monoid.order_dvd_exponent (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
      rwa [h3_ord] at h
    have h6 : 6 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd2 hd3
    have hdvd : Monoid.exponent (Equiv.Perm (Fin 3)) ∣ 6 :=
      hcard ▸ exponent_dvd_natCard (Equiv.Perm (Fin 3))
    exact Nat.dvd_antisymm hdvd h6
  let N : Subgroup (Equiv.Perm (Fin 3)) :=
    Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
  have hN_card : Nat.card N = 3 := by
    rw [Nat.card_zpowers, h3_ord]
  have hN_index : N.index = 2 := by
    have hmul := N.card_mul_index
    rw [hN_card, hcard] at hmul
    omega
  have hN_norm : N.Normal := Subgroup.normal_of_index_eq_two hN_index
  have hN_cyc : IsCyclic N := Subgroup.isCyclic_zpowers _
  have hN_exp : Monoid.exponent N = 3 := by
    let _ : CommGroup N := IsCyclic.commGroup
    have hiff := (finiteAbelian_isCyclic_iff_exponent_eq_card N).mp hN_cyc
    exact hiff.trans hN_card
  have hquot_card : Nat.card (Equiv.Perm (Fin 3) ⧸ N) = 2 := by
    rw [← Subgroup.index_eq_card]
    exact hN_index
  have hquot_cyc : IsCyclic (Equiv.Perm (Fin 3) ⧸ N) :=
    isCyclic_of_prime_card (p := 2) hquot_card
  have hquot_exp : Monoid.exponent (Equiv.Perm (Fin 3) ⧸ N) = 2 := by
    let _ : CommGroup (Equiv.Perm (Fin 3) ⧸ N) := IsCyclic.commGroup
    have hiff := (finiteAbelian_isCyclic_iff_exponent_eq_card
      (Equiv.Perm (Fin 3) ⧸ N)).mp hquot_cyc
    exact hiff.trans hquot_card
  refine ⟨hnc_comm, hnc_cyc, hexp, hcard, N, hN_norm, ?_⟩
  rw [hN_exp, hquot_exp, hexp]

/-- Witness 4 (`TauCeti.HeisenbergGroup (ZMod 3)`): a non-abelian finite group of order `27`
and exponent `3`, providing a non-vacuity witness for Levi–van der Waerden's theorem with
exact nilpotency class `2`. -/
theorem exponent_witness_heisenberg_zmod_three :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) ∧
    Monoid.exponent (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ∧
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 ∧
    Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) ∧
    Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) = 2 := by
  have hnc : ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) := by
    intro h
    have hne : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) * ⟨0, 1, 0⟩ ≠
        ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by
      intro heq
      have hz := congrArg TauCeti.HeisenbergGroup.z heq
      simp only [TauCeti.HeisenbergGroup.mul_z, zero_add, mul_one, mul_zero] at hz
      exact one_ne_zero hz
    exact hne (h.is_comm.comm _ _)
  have hpow3 : ∀ a : TauCeti.HeisenbergGroup (ZMod 3), a ^ 3 = 1 := by
    intro a
    rw [TauCeti.HeisenbergGroup.pow_eq]
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h3c : ((Nat.choose 3 2 : ℕ) : ZMod 3) = 0 := by decide
    ext <;> simp only [nsmul_eq_mul, Nat.cast_ofNat, h3, zero_mul, h3c, add_zero,
      TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
      TauCeti.HeisenbergGroup.one_z]
  have hexp : Monoid.exponent (TauCeti.HeisenbergGroup (ZMod 3)) = 3 := by
    have hdvd : Monoid.exponent (TauCeti.HeisenbergGroup (ZMod 3)) ∣ 3 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one hpow3
    have hgt : 1 < Monoid.exponent (TauCeti.HeisenbergGroup (ZMod 3)) := by
      have _ : Nontrivial (TauCeti.HeisenbergGroup (ZMod 3)) :=
        ⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.x h)⟩⟩
      exact Monoid.one_lt_exponent
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · omega
    · exact h3
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
    decide
  have hnil : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) :=
    (burnsideExponentThree_nilpotentClassThree (TauCeti.HeisenbergGroup (ZMod 3)) hpow3).1
  have hcl_le : Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) ≤ 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
    refine Subgroup.lowerCentralSeries_succ_eq_bot _ ?_
    rw [Subgroup.top_lowerCentralSeries_one, TauCeti.HeisenbergGroup.commutator_eq_zAxis]
    exact TauCeti.HeisenbergGroup.zAxis_le_center
  have hcl_gt : ¬ Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) ≤ 1 := by
    rw [Group.IsNilpotent.nilpotencyClass_le_one_iff]
    exact hnc
  have hcl : Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) = 2 := by omega
  exact ⟨hnc, hexp, hcard, hnil, hcl⟩

/-- Witness 5 (`(ZMod 7)ˣ`): the unit group of the finite field `ZMod 7` is cyclic of order
`6` and exponent `6`, witnessing `finiteSubgroup_field_isCyclic` and
`finite_units_isCyclic_of_isDomain`. -/
theorem exponent_witness_zmod_seven_units :
    IsCyclic (ZMod 7)ˣ ∧
    Monoid.exponent (ZMod 7)ˣ = 6 ∧
    Nat.card (ZMod 7)ˣ = 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcyc : IsCyclic (ZMod 7)ˣ := finite_units_isCyclic_of_isDomain (ZMod 7)
  have hcard : Nat.card (ZMod 7)ˣ = 6 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units 7]
  have hexp : Monoid.exponent (ZMod 7)ˣ = 6 := by
    have hiff := (finiteAbelian_isCyclic_iff_exponent_eq_card (ZMod 7)ˣ).mp hcyc
    exact hiff.trans hcard
  exact ⟨hcyc, hexp, hcard⟩

end Witnesses

end GroupTheory.ExponentSpectrumSpan
