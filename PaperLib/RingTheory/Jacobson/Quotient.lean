module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.RingTheory.Jacobson.Basic

import Mathlib.RingTheory.Artinian.Module

/-!
# Unit, Regularity, and Zero-Divisor Reflection Modulo the Jacobson Radical

Over an arbitrary (not necessarily commutative) ring `R`, `Ring.jacobson R` denotes the Jacobson
radical. Building on the elementwise characterization and local quotient map
`TauCeti.Ring.isLocalHom_mk_jacobson` from `TauCeti.RingTheory.Jacobson.Basic`, this module
establishes three families of quotient-reflection results:

* **Coset sum non-invertibility**: over any ring `R` and two-sided ideal `I`, if `2 + I` is not a
  unit in `R ⧸ I` and `x - y ∈ I`, then `x + y` is not a unit in `R`
  (`Ideal.not_isUnit_add_of_sub_mem_of_not_isUnit_two`).
* **Local homomorphisms, unit reflection, and nontriviality**: a ring homomorphism `g : R →+* S`
  that reflects units (`IsLocalHom g`) has kernel contained in `Ring.jacobson R`, and for
  surjective homomorphisms this condition is both necessary and sufficient
  (`Ring.isLocalHom_iff_ker_le_jacobson`). In particular, for any two-sided ideal
  `I ≤ Ring.jacobson R`, the quotient map `Ideal.Quotient.mk I : R →+* R ⧸ I` is a local
  homomorphism and reflects and preserves units and coset sums/products of units, while for any
  left ideal `I ≤ Ring.jacobson R` the quotient `R ⧸ I` reflects and preserves both `Nontrivial`
  and `Subsingleton`.
* **Regularity and zero-divisor reflection in left Artinian and finite rings**: when `R` is left
  Artinian (`[IsArtinianRing R]`) or finite (`[Finite R]`), `R ⧸ I` inherits the same finiteness
  condition, so units coincide with regular elements (`IsRegular`) and two-sided non-zero-divisors
  (`nonZeroDivisors`). Consequently, `Ideal.Quotient.mk I` reflects and preserves regularity,
  membership in `nonZeroDivisors`, and zero-divisor status (`∉ nonZeroDivisors`), and concrete
  witnesses over `ZMod 4` and `ZMod 6` confirm both non-vacuity and sharpness of the hypothesis
  `I ≤ Ring.jacobson R`.

## Main declarations

* `Ideal.not_isUnit_add_of_sub_mem_of_not_isUnit_two`: coset-sum non-invertibility when the
  residue class of `2` modulo a two-sided ideal `I` is not a unit.
* `Ring.ker_le_jacobson_of_isLocalHom`, `Ring.isLocalHom_of_surjective_of_ker_le_jacobson`,
  `Ring.isLocalHom_iff_ker_le_jacobson`, `Ring.isLocalHom_quotient_mk_of_le_jacobson`:
  noncommutative characterization of surjective local ring homomorphisms via `Ring.jacobson`.
* `Ring.isUnit_quotient_mk_iff_of_le_jacobson`, `Ring.isUnit_quotient_jacobson_iff`,
  `Ring.isUnit_add_iff_quotient_mk_of_le_jacobson`,
  `Ring.isUnit_mul_iff_quotient_mk_of_le_jacobson`,
  `Ring.isUnit_add_iff_quotient_jacobson_of_sub_mem`,
  `Ring.isUnit_mul_iff_quotient_jacobson_of_sub_mem`: unit reflection and coset-congruence
  invariance of unit sums and products modulo two-sided ideals in `Ring.jacobson`.
* `Ring.nontrivial_quotient_of_le_jacobson`, `Ring.subsingleton_of_quotient_of_le_jacobson`,
  `Ring.nontrivial_quotient_iff_of_le_jacobson`, `Ring.subsingleton_quotient_iff_of_le_jacobson`:
  nontriviality and subsingleton reflection across quotients by left ideals in `Ring.jacobson`.
* `Ring.isRegular_quotient_mk_iff_of_le_jacobson`, `Ring.isRegular_quotient_jacobson_iff`,
  `Ring.mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson`,
  `Ring.mem_nonZeroDivisors_quotient_jacobson_iff`,
  `Ring.notMem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson`,
  `Ring.notMem_nonZeroDivisors_quotient_jacobson_iff`,
  `Ring.mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem`,
  `Ring.notMem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem`: regularity,
  non-zero-divisor, and zero-divisor reflection over left Artinian rings.
* `Ring.mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite`,
  `Ring.notMem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite`,
  `Ring.mem_nonZeroDivisors_quotient_jacobson_iff_of_finite`,
  `Ring.notMem_nonZeroDivisors_quotient_jacobson_iff_of_finite`,
  `Ring.mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem_of_finite`,
  `Ring.notMem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem_of_finite`: specializations to
  finite (not necessarily commutative) rings.
* `Ring.jacobson_zmod_four`, `Ring.two_mem_jacobson_zmod_four`,
  `Ring.mem_nonZeroDivisors_zmod_four_jacobson_witness`, `Ring.jacobson_zmod_six`,
  `Ring.not_span_two_le_jacobson_zmod_six`, `Ring.isUnit_quotient_span_two_three_zmod_six`:
  concrete Jacobson radical computations and non-vacuity/sharpness witnesses over `ZMod 4` and
  `ZMod 6`.
-/

public section

/-! ### Coset sum non-invertibility -/

namespace Ideal

section CosetSum

variable {R : Type*} [Ring R]

/-- Over any ring `R`, let `I` be a two-sided ideal such that `2 + I` is not a unit in `R ⧸ I`. If
`x, y ∈ R` lie in the same coset of `I` (`x - y ∈ I`), then `x + y` is not a unit in `R`. -/
theorem not_isUnit_add_of_sub_mem_of_not_isUnit_two {I : Ideal R} [I.IsTwoSided]
    (h2 : ¬ IsUnit (Ideal.Quotient.mk I 2)) {x y : R} (hxy : x - y ∈ I) :
    ¬ IsUnit (x + y) := by
  intro hu
  apply h2
  have hπ : Ideal.Quotient.mk I (x + y) = Ideal.Quotient.mk I 2 * Ideal.Quotient.mk I y := by
    rw [map_add, Ideal.Quotient.eq.2 hxy, map_ofNat, two_mul]
  have huπ : IsUnit (Ideal.Quotient.mk I 2 * Ideal.Quotient.mk I y) :=
    hπ ▸ hu.map (Ideal.Quotient.mk I)
  exact ((Commute.ofNat_left 2 (Ideal.Quotient.mk I y)).isUnit_mul_iff.mp huπ).1

end CosetSum

end Ideal

/-! ### Local homomorphisms, unit reflection, and nontriviality -/

namespace Ring

section LocalHom

variable {R S : Type*} [Ring R] [Ring S]

/-- For any local ring homomorphism `g : R →+* S` between (not necessarily commutative) rings, the
kernel `RingHom.ker g` is contained in the Jacobson radical `Ring.jacobson R`. -/
theorem ker_le_jacobson_of_isLocalHom (g : R →+* S) [IsLocalHom g] :
    RingHom.ker g ≤ Ring.jacobson R := fun x hx ↦ by
  rw [RingHom.mem_ker] at hx
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y ↦ ?_
  exact (isUnit_map_iff g (1 + y * x)).mp (by simp [hx])

/-- A surjective ring homomorphism `g : R →+* S` between (not necessarily commutative) rings whose
kernel is contained in `Ring.jacobson R` is a local homomorphism (`IsLocalHom g`). -/
theorem isLocalHom_of_surjective_of_ker_le_jacobson {g : R →+* S}
    (hg : Function.Surjective g) (hle : RingHom.ker g ≤ Ring.jacobson R) :
    IsLocalHom g where
  map_nonunit a ha := by
    obtain ⟨b, hb⟩ := hg (↑ha.unit⁻¹ : S)
    have hunit {x : R} (hx : g x = 1) : IsUnit x := by
      have hmem : x - 1 ∈ Ring.jacobson R :=
        hle (by rw [RingHom.mem_ker, map_sub, hx, map_one, sub_self])
      simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hmem) 1
    obtain ⟨u, hu⟩ := hunit (x := a * b) (by simp [hb])
    obtain ⟨v, hv⟩ := hunit (x := b * a) (by simp [hb])
    exact isUnit_iff_exists_and_exists.mpr
      ⟨⟨b * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
       ⟨↑v⁻¹ * b, by rw [mul_assoc, ← hv, Units.inv_mul]⟩⟩

/-- For a surjective ring homomorphism `g : R →+* S` between (not necessarily commutative) rings,
`g` is a local homomorphism if and only if `RingHom.ker g ≤ Ring.jacobson R`. -/
theorem isLocalHom_iff_ker_le_jacobson {g : R →+* S} (hg : Function.Surjective g) :
    IsLocalHom g ↔ RingHom.ker g ≤ Ring.jacobson R :=
  ⟨fun _ ↦ ker_le_jacobson_of_isLocalHom g, isLocalHom_of_surjective_of_ker_le_jacobson hg⟩

end LocalHom

section QuotientUnitReflection

variable {R : Type*} [Ring R]

/-- For any two-sided ideal `I ≤ Ring.jacobson R` of a ring `R`, the canonical quotient projection
`Ideal.Quotient.mk I : R →+* R ⧸ I` is a local homomorphism. -/
theorem isLocalHom_quotient_mk_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) : IsLocalHom (Ideal.Quotient.mk I) :=
  isLocalHom_of_surjective_of_ker_le_jacobson Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])

/-- Over any ring `R`, for any two-sided ideal `I ≤ Ring.jacobson R`, an element `x ∈ R` has
invertible residue class in `R ⧸ I` if and only if `x` is a unit in `R`. -/
theorem isUnit_quotient_mk_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {x : R} :
    IsUnit (Ideal.Quotient.mk I x) ↔ IsUnit x := by
  have := isLocalHom_quotient_mk_of_le_jacobson hI
  exact isUnit_map_iff (Ideal.Quotient.mk I) x

/-- Over any ring `R`, the residue class of `x ∈ R` modulo `Ring.jacobson R` is a unit in
`R ⧸ Ring.jacobson R` if and only if `x` is a unit in `R`. -/
@[grind =]
theorem isUnit_quotient_jacobson_iff {x : R} :
    IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x) ↔ IsUnit x :=
  isUnit_map_iff (Ideal.Quotient.mk (Ring.jacobson R)) x

/-- Over any ring `R` and two-sided ideal `I ≤ Ring.jacobson R`, if `a - x ∈ I` and `b - y ∈ I`,
then `a + b` is a unit in `R` if and only if the sum of the residue classes of `x` and `y` in
`R ⧸ I` is a unit. -/
theorem isUnit_add_iff_quotient_mk_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {a b x y : R} (ha : a - x ∈ I) (hb : b - y ∈ I) :
    IsUnit (a + b) ↔ IsUnit (Ideal.Quotient.mk I x + Ideal.Quotient.mk I y) := by
  rw [← isUnit_quotient_mk_iff_of_le_jacobson hI, map_add, Ideal.Quotient.eq.2 ha,
    Ideal.Quotient.eq.2 hb]

/-- Over any ring `R` and two-sided ideal `I ≤ Ring.jacobson R`, if `a - x ∈ I` and `b - y ∈ I`,
then `a * b` is a unit in `R` if and only if the product of the residue classes of `x` and `y` in
`R ⧸ I` is a unit. -/
theorem isUnit_mul_iff_quotient_mk_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {a b x y : R} (ha : a - x ∈ I) (hb : b - y ∈ I) :
    IsUnit (a * b) ↔ IsUnit (Ideal.Quotient.mk I x * Ideal.Quotient.mk I y) := by
  rw [← isUnit_quotient_mk_iff_of_le_jacobson hI, map_mul, Ideal.Quotient.eq.2 ha,
    Ideal.Quotient.eq.2 hb]

/-- Over any ring `R`, if `a - x ∈ Ring.jacobson R` and `b - y ∈ Ring.jacobson R`, then `a + b` is
a unit in `R` if and only if the sum of the residue classes of `x` and `y` in
`R ⧸ Ring.jacobson R` is a unit. -/
theorem isUnit_add_iff_quotient_jacobson_of_sub_mem {a b x y : R}
    (ha : a - x ∈ Ring.jacobson R) (hb : b - y ∈ Ring.jacobson R) :
    IsUnit (a + b) ↔
      IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x +
        Ideal.Quotient.mk (Ring.jacobson R) y) :=
  isUnit_add_iff_quotient_mk_of_le_jacobson le_rfl ha hb

/-- Over any ring `R`, if `a - x ∈ Ring.jacobson R` and `b - y ∈ Ring.jacobson R`, then `a * b` is
a unit in `R` if and only if the product of the residue classes of `x` and `y` in
`R ⧸ Ring.jacobson R` is a unit. -/
theorem isUnit_mul_iff_quotient_jacobson_of_sub_mem {a b x y : R}
    (ha : a - x ∈ Ring.jacobson R) (hb : b - y ∈ Ring.jacobson R) :
    IsUnit (a * b) ↔
      IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x *
        Ideal.Quotient.mk (Ring.jacobson R) y) :=
  isUnit_mul_iff_quotient_mk_of_le_jacobson le_rfl ha hb

/-- Over a nontrivial ring `R`, for any left ideal `I ≤ Ring.jacobson R`, the quotient `R ⧸ I` is
nontrivial. -/
theorem nontrivial_quotient_of_le_jacobson [Nontrivial R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) : Nontrivial (R ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr (lt_of_le_of_lt hI (Ring.jacobson_lt_top R)).ne

/-- If `I ≤ Ring.jacobson R` is a left ideal of `R` and `R ⧸ I` is subsingleton, then `R` is
subsingleton. -/
theorem subsingleton_of_quotient_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) [Subsingleton (R ⧸ I)] : Subsingleton R := by
  by_contra hR
  rw [not_subsingleton_iff_nontrivial] at hR
  have : Nontrivial (R ⧸ I) := nontrivial_quotient_of_le_jacobson hI
  exact false_of_nontrivial_of_subsingleton (R ⧸ I)

/-- For any left ideal `I ≤ Ring.jacobson R` of a ring `R`, the quotient `R ⧸ I` is nontrivial if
and only if `R` is nontrivial. -/
theorem nontrivial_quotient_iff_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) : Nontrivial (R ⧸ I) ↔ Nontrivial R :=
  ⟨fun _ ↦ (Submodule.Quotient.mk_surjective I).nontrivial,
   fun _ ↦ nontrivial_quotient_of_le_jacobson hI⟩

/-- For any left ideal `I ≤ Ring.jacobson R` of a ring `R`, the quotient `R ⧸ I` is subsingleton if
and only if `R` is subsingleton. -/
theorem subsingleton_quotient_iff_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) : Subsingleton (R ⧸ I) ↔ Subsingleton R :=
  ⟨fun _ ↦ subsingleton_of_quotient_of_le_jacobson hI,
   fun _ ↦ (Submodule.Quotient.mk_surjective I).subsingleton⟩

end QuotientUnitReflection

/-! ### Regularity and zero-divisor reflection in left Artinian and finite rings -/

section ArtinianReflection

variable {R : Type*} [Ring R] [IsArtinianRing R]

/-- Over a left Artinian ring `R`, for any two-sided ideal `I ≤ Ring.jacobson R`, the residue class
of `x ∈ R` in `R ⧸ I` is regular (`IsRegular`) if and only if `x` is regular in `R`. -/
theorem isRegular_quotient_mk_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {x : R} :
    IsRegular (Ideal.Quotient.mk I x) ↔ IsRegular x := by
  have : IsArtinianRing (R ⧸ I) :=
    (Ideal.Quotient.mk_surjective (I := I)).isArtinianRing
  rw [← IsArtinianRing.isUnit_iff_isRegular, ← IsArtinianRing.isUnit_iff_isRegular,
    isUnit_quotient_mk_iff_of_le_jacobson hI]

/-- Over a left Artinian ring `R`, the residue class of `x ∈ R` in `R ⧸ Ring.jacobson R` is
regular (`IsRegular`) if and only if `x` is regular in `R`. -/
@[grind =]
theorem isRegular_quotient_jacobson_iff {x : R} :
    IsRegular (Ideal.Quotient.mk (Ring.jacobson R) x) ↔ IsRegular x :=
  isRegular_quotient_mk_iff_of_le_jacobson le_rfl

/-- Over a left Artinian ring `R`, for any two-sided ideal `I ≤ Ring.jacobson R`, the residue class
of `x ∈ R` in `R ⧸ I` belongs to `nonZeroDivisors (R ⧸ I)` if and only if `x` belongs to
`nonZeroDivisors R`. -/
theorem mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {x : R} :
    Ideal.Quotient.mk I x ∈ nonZeroDivisors (R ⧸ I) ↔ x ∈ nonZeroDivisors R := by
  rw [← isRegular_iff_mem_nonZeroDivisors, ← isRegular_iff_mem_nonZeroDivisors,
    isRegular_quotient_mk_iff_of_le_jacobson hI]

/-- Over a left Artinian ring `R`, the residue class of `x ∈ R` in `R ⧸ Ring.jacobson R` belongs to
`nonZeroDivisors (R ⧸ Ring.jacobson R)` if and only if `x` belongs to `nonZeroDivisors R`. -/
@[grind =]
theorem mem_nonZeroDivisors_quotient_jacobson_iff {x : R} :
    Ideal.Quotient.mk (Ring.jacobson R) x ∈ nonZeroDivisors (R ⧸ Ring.jacobson R) ↔
      x ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson le_rfl

/-- Over a left Artinian ring `R`, for any two-sided ideal `I ≤ Ring.jacobson R`, the residue class
of `x ∈ R` in `R ⧸ I` is a zero divisor (`∉ nonZeroDivisors (R ⧸ I)`) if and only if `x` is a zero
divisor (`∉ nonZeroDivisors R`). -/
theorem notMem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {x : R} :
    Ideal.Quotient.mk I x ∉ nonZeroDivisors (R ⧸ I) ↔ x ∉ nonZeroDivisors R :=
  (mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson hI).not

/-- Over a left Artinian ring `R`, the residue class of `x ∈ R` in `R ⧸ Ring.jacobson R` is a zero
divisor (`∉ nonZeroDivisors (R ⧸ Ring.jacobson R)`) if and only if `x` is a zero divisor
(`∉ nonZeroDivisors R`). -/
@[grind =]
theorem notMem_nonZeroDivisors_quotient_jacobson_iff {x : R} :
    Ideal.Quotient.mk (Ring.jacobson R) x ∉ nonZeroDivisors (R ⧸ Ring.jacobson R) ↔
      x ∉ nonZeroDivisors R :=
  notMem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson le_rfl

/-- Over a left Artinian ring `R`, if `a - x ∈ Ring.jacobson R` and `b - y ∈ Ring.jacobson R`, then
`a * b ∈ nonZeroDivisors R` if and only if the product of the residue classes of `x` and `y` in
`R ⧸ Ring.jacobson R` belongs to `nonZeroDivisors (R ⧸ Ring.jacobson R)`. -/
theorem mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem {a b x y : R}
    (ha : a - x ∈ Ring.jacobson R) (hb : b - y ∈ Ring.jacobson R) :
    a * b ∈ nonZeroDivisors R ↔
      Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) y ∈
        nonZeroDivisors (R ⧸ Ring.jacobson R) := by
  rw [← mem_nonZeroDivisors_quotient_jacobson_iff, map_mul, Ideal.Quotient.eq.2 ha,
    Ideal.Quotient.eq.2 hb]

/-- Over a left Artinian ring `R`, if `a - x ∈ Ring.jacobson R` and `b - y ∈ Ring.jacobson R`, then
`a * b ∉ nonZeroDivisors R` if and only if the product of the residue classes of `x` and `y` in
`R ⧸ Ring.jacobson R` does not belong to `nonZeroDivisors (R ⧸ Ring.jacobson R)`. -/
theorem notMem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem {a b x y : R}
    (ha : a - x ∈ Ring.jacobson R) (hb : b - y ∈ Ring.jacobson R) :
    a * b ∉ nonZeroDivisors R ↔
      Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) y ∉
        nonZeroDivisors (R ⧸ Ring.jacobson R) :=
  (mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem ha hb).not

end ArtinianReflection

section FiniteReflection

variable {R : Type*} [Ring R]

/-- Over a finite ring `R`, for any two-sided ideal `I ≤ Ring.jacobson R`, the residue class of
`x ∈ R` in `R ⧸ I` belongs to `nonZeroDivisors (R ⧸ I)` if and only if `x ∈ nonZeroDivisors R`. -/
theorem mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite [Finite R] {I : Ideal R}
    [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) {x : R} :
    Ideal.Quotient.mk I x ∈ nonZeroDivisors (R ⧸ I) ↔ x ∈ nonZeroDivisors R :=
  have : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson hI

/-- Over a finite ring `R`, for any two-sided ideal `I ≤ Ring.jacobson R`, the residue class of
`x ∈ R` in `R ⧸ I` is a zero divisor (`∉ nonZeroDivisors (R ⧸ I)`) if and only if
`x ∉ nonZeroDivisors R`. -/
theorem notMem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite [Finite R] {I : Ideal R}
    [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) {x : R} :
    Ideal.Quotient.mk I x ∉ nonZeroDivisors (R ⧸ I) ↔ x ∉ nonZeroDivisors R :=
  (mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite hI).not

/-- Over a finite ring `R`, the residue class of `x ∈ R` in `R ⧸ Ring.jacobson R` belongs to
`nonZeroDivisors (R ⧸ Ring.jacobson R)` if and only if `x ∈ nonZeroDivisors R`. -/
theorem mem_nonZeroDivisors_quotient_jacobson_iff_of_finite [Finite R] {x : R} :
    Ideal.Quotient.mk (Ring.jacobson R) x ∈ nonZeroDivisors (R ⧸ Ring.jacobson R) ↔
      x ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite le_rfl

/-- Over a finite ring `R`, the residue class of `x ∈ R` in `R ⧸ Ring.jacobson R` is a zero divisor
(`∉ nonZeroDivisors (R ⧸ Ring.jacobson R)`) if and only if `x ∉ nonZeroDivisors R`. -/
theorem notMem_nonZeroDivisors_quotient_jacobson_iff_of_finite [Finite R] {x : R} :
    Ideal.Quotient.mk (Ring.jacobson R) x ∉ nonZeroDivisors (R ⧸ Ring.jacobson R) ↔
      x ∉ nonZeroDivisors R :=
  notMem_nonZeroDivisors_quotient_mk_iff_of_le_jacobson_of_finite le_rfl

/-- Over a finite ring `R`, if `a - x ∈ Ring.jacobson R` and `b - y ∈ Ring.jacobson R`, then
`a * b ∈ nonZeroDivisors R` if and only if the product of the residue classes of `x` and `y` in
`R ⧸ Ring.jacobson R` belongs to `nonZeroDivisors (R ⧸ Ring.jacobson R)`. -/
theorem mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem_of_finite [Finite R] {a b x y : R}
    (ha : a - x ∈ Ring.jacobson R) (hb : b - y ∈ Ring.jacobson R) :
    a * b ∈ nonZeroDivisors R ↔
      Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) y ∈
        nonZeroDivisors (R ⧸ Ring.jacobson R) :=
  have : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem ha hb

/-- Over a finite ring `R`, if `a - x ∈ Ring.jacobson R` and `b - y ∈ Ring.jacobson R`, then
`a * b ∉ nonZeroDivisors R` if and only if the product of the residue classes of `x` and `y` in
`R ⧸ Ring.jacobson R` does not belong to `nonZeroDivisors (R ⧸ Ring.jacobson R)`. -/
theorem notMem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem_of_finite [Finite R]
    {a b x y : R} (ha : a - x ∈ Ring.jacobson R) (hb : b - y ∈ Ring.jacobson R) :
    a * b ∉ nonZeroDivisors R ↔
      Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) y ∉
        nonZeroDivisors (R ⧸ Ring.jacobson R) :=
  (mem_nonZeroDivisors_mul_iff_quotient_jacobson_of_sub_mem_of_finite ha hb).not

end FiniteReflection

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- In the finite local ring `ZMod 4`, the Jacobson radical `Ring.jacobson (ZMod 4)` equals the
principal ideal generated by `2`. -/
theorem jacobson_zmod_four : Ring.jacobson (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  ext x
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, Ideal.mem_span_singleton']
  revert x
  decide

/-- In the finite local ring `ZMod 4`, the nilpotent element `2` belongs to
`Ring.jacobson (ZMod 4)`. -/
theorem two_mem_jacobson_zmod_four : (2 : ZMod 4) ∈ Ring.jacobson (ZMod 4) :=
  jacobson_zmod_four ▸ Ideal.mem_span_singleton_self (2 : ZMod 4)

/-- Positive and negative unit and zero-divisor reflection witness over `ZMod 4`: `3` and its
residue class modulo `Ring.jacobson (ZMod 4)` are units and belong to `nonZeroDivisors`, whereas
`2` and its residue class modulo `Ring.jacobson (ZMod 4)` are zero divisors
(`∉ nonZeroDivisors`). -/
theorem mem_nonZeroDivisors_zmod_four_jacobson_witness :
    IsUnit (3 : ZMod 4) ∧
    IsUnit (Ideal.Quotient.mk (Ring.jacobson (ZMod 4)) (3 : ZMod 4)) ∧
    (3 : ZMod 4) ∈ nonZeroDivisors (ZMod 4) ∧
    Ideal.Quotient.mk (Ring.jacobson (ZMod 4)) (3 : ZMod 4) ∈
      nonZeroDivisors (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) ∧
    (2 : ZMod 4) ∉ nonZeroDivisors (ZMod 4) ∧
    Ideal.Quotient.mk (Ring.jacobson (ZMod 4)) (2 : ZMod 4) ∉
      nonZeroDivisors (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) := by
  have hu3 : IsUnit (3 : ZMod 4) := by decide
  have h3 : (3 : ZMod 4) ∈ nonZeroDivisors (ZMod 4) :=
    isUnit_iff_mem_nonZeroDivisors_of_finite.mp hu3
  have h2 : (2 : ZMod 4) ∉ nonZeroDivisors (ZMod 4) :=
    isUnit_iff_mem_nonZeroDivisors_of_finite.not.mp (by decide : ¬ IsUnit (2 : ZMod 4))
  exact ⟨hu3, isUnit_quotient_jacobson_iff.mpr hu3, h3,
    mem_nonZeroDivisors_quotient_jacobson_iff_of_finite.mpr h3, h2,
    notMem_nonZeroDivisors_quotient_jacobson_iff_of_finite.mpr h2⟩

/-- In `ZMod 6`, the Jacobson radical `Ring.jacobson (ZMod 6)` is the zero ideal `⊥`. -/
theorem jacobson_zmod_six : Ring.jacobson (ZMod 6) = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr <|
    (by decide : ∀ x : ZMod 6, (∀ y : ZMod 6, IsUnit (1 + y * x)) → x = 0) x
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx)

/-- Sharpness witness in `ZMod 6`: the principal ideal generated by `2` is not contained in
`Ring.jacobson (ZMod 6)`. -/
theorem not_span_two_le_jacobson_zmod_six :
    ¬ (Ideal.span {(2 : ZMod 6)} ≤ Ring.jacobson (ZMod 6)) := fun hle ↦
  (by decide : (2 : ZMod 6) ≠ 0) <|
    Ideal.mem_bot.mp (jacobson_zmod_six ▸ hle (Ideal.mem_span_singleton_self _))

/-- Sharpness witness in `ZMod 6` showing that `I ≤ Ring.jacobson R` cannot be dropped in unit or
non-zero-divisor reflection: the ideal `I = Ideal.span {(2 : ZMod 6)}` does not lie in
`Ring.jacobson (ZMod 6)`, the residue class of `3` in `ZMod 6 ⧸ I` equals `1`, is a unit, and
belongs to `nonZeroDivisors (ZMod 6 ⧸ I)`, whereas `3` is neither a unit nor a non-zero-divisor in
`ZMod 6`. -/
theorem isUnit_quotient_span_two_three_zmod_six :
    ¬ (Ideal.span {(2 : ZMod 6)} ≤ Ring.jacobson (ZMod 6)) ∧
    Ideal.Quotient.mk (Ideal.span {(2 : ZMod 6)}) (3 : ZMod 6) = 1 ∧
    IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : ZMod 6)}) (3 : ZMod 6)) ∧
    Ideal.Quotient.mk (Ideal.span {(2 : ZMod 6)}) (3 : ZMod 6) ∈
      nonZeroDivisors (ZMod 6 ⧸ Ideal.span {(2 : ZMod 6)}) ∧
    ¬ IsUnit (3 : ZMod 6) ∧
    (3 : ZMod 6) ∉ nonZeroDivisors (ZMod 6) := by
  have h3 : Ideal.Quotient.mk (Ideal.span {(2 : ZMod 6)}) (3 : ZMod 6) = 1 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    change (2 : ZMod 6) ∈ Ideal.span {(2 : ZMod 6)}
    exact Ideal.mem_span_singleton_self _
  have hnu3 : ¬ IsUnit (3 : ZMod 6) := by decide
  exact ⟨not_span_two_le_jacobson_zmod_six, h3, h3 ▸ isUnit_one, h3 ▸ one_mem _, hnu3,
    isUnit_iff_mem_nonZeroDivisors_of_finite.not.mp hnu3⟩

end Witnesses

end Ring
