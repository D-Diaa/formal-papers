/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# The Mordell–Weil Sieve on Commutative Group Quotients

This module develops the abstract algebraic and set-theoretic framework of Scharaschkin's
Mordell–Weil sieve for obstructing rational points, residue disks, and Mordell–Weil cosets via
reduction modulo finite sets of places and integer multiples.

Given an ambient point set `X` mapping into an additive commutative group `J` (such as a curve
mapped into the Mordell–Weil group of its Jacobian via an Abel–Jacobi map `ι : X → J`), a finite
set `S` of places `v : V`, local point sets `Xv v`, local commutative groups `Jv v` with reduction
homomorphisms `redJ v : J →+ Jv v` and local maps `ιv v : Xv v → Jv v` compatible with
`redX v : X → Xv v`, and a modulus `M : ℤ`, the reduction diagram commutes modulo `M • ⊤`:
```
        X ───────────────► J ⧸ M • J
        │                      │
diagRedX│                      │ alphaSieveQuot
        ▼                      ▼
  ∏_{v ∈ S} Xv v ────► ∏_{v ∈ S} Jv v ⧸ M • Jv v
               betaSieve
```

## Main definitions

* `MordellWeilSieve.modSubgroup`: the subgroup `M • A` of integer `M`-multiples in an additive
  commutative group `A`.
* `MordellWeilSieve.quotModHom`, `MordellWeilSieve.quotModFactor`: canonical quotient projection
  `A →+ A ⧸ modSubgroup A M` and surjective transition maps for `M₁ ∣ M₂`.
* `MordellWeilSieve.alphaSieve`, `MordellWeilSieve.alphaSieveQuot`, `MordellWeilSieve.betaSieve`,
  `MordellWeilSieve.diagRedX`: global-to-local homomorphisms and local reduction maps of the
  Mordell–Weil sieve diagram.
* `MordellWeilSieve.modSixLocalSet`, `MordellWeilSieve.globalEvenModSixSet`,
  `MordellWeilSieve.modSixRedX`: concrete nontrivial sieve setup on `J = ℤ` with local groups
  `ZMod n` at `S = {6}` and `M = 2`.

## Main results

* `MordellWeilSieve.modSubgroup_zero`, `MordellWeilSieve.modSubgroup_one`,
  `MordellWeilSieve.modSubgroup_neg`, `MordellWeilSieve.modSubgroup_dvd`: elementary laws and
  divisibility antitone law for `modSubgroup`.
* `MordellWeilSieve.alphaSieve_comp_ι`, `MordellWeilSieve.alphaSieveQuot_mk_ι`: commutativity of
  the Mordell–Weil sieve square.
* `MordellWeilSieve.mem_range_betaSieve_iff`,
  `MordellWeilSieve.not_exists_point_in_coset_of_notMem_range_betaSieve`,
  `MordellWeilSieve.not_exists_point_in_coset_of_exists_place`: dependent-product range
  factorization and global/single-place coset exclusion criteria.
* `MordellWeilSieve.eq_empty_of_disjoint_betaSieve_image`,
  `MordellWeilSieve.eq_empty_of_exists_place_notMem_range`,
  `MordellWeilSieve.isEmpty_of_disjoint_range_alphaSieve_betaSieve`,
  `MordellWeilSieve.subset_sUnion_empty_of_coset_excluded`,
  `MordellWeilSieve.eq_empty_of_coset_finset_excluded`: residue-disk / subset emptiness and
  finite-coset exhaustion criteria.
* `MordellWeilSieve.notMem_range_betaSieve_of_subset`,
  `MordellWeilSieve.disjoint_betaSieve_image_of_subset`,
  `MordellWeilSieve.notMem_range_betaSieve_of_dvd`,
  `MordellWeilSieve.disjoint_betaSieve_image_of_dvd`: monotonicity of coset exclusion and subset
  disjointness under enlarging `S₁ ⊆ S₂` and refining `M₁ ∣ M₂`.
* `MordellWeilSieve.oddCoset_excluded_modSix`, `MordellWeilSieve.evenCoset_inhabited_modSix`:
  positive and negative coset exclusion examples on `ℤ` via `ZMod 6` modulo `2`.

## References

* N. Bruin and M. Stoll, *The Mordell–Weil sieve: proving non-existence of rational points on
  curves*, LMS Journal of Computation and Mathematics **13** (2010), 272–306,
  `doi:10.1112/S1461157009000187`.
* B. Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics, vol. 186, American
  Mathematical Society, Providence, RI, 2017, ISBN 978-1-4704-3773-2, `doi:10.1090/gsm/186`.
* V. Scharaschkin, *Local-Global Problems and the Brauer–Manin Obstruction*, Ph.D. thesis,
  University of Michigan, 1999.
-/

public section

namespace MordellWeilSieve

/-! ### Subgroup of `M`-multiples and canonical mod-`M` quotient homomorphism -/

section ModSubgroup

variable (A : Type*) [AddCommGroup A]

/-- For an additive commutative group `A` and an integer `M : ℤ`, `modSubgroup A M` is the subgroup
`M • A` of integer `M`-multiples in `A`, realized as `(zsmulAddGroupHom M).range`. -/
@[expose] def modSubgroup (M : ℤ) : AddSubgroup A :=
  (zsmulAddGroupHom M : A →+ A).range

/-- Definitional formula for `MordellWeilSieve.modSubgroup`. -/
theorem modSubgroup_def (M : ℤ) :
    modSubgroup A M = (zsmulAddGroupHom M : A →+ A).range := rfl

variable {A}

/-- Membership characterization of `modSubgroup A M` as integer `M`-multiples. -/
theorem mem_modSubgroup_iff {M : ℤ} {x : A} :
    x ∈ modSubgroup A M ↔ ∃ y : A, M • y = x := Iff.rfl

/-- Every explicit `M`-multiple `M • y` belongs to `modSubgroup A M`. -/
theorem zsmul_mem_modSubgroup (M : ℤ) (y : A) : M • y ∈ modSubgroup A M := ⟨y, rfl⟩

/-- Additive group homomorphisms carry `modSubgroup A M` into `modSubgroup B M`. -/
theorem map_mem_modSubgroup {B : Type*} [AddCommGroup B] (f : A →+ B) {M : ℤ} {x : A}
    (hx : x ∈ modSubgroup A M) : f x ∈ modSubgroup B M := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨f y, (map_zsmul f M y).symm⟩

variable (A)

/-- At `M = 0`, `modSubgroup A 0` is the trivial subgroup `⊥`. -/
@[simp, grind =]
theorem modSubgroup_zero : modSubgroup A 0 = ⊥ := by
  ext x; simp [mem_modSubgroup_iff, eq_comm]

/-- At `M = 1`, `modSubgroup A 1` is the full group `⊤`. -/
@[simp, grind =]
theorem modSubgroup_one : modSubgroup A 1 = ⊤ := by
  ext x; simp [mem_modSubgroup_iff]

/-- Negating the modulus leaves `modSubgroup A M` unchanged (`(-M) • A = M • A`). -/
@[simp, grind =]
theorem modSubgroup_neg (M : ℤ) : modSubgroup A (-M) = modSubgroup A M := by
  ext x
  simp only [mem_modSubgroup_iff, neg_smul]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨-y, by rw [smul_neg, hy]⟩,
    fun ⟨y, hy⟩ ↦ ⟨-y, by rw [smul_neg, neg_neg, hy]⟩⟩

/-- Antitone divisibility law for `modSubgroup`: if `M₁ ∣ M₂` in `ℤ`, then
`modSubgroup A M₂ ≤ modSubgroup A M₁` (`M₂ • A ⊆ M₁ • A`). -/
theorem modSubgroup_dvd {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂) :
    modSubgroup A M₂ ≤ modSubgroup A M₁ := by
  rcases hdvd with ⟨k, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨k • y, (mul_smul M₁ k y).symm⟩

/-- Canonical quotient additive group homomorphism `A →+ A ⧸ modSubgroup A M`. -/
@[expose] def quotModHom (M : ℤ) : A →+ A ⧸ modSubgroup A M :=
  QuotientAddGroup.mk' (modSubgroup A M)

/-- Definitional formula for `MordellWeilSieve.quotModHom`. -/
theorem quotModHom_def (M : ℤ) :
    quotModHom A M = QuotientAddGroup.mk' (modSubgroup A M) := rfl

/-- Evaluation of `quotModHom A M` on an element `a : A`. -/
@[simp, grind =]
theorem quotModHom_apply (M : ℤ) (a : A) :
    quotModHom A M a = (a : A ⧸ modSubgroup A M) := rfl

/-- The kernel of `quotModHom A M` is `modSubgroup A M`. -/
@[simp, grind =]
theorem ker_quotModHom (M : ℤ) : (quotModHom A M).ker = modSubgroup A M :=
  QuotientAddGroup.ker_mk' (modSubgroup A M)

/-- The canonical projection `quotModHom A M` is surjective. -/
theorem quotModHom_surjective (M : ℤ) : Function.Surjective (quotModHom A M) :=
  QuotientAddGroup.mk'_surjective (modSubgroup A M)

variable {A}

/-- Two elements of `A` have the same image under `quotModHom A M` if and only if their difference
lies in `modSubgroup A M` (`-a + b ∈ modSubgroup A M`). -/
theorem quotModHom_eq_iff {M : ℤ} {a b : A} :
    quotModHom A M a = quotModHom A M b ↔ -a + b ∈ modSubgroup A M :=
  QuotientAddGroup.eq

/-- Explicit `M`-multiple characterization of equality under `quotModHom A M`:
`quotModHom A M a = quotModHom A M b ↔ ∃ y : A, a + M • y = b`. -/
theorem quotModHom_eq_iff_exists {M : ℤ} {a b : A} :
    quotModHom A M a = quotModHom A M b ↔ ∃ y : A, a + M • y = b := by
  rw [quotModHom_def, QuotientAddGroup.mk'_eq_mk']
  refine ⟨fun ⟨z, hz_mem, hz_eq⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨M • y, zsmul_mem_modSubgroup M y, hy⟩⟩
  rcases mem_modSubgroup_iff.mp hz_mem with ⟨y, rfl⟩
  exact ⟨y, hz_eq⟩

/-- Scalar multiplication by `M` annihilates the quotient `A ⧸ modSubgroup A M`. -/
@[simp, grind =]
theorem zsmul_self_quotMod (M : ℤ) (x : A ⧸ modSubgroup A M) : M • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_zsmul]
    exact (QuotientAddGroup.eq_zero_iff (M • y)).mpr (zsmul_mem_modSubgroup M y)

/-- `quotModHom A M` vanishes on every `M`-multiple `M • y`. -/
@[grind =]
theorem quotModHom_zsmul (M : ℤ) (y : A) : quotModHom A M (M • y) = 0 :=
  (QuotientAddGroup.eq_zero_iff (M • y)).mpr (zsmul_mem_modSubgroup M y)

variable (A)

/-- Canonical quotient transition homomorphism `(A ⧸ modSubgroup A M₂) →+ (A ⧸ modSubgroup A M₁)`
induced when `M₁ ∣ M₂`. -/
@[expose] def quotModFactor {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂) :
    (A ⧸ modSubgroup A M₂) →+ (A ⧸ modSubgroup A M₁) :=
  QuotientAddGroup.map (modSubgroup A M₂) (modSubgroup A M₁) (AddMonoidHom.id A)
    (fun _ hx ↦ modSubgroup_dvd A hdvd hx)

/-- Definitional formula for `MordellWeilSieve.quotModFactor`. -/
theorem quotModFactor_def {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂) :
    quotModFactor A hdvd =
      QuotientAddGroup.map (modSubgroup A M₂) (modSubgroup A M₁) (AddMonoidHom.id A)
        (fun _ hx ↦ modSubgroup_dvd A hdvd hx) := rfl

/-- Compatibility of `quotModFactor` with `quotModHom`. -/
@[simp, grind =]
theorem quotModFactor_quotModHom {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂) (a : A) :
    quotModFactor A hdvd (quotModHom A M₂ a) = quotModHom A M₁ a := rfl

/-- Evaluation of `quotModFactor` on a quotient class `(a : A ⧸ modSubgroup A M₂)`. -/
@[simp, grind =]
theorem quotModFactor_mk {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂) (a : A) :
    quotModFactor A hdvd (a : A ⧸ modSubgroup A M₂) = (a : A ⧸ modSubgroup A M₁) := rfl

/-- The transition homomorphism `quotModFactor A hdvd` is surjective whenever `M₁ ∣ M₂`. -/
theorem quotModFactor_surjective {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂) :
    Function.Surjective (quotModFactor A hdvd) := fun c ↦ by
  obtain ⟨a, rfl⟩ := quotModHom_surjective A M₁ c
  exact ⟨quotModHom A M₂ a, rfl⟩

end ModSubgroup

/-! ### Sieve maps and commutativity of the Mordell–Weil sieve square -/

section SieveDiagram

variable {X J V : Type*} [AddCommGroup J]
variable {Xv : V → Type*} {Jv : V → Type*} [∀ v, AddCommGroup (Jv v)]

/-- The global-to-local Mordell–Weil reduction homomorphism
`α'_{S,M} : J →+ ∏_{v ∈ S} (Jv v ⧸ M • Jv v)` across a finite set of places `S : Finset V`. -/
@[expose] def alphaSieve (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    J →+ ((v : S) → Jv v ⧸ modSubgroup (Jv v) M) :=
  AddMonoidHom.pi fun v : S ↦ (quotModHom (Jv v.1) M).comp (redJ v.1)

/-- Definitional formula for `MordellWeilSieve.alphaSieve`. -/
theorem alphaSieve_def (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    alphaSieve redJ S M =
      AddMonoidHom.pi fun v : S ↦ (quotModHom (Jv v.1) M).comp (redJ v.1) := rfl

/-- Coordinatewise evaluation of `alphaSieve redJ S M`. -/
@[simp, grind =]
theorem alphaSieve_apply (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) (Q : J) (v : S) :
    alphaSieve redJ S M Q v = quotModHom (Jv v.1) M (redJ v.1 Q) := rfl

/-- Every `M`-multiple in `J` lies in the kernel of `alphaSieve redJ S M`. -/
theorem modSubgroup_le_ker_alphaSieve (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    modSubgroup J M ≤ (alphaSieve redJ S M).ker := by
  intro x hx
  rcases mem_modSubgroup_iff.mp hx with ⟨y, rfl⟩
  rw [AddMonoidHom.mem_ker]
  ext v
  rw [Pi.zero_apply, alphaSieve_apply, map_zsmul, quotModHom_zsmul]

/-- The quotient Mordell–Weil sieve homomorphism
`α_{S,M} : (J ⧸ M • J) →+ ∏_{v ∈ S} (Jv v ⧸ M • Jv v)` descended from `alphaSieve redJ S M`. -/
@[expose] def alphaSieveQuot (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    (J ⧸ modSubgroup J M) →+ ((v : S) → Jv v ⧸ modSubgroup (Jv v) M) :=
  QuotientAddGroup.lift (modSubgroup J M) (alphaSieve redJ S M)
    (modSubgroup_le_ker_alphaSieve redJ S M)

/-- Definitional formula for `MordellWeilSieve.alphaSieveQuot`. -/
theorem alphaSieveQuot_def (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    alphaSieveQuot redJ S M =
      QuotientAddGroup.lift (modSubgroup J M) (alphaSieve redJ S M)
        (modSubgroup_le_ker_alphaSieve redJ S M) := rfl

/-- Evaluation of `alphaSieveQuot` on `quotModHom J M Q`. -/
@[simp, grind =]
theorem alphaSieveQuot_quotModHom (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) (Q : J) :
    alphaSieveQuot redJ S M (quotModHom J M Q) = alphaSieve redJ S M Q := rfl

/-- Evaluation of `alphaSieveQuot` on a quotient class `(Q : J ⧸ modSubgroup J M)`. -/
@[simp, grind =]
theorem alphaSieveQuot_mk (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) (Q : J) :
    alphaSieveQuot redJ S M (Q : J ⧸ modSubgroup J M) = alphaSieve redJ S M Q := rfl

/-- Composition of `alphaSieveQuot` with `quotModHom` recovers `alphaSieve`. -/
@[simp, grind =]
theorem alphaSieveQuot_comp_quotModHom (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    (alphaSieveQuot redJ S M).comp (quotModHom J M) = alphaSieve redJ S M := rfl

/-- The quotient map `alphaSieveQuot` has the same range as `alphaSieve`. -/
@[simp, grind =]
theorem range_alphaSieveQuot (redJ : ∀ v, J →+ Jv v) (S : Finset V) (M : ℤ) :
    Set.range (alphaSieveQuot redJ S M) = Set.range (alphaSieve redJ S M) := by
  ext y
  refine ⟨?_, fun ⟨Q, hQ⟩ ↦ ⟨quotModHom J M Q, hQ⟩⟩
  rintro ⟨c, rfl⟩
  obtain ⟨Q, rfl⟩ := quotModHom_surjective J M c
  exact ⟨Q, rfl⟩

/-- The local product map `β_{S,M} : (∏_{v ∈ S} Xv v) → (∏_{v ∈ S} Jv v ⧸ M • Jv v)` induced by
the local Abel–Jacobi maps `ιv v : Xv v → Jv v` composed with mod-`M` projections. -/
@[expose] def betaSieve (ιv : ∀ v, Xv v → Jv v) (S : Finset V) (M : ℤ)
    (x : (v : S) → Xv v) (v : S) : Jv v ⧸ modSubgroup (Jv v) M :=
  quotModHom (Jv v.1) M (ιv v.1 (x v))

/-- Definitional formula for `MordellWeilSieve.betaSieve`. -/
theorem betaSieve_def (ιv : ∀ v, Xv v → Jv v) (S : Finset V) (M : ℤ) :
    betaSieve ιv S M = fun (x : (v : S) → Xv v) (v : S) ↦ quotModHom (Jv v.1) M (ιv v.1 (x v)) :=
  rfl

/-- Coordinatewise evaluation of `betaSieve ιv S M`. -/
@[simp, grind =]
theorem betaSieve_apply (ιv : ∀ v, Xv v → Jv v) (S : Finset V) (M : ℤ)
    (x : (v : S) → Xv v) (v : S) :
    betaSieve ιv S M x v = quotModHom (Jv v.1) M (ιv v.1 (x v)) := rfl

/-- Diagonal local reduction `X → ∏_{v ∈ S} Xv v` across the places in `S`. -/
@[expose] def diagRedX (redX : ∀ v, X → Xv v) (S : Finset V) (P : X) (v : S) : Xv v :=
  redX v.1 P

/-- Definitional formula for `MordellWeilSieve.diagRedX`. -/
theorem diagRedX_def (redX : ∀ v, X → Xv v) (S : Finset V) :
    diagRedX redX S = fun (P : X) (v : S) ↦ redX v.1 P := rfl

/-- Coordinatewise evaluation of `diagRedX redX S`. -/
@[simp, grind =]
theorem diagRedX_apply (redX : ∀ v, X → Xv v) (S : Finset V) (P : X) (v : S) :
    diagRedX redX S P v = redX v.1 P := rfl

/-- **Commutativity of the Mordell–Weil sieve diagram** (unquotiented form): whenever local and
global embeddings commute with reduction (`∀ v P, redJ v (ι P) = ιv v (redX v P)`),
`alphaSieve redJ S M (ι P) = betaSieve ιv S M (diagRedX redX S P)` for every `P : X`. -/
theorem alphaSieve_comp_ι {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v}
    {ιv : ∀ v, Xv v → Jv v} (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    (S : Finset V) (M : ℤ) (P : X) :
    alphaSieve redJ S M (ι P) = betaSieve ιv S M (diagRedX redX S P) := by
  ext v; simp [hcompat v.1 P]

/-- **Commutativity of the Mordell–Weil sieve square** (quotient form): under
`hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P)`, the image of `quotModHom J M (ι P)` under
`alphaSieveQuot redJ S M` coincides with `betaSieve ιv S M (diagRedX redX S P)`. -/
theorem alphaSieveQuot_mk_ι {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v}
    {ιv : ∀ v, Xv v → Jv v} (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    (S : Finset V) (M : ℤ) (P : X) :
    alphaSieveQuot redJ S M (quotModHom J M (ι P)) = betaSieve ιv S M (diagRedX redX S P) :=
  alphaSieve_comp_ι hcompat S M P

/-! ### Exclusion criteria for cosets, residue disks, and finite coset covers -/

/-- **Dependent-product factorization of `Set.range (betaSieve ιv S M)`**: a local tuple
`y : (v : S) → Jv v ⧸ modSubgroup (Jv v) M` lies in `Set.range (betaSieve ιv S M)` if and only if
for every `v : S`, its `v`-component lies in the local image of `quotModHom ∘ ιv v.1`. -/
theorem mem_range_betaSieve_iff (ιv : ∀ v, Xv v → Jv v) (S : Finset V) (M : ℤ)
    (y : (v : S) → Jv v ⧸ modSubgroup (Jv v) M) :
    y ∈ Set.range (betaSieve ιv S M) ↔
      ∀ v : S, y v ∈ Set.range (fun xv : Xv v.1 ↦ quotModHom (Jv v.1) M (ιv v.1 xv)) := by
  refine ⟨fun ⟨x, hx⟩ v ↦ ⟨x v, congrFun hx v⟩, fun hy ↦ ?_⟩
  choose x hx using hy
  exact ⟨x, funext hx⟩

/-- Specialization of `mem_range_betaSieve_iff` to `alphaSieveQuot redJ S M c`. -/
theorem alphaSieveQuot_mem_range_betaSieve_iff (redJ : ∀ v, J →+ Jv v) (ιv : ∀ v, Xv v → Jv v)
    (S : Finset V) (M : ℤ) (c : J ⧸ modSubgroup J M) :
    alphaSieveQuot redJ S M c ∈ Set.range (betaSieve ιv S M) ↔
      ∀ v : S, alphaSieveQuot redJ S M c v ∈
        Set.range (fun xv : Xv v.1 ↦ quotModHom (Jv v.1) M (ιv v.1 xv)) :=
  mem_range_betaSieve_iff ιv S M (alphaSieveQuot redJ S M c)

/-- **Coset Exclusion Criterion**: if `alphaSieveQuot redJ S M c ∉ Set.range (betaSieve ιv S M)`,
then no global point `P : X` maps into the coset `c : J ⧸ modSubgroup J M`. -/
theorem not_exists_point_in_coset_of_notMem_range_betaSieve
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {S : Finset V} {M : ℤ} {c : J ⧸ modSubgroup J M}
    (hexcl : alphaSieveQuot redJ S M c ∉ Set.range (betaSieve ιv S M)) (P : X) :
    quotModHom J M (ι P) ≠ c := by
  intro hP
  apply hexcl
  rw [← hP, alphaSieveQuot_mk_ι hcompat S M P]
  exact ⟨diagRedX redX S P, rfl⟩

/-- **Single-Place Coset Exclusion Criterion**: if there exists a place `v : S` at which
`alphaSieveQuot redJ S M c v` misses the local image of `Xv v.1` inside
`Jv v.1 ⧸ modSubgroup (Jv v.1) M`, then `quotModHom J M (ι P) ≠ c` for every `P : X`. -/
theorem not_exists_point_in_coset_of_exists_place
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {S : Finset V} {M : ℤ} {c : J ⧸ modSubgroup J M}
    (hexcl : ∃ v : S, alphaSieveQuot redJ S M c v ∉
      Set.range (fun xv : Xv v.1 ↦ quotModHom (Jv v.1) M (ιv v.1 xv))) (P : X) :
    quotModHom J M (ι P) ≠ c := by
  have hnot : alphaSieveQuot redJ S M c ∉ Set.range (betaSieve ιv S M) := by
    rw [alphaSieveQuot_mem_range_betaSieve_iff]
    rcases hexcl with ⟨v, hv⟩
    exact fun hall ↦ hv (hall v)
  exact not_exists_point_in_coset_of_notMem_range_betaSieve hcompat hnot P

/-- **Subset / Residue-Disk Exclusion Criterion**: if `U : Set X` (for example, the global points
lying in a `p`-adic residue disk) has local `betaSieve` image disjoint from
`Set.range (alphaSieve redJ S M)`, then `U = ∅`. -/
theorem eq_empty_of_disjoint_betaSieve_image
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {S : Finset V} {M : ℤ} {U : Set X}
    (hdisj : Disjoint (Set.range (alphaSieve redJ S M))
      (betaSieve ιv S M '' (diagRedX redX S '' U))) :
    U = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  exact Set.disjoint_left.mp hdisj
    ⟨ι P, alphaSieve_comp_ι hcompat S M P⟩
    ⟨diagRedX redX S P, ⟨P, hP, rfl⟩, rfl⟩

/-- **Single-Place Subset Exclusion Criterion**: if at some place `v : V` every `P ∈ U` has local
mod-`M` image missing the global reduction image of `J`, then `U = ∅`. -/
theorem eq_empty_of_exists_place_notMem_range
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {U : Set X} (v : V) (M : ℤ)
    (hmiss : ∀ P ∈ U, quotModHom (Jv v) M (ιv v (redX v P)) ∉
      Set.range (fun Q : J ↦ quotModHom (Jv v) M (redJ v Q))) :
    U = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  exact hmiss P hP ⟨ι P, congrArg (quotModHom (Jv v) M) (hcompat v P)⟩

/-- **Global Empty-Point Criterion**: if `Set.range (alphaSieve redJ S M)` is disjoint from
`Set.range (betaSieve ιv S M)`, then `X` has no points (`IsEmpty X`). -/
theorem isEmpty_of_disjoint_range_alphaSieve_betaSieve
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {S : Finset V} {M : ℤ}
    (hdisj : Disjoint (Set.range (alphaSieve redJ S M)) (Set.range (betaSieve ιv S M))) :
    IsEmpty X :=
  ⟨fun P ↦ Set.disjoint_left.mp hdisj ⟨ι P, alphaSieve_comp_ι hcompat S M P⟩
    ⟨diagRedX redX S P, rfl⟩⟩

/-- **Finite-Coset Exhaustion Criterion**: if a subset `U : Set X` maps into a finite set
`C : Finset (J ⧸ modSubgroup J M)` of Mordell–Weil cosets (for example, the full finite quotient
under weak Mordell–Weil, or the candidate cosets singled out by `p`-adic Chabauty / abelian
logarithms) and every coset `c ∈ C` fails the local image test at some place `v ∈ S`, then
`U = ∅`. -/
theorem subset_sUnion_empty_of_coset_excluded
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {S : Finset V} {M : ℤ} {U : Set X} {C : Finset (J ⧸ modSubgroup J M)}
    (hcov : ∀ P ∈ U, quotModHom J M (ι P) ∈ C)
    (hexcl : ∀ c ∈ C, ∃ v : S, alphaSieveQuot redJ S M c v ∉
      Set.range (fun xv : Xv v.1 ↦ quotModHom (Jv v.1) M (ιv v.1 xv))) :
    U = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun P hP ↦ not_exists_point_in_coset_of_exists_place hcompat (hexcl _ (hcov P hP)) P rfl

/-- Variant of `subset_sUnion_empty_of_coset_excluded` phrased directly with
`alphaSieveQuot redJ S M c ∉ Set.range (betaSieve ιv S M)` for each `c ∈ C`. -/
theorem eq_empty_of_coset_finset_excluded
    {ι : X → J} {redX : ∀ v, X → Xv v} {redJ : ∀ v, J →+ Jv v} {ιv : ∀ v, Xv v → Jv v}
    (hcompat : ∀ v P, redJ v (ι P) = ιv v (redX v P))
    {S : Finset V} {M : ℤ} {U : Set X} {C : Finset (J ⧸ modSubgroup J M)}
    (hcov : ∀ P ∈ U, quotModHom J M (ι P) ∈ C)
    (hexcl : ∀ c ∈ C, alphaSieveQuot redJ S M c ∉ Set.range (betaSieve ιv S M)) :
    U = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun P hP ↦
    not_exists_point_in_coset_of_notMem_range_betaSieve hcompat (hexcl _ (hcov P hP)) P rfl

/-! ### Monotonicity in the prime set `S` and modulus `M` -/

/-- Restricting `alphaSieveQuot` from a larger finite set `S₂` to a subset `S₁ ⊆ S₂` recovers
`alphaSieveQuot` on `S₁`. -/
@[simp, grind =]
theorem alphaSieveQuot_restrict {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂)
    (redJ : ∀ v, J →+ Jv v) (M : ℤ) (c : J ⧸ modSubgroup J M) (v : S₁) :
    alphaSieveQuot redJ S₂ M c ⟨v.1, hS v.2⟩ = alphaSieveQuot redJ S₁ M c v := by
  obtain ⟨Q, rfl⟩ := quotModHom_surjective J M c
  rfl

/-- **Prime-Set Monotonicity for Coset Exclusion**: enlarging the finite set of places `S₁ ⊆ S₂`
preserves coset exclusion: if `c` is excluded using `S₁`, then `c` remains excluded using `S₂`. -/
theorem notMem_range_betaSieve_of_subset {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂)
    (redJ : ∀ v, J →+ Jv v) (ιv : ∀ v, Xv v → Jv v) (M : ℤ) (c : J ⧸ modSubgroup J M)
    (hexcl : alphaSieveQuot redJ S₁ M c ∉ Set.range (betaSieve ιv S₁ M)) :
    alphaSieveQuot redJ S₂ M c ∉ Set.range (betaSieve ιv S₂ M) := by
  rintro ⟨x₂, hx₂⟩
  refine hexcl ⟨fun v ↦ x₂ ⟨v.1, hS v.2⟩, funext fun v ↦ ?_⟩
  simpa using congrFun hx₂ ⟨v.1, hS v.2⟩

/-- **Prime-Set Monotonicity for Subset Disjointness**: if `U : Set X` is excluded by disjointness
of `alphaSieve` and `betaSieve` over `S₁` and `S₁ ⊆ S₂`, then disjointness also holds over `S₂`. -/
theorem disjoint_betaSieve_image_of_subset {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂)
    (redX : ∀ v, X → Xv v) (redJ : ∀ v, J →+ Jv v) (ιv : ∀ v, Xv v → Jv v)
    (M : ℤ) (U : Set X)
    (hdisj : Disjoint (Set.range (alphaSieve redJ S₁ M))
      (betaSieve ιv S₁ M '' (diagRedX redX S₁ '' U))) :
    Disjoint (Set.range (alphaSieve redJ S₂ M))
      (betaSieve ιv S₂ M '' (diagRedX redX S₂ '' U)) := by
  rw [Set.disjoint_left] at hdisj ⊢
  rintro _ ⟨Q, rfl⟩ ⟨_, ⟨P, hP, rfl⟩, hy⟩
  exact hdisj ⟨Q, rfl⟩ ⟨diagRedX redX S₁ P, ⟨P, hP, rfl⟩, funext fun v ↦ congrFun hy ⟨v.1, hS v.2⟩⟩

/-- Compatibility of `alphaSieveQuot` with the quotient transition maps `quotModFactor` when
`M₁ ∣ M₂`. -/
@[simp, grind =]
theorem quotModFactor_alphaSieveQuot {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂)
    (redJ : ∀ v, J →+ Jv v) (S : Finset V) (c₂ : J ⧸ modSubgroup J M₂) (v : S) :
    quotModFactor (Jv v.1) hdvd (alphaSieveQuot redJ S M₂ c₂ v) =
      alphaSieveQuot redJ S M₁ (quotModFactor J hdvd c₂) v := by
  obtain ⟨Q, rfl⟩ := quotModHom_surjective J M₂ c₂
  rfl

/-- **Modulus Monotonicity for Coset Exclusion**: if `M₁ ∣ M₂` and a coarse coset
`quotModFactor J hdvd c₂` modulo `M₁` is excluded by `(S, M₁)`, then the refined coset
`c₂ : J ⧸ modSubgroup J M₂` is excluded by `(S, M₂)`. -/
theorem notMem_range_betaSieve_of_dvd {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂)
    (redJ : ∀ v, J →+ Jv v) (ιv : ∀ v, Xv v → Jv v) (S : Finset V)
    (c₂ : J ⧸ modSubgroup J M₂)
    (hexcl : alphaSieveQuot redJ S M₁ (quotModFactor J hdvd c₂) ∉
      Set.range (betaSieve ιv S M₁)) :
    alphaSieveQuot redJ S M₂ c₂ ∉ Set.range (betaSieve ιv S M₂) := by
  rintro ⟨x, hx⟩
  refine hexcl ⟨x, funext fun v ↦ ?_⟩
  simpa using congrArg (quotModFactor (Jv v.1) hdvd) (congrFun hx v)

/-- **Modulus Monotonicity for Subset Disjointness**: if `M₁ ∣ M₂` and `U : Set X` is excluded at
modulus `M₁`, then `U` is also excluded at modulus `M₂`. -/
theorem disjoint_betaSieve_image_of_dvd {M₁ M₂ : ℤ} (hdvd : M₁ ∣ M₂)
    (redX : ∀ v, X → Xv v) (redJ : ∀ v, J →+ Jv v) (ιv : ∀ v, Xv v → Jv v)
    (S : Finset V) (U : Set X)
    (hdisj : Disjoint (Set.range (alphaSieve redJ S M₁))
      (betaSieve ιv S M₁ '' (diagRedX redX S '' U))) :
    Disjoint (Set.range (alphaSieve redJ S M₂))
      (betaSieve ιv S M₂ '' (diagRedX redX S '' U)) := by
  rw [Set.disjoint_left] at hdisj ⊢
  rintro _ ⟨Q, rfl⟩ ⟨_, ⟨P, hP, rfl⟩, hy⟩
  refine hdisj ⟨Q, rfl⟩ ⟨diagRedX redX S P, ⟨P, hP, rfl⟩, funext fun v ↦ ?_⟩
  simpa using congrArg (quotModFactor (Jv v.1) hdvd) (congrFun hy v)

end SieveDiagram

/-! ### Explicit examples on `ℤ` via `ZMod 6` modulo `2` -/

section Witnesses

/-- Local point subset at modulus `n`: at `n = 6` only `2`-multiples `{0, 2, 4} ⊆ ZMod 6` are
allowed (where `#J(𝔽_v) = 6` shares the factor `2` with `M = 2`), while for `n ≠ 6` all of `ZMod n`
is allowed. -/
@[expose] def modSixLocalSet (n : ℕ) : Set (ZMod n) :=
  {x : ZMod n | n = 6 → ∃ y : ZMod n, (2 : ℤ) • y = x}

/-- Definitional formula for `MordellWeilSieve.modSixLocalSet`. -/
theorem modSixLocalSet_def (n : ℕ) :
    modSixLocalSet n = {x : ZMod n | n = 6 → ∃ y : ZMod n, (2 : ℤ) • y = x} := rfl

/-- Membership characterization of `modSixLocalSet n`. -/
theorem mem_modSixLocalSet_iff {n : ℕ} {x : ZMod n} :
    x ∈ modSixLocalSet n ↔ (n = 6 → ∃ y : ZMod n, (2 : ℤ) • y = x) := Iff.rfl

/-- Global integer set `{m : ℤ | (m : ZMod 6) ∈ modSixLocalSet 6}` whose mod-`6` reduction lands in
`modSixLocalSet 6`. -/
@[expose] def globalEvenModSixSet : Set ℤ :=
  {m : ℤ | (m : ZMod 6) ∈ modSixLocalSet 6}

/-- Definitional formula for `MordellWeilSieve.globalEvenModSixSet`. -/
theorem globalEvenModSixSet_def :
    globalEvenModSixSet = {m : ℤ | (m : ZMod 6) ∈ modSixLocalSet 6} := rfl

/-- Membership characterization of `globalEvenModSixSet`. -/
theorem mem_globalEvenModSixSet_iff {m : ℤ} :
    m ∈ globalEvenModSixSet ↔ ∃ y : ZMod 6, (2 : ℤ) • y = (m : ZMod 6) := by
  simp [globalEvenModSixSet_def, mem_modSixLocalSet_iff]

/-- Local reduction `redX n : globalEvenModSixSet → modSixLocalSet n`. -/
@[expose] def modSixRedX (n : ℕ) (P : globalEvenModSixSet) : modSixLocalSet n :=
  ⟨(P.1 : ZMod n), fun hn ↦ by subst hn; exact P.2 rfl⟩

/-- Definitional formula for `MordellWeilSieve.modSixRedX`. -/
theorem modSixRedX_def (n : ℕ) (P : globalEvenModSixSet) :
    (modSixRedX n P).1 = (P.1 : ZMod n) := rfl

/-- `globalEvenModSixSet` is nontrivial (`0 ≠ 2` in `globalEvenModSixSet`). -/
instance instNontrivialGlobalEvenModSixSet : Nontrivial globalEvenModSixSet :=
  ⟨⟨0, fun _ ↦ ⟨0, by simp⟩⟩, ⟨2, fun _ ↦ ⟨1, by decide⟩⟩, fun h ↦ by
    have hval : (0 : ℤ) = 2 := congrArg Subtype.val h
    omega⟩

/-- The quotient group `ℤ ⧸ modSubgroup ℤ 2` is nontrivial (`0 mod 2 ≠ 1 mod 2`). -/
instance instNontrivialIntQuotModTwo : Nontrivial (ℤ ⧸ modSubgroup ℤ 2) :=
  ⟨quotModHom ℤ 2 0, quotModHom ℤ 2 1, fun h ↦ by
    rcases (mem_modSubgroup_iff.mp (quotModHom_eq_iff.mp h)) with ⟨y, hy⟩
    have hy' : 2 * y = 1 := by simpa [zsmul_eq_mul] using hy
    omega⟩

/-- **Positive Exclusion Example**: on the nontrivial global carrier `X = globalEvenModSixSet`
embedded into `J = ℤ` with single place `S = {6}` and local group `Jv n = ZMod n` at modulus
`M = 2`, the odd coset `c = quotModHom ℤ 2 1` satisfies
`alphaSieveQuot ... c ∉ Set.range (betaSieve ...)` and hence contains no point of `X`. -/
theorem oddCoset_excluded_modSix :
    alphaSieveQuot (fun n ↦ Int.castAddHom (ZMod n)) ({6} : Finset ℕ) 2 (quotModHom ℤ 2 1) ∉
      Set.range (betaSieve (fun n (xv : modSixLocalSet n) ↦ xv.1) ({6} : Finset ℕ) 2) ∧
    ∀ P : globalEvenModSixSet, quotModHom ℤ 2 P.1 ≠ quotModHom ℤ 2 1 := by
  have hcompat : ∀ n (P : globalEvenModSixSet),
      Int.castAddHom (ZMod n) P.1 = (modSixRedX n P).1 := fun _ _ ↦ rfl
  have hexcl :
      alphaSieveQuot (fun n ↦ Int.castAddHom (ZMod n)) ({6} : Finset ℕ) 2 (quotModHom ℤ 2 1) ∉
        Set.range (betaSieve (fun n (xv : modSixLocalSet n) ↦ xv.1) ({6} : Finset ℕ) 2) := by
    rintro ⟨x, hx⟩
    let v₆ : ({6} : Finset ℕ) := ⟨6, Finset.mem_singleton_self 6⟩
    have hv := congrFun hx v₆
    rw [alphaSieveQuot_quotModHom, alphaSieve_apply, betaSieve_apply] at hv
    have hzero : quotModHom (ZMod 6) 2 (x v₆).1 = 0 := by
      rcases (x v₆).2 rfl with ⟨y, hy⟩
      rw [← hy, quotModHom_zsmul]
    rw [hzero] at hv
    have hone : (1 : ZMod 6) ∈ modSubgroup (ZMod 6) 2 := by
      have hv' : quotModHom (ZMod 6) 2 0 = quotModHom (ZMod 6) 2 (1 : ZMod 6) := by
        simpa [v₆] using hv
      simpa using quotModHom_eq_iff.mp hv'
    rcases hone with ⟨y, hy⟩
    have hmul : (2 : ZMod 6) * y = 1 := by simpa [two_smul, two_mul] using hy
    revert y hmul
    decide
  exact ⟨hexcl, not_exists_point_in_coset_of_notMem_range_betaSieve hcompat hexcl⟩

/-- **Negative (Non-Excluded) Example**: in the same mod-`6` sieve setup at modulus `M = 2`,
the even coset `c₀ = quotModHom ℤ 2 0` lies in `Set.range (betaSieve ...)` and is realized by
the nonzero global point `P = ⟨2, ...⟩ : globalEvenModSixSet`. -/
theorem evenCoset_inhabited_modSix :
    alphaSieveQuot (fun n ↦ Int.castAddHom (ZMod n)) ({6} : Finset ℕ) 2 (quotModHom ℤ 2 0) ∈
      Set.range (betaSieve (fun n (xv : modSixLocalSet n) ↦ xv.1) ({6} : Finset ℕ) 2) ∧
    ∃ P : globalEvenModSixSet, P.1 ≠ 0 ∧ quotModHom ℤ 2 P.1 = quotModHom ℤ 2 0 := by
  let P₂ : globalEvenModSixSet := ⟨2, fun _ ↦ ⟨1, by decide⟩⟩
  have hcoset : quotModHom ℤ 2 P₂.1 = quotModHom ℤ 2 0 := by
    change quotModHom ℤ 2 2 = quotModHom ℤ 2 0
    rw [quotModHom_eq_iff, mem_modSubgroup_iff]
    exact ⟨-1, by decide⟩
  refine ⟨⟨fun _ ↦ ⟨0, fun _ ↦ ⟨0, by simp⟩⟩, funext fun _ ↦ by simp⟩, P₂, by decide, hcoset⟩

end Witnesses

end MordellWeilSieve
