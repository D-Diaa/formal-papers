module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.KnotTheory.Alexander
public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.Trefoil

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Combinatorial Hat Heegaard Floer Homology and Symmetrized Alexander Normalization

This module develops combinatorial hat Heegaard Floer homology on finite Heegaard region incidence
systems (`TauCeti.HeegaardRegionSystem`) and establishes the shift classification and unique
symmetrized Laurent normalization of absolute Alexander gradings:

1. **Combinatorial hat cycles, boundaries, and subquotient hat homology**: the kernel submodule
   `TauCeti.HeegaardRegionSystem.hatCycles`, image submodule
   `TauCeti.HeegaardRegionSystem.hatBoundaries`, pullback submodule
   `TauCeti.HeegaardRegionSystem.hatBoundariesInCycles`, and subquotient vector space
   `TauCeti.HeegaardRegionSystem.hatHomology` over `ZMod 2`, together with the rank-nullity identity
   when `hatDifferential` squares to zero, the canonical linear equivalence
   `TauCeti.HeegaardRegionSystem.hatHomologyEquivOfEqZero` when `hatDifferential = 0`, exact
   generator equivalences and `ZMod 2`-dimension evaluations on `circleTimesSphere`, `lensSpace`,
   and `trefoil ![1, 2]`, and non-vanishing differential and non-trivial boundary witnesses on
   singly pointed `trefoil (fun _ : Unit ↦ 1)` (including a square-zero Euler assignment with
   `finrank = 1`).
2. **Absolute Alexander gradings and homogeneous chain pieces**: the predicate
   `TauCeti.HeegaardRegionSystem.IsAbsoluteAlexanderGrading`, classification of all absolute
   Alexander gradings up to additive integer constants, anchored realizations
   `TauCeti.HeegaardRegionSystem.anchoredAlexanderGrading` when periodic Alexander values vanish and
   every pair of generators is connected by a domain, and preservation of the degree-`a` submodule
   `TauCeti.HeegaardRegionSystem.alexanderChainPiece` under `hatDifferential`.
3. **Symmetrized Laurent normalization and trefoil knot Floer Euler characteristic**: monomial-shift
   cancellation `LaurentPolynomial.T_mul_eq_self_iff` and inversion-symmetry pinning
   `LaurentPolynomial.invert_T_mul_eq_self_iff`, the generator Alexander Euler Laurent polynomial
   `TauCeti.HeegaardRegionSystem.alexanderEulerLaurent`, uniqueness of symmetric absolute Alexander
   gradings, and explicit evaluation on `trefoil ![1, 2]` matching the Conway-normalized Seifert
   Alexander polynomial `T - 1 + T⁻¹`.

## Main declarations

- `TauCeti.HeegaardRegionSystem.hatCycles`, `TauCeti.HeegaardRegionSystem.hatBoundaries`,
  `TauCeti.HeegaardRegionSystem.hatBoundariesInCycles`,
  `TauCeti.HeegaardRegionSystem.hatHomology`, `TauCeti.HeegaardRegionSystem.hatHomologyMk`:
  combinatorial hat cycle, boundary, pullback, and subquotient homology over `ZMod 2`.
- `TauCeti.HeegaardRegionSystem.hatBoundaries_le_hatCycles`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_add_two_mul_finrank_hatBoundaries`,
  `TauCeti.HeegaardRegionSystem.hatHomologyEquivOfEqZero`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_of_eq_zero`: square-zero rank-nullity and
  choice-free linear equivalence when the hat differential vanishes.
- `TauCeti.HeegaardRegionSystem.circleTimesSphereGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.lensSpaceGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.trefoilGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_circleTimesSphere_zero`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_lensSpace`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_trefoil`,
  `TauCeti.HeegaardRegionSystem.hatDifferential_trefoil_unit_ne_zero`,
  `TauCeti.HeegaardRegionSystem.hatBoundaries_trefoil_unit_ne_bot`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_trefoil_unit_torus`: genus-one dimensions (`2`,
  `p`, `3`) and singly pointed trefoil non-vanishing differential and square-zero `finrank = 1`
  witnesses.
- `TauCeti.HeegaardRegionSystem.IsAbsoluteAlexanderGrading`,
  `TauCeti.HeegaardRegionSystem.anchoredAlexanderGrading`,
  `TauCeti.HeegaardRegionSystem.alexanderChainPiece`,
  `TauCeti.HeegaardRegionSystem.alexanderEulerLaurent`: absolute Alexander gradings, anchored
  constructions, homogeneous Alexander chain pieces, and generator Alexander Euler Laurent
  polynomials.
- `LaurentPolynomial.T_mul_eq_self_iff`, `LaurentPolynomial.invert_T_mul_eq_self_iff`,
  `HeegaardRegionSystem.eq_of_isAbsoluteAlexanderGrading_of_invert_alexanderEulerLaurent_eq`,
  `TauCeti.HeegaardRegionSystem.trefoilAlexanderGrading`,
  `TauCeti.HeegaardRegionSystem.trefoilMaslovGrading`,
  `TauCeti.HeegaardRegionSystem.alexanderEulerLaurent_trefoil`,
  `TauCeti.HeegaardRegionSystem.alexanderEulerLaurent_trefoil_eq_alexander`,
  `TauCeti.HeegaardRegionSystem.eq_trefoilAlexanderGrading_of_invert_alexanderEulerLaurent_eq`,
  `TauCeti.HeegaardRegionSystem.invert_alexanderEulerLaurent_trefoil_add_one_ne_self`: uniqueness
  of symmetrized Alexander normalization, trefoil Euler characteristic, and non-symmetric shifted
  counterexample.
-/

@[expose] public section

/-! ### Monomial shifts and inversion symmetry on Laurent polynomials -/

namespace LaurentPolynomial

/-- Multiplying a nonzero Laurent polynomial `P` over any semiring by the monomial `T c` fixes `P`
if and only if the exponent shift `c` vanishes. -/
theorem T_mul_eq_self_iff {R : Type*} [Semiring R] {P : R[T;T⁻¹]} (hP : P ≠ 0) {c : ℤ} :
    T c * P = P ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ by simp [hc]⟩
  by_contra hc
  have hP' : P.coeff ≠ 0 := fun h0 ↦ hP (LaurentPolynomial.ext fun a ↦ by simp [h0])
  have hne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP'
  let m := P.coeff.support.max' hne
  have hm_mem : m ∈ P.coeff.support := Finset.max'_mem P.coeff.support hne
  have hm_coeff : P.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · have hcoeff := congrArg (fun q : R[T;T⁻¹] ↦ q.coeff m) h
    rw [coeff_T_mul] at hcoeff
    have hnotin : m - c ∉ P.coeff.support := fun hmc ↦ by
      have hle := Finset.le_max' P.coeff.support (m - c) hmc
      omega
    have hzero : P.coeff (m - c) = 0 := Finsupp.notMem_support_iff.mp hnotin
    exact hm_coeff (hcoeff.symm.trans hzero)
  · have hcoeff := congrArg (fun q : R[T;T⁻¹] ↦ q.coeff (m + c)) h
    rw [coeff_T_mul, add_sub_cancel_right] at hcoeff
    have hnotin : m + c ∉ P.coeff.support := fun hmc ↦ by
      have hle := Finset.le_max' P.coeff.support (m + c) hmc
      omega
    have hzero : P.coeff (m + c) = 0 := Finsupp.notMem_support_iff.mp hnotin
    exact hm_coeff (hcoeff.trans hzero)

/-- If a nonzero Laurent polynomial `P` over a commutative ring is fixed by Laurent inversion
(`invert P = P`), then a monomial shift `T c * P` is fixed by Laurent inversion if and only if
`c = 0`. -/
theorem invert_T_mul_eq_self_iff {R : Type*} [CommRing R] {P : R[T;T⁻¹]}
    (hP : P ≠ 0) (hsym : invert P = P) {c : ℤ} :
    invert (T c * P) = T c * P ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ by simp [hc, hsym]⟩
  rw [map_mul, invert_T, hsym] at h
  have h2 : T (2 * c) * P = P := by
    calc
      T (2 * c) * P = T c * (T c * P) := by rw [← mul_assoc, ← T_add, two_mul]
      _ = T c * (T (-c) * P) := by rw [← h]
      _ = P := by rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  have h2c : 2 * c = 0 := (T_mul_eq_self_iff hP).mp h2
  omega

end LaurentPolynomial

namespace TauCeti.HeegaardRegionSystem

/-! ### Combinatorial hat cycles, boundaries, and subquotient hat homology -/

section HatHomology

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- The combinatorial hat cycle submodule `ker(hatDifferential χ)` inside the `ZMod 2`-chain module
on generators of `H`. -/
noncomputable def hatCycles [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) : Submodule (ZMod 2) (H.Generator →₀ ZMod 2) :=
  LinearMap.ker (H.hatDifferential χ)

/-- The combinatorial hat boundary submodule `range(hatDifferential χ)` inside the `ZMod 2`-chain
module on generators of `H`. -/
noncomputable def hatBoundaries [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) : Submodule (ZMod 2) (H.Generator →₀ ZMod 2) :=
  LinearMap.range (H.hatDifferential χ)

/-- Shortcut additive group instance on `hatCycles` for quotient elaboration. -/
noncomputable instance instAddCommGroupHatCycles [Fintype Point] [DecidableEq Region]
    [Fintype Region] (χ : Region → ℤ) : AddCommGroup (H.hatCycles χ) := inferInstance

/-- Shortcut `ZMod 2`-module instance on `hatCycles` for quotient elaboration. -/
noncomputable instance instModuleHatCycles [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) : Module (ZMod 2) (H.hatCycles χ) := inferInstance

/-- The pullback of `hatBoundaries χ` along the inclusion of `hatCycles χ`, consisting of hat
cycles that are also hat boundaries. -/
noncomputable def hatBoundariesInCycles [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) : Submodule (ZMod 2) (H.hatCycles χ) :=
  (H.hatBoundaries χ).comap (H.hatCycles χ).subtype

/-- The combinatorial hat Heegaard Floer homology `hatCycles χ ⧸ hatBoundariesInCycles χ` of the
region incidence system `H` with region Euler characteristics `χ`. -/
def hatHomology (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) : Type _ :=
  H.hatCycles χ ⧸ H.hatBoundariesInCycles χ

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- Defining formula for `TauCeti.HeegaardRegionSystem.hatCycles`. -/
theorem hatCycles_def (χ : Region → ℤ) :
    H.hatCycles χ = LinearMap.ker (H.hatDifferential χ) := rfl

variable {H} in
/-- Membership characterization for `hatCycles`: a chain `c` is a hat cycle iff
`H.hatDifferential χ c = 0`. -/
@[simp, grind =]
theorem mem_hatCycles_iff {χ : Region → ℤ} {c : H.Generator →₀ ZMod 2} :
    c ∈ H.hatCycles χ ↔ H.hatDifferential χ c = 0 :=
  Iff.rfl

/-- Defining formula for `TauCeti.HeegaardRegionSystem.hatBoundaries`. -/
theorem hatBoundaries_def (χ : Region → ℤ) :
    H.hatBoundaries χ = LinearMap.range (H.hatDifferential χ) := rfl

variable {H} in
/-- Membership characterization for `hatBoundaries`: a chain `c` is a hat boundary iff it lies in
the image of `H.hatDifferential χ`. -/
@[simp, grind =]
theorem mem_hatBoundaries_iff {χ : Region → ℤ} {c : H.Generator →₀ ZMod 2} :
    c ∈ H.hatBoundaries χ ↔ ∃ b, H.hatDifferential χ b = c :=
  Iff.rfl

/-- Defining formula for `TauCeti.HeegaardRegionSystem.hatBoundariesInCycles`. -/
theorem hatBoundariesInCycles_def (χ : Region → ℤ) :
    H.hatBoundariesInCycles χ = (H.hatBoundaries χ).comap (H.hatCycles χ).subtype := rfl

variable {H} in
/-- Membership characterization for `hatBoundariesInCycles`: a hat cycle `z` lies in
`hatBoundariesInCycles χ` iff its underlying chain lies in `hatBoundaries χ`. -/
@[simp, grind =]
theorem mem_hatBoundariesInCycles_iff {χ : Region → ℤ} {z : H.hatCycles χ} :
    z ∈ H.hatBoundariesInCycles χ ↔ (z : H.Generator →₀ ZMod 2) ∈ H.hatBoundaries χ :=
  Iff.rfl

/-- Additive group structure on `hatHomology H χ`. -/
noncomputable instance instAddCommGroupHatHomology (χ : Region → ℤ) :
    AddCommGroup (H.hatHomology χ) :=
  Submodule.Quotient.addCommGroup (H.hatBoundariesInCycles χ)

/-- `ZMod 2`-vector space structure on `hatHomology H χ`. -/
noncomputable instance instModuleHatHomology (χ : Region → ℤ) :
    Module (ZMod 2) (H.hatHomology χ) :=
  Submodule.Quotient.module' (H.hatBoundariesInCycles χ)

/-- The canonical `ZMod 2`-linear quotient projection from hat cycles onto `hatHomology H χ`. -/
noncomputable def hatHomologyMk (χ : Region → ℤ) :
    H.hatCycles χ →ₗ[ZMod 2] H.hatHomology χ :=
  (H.hatBoundariesInCycles χ).mkQ

/-- Defining formula for `TauCeti.HeegaardRegionSystem.hatHomologyMk`. -/
theorem hatHomologyMk_def (χ : Region → ℤ) :
    H.hatHomologyMk χ = (H.hatBoundariesInCycles χ).mkQ := rfl

variable {H} in
/-- A hat cycle `z` represents `0` in `hatHomology H χ` iff its underlying chain is a hat
boundary. -/
@[simp, grind =]
theorem hatHomologyMk_eq_zero_iff {χ : Region → ℤ} {z : H.hatCycles χ} :
    H.hatHomologyMk χ z = 0 ↔ (z : H.Generator →₀ ZMod 2) ∈ H.hatBoundaries χ :=
  Submodule.Quotient.mk_eq_zero _

variable {H} in
/-- Two hat cycles project to the same class in `hatHomology H χ` if and only if their difference
in the ambient chain module is a hat boundary. -/
theorem hatHomologyMk_eq_iff {χ : Region → ℤ} {z w : H.hatCycles χ} :
    H.hatHomologyMk χ z = H.hatHomologyMk χ w ↔
      (z : H.Generator →₀ ZMod 2) - w ∈ H.hatBoundaries χ := by
  rw [← sub_eq_zero, ← map_sub, hatHomologyMk_eq_zero_iff, Submodule.coe_sub]

variable {H} {χ : Region → ℤ}

/-- When the hat differential squares to zero, every hat boundary is a hat cycle. -/
theorem hatBoundaries_le_hatCycles (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    H.hatBoundaries χ ≤ H.hatCycles χ := by
  rintro _ ⟨c, rfl⟩
  exact LinearMap.congr_fun hd c

local instance instFactPrimeTwoHatHomology : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Rank-nullity for square-zero hat differentials**: when `hatDifferential χ` squares to zero,
the `ZMod 2`-dimension of `hatHomology H χ` plus twice the `ZMod 2`-dimension of
`hatBoundaries H χ` equals the number of Heegaard generators. -/
theorem finrank_hatHomology_add_two_mul_finrank_hatBoundaries
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    Module.finrank (ZMod 2) (H.hatHomology χ) +
      2 * Module.finrank (ZMod 2) (H.hatBoundaries χ) = Fintype.card H.Generator := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (H.hatDifferential χ)
  have hle := H.hatBoundaries_le_hatCycles hd
  have hB : Module.finrank (ZMod 2) (H.hatBoundariesInCycles χ) =
      Module.finrank (ZMod 2) (H.hatBoundaries χ) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hq : Module.finrank (ZMod 2) (H.hatHomology χ) +
      Module.finrank (ZMod 2) (H.hatBoundariesInCycles χ) =
        Module.finrank (ZMod 2) (H.hatCycles χ) :=
    Submodule.finrank_quotient_add_finrank (H.hatBoundariesInCycles χ)
  rw [Module.finrank_finsupp_self] at hrk
  rw [← hatBoundaries_def, ← hatCycles_def] at hrk
  omega

/-- When `hatDifferential χ = 0`, every chain is a hat cycle. -/
theorem hatCycles_eq_top_of_eq_zero (h0 : H.hatDifferential χ = 0) :
    H.hatCycles χ = ⊤ := by
  rw [hatCycles_def, h0, LinearMap.ker_zero]

/-- When `hatDifferential χ = 0`, the hat boundary submodule is trivial. -/
theorem hatBoundaries_eq_bot_of_eq_zero (h0 : H.hatDifferential χ = 0) :
    H.hatBoundaries χ = ⊥ := by
  rw [hatBoundaries_def, h0, LinearMap.range_zero]

/-- When `hatDifferential χ = 0`, the pullback boundary submodule inside hat cycles is trivial. -/
theorem hatBoundariesInCycles_eq_bot_of_eq_zero (h0 : H.hatDifferential χ = 0) :
    H.hatBoundariesInCycles χ = ⊥ := by
  rw [hatBoundariesInCycles_def, H.hatBoundaries_eq_bot_of_eq_zero h0,
    Submodule.comap_bot, Submodule.ker_subtype]

/-- **Vanishing-differential homology equivalence**: when `hatDifferential χ = 0`, the cycle
inclusion lifts across `hatHomologyMk` to a canonical `ZMod 2`-linear isomorphism between
`hatHomology H χ` and the full chain module `H.Generator →₀ ZMod 2`. -/
noncomputable def hatHomologyEquivOfEqZero (h0 : H.hatDifferential χ = 0) :
    H.hatHomology χ ≃ₗ[ZMod 2] (H.Generator →₀ ZMod 2) :=
  LinearEquiv.ofLinearMap
    ((H.hatBoundariesInCycles χ).liftQ (H.hatCycles χ).subtype
      (by rw [H.hatBoundariesInCycles_eq_bot_of_eq_zero h0]; exact bot_le))
    ((H.hatHomologyMk χ).comp
      (LinearMap.codRestrict (H.hatCycles χ) LinearMap.id
        (fun c ↦ by simp [h0])))
    (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective (H.hatBoundariesInCycles χ) q
      rfl)

/-- Forward evaluation of `hatHomologyEquivOfEqZero` on a cycle class recovers the underlying
chain. -/
@[simp]
theorem hatHomologyEquivOfEqZero_apply_mk (h0 : H.hatDifferential χ = 0) (z : H.hatCycles χ) :
    H.hatHomologyEquivOfEqZero h0 (H.hatHomologyMk χ z) = (z : H.Generator →₀ ZMod 2) :=
  rfl

/-- Inverse evaluation of `hatHomologyEquivOfEqZero` sends any chain to its homology class. -/
@[simp]
theorem hatHomologyEquivOfEqZero_symm_apply (h0 : H.hatDifferential χ = 0)
    (c : H.Generator →₀ ZMod 2) :
    (H.hatHomologyEquivOfEqZero h0).symm c =
      H.hatHomologyMk χ ⟨c, by simp [h0]⟩ :=
  rfl

/-- When `hatDifferential χ = 0`, the `ZMod 2`-dimension of `hatHomology H χ` equals the number of
Heegaard generators. -/
theorem finrank_hatHomology_of_eq_zero (h0 : H.hatDifferential χ = 0) :
    Module.finrank (ZMod 2) (H.hatHomology χ) = Fintype.card H.Generator := by
  rw [(H.hatHomologyEquivOfEqZero h0).finrank_eq, Module.finrank_finsupp_self]

end HatHomology

/-! ### Genus-one generator equivalences, dimensions, and singly pointed trefoil witnesses -/

section GenusOneExamples

local instance instFactPrimeTwoGenusOne : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Explicit bijection between `Fin 2` and the generators of the genus-one diagram
`circleTimesSphere r`. -/
def circleTimesSphereGeneratorEquiv (r : Fin 3) :
    Fin 2 ≃ (circleTimesSphere r).Generator where
  toFun := circleTimesSphereGenerator r
  invFun x := x.2 0
  left_inv a := by
    simpa only [HeegaardIntersectionSystem.point_apply] using
      circleTimesSphereGenerator_point r a 0
  right_inv := circleTimesSphereGenerator_snd_zero r

/-- Forward evaluation of `circleTimesSphereGeneratorEquiv`. -/
@[simp]
theorem circleTimesSphereGeneratorEquiv_apply (r : Fin 3) (a : Fin 2) :
    circleTimesSphereGeneratorEquiv r a = circleTimesSphereGenerator r a := rfl

/-- Inverse evaluation of `circleTimesSphereGeneratorEquiv`. -/
@[simp]
theorem circleTimesSphereGeneratorEquiv_symm_apply (r : Fin 3)
    (x : (circleTimesSphere r).Generator) :
    (circleTimesSphereGeneratorEquiv r).symm x = x.2 0 := rfl

/-- The genus-one diagram `circleTimesSphere r` has exactly two generators. -/
@[simp]
theorem card_generator_circleTimesSphere (r : Fin 3) :
    Fintype.card (circleTimesSphere r).Generator = 2 := by
  rw [← Fintype.card_congr (circleTimesSphereGeneratorEquiv r), Fintype.card_fin]

/-- With the basepoint in the annulus `0` and Euler characteristics `![0, 1, 1]`, the combinatorial
hat Heegaard Floer homology of `circleTimesSphere 0` has `ZMod 2`-dimension `2`. -/
theorem finrank_hatHomology_circleTimesSphere_zero :
    Module.finrank (ZMod 2) ((circleTimesSphere 0).hatHomology ![0, 1, 1]) = 2 := by
  rw [finrank_hatHomology_of_eq_zero hatDifferential_circleTimesSphere_zero,
    card_generator_circleTimesSphere]

/-- Explicit bijection between `ZMod p` and the generators of the genus-one lens space diagram
`lensSpace p q r`. -/
def lensSpaceGeneratorEquiv (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    ZMod p ≃ (lensSpace p q r).Generator where
  toFun := lensSpaceGenerator p q r
  invFun x := x.2 0
  left_inv a := coe_lensSpaceGenerator_snd (p := p) (q := q) (r := r) a 0
  right_inv := lensSpaceGenerator_point

/-- Forward evaluation of `lensSpaceGeneratorEquiv`. -/
@[simp]
theorem lensSpaceGeneratorEquiv_apply (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r a : ZMod p) :
    lensSpaceGeneratorEquiv p q r a = lensSpaceGenerator p q r a := rfl

/-- Inverse evaluation of `lensSpaceGeneratorEquiv`. -/
@[simp]
theorem lensSpaceGeneratorEquiv_symm_apply (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p)
    (x : (lensSpace p q r).Generator) :
    (lensSpaceGeneratorEquiv p q r).symm x = x.2 0 := rfl

/-- The genus-one lens space diagram `lensSpace p q r` has exactly `p` generators. -/
@[simp]
theorem card_generator_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    Fintype.card (lensSpace p q r).Generator = p := by
  rw [← Fintype.card_congr (lensSpaceGeneratorEquiv p q r), ZMod.card]

/-- The combinatorial hat Heegaard Floer homology of the genus-one lens space diagram
`lensSpace p q r` with region Euler characteristics `1` has `ZMod 2`-dimension `p`. -/
theorem finrank_hatHomology_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    Module.finrank (ZMod 2) ((lensSpace p q r).hatHomology 1) = p := by
  rw [finrank_hatHomology_of_eq_zero hatDifferential_lensSpace, card_generator_lensSpace]

/-- Explicit bijection between `Fin 3` and the generators of the genus-one trefoil diagram
`trefoil b`. -/
def trefoilGeneratorEquiv {B : Type*} (b : B → Fin 3) :
    Fin 3 ≃ (trefoil b).Generator where
  toFun := trefoilGenerator b
  invFun x := x.2 0
  left_inv a := by
    simpa only [HeegaardIntersectionSystem.point_apply] using
      trefoilGenerator_point (b := b) a 0
  right_inv := trefoilGenerator_snd_zero

/-- Forward evaluation of `trefoilGeneratorEquiv`. -/
@[simp]
theorem trefoilGeneratorEquiv_apply {B : Type*} (b : B → Fin 3) (a : Fin 3) :
    trefoilGeneratorEquiv b a = trefoilGenerator b a := rfl

/-- Inverse evaluation of `trefoilGeneratorEquiv`. -/
@[simp]
theorem trefoilGeneratorEquiv_symm_apply {B : Type*} (b : B → Fin 3)
    (x : (trefoil b).Generator) :
    (trefoilGeneratorEquiv b).symm x = x.2 0 := rfl

/-- The genus-one trefoil diagram `trefoil b` has exactly three generators. -/
@[simp]
theorem card_generator_trefoil {B : Type*} (b : B → Fin 3) :
    Fintype.card (trefoil b).Generator = 3 := by
  rw [← Fintype.card_congr (trefoilGeneratorEquiv b), Fintype.card_fin]

/-- The generator type of the genus-one trefoil diagram `trefoil b` is nontrivial. -/
theorem nontrivial_generator_trefoil {B : Type*} (b : B → Fin 3) :
    Nontrivial (trefoil b).Generator :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_generator_trefoil]; decide)

/-- On the doubly pointed genus-one trefoil diagram `trefoil ![1, 2]`, the combinatorial hat
Heegaard Floer homology has `ZMod 2`-dimension `3` for every region Euler-characteristic
assignment `χ`. -/
theorem finrank_hatHomology_trefoil (χ : Fin 3 → ℤ) :
    Module.finrank (ZMod 2) ((trefoil ![1, 2]).hatHomology χ) = 3 := by
  rw [finrank_hatHomology_of_eq_zero (hatDifferential_trefoil χ), card_generator_trefoil]

/-- On the singly pointed trefoil diagram `trefoil (fun _ : Unit ↦ 1)` pointed in `B_w = 1`, the
bigon `B_z = Pi.single 2 1` is counted by `hatDomains 1` from `x₀` to `x₂`. -/
theorem mem_hatDomains_trefoil_unit_zero_two :
    (Pi.single 2 1 : Fin 3 → ℤ) ∈
      (trefoil (fun _ : Unit ↦ 1)).hatDomains 1
        (trefoilGenerator _ 0) (trefoilGenerator _ 2) :=
  mem_hatDomains_iff.mpr ⟨isDomainBetween_trefoil_single_two,
    fun _ ↦ by rw [trefoil_basepoint]; decide,
    Pi.single_nonneg.mpr zero_le_one, maslovIndex_trefoil_single_two⟩

/-- On the singly pointed trefoil diagram `trefoil (fun _ : Unit ↦ 1)` with `χ = 1`, the hat
coefficient from `x₀` to `x₂` equals `1`. -/
theorem hatCoefficient_trefoil_unit_zero_two :
    (trefoil (fun _ : Unit ↦ 1)).hatCoefficient 1
      (trefoilGenerator _ 0) (trefoilGenerator _ 2) = 1 :=
  (hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot periodicDomains_trefoil).mpr
    ⟨Pi.single 2 1, mem_hatDomains_trefoil_unit_zero_two⟩

/-- Non-vanishing witness for the hat differential: on the singly pointed trefoil diagram
`trefoil (fun _ : Unit ↦ 1)` with `χ = 1`, `hatDifferential 1 ≠ 0`. -/
theorem hatDifferential_trefoil_unit_ne_zero :
    (trefoil (fun _ : Unit ↦ 1)).hatDifferential 1 ≠ 0 := by
  intro h0
  have h1 := (hatDifferential_eq_zero_iff.mp h0)
    (trefoilGenerator _ 0) (trefoilGenerator _ 2)
  rw [hatCoefficient_trefoil_unit_zero_two] at h1
  exact one_ne_zero h1

/-- Non-triviality witness for hat boundaries: on the singly pointed trefoil diagram
`trefoil (fun _ : Unit ↦ 1)` with `χ = 1`, `hatBoundaries 1 ≠ ⊥`. -/
theorem hatBoundaries_trefoil_unit_ne_bot :
    (trefoil (fun _ : Unit ↦ 1)).hatBoundaries 1 ≠ ⊥ := by
  rw [hatBoundaries_def, Submodule.ne_bot_iff]
  refine ⟨(trefoil (fun _ : Unit ↦ 1)).hatDifferential 1
    (Finsupp.single (trefoilGenerator _ 0) 1), ⟨_, rfl⟩, ?_⟩
  intro h0
  have h1 := DFunLike.congr_fun h0 (trefoilGenerator _ 2)
  rw [hatDifferential_single_apply, one_mul, hatCoefficient_trefoil_unit_zero_two] at h1
  exact one_ne_zero h1

private theorem trefoilGenerator_ne_of_ne {B : Type*} {b : B → Fin 3} {a c : Fin 3}
    (h : a ≠ c) : trefoilGenerator b a ≠ trefoilGenerator b c := by
  intro heq
  have hp := congrArg (fun g ↦ (trefoil b).point g 0) heq
  simp only [trefoilGenerator_point] at hp
  exact h hp

private theorem mem_hatDomains_trefoil_unit_torus_zero_two :
    (Pi.single 2 1 : Fin 3 → ℤ) ∈
      (trefoil (fun _ : Unit ↦ 1)).hatDomains ![-1, 1, 1]
        (trefoilGenerator _ 0) (trefoilGenerator _ 2) := by
  refine mem_hatDomains_iff.mpr ⟨isDomainBetween_trefoil_single_two,
    fun _ ↦ by rw [trefoil_basepoint]; decide,
    Pi.single_nonneg.mpr zero_le_one, ?_⟩
  norm_num +decide [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
    pointMeasure_apply, Pi.single_apply, Fin.sum_univ_three]

private theorem hatDomains_trefoil_unit_torus_eq_empty_of_ne {a c : Fin 3}
    (h02 : ¬(a = 0 ∧ c = 2)) :
    (trefoil (fun _ : Unit ↦ 1)).hatDomains ![-1, 1, 1]
      (trefoilGenerator _ a) (trefoilGenerator _ c) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD ↦ ?_
  obtain ⟨hDom, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
  have hz1 : D 1 = 0 := by simpa only [trefoil_basepoint] using hz ()
  obtain ⟨hd0, hd1⟩ := (isDomainBetween_trefoil_iff a c D).mp hDom
  have h0 : 0 ≤ D 0 := hD0 0
  have h2 : 0 ≤ D 2 := hD0 2
  have hd1' : D 0 = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) := by omega
  have hd0' : D 2 = D 0 - ((if c = 0 then 1 else 0) - (if a = 0 then 1 else 0)) := by omega
  fin_cases a <;> fin_cases c
  · have hEq : D = 0 := funext fun r ↦ by fin_cases r <;> simp_all
    rw [hEq] at hμ; simp at hμ
  · have hEq : D = Pi.single 0 1 + 2 • Pi.single 2 1 := funext fun r ↦ by fin_cases r <;> simp_all
    rw [hEq] at hμ
    norm_num +decide [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
      pointMeasure_apply, Pi.single_apply, Fin.sum_univ_three] at hμ
  · exact h02 ⟨rfl, rfl⟩
  · simp_all
  · have hEq : D = 0 := funext fun r ↦ by fin_cases r <;> simp_all
    rw [hEq] at hμ; simp at hμ
  · simp_all
  · simp_all
  · have hEq : D = Pi.single 0 1 + Pi.single 2 1 := funext fun r ↦ by fin_cases r <;> simp_all
    rw [hEq] at hμ
    norm_num +decide [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
      pointMeasure_apply, Pi.single_apply, Fin.sum_univ_three] at hμ
  · have hEq : D = 0 := funext fun r ↦ by fin_cases r <;> simp_all
    rw [hEq] at hμ; simp at hμ

private theorem hatCoefficient_trefoil_unit_torus (a c : Fin 3) :
    (trefoil (fun _ : Unit ↦ 1)).hatCoefficient ![-1, 1, 1]
      (trefoilGenerator _ a) (trefoilGenerator _ c) =
      if a = 0 ∧ c = 2 then 1 else 0 := by
  split_ifs with hac
  · rcases hac with ⟨rfl, rfl⟩
    exact (hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot periodicDomains_trefoil).mpr
      ⟨Pi.single 2 1, mem_hatDomains_trefoil_unit_torus_zero_two⟩
  · exact hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (hatDomains_trefoil_unit_torus_eq_empty_of_ne hac)

private theorem hatDifferential_trefoil_unit_torus_single (a : Fin 3) :
    (trefoil (fun _ : Unit ↦ 1)).hatDifferential ![-1, 1, 1]
      (Finsupp.single (trefoilGenerator _ a) 1) =
      if a = 0 then Finsupp.single (trefoilGenerator _ 2) 1 else 0 := by
  ext y
  rw [← trefoilGenerator_snd_zero y]
  generalize (y.2 0 : Fin 3) = c
  rw [hatDifferential_single_apply, one_mul, hatCoefficient_trefoil_unit_torus]
  fin_cases a <;> fin_cases c <;>
    simp [Finsupp.single_eq_of_ne (trefoilGenerator_ne_of_ne (by decide : (0 : Fin 3) ≠ 2)),
      Finsupp.single_eq_of_ne (trefoilGenerator_ne_of_ne (by decide : (1 : Fin 3) ≠ 2))]

/-- Square-zero differential witness with nontrivial image: on `trefoil (fun _ : Unit ↦ 1)` with
`χ = ![-1, 1, 1]`, the hat differential sends `x₀` to `x₂` and kills `x₁` and `x₂`, hence squares
to zero while having `hatBoundaries ![-1, 1, 1] ≠ ⊥`. -/
theorem hatDifferential_trefoil_unit_torus_comp_self :
    (trefoil (fun _ : Unit ↦ 1)).hatDifferential ![-1, 1, 1] ∘ₗ
      (trefoil (fun _ : Unit ↦ 1)).hatDifferential ![-1, 1, 1] = 0 := by
  ext x y
  rw [← trefoilGenerator_snd_zero x]
  generalize (x.2 0 : Fin 3) = a
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    hatDifferential_trefoil_unit_torus_single, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  split_ifs with ha
  · rw [hatDifferential_trefoil_unit_torus_single]
    simp
  · simp

/-- Active rank-nullity witness with `hatBoundaries ≠ ⊥`: on `trefoil (fun _ : Unit ↦ 1)` with
`χ = ![-1, 1, 1]`, `hatBoundaries` has dimension `1` and `hatHomology` has `ZMod 2`-dimension `1`
(`1 + 2 * 1 = 3`). -/
theorem finrank_hatHomology_trefoil_unit_torus :
    Module.finrank (ZMod 2) ((trefoil (fun _ : Unit ↦ 1)).hatHomology ![-1, 1, 1]) = 1 := by
  have hrk := finrank_hatHomology_add_two_mul_finrank_hatBoundaries
    hatDifferential_trefoil_unit_torus_comp_self
  rw [card_generator_trefoil] at hrk
  have hB : Module.finrank (ZMod 2) ((trefoil (fun _ : Unit ↦ 1)).hatBoundaries ![-1, 1, 1]) =
      1 := by
    have hspan : (trefoil (fun _ : Unit ↦ 1)).hatBoundaries ![-1, 1, 1] =
        Submodule.span (ZMod 2) {Finsupp.single (trefoilGenerator _ 2) 1} := by
      ext c
      rw [mem_hatBoundaries_iff, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨b, rfl⟩
        refine ⟨b (trefoilGenerator _ 0), ?_⟩
        have hb : b = ∑ a : Fin 3, b (trefoilGenerator _ a) •
            Finsupp.single (trefoilGenerator _ a) 1 := by
          simpa only [trefoilGeneratorEquiv_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.univ_sum_single] using
            (Equiv.sum_comp (trefoilGeneratorEquiv (fun _ : Unit ↦ 1))
              fun g ↦ b g • Finsupp.single g (1 : ZMod 2)).symm
        nth_rw 2 [hb]
        rw [map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul,
          hatDifferential_trefoil_unit_torus_single,
          hatDifferential_trefoil_unit_torus_single,
          hatDifferential_trefoil_unit_torus_single]
        simp
      · rintro ⟨r, rfl⟩
        refine ⟨r • Finsupp.single (trefoilGenerator _ 0) 1, ?_⟩
        rw [map_smul, hatDifferential_trefoil_unit_torus_single]
        simp
    rw [hspan]
    exact finrank_span_singleton (Finsupp.single_ne_zero.mpr one_ne_zero)
  omega

end GenusOneExamples

/-! ### Absolute Alexander gradings, homogeneous chain pieces, and Laurent Euler polynomials -/

section Alexander

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- An integer-valued function `A` on the generators of `H` is an absolute Alexander grading for
the basepoints `(w, z)` if `A x - A y = H.relativeAlexanderGrading w z x y` for all generators
`x` and `y`. -/
def IsAbsoluteAlexanderGrading (w z : Basepoint) (A : H.Generator → ℤ) : Prop :=
  ∀ x y : H.Generator, A x - A y = H.relativeAlexanderGrading w z x y

variable {H} in
/-- Characterization of `IsAbsoluteAlexanderGrading w z A` as matching
`H.relativeAlexanderGrading w z` on all pairs of generators. -/
@[grind =]
theorem isAbsoluteAlexanderGrading_iff {w z : Basepoint} {A : H.Generator → ℤ} :
    H.IsAbsoluteAlexanderGrading w z A ↔
      ∀ x y : H.Generator, A x - A y = H.relativeAlexanderGrading w z x y :=
  Iff.rfl

variable {H} in
/-- Shifting an absolute Alexander grading by an additive integer constant yields another absolute
Alexander grading. -/
theorem IsAbsoluteAlexanderGrading.add_const {w z : Basepoint} {A : H.Generator → ℤ}
    (hA : H.IsAbsoluteAlexanderGrading w z A) (c : ℤ) :
    H.IsAbsoluteAlexanderGrading w z (fun x ↦ A x + c) := by
  intro x y
  dsimp only
  have hxy := hA x y
  omega

variable {H} in
/-- Any two absolute Alexander gradings for the same basepoint pair `(w, z)` have constant
difference across all pairs of generators. -/
theorem IsAbsoluteAlexanderGrading.sub_eq_sub {w z : Basepoint} {A A' : H.Generator → ℤ}
    (hA : H.IsAbsoluteAlexanderGrading w z A) (hA' : H.IsAbsoluteAlexanderGrading w z A')
    (x y : H.Generator) :
    A' x - A x = A' y - A y := by
  have h1 := hA x y
  have h2 := hA' x y
  omega

variable {H} in
/-- Given an absolute Alexander grading `A` and a reference generator `x₀`, a function `A'` is an
absolute Alexander grading if and only if `A'` differs from `A` by a uniform integer constant. -/
theorem isAbsoluteAlexanderGrading_iff_exists_add_const {w z : Basepoint}
    {A A' : H.Generator → ℤ} (hA : H.IsAbsoluteAlexanderGrading w z A)
    (x₀ : H.Generator) :
    H.IsAbsoluteAlexanderGrading w z A' ↔ ∃ c : ℤ, ∀ x, A' x = A x + c := by
  refine ⟨fun hA' ↦ ⟨A' x₀ - A x₀, fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h := hA.sub_eq_sub hA' x x₀
    omega
  · convert hA.add_const c with x
    exact hc x

/-- The candidate Alexander function anchored at a reference generator `x₀` with value `a₀`:
`x ↦ a₀ + H.relativeAlexanderGrading w z x x₀`. -/
noncomputable def anchoredAlexanderGrading (w z : Basepoint) (x₀ : H.Generator) (a₀ : ℤ)
    (x : H.Generator) : ℤ :=
  a₀ + H.relativeAlexanderGrading w z x x₀

/-- Defining formula for `TauCeti.HeegaardRegionSystem.anchoredAlexanderGrading`. -/
theorem anchoredAlexanderGrading_def (w z : Basepoint) (x₀ : H.Generator) (a₀ : ℤ)
    (x : H.Generator) :
    H.anchoredAlexanderGrading w z x₀ a₀ x = a₀ + H.relativeAlexanderGrading w z x x₀ :=
  rfl

variable {H} in
/-- When the periodic Alexander value subgroup vanishes, the anchored Alexander function takes its
prescribed value `a₀` at the anchor generator `x₀`. -/
@[simp]
theorem anchoredAlexanderGrading_self {w z : Basepoint}
    (hP : H.periodicAlexanderValues w z = ⊥) (x₀ : H.Generator) (a₀ : ℤ) :
    H.anchoredAlexanderGrading w z x₀ a₀ x₀ = a₀ := by
  rw [anchoredAlexanderGrading_def, relativeAlexanderGrading_self hP, add_zero]

variable {H} in
/-- When the periodic Alexander value subgroup vanishes and every pair of generators is connected
by a domain, `anchoredAlexanderGrading` is an absolute Alexander grading. -/
theorem isAbsoluteAlexanderGrading_anchoredAlexanderGrading {w z : Basepoint}
    (hP : H.periodicAlexanderValues w z = ⊥)
    (hDom : ∀ x y : H.Generator, ∃ D, H.IsDomainBetween x y D)
    (x₀ : H.Generator) (a₀ : ℤ) :
    H.IsAbsoluteAlexanderGrading w z (H.anchoredAlexanderGrading w z x₀ a₀) := by
  intro x y
  obtain ⟨Dxy, hDxy⟩ := hDom x y
  obtain ⟨Dyx₀, hDyx₀⟩ := hDom y x₀
  have hadd := hDxy.relativeAlexanderGrading_add hP hDyx₀
  rw [anchoredAlexanderGrading_def, anchoredAlexanderGrading_def]
  omega

/-- The degree-`a` Alexander chain piece: the `ZMod 2`-submodule of finitely supported generator
chains whose support lies entirely in Alexander degree `a`. -/
def alexanderChainPiece (A : H.Generator → ℤ) (a : ℤ) :
    Submodule (ZMod 2) (H.Generator →₀ ZMod 2) where
  carrier := {c | ∀ x ∈ c.support, A x = a}
  add_mem' {c d} hc hd x hx := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hxc | hxd
    · exact hc x hxc
    · exact hd x hxd
  zero_mem' x hx := by simp at hx
  smul_mem' _ {c} hc x hx := hc x (Finsupp.support_smul hx)

/-- Defining carrier set of `TauCeti.HeegaardRegionSystem.alexanderChainPiece`. -/
theorem alexanderChainPiece_def (A : H.Generator → ℤ) (a : ℤ) :
    (H.alexanderChainPiece A a : Set (H.Generator →₀ ZMod 2)) =
      {c | ∀ x ∈ c.support, A x = a} := rfl

variable {H} in
/-- Membership characterization for `alexanderChainPiece`: a chain `c` lies in the degree-`a`
piece iff every generator in `c.support` has Alexander degree `a`. -/
@[simp, grind =]
theorem mem_alexanderChainPiece_iff {A : H.Generator → ℤ} {a : ℤ}
    {c : H.Generator →₀ ZMod 2} :
    c ∈ H.alexanderChainPiece A a ↔ ∀ x ∈ c.support, A x = a :=
  Iff.rfl

variable {H} in
/-- A single-generator chain `Finsupp.single x r` lies in `alexanderChainPiece A a` iff `r = 0`
or `A x = a`. -/
@[grind =]
theorem single_mem_alexanderChainPiece_iff {A : H.Generator → ℤ} {a : ℤ}
    {x : H.Generator} {r : ZMod 2} :
    Finsupp.single x r ∈ H.alexanderChainPiece A a ↔ r = 0 ∨ A x = a := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp [hr]

variable {H} in
/-- **Alexander preservation of the hat differential**: when the periodic Alexander value subgroup
vanishes and `A` is an absolute Alexander grading for `(w, z)`, the hat differential preserves
every homogeneous Alexander chain piece `alexanderChainPiece A a`. -/
theorem hatDifferential_mem_alexanderChainPiece [Fintype Point] [DecidableEq Region]
    [Fintype Region] {w z : Basepoint} {A : H.Generator → ℤ} {χ : Region → ℤ} {a : ℤ}
    (hP : H.periodicAlexanderValues w z = ⊥)
    (hA : H.IsAbsoluteAlexanderGrading w z A)
    {c : H.Generator →₀ ZMod 2} (hc : c ∈ H.alexanderChainPiece A a) :
    H.hatDifferential χ c ∈ H.alexanderChainPiece A a := by
  rw [mem_alexanderChainPiece_iff] at hc ⊢
  intro y hy
  rw [Finsupp.mem_support_iff, hatDifferential_apply] at hy
  obtain ⟨x, hxc, hterm⟩ : ∃ x ∈ c.support, c x * H.hatCoefficient χ x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (Finset.sum_eq_zero h)
  have hcoeff : H.hatCoefficient χ x y ≠ 0 := right_ne_zero_of_mul hterm
  have hrel := relativeAlexanderGrading_eq_zero_of_hatCoefficient_ne_zero hP hcoeff
  have hdiff := hA x y
  have hAx := hc x hxc
  omega

/-- The generator Alexander Euler Laurent polynomial `∑ x, (-1)^{M(x)} T^{A(x)}` in `ℤ[T;T⁻¹]`
associated to an Alexander grading `A` and an integer Maslov grading `M`. -/
noncomputable def alexanderEulerLaurent (A M : H.Generator → ℤ) : LaurentPolynomial ℤ :=
  ∑ x : H.Generator, (M x).negOnePow • LaurentPolynomial.T (A x)

/-- Defining formula for `TauCeti.HeegaardRegionSystem.alexanderEulerLaurent`. -/
theorem alexanderEulerLaurent_def (A M : H.Generator → ℤ) :
    H.alexanderEulerLaurent A M =
      ∑ x : H.Generator, (M x).negOnePow • LaurentPolynomial.T (A x) :=
  rfl

/-- Shifting an Alexander grading by an integer constant `c` multiplies the generator Alexander
Euler Laurent polynomial by `T c`. -/
theorem alexanderEulerLaurent_add_const (A M : H.Generator → ℤ) (c : ℤ) :
    H.alexanderEulerLaurent (fun x ↦ A x + c) M =
      LaurentPolynomial.T c * H.alexanderEulerLaurent A M := by
  rw [alexanderEulerLaurent_def, alexanderEulerLaurent_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [add_comm (A x) c, LaurentPolynomial.T_add, mul_smul_comm]

variable {H} in
/-- **Uniqueness of symmetrized Alexander normalization**: on a diagram with at least one generator,
at most one absolute Alexander grading for `(w, z)` has a nonzero generator Alexander Euler Laurent
polynomial fixed by Laurent inversion (`invert P = P`). -/
theorem eq_of_isAbsoluteAlexanderGrading_of_invert_alexanderEulerLaurent_eq
    [Nonempty H.Generator] {w z : Basepoint} {A A' M : H.Generator → ℤ}
    (hA : H.IsAbsoluteAlexanderGrading w z A)
    (hA' : H.IsAbsoluteAlexanderGrading w z A')
    (hne : H.alexanderEulerLaurent A M ≠ 0)
    (hsym : LaurentPolynomial.invert (H.alexanderEulerLaurent A M) =
      H.alexanderEulerLaurent A M)
    (hsym' : LaurentPolynomial.invert (H.alexanderEulerLaurent A' M) =
      H.alexanderEulerLaurent A' M) :
    A' = A := by
  obtain ⟨x₀⟩ := ‹Nonempty H.Generator›
  obtain ⟨c, hc⟩ := (isAbsoluteAlexanderGrading_iff_exists_add_const hA x₀).mp hA'
  have hfun : A' = fun x ↦ A x + c := funext hc
  rw [hfun, H.alexanderEulerLaurent_add_const A M c] at hsym'
  have hc0 : c = 0 := (LaurentPolynomial.invert_T_mul_eq_self_iff hne hsym).mp hsym'
  ext x
  rw [hc x, hc0, add_zero]

end Alexander

/-! ### Doubly pointed trefoil Alexander normalization and Seifert polynomial comparison -/

section TrefoilAlexander

/-- Every pair of generators of the genus-one trefoil diagram `trefoil b` is connected by an
integral domain. -/
theorem exists_isDomainBetween_trefoil {B : Type*} (b : B → Fin 3)
    (x y : (trefoil b).Generator) :
    ∃ D, (trefoil b).IsDomainBetween x y D := by
  rw [← trefoilGenerator_snd_zero x, ← trefoilGenerator_snd_zero y]
  generalize (x.2 0 : Fin 3) = a
  generalize (y.2 0 : Fin 3) = c
  have h : ∀ k : Fin 3, ∃ D, (trefoil b).IsDomainBetween
      (trefoilGenerator b k) (trefoilGenerator b 2) D := fun k ↦ by
    fin_cases k
    · exact ⟨Pi.single 2 1, isDomainBetween_trefoil_single_two⟩
    · exact ⟨Pi.single 1 1, isDomainBetween_trefoil_single_one⟩
    · exact ⟨0, isDomainBetween_zero _⟩
  obtain ⟨Da, hDa⟩ := h a
  obtain ⟨Dc, hDc⟩ := h c
  exact ⟨Da + -Dc, hDa.add hDc.neg⟩

/-- The symmetrized absolute Alexander grading on the doubly pointed genus-one trefoil diagram
`trefoil ![1, 2]`, assigning degrees `1`, `-1`, and `0` to `x₀`, `x₁`, and `x₂`. -/
def trefoilAlexanderGrading (x : (trefoil (![1, 2] : Fin 2 → Fin 3)).Generator) : ℤ :=
  ![1, -1, 0] ((trefoil ![1, 2]).point x 0)

/-- Defining formula for `TauCeti.HeegaardRegionSystem.trefoilAlexanderGrading`. -/
theorem trefoilAlexanderGrading_def (x : (trefoil (![1, 2] : Fin 2 → Fin 3)).Generator) :
    trefoilAlexanderGrading x = ![1, -1, 0] ((trefoil ![1, 2]).point x 0) :=
  rfl

/-- The absolute Maslov grading on the doubly pointed genus-one trefoil diagram `trefoil ![1, 2]`,
assigning degrees `0`, `-2`, and `-1` to `x₀`, `x₁`, and `x₂`. -/
def trefoilMaslovGrading (x : (trefoil (![1, 2] : Fin 2 → Fin 3)).Generator) : ℤ :=
  ![0, -2, -1] ((trefoil ![1, 2]).point x 0)

/-- Defining formula for `TauCeti.HeegaardRegionSystem.trefoilMaslovGrading`. -/
theorem trefoilMaslovGrading_def (x : (trefoil (![1, 2] : Fin 2 → Fin 3)).Generator) :
    trefoilMaslovGrading x = ![0, -2, -1] ((trefoil ![1, 2]).point x 0) :=
  rfl

/-- Evaluation of `trefoilAlexanderGrading` on the `a`-th trefoil generator. -/
@[simp, grind =]
theorem trefoilAlexanderGrading_trefoilGenerator (a : Fin 3) :
    trefoilAlexanderGrading (trefoilGenerator ![1, 2] a) = ![1, -1, 0] a := by
  simp [trefoilAlexanderGrading]

/-- Evaluation of `trefoilMaslovGrading` on the `a`-th trefoil generator. -/
@[simp, grind =]
theorem trefoilMaslovGrading_trefoilGenerator (a : Fin 3) :
    trefoilMaslovGrading (trefoilGenerator ![1, 2] a) = ![0, -2, -1] a := by
  simp [trefoilMaslovGrading]

/-- `trefoilAlexanderGrading` coincides with the anchored Alexander grading on `trefoil ![1, 2]`
anchored at `(x₂, 0)`. -/
theorem trefoilAlexanderGrading_eq_anchoredAlexanderGrading :
    trefoilAlexanderGrading =
      (trefoil (![1, 2] : Fin 2 → Fin 3)).anchoredAlexanderGrading 0 1
        (trefoilGenerator ![1, 2] 2) 0 := by
  ext x
  rw [← trefoilGenerator_snd_zero x]
  generalize (x.2 0 : Fin 3) = a
  rw [trefoilAlexanderGrading_trefoilGenerator, anchoredAlexanderGrading_def, zero_add]
  fin_cases a <;> simp

/-- `trefoilAlexanderGrading` is an absolute Alexander grading on the doubly pointed trefoil
diagram `trefoil ![1, 2]` for `(w, z) = (0, 1)`. -/
theorem isAbsoluteAlexanderGrading_trefoilAlexanderGrading :
    (trefoil (![1, 2] : Fin 2 → Fin 3)).IsAbsoluteAlexanderGrading 0 1
      trefoilAlexanderGrading := by
  rw [trefoilAlexanderGrading_eq_anchoredAlexanderGrading]
  exact isAbsoluteAlexanderGrading_anchoredAlexanderGrading
    (periodicAlexanderValues_trefoil 0 1)
    (exists_isDomainBetween_trefoil ![1, 2]) _ _

/-- Negative witness for `IsAbsoluteAlexanderGrading`: a constant integer function is not an
absolute Alexander grading on `trefoil ![1, 2]`. -/
theorem not_isAbsoluteAlexanderGrading_const_trefoil (c : ℤ) :
    ¬ (trefoil (![1, 2] : Fin 2 → Fin 3)).IsAbsoluteAlexanderGrading 0 1 (fun _ ↦ c) := by
  intro h
  have h02 := h (trefoilGenerator ![1, 2] 0) (trefoilGenerator ![1, 2] 2)
  rw [sub_self, relativeAlexanderGrading_trefoil_zero_two] at h02
  omega

/-- The generator Alexander Euler Laurent polynomial of `(trefoil ![1, 2], trefoilAlexanderGrading,
trefoilMaslovGrading)` evaluates to `T - 1 + T⁻¹`. -/
theorem alexanderEulerLaurent_trefoil :
    (trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
      trefoilAlexanderGrading trefoilMaslovGrading =
      LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) := by
  rw [alexanderEulerLaurent_def, ← Equiv.sum_comp (trefoilGeneratorEquiv ![1, 2])]
  simp only [trefoilGeneratorEquiv_apply, Fin.sum_univ_three,
    trefoilAlexanderGrading_trefoilGenerator, trefoilMaslovGrading_trefoilGenerator,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.negOnePow_zero, one_smul, LaurentPolynomial.T_zero]
  have hm2 : (-2 : ℤ).negOnePow = 1 := Int.negOnePow_even (-2) ⟨-1, by omega⟩
  have hm1 : (-1 : ℤ).negOnePow = -1 := Int.negOnePow_odd (-1) ⟨-1, by omega⟩
  rw [hm2, hm1, one_smul, Units.neg_smul, one_smul]
  ring

/-- The generator Alexander Euler Laurent polynomial of `trefoil ![1, 2]` agrees with the
Conway-normalized Seifert-matrix Alexander polynomial of the right-handed trefoil. -/
theorem alexanderEulerLaurent_trefoil_eq_alexander :
    (trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
      trefoilAlexanderGrading trefoilMaslovGrading =
      TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix := by
  rw [alexanderEulerLaurent_trefoil, TauCeti.KnotTheory.alexander_trefoilSeifertMatrix]

/-- The trefoil generator Alexander Euler Laurent polynomial is nonzero. -/
theorem alexanderEulerLaurent_trefoil_ne_zero :
    (trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
      trefoilAlexanderGrading trefoilMaslovGrading ≠ 0 := by
  rw [alexanderEulerLaurent_trefoil]
  intro h0
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 0) h0
  simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub] at hc

/-- The trefoil generator Alexander Euler Laurent polynomial is symmetric under Laurent inversion
(`invert P = P`). -/
theorem invert_alexanderEulerLaurent_trefoil :
    LaurentPolynomial.invert
      ((trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
        trefoilAlexanderGrading trefoilMaslovGrading) =
      (trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
        trefoilAlexanderGrading trefoilMaslovGrading := by
  rw [alexanderEulerLaurent_trefoil_eq_alexander]
  exact TauCeti.KnotTheory.invert_alexander
    TauCeti.KnotTheory.trefoilSeifertMatrix (g := 1) (by decide)

/-- **Uniqueness of `trefoilAlexanderGrading`**: `trefoilAlexanderGrading` is the unique absolute
Alexander grading on `trefoil ![1, 2]` for `(w, z) = (0, 1)` whose generator Alexander Euler
Laurent polynomial (with `trefoilMaslovGrading`) is fixed by Laurent inversion. -/
theorem eq_trefoilAlexanderGrading_of_invert_alexanderEulerLaurent_eq
    {A : (trefoil (![1, 2] : Fin 2 → Fin 3)).Generator → ℤ}
    (hA : (trefoil (![1, 2] : Fin 2 → Fin 3)).IsAbsoluteAlexanderGrading 0 1 A)
    (hsym : LaurentPolynomial.invert
      ((trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent A trefoilMaslovGrading) =
      (trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent A trefoilMaslovGrading) :
    A = trefoilAlexanderGrading :=
  have : Nonempty (trefoil (![1, 2] : Fin 2 → Fin 3)).Generator :=
    ⟨trefoilGenerator ![1, 2] 0⟩
  eq_of_isAbsoluteAlexanderGrading_of_invert_alexanderEulerLaurent_eq
    isAbsoluteAlexanderGrading_trefoilAlexanderGrading hA
    alexanderEulerLaurent_trefoil_ne_zero invert_alexanderEulerLaurent_trefoil hsym

/-- The shifted grading `x ↦ trefoilAlexanderGrading x + 1` is an absolute Alexander grading on
`trefoil ![1, 2]`. -/
theorem isAbsoluteAlexanderGrading_trefoilAlexanderGrading_add_one :
    (trefoil (![1, 2] : Fin 2 → Fin 3)).IsAbsoluteAlexanderGrading 0 1
      (fun x ↦ trefoilAlexanderGrading x + 1) :=
  isAbsoluteAlexanderGrading_trefoilAlexanderGrading.add_const 1

/-- Non-example for symmetry normalization: the shifted absolute Alexander grading
`fun x ↦ trefoilAlexanderGrading x + 1` on `trefoil ![1, 2]` has an Alexander Euler Laurent
polynomial that is not fixed by Laurent inversion. -/
theorem invert_alexanderEulerLaurent_trefoil_add_one_ne_self :
    LaurentPolynomial.invert
      ((trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
        (fun x ↦ trefoilAlexanderGrading x + 1) trefoilMaslovGrading) ≠
      (trefoil (![1, 2] : Fin 2 → Fin 3)).alexanderEulerLaurent
        (fun x ↦ trefoilAlexanderGrading x + 1) trefoilMaslovGrading := by
  rw [alexanderEulerLaurent_add_const]
  exact mt (LaurentPolynomial.invert_T_mul_eq_self_iff
    alexanderEulerLaurent_trefoil_ne_zero invert_alexanderEulerLaurent_trefoil).mp one_ne_zero

end TrefoilAlexander

end TauCeti.HeegaardRegionSystem
