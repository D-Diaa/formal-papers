module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motivic Atiyah–Hirzebruch Spectral Collapse and Odd-Prime Higher K-Theory

Over the ring of integers `𝓞 F` of a number field `F` localized away from an odd prime `l ≥ 3`,
the fourth-quadrant Bloch–Lichtenbaum and Friedlander–Suslin motivic-to-`K`-theory
Atiyah–Hirzebruch spectral sequence with finite `ℤ / l^r`-coefficients takes the form
`E_2^{p, q} = H^{p - q}_{mot}(Spec 𝓞_F[1 / l], ℤ / l^r(-q)) => K_{-p - q}(𝓞_F[1 / l], ℤ / l^r)`.
This module develops the concrete bidegree calculus, arithmetic localization units, real-place
involution exactness, `E_2`-page cohomological-dimension collapse, truncated Suslin–Voevodsky
étale–motivic comparison, mod-`l^r` higher `K`-group edge exact sequences, inverse-limit `l`-adic
Chern character bijectivity, and sharpness obstructions:
1. **Fourth-quadrant motivic bidegrees and differential jump calculus**: `motivicDegree`,
   `tateTwist`, `kTheoryDegree`, `fromWeightCohomology`, and `cohomologicalShift`, proving the
   `+3` cohomological degree jump (`u ≥ 2`) and diagonal classification on `0 ≤ s ≤ 2`.
2. **Localization away from `l ≥ 3`, real-place involutions, and Quillen residue units**:
   `twoUnitModPrimePow`, `awayPrimeUnit`, injective `awayPrimeToField : 𝓞_F[1 / l] →+* F`,
   involution exactness (`involutionMinus`, `involutionPlus`), and `residueOrderUnit`.
3. **Collapse of `E_2`-cohomological spectral sequences under `cd_l ≤ 2`**: `IsEtaleTruncated`,
   `IsEtaleCollapsed`, `isEtaleCollapsed_of_truncated`, `motivicPageIso`, diagonal concentration,
   and `singleFiltrationAbutmentIso`.
4. **Suslin–Voevodsky comparison and mod-`l^r` edge sequences**: `IsMotivicComparison`,
   `IsBoundedEtale`, `etaleBandEquiv`, `IsGradedStep`, `IsBottomStep`, `oddEtaleEquiv`,
   `evenEdgeIn`, `evenEdgeOut`, `evenEdge_shortExact`, and `evenEtaleEquiv`.
5. **Roots of unity in `𝓞_F[1 / l]`, Tate invariants, and `l`-adic Chern bijectivity**:
   integral descent and uniform exponent bound `ζ^(l ^ torsionOrder F) = 1`, `tateInvariants`,
   `projLimSubmodule`, `projLimEquiv`, and `adicChernEquiv` (`i ≥ 2`).
6. **Ground realizations and sharpness**: closed realizations over `ZMod 3`, `ZMod 5`, `ZMod 9`,
   and `ℚ`, plus five `*_sharpness` theorems (`l = 2`, `cd = 3`, `i = 1`, `H^0 ≠ 0`, towers).
## References
* A. Suslin and V. Voevodsky, *Bloch–Kato conjecture and motivic cohomology with finite
  coefficients*, in *The Arithmetic and Geometry of Algebraic Cycles*, NATO Science Series C,
  vol. 548, Kluwer Academic Publishers, Dordrecht, 2000, pp. 117–189, Theorem 7.4.
* M. Levine, *K-theory and motivic cohomology of schemes, I*, *K-Theory* 30 (2003), Theorem 11.8.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics, vol. 145, American Mathematical Society, Providence, RI, 2013, Chapter VI,
  Section 8 (Theorem 8.3 and Corollary 8.4).
-/
@[expose] public section
namespace Algebra.KTheory.AtiyahHirzebruchK
open CategoryTheory Limits NumberField

/-! ### 1. Fourth-quadrant Bloch–Lichtenbaum bidegrees and differential jump calculus -/
/-- Motivic cohomological degree `s = p - q` of `pq : ℤ × ℤ`. -/
def motivicDegree (pq : ℤ × ℤ) : ℤ := pq.1 - pq.2
/-- Motivic and étale Tate twist weight `i = -q` of `pq : ℤ × ℤ`. -/
def tateTwist (pq : ℤ × ℤ) : ℤ := -pq.2
/-- Abutment algebraic `K`-theory degree `n = -p - q` of `pq : ℤ × ℤ`. -/
def kTheoryDegree (pq : ℤ × ℤ) : ℤ := -pq.1 - pq.2
/-- Inverse chart sending `(i, s)` to the fourth-quadrant bidegree `(s - i, -i)`. -/
def fromWeightCohomology (i s : ℤ) : ℤ × ℤ := (s - i, -i)
/-- Cohomological page-`u` differential bidegree shift `(u, 1 - u)`. -/
def cohomologicalShift (u : ℤ) : ℤ × ℤ := (u, 1 - u)
/-- Evaluation of `motivicDegree` on `(p, q)`. -/
@[scoped simp] theorem motivicDegree_mk (p q : ℤ) : motivicDegree (p, q) = p - q := rfl
/-- Evaluation of `tateTwist` on `(p, q)`. -/
@[scoped simp] theorem tateTwist_mk (p q : ℤ) : tateTwist (p, q) = -q := rfl
/-- Evaluation of `kTheoryDegree` on `(p, q)`. -/
@[scoped simp] theorem kTheoryDegree_mk (p q : ℤ) : kTheoryDegree (p, q) = -p - q := rfl
/-- Motivic cohomological degree of `fromWeightCohomology i s` recovers `s`. -/
@[scoped simp] theorem motivicDegree_fromWeightCohomology (i s : ℤ) :
    motivicDegree (fromWeightCohomology i s) = s :=
  show (s - i) - -i = s by omega
/-- Tate twist weight of `fromWeightCohomology i s` recovers `i`. -/
@[scoped simp] theorem tateTwist_fromWeightCohomology (i s : ℤ) :
    tateTwist (fromWeightCohomology i s) = i :=
  neg_neg i
/-- Total `K`-theory degree of `fromWeightCohomology i s` equals `2 * i - s`. -/
@[scoped simp] theorem kTheoryDegree_fromWeightCohomology (i s : ℤ) :
    kTheoryDegree (fromWeightCohomology i s) = 2 * i - s :=
  show -(s - i) - -i = 2 * i - s by omega
/-- Reconstructing `pq` from its Tate twist and motivic cohomological degree. -/
@[scoped simp] theorem fromWeightCohomology_tateTwist_motivicDegree (pq : ℤ × ℤ) :
    fromWeightCohomology (tateTwist pq) (motivicDegree pq) = pq :=
  Prod.ext (show pq.1 - pq.2 - -pq.2 = pq.1 by omega) (neg_neg pq.2)
/-- Fundamental linear relation `n = 2i - s` on every bidegree `pq`. -/
theorem kTheoryDegree_eq_two_mul_tateTwist_sub_motivicDegree (pq : ℤ × ℤ) :
    kTheoryDegree pq = 2 * tateTwist pq - motivicDegree pq :=
  show -pq.1 - pq.2 = 2 * -pq.2 - (pq.1 - pq.2) by omega
/-- Additivity of `motivicDegree` on `ℤ × ℤ`. -/
theorem motivicDegree_add (pq₁ pq₂ : ℤ × ℤ) :
    motivicDegree (pq₁ + pq₂) = motivicDegree pq₁ + motivicDegree pq₂ :=
  show (pq₁.1 + pq₂.1) - (pq₁.2 + pq₂.2) = (pq₁.1 - pq₁.2) + (pq₂.1 - pq₂.2) by omega
/-- Under `cohomologicalShift u`, `motivicDegree` increases by `2 * u - 1`. -/
theorem motivicDegree_add_cohomologicalShift (pq : ℤ × ℤ) (u : ℤ) :
    motivicDegree (pq + cohomologicalShift u) = motivicDegree pq + (2 * u - 1) :=
  show (pq.1 + u) - (pq.2 + (1 - u)) = pq.1 - pq.2 + (2 * u - 1) by omega
/-- Under `cohomologicalShift u`, `tateTwist` shifts by `u - 1`. -/
theorem tateTwist_add_cohomologicalShift (pq : ℤ × ℤ) (u : ℤ) :
    tateTwist (pq + cohomologicalShift u) = tateTwist pq + u - 1 :=
  show -(pq.2 + (1 - u)) = -pq.2 + u - 1 by omega
/-- Every differential shift `cohomologicalShift u` lowers `kTheoryDegree` by `1`. -/
theorem kTheoryDegree_add_cohomologicalShift (pq : ℤ × ℤ) (u : ℤ) :
    kTheoryDegree (pq + cohomologicalShift u) = kTheoryDegree pq - 1 :=
  show -(pq.1 + u) - (pq.2 + (1 - u)) = -pq.1 - pq.2 - 1 by omega
/-- Action of `cohomologicalShift u` in `(i, s)`-coordinates. -/
theorem fromWeightCohomology_add_cohomologicalShift (i s u : ℤ) :
    fromWeightCohomology i s + cohomologicalShift u =
    fromWeightCohomology (i + u - 1) (s + (2 * u - 1)) :=
  Prod.ext (show s - i + u = s + (2 * u - 1) - (i + u - 1) by omega)
    (show -i + (1 - u) = -(i + u - 1) by omega)
/-- Stepwise recurrence for `cohomologicalShift (u + 1)`. -/
theorem cohomologicalShift_add_one (u : ℤ) :
    cohomologicalShift (u + 1) = cohomologicalShift u + (1, -1) :=
  Prod.ext rfl (show 1 - (u + 1) = 1 - u + -1 by omega)
/-- **Minimum jump of `+3` in motivic degree**: for every page `u ≥ 2`, the differential target
`pq + cohomologicalShift u` has `motivicDegree` at least `motivicDegree pq + 3`. -/
theorem motivicDegree_jump_ge_three (pq : ℤ × ℤ) {u : ℤ} (hu : 2 ≤ u) :
    motivicDegree pq + 3 ≤ motivicDegree (pq + cohomologicalShift u) := by
  rw [motivicDegree_add_cohomologicalShift]
  omega
/-- **Odd-diagonal uniqueness in the étale band `{0, 1, 2}`**: if `0 ≤ motivicDegree pq ≤ 2` and
`kTheoryDegree pq = 2 * i - 1`, then `motivicDegree pq = 1` and `tateTwist pq = i`. -/
theorem odd_diagonal_band_unique {pq : ℤ × ℤ} {i : ℤ}
    (h0 : 0 ≤ motivicDegree pq) (h2 : motivicDegree pq ≤ 2)
    (hk : kTheoryDegree pq = 2 * i - 1) : motivicDegree pq = 1 ∧ tateTwist pq = i := by
  have hrel : kTheoryDegree pq = 2 * tateTwist pq - motivicDegree pq :=
    kTheoryDegree_eq_two_mul_tateTwist_sub_motivicDegree pq
  omega
/-- Explicit bidegree characterization on the odd total-degree diagonal `2 * i - 1` inside the
étale band `0 ≤ motivicDegree pq ≤ 2`. -/
theorem odd_diagonal_eq_fromWeightCohomology {pq : ℤ × ℤ} {i : ℤ}
    (h0 : 0 ≤ motivicDegree pq) (h2 : motivicDegree pq ≤ 2)
    (hk : kTheoryDegree pq = 2 * i - 1) : pq = fromWeightCohomology i 1 := by
  obtain ⟨hs, hi⟩ := odd_diagonal_band_unique h0 h2 hk
  rw [← fromWeightCohomology_tateTwist_motivicDegree pq, hi, hs]
/-- **Even-diagonal dichotomy in the étale band `{0, 1, 2}`**: if `0 ≤ motivicDegree pq ≤ 2` and
`kTheoryDegree pq = 2 * i`, then `pq` is either the top-edge term `fromWeightCohomology i 0`
or the bottom-edge term `fromWeightCohomology (i + 1) 2`. -/
theorem even_diagonal_eq_fromWeightCohomology {pq : ℤ × ℤ} {i : ℤ}
    (h0 : 0 ≤ motivicDegree pq) (h2 : motivicDegree pq ≤ 2) (hk : kTheoryDegree pq = 2 * i) :
    pq = fromWeightCohomology i 0 ∨ pq = fromWeightCohomology (i + 1) 2 := by
  have hrel : kTheoryDegree pq = 2 * tateTwist pq - motivicDegree pq :=
    kTheoryDegree_eq_two_mul_tateTwist_sub_motivicDegree pq
  have hcases : (motivicDegree pq = 0 ∧ tateTwist pq = i) ∨
      (motivicDegree pq = 2 ∧ tateTwist pq = i + 1) := by
    omega
  rcases hcases with ⟨hs0, hi0⟩ | ⟨hs2, hi2⟩
  · left
    rw [← fromWeightCohomology_tateTwist_motivicDegree pq, hi0, hs0]
  · right
    rw [← fromWeightCohomology_tateTwist_motivicDegree pq, hi2, hs2]

/-! ### 2. Localization away from an odd prime, real-place involutions, and Quillen residue units -/
/-- Canonical invertible `2` in `(ZMod (l ^ r))ˣ` for every odd prime `l ≥ 3` and level `r : ℕ`,
annihilating `2`-torsion real-archimedean Galois cohomology. -/
def twoUnitModPrimePow (l : ℕ) [hlp : Fact l.Prime] (hl : 3 ≤ l) (r : ℕ) : (ZMod (l ^ r))ˣ :=
  ZMod.unitOfCoprime 2 (by
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd
    rcases (Nat.Prime.dvd_iff_eq hlp.out (by decide : 2 ≠ 1)).mp hdvd with heq
    omega)
/-- The underlying element of `twoUnitModPrimePow l hl r` in `ZMod (l ^ r)` is `2`. -/
@[scoped simp] theorem twoUnitModPrimePow_val (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (r : ℕ) :
    ((twoUnitModPrimePow l hl r : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) = 2 := by
  simp [twoUnitModPrimePow]
/-- Multiplicative inverse identity for `twoUnitModPrimePow l hl r` in `ZMod (l ^ r)`. -/
theorem twoUnitModPrimePow_mul_inv (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (r : ℕ) :
    ((twoUnitModPrimePow l hl r : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) *
    (twoUnitModPrimePow l hl r).inv = 1 := (twoUnitModPrimePow l hl r).val_inv
/-- Halving identity on any `ZMod (l ^ r)`-module `M` when `l ≥ 3` is prime. -/
theorem smul_inv_twoUnitModPrimePow_add_self {M : Type*} [AddCommGroup M]
    (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (r : ℕ) [Module (ZMod (l ^ r)) M] (x : M) :
    (twoUnitModPrimePow l hl r).inv • (x + x) = x := by
  have htwo : x + x = (2 : ZMod (l ^ r)) • x := by
    rw [show (2 : ZMod (l ^ r)) = 1 + 1 by ring, add_smul, one_smul]
  rw [htwo, smul_smul, ← twoUnitModPrimePow_val l hl r, (twoUnitModPrimePow l hl r).inv_val,
    one_smul]
/-- Anti-invariant coboundary operator `x ↦ x - τ x` of a linear operator `τ : M →ₗ[R] M`. -/
def involutionMinus {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (τ : M →ₗ[R] M) : M →ₗ[R] M where
  toFun x := x - τ x
  map_add' x y := by
    rw [map_add]
    abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_sub]
/-- Norm operator `x ↦ x + τ x` of a linear operator `τ : M →ₗ[R] M`. -/
def involutionPlus {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (τ : M →ₗ[R] M) : M →ₗ[R] M where
  toFun x := x + τ x
  map_add' x y := by
    rw [map_add]
    abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_add]
/-- Pointwise evaluation of `involutionMinus`. -/
@[scoped simp] theorem involutionMinus_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (τ : M →ₗ[R] M) (x : M) : involutionMinus τ x = x - τ x := rfl
/-- Pointwise evaluation of `involutionPlus`. -/
@[scoped simp] theorem involutionPlus_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (τ : M →ₗ[R] M) (x : M) : involutionPlus τ x = x + τ x := rfl
/-- **Real-archimedean odd-prime involution exactness**: for every odd prime `l ≥ 3`, level `r`,
`ZMod (l ^ r)`-module `M`, and linear involution `τ` (`τ (τ x) = x`, modeling complex
conjugation `Gal(ℂ / ℝ)` on `μ_{l^r}^{⊗ i}`), both `(involutionMinus τ, involutionPlus τ)`
and `(involutionPlus τ, involutionMinus τ)` are exact, so all positive `ℤ / 2`-cohomology
vanishes. -/
theorem odd_prime_involution_exact {M : Type*} [AddCommGroup M]
    (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (r : ℕ) [Module (ZMod (l ^ r)) M]
    (τ : M →ₗ[ZMod (l ^ r)] M) (hτ : ∀ x : M, τ (τ x) = x) :
    Function.Exact (involutionMinus τ) (involutionPlus τ) ∧
    Function.Exact (involutionPlus τ) (involutionMinus τ) := by
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · refine ⟨(twoUnitModPrimePow l hl r).inv • x, ?_⟩
    rw [involutionMinus_apply, map_smul, ← smul_sub]
    have htx : τ x = -x := eq_neg_of_add_eq_zero_right hx
    rw [htx, sub_neg_eq_add]
    exact smul_inv_twoUnitModPrimePow_add_self l hl r x
  · rw [← hy, involutionPlus_apply, involutionMinus_apply, map_sub, hτ y]
    abel
  · refine ⟨(twoUnitModPrimePow l hl r).inv • x, ?_⟩
    rw [involutionPlus_apply, map_smul, ← smul_add]
    have htx : τ x = x := (sub_eq_zero.mp hx).symm
    rw [htx]
    exact smul_inv_twoUnitModPrimePow_add_self l hl r x
  · rw [← hy, involutionMinus_apply, involutionPlus_apply, map_add, hτ y]
    abel
/-- Canonical unit representing `l` inside the localized ring of integers `Localization.Away (l
: 𝓞 F)` (`𝓞_F[1 / l]`) of a field `F`. -/
noncomputable def awayPrimeUnit (F : Type*) [Field F] (l : ℕ) :
    (Localization.Away (l : RingOfIntegers F))ˣ :=
  (show IsUnit (l : Localization.Away (l : RingOfIntegers F)) by
    have hu : IsUnit (algebraMap (RingOfIntegers F)
        (Localization.Away (l : RingOfIntegers F)) (l : RingOfIntegers F)) :=
      IsLocalization.Away.algebraMap_isUnit (l : RingOfIntegers F)
    rw [map_natCast] at hu
    exact hu).unit
/-- Coercion of `awayPrimeUnit F l` to `Localization.Away (l : 𝓞 F)` equals `(l : _)`. -/
@[scoped simp] theorem awayPrimeUnit_val (F : Type*) [Field F] (l : ℕ) :
    ((awayPrimeUnit F l : (Localization.Away (l : RingOfIntegers F))ˣ) :
    Localization.Away (l : RingOfIntegers F)) = l := by
  simp [awayPrimeUnit]
/-- Canonical ring homomorphism `𝓞_F[1 / l] →+* F` extending `algebraMap (𝓞 F) F`. -/
noncomputable def awayPrimeToField (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [hlp : Fact l.Prime] : Localization.Away (l : RingOfIntegers F) →+* F :=
  IsLocalization.Away.lift (l : RingOfIntegers F) (g := algebraMap (RingOfIntegers F) F)
    (by
      rw [map_natCast]
      exact IsUnit.mk0 (l : F) (Nat.cast_ne_zero.mpr hlp.out.ne_zero))
/-- Compatibility of `awayPrimeToField F l` with `algebraMap (𝓞 F) (𝓞_F[1 / l])`. -/
@[scoped simp] theorem awayPrimeToField_algebraMap (F : Type*) [Field F] [NumberField F]
    (l : ℕ) [Fact l.Prime] (x : RingOfIntegers F) :
    awayPrimeToField F l (algebraMap (RingOfIntegers F)
    (Localization.Away (l : RingOfIntegers F)) x) = algebraMap (RingOfIntegers F) F x :=
  IsLocalization.Away.lift_eq (l : RingOfIntegers F) _ x
/-- Image of `awayPrimeUnit F l` under `awayPrimeToField F l` equals `(l : F)`. -/
theorem awayPrimeToField_awayPrimeUnit (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] : awayPrimeToField F l (awayPrimeUnit F l) = (l : F) := by
  rw [awayPrimeUnit_val, map_natCast]
/-- Injectivity of `awayPrimeToField F l : 𝓞_F[1 / l] →+* F` and of the localization map
`algebraMap (𝓞 F) (𝓞_F[1 / l])` for every number field `F` and prime `l`. -/
theorem awayPrimeToField_injective (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] : Function.Injective (awayPrimeToField F l) ∧
    Function.Injective (algebraMap (RingOfIntegers F)
    (Localization.Away (l : RingOfIntegers F))) := by
  have hinj_loc : Function.Injective (awayPrimeToField F l) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨n, a, hsec⟩ := IsLocalization.Away.surj (l : RingOfIntegers F) z
    have hfa : algebraMap (RingOfIntegers F) F a = 0 := by
      rw [← awayPrimeToField_algebraMap F l a, ← hsec, map_mul, hz, zero_mul]
    have ha0 : a = 0 :=
      RingOfIntegers.coe_injective (hfa.trans (map_zero (algebraMap (RingOfIntegers F) F)).symm)
    rw [ha0, map_zero, map_natCast, ← awayPrimeUnit_val F l] at hsec
    have hmul : z * (((awayPrimeUnit F l ^ n :
        (Localization.Away (l : RingOfIntegers F))ˣ) :
        Localization.Away (l : RingOfIntegers F)) *
        (awayPrimeUnit F l ^ n).inv) = 0 := by
      rw [← mul_assoc, Units.val_pow_eq_pow_val, hsec, zero_mul]
    rw [(awayPrimeUnit F l ^ n).val_inv, mul_one] at hmul
    exact hmul
  refine ⟨hinj_loc, fun a b hab ↦ ?_⟩
  apply RingOfIntegers.coe_injective
  rw [← awayPrimeToField_algebraMap F l a, ← awayPrimeToField_algebraMap F l b, hab]
/-- Nilpotence of `((l : ZMod (l ^ r)) ^ f) ^ m` in `ZMod (l ^ r)` for `1 ≤ f` and `1 ≤ m`. -/
private theorem zmod_prime_pow_twist_nilpotent (l : ℕ) (r f m : ℕ) (hf : 1 ≤ f) (hm : 1 ≤ m) :
    (((l : ZMod (l ^ r)) ^ f) ^ m) ^ r = 0 := by
  have hne : f * m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hf hm)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  calc
    (((l : ZMod (l ^ r)) ^ f) ^ m) ^ r
        = (l : ZMod (l ^ r)) ^ (f * (m * r)) := by
          rw [← pow_mul, ← pow_mul]
    _ = (l : ZMod (l ^ r)) ^ (r * (f * m)) :=
          congrArg (fun t ↦ (l : ZMod (l ^ r)) ^ t) (by ring)
    _ = ((l ^ r : ℕ) : ZMod (l ^ r)) * (l : ZMod (l ^ r)) ^ (r * k) := by
          rw [hk, Nat.mul_succ, pow_add, mul_comm ((l : ZMod (l ^ r)) ^ (r * k)), Nat.cast_pow]
    _ = 0 := by
          rw [ZMod.natCast_self, zero_mul]
/-- Canonical unit in `(ZMod (l ^ r))ˣ` representing the Quillen finite-residue-field `K`-group
order `q_v^m - 1 = (l ^ f) ^ m - 1` at a prime `v ∣ l` of residue degree `f ≥ 1` and twist
`m ≥ 1`. -/
def residueOrderUnit (l : ℕ) (r f m : ℕ) (hf : 1 ≤ f) (hm : 1 ≤ m) : (ZMod (l ^ r))ˣ :=
  let x : ZMod (l ^ r) := ((l : ZMod (l ^ r)) ^ f) ^ m
  Units.mkOfMulEqOne (x - 1) (-∑ k ∈ Finset.range r, x ^ k) (by
    dsimp only [x]
    rw [mul_neg, mul_comm, geom_sum_mul, zmod_prime_pow_twist_nilpotent l r f m hf hm, zero_sub,
      neg_neg])
/-- Underlying value of `residueOrderUnit l r f m hf hm` in `ZMod (l ^ r)`. -/
@[scoped simp] theorem residueOrderUnit_val (l : ℕ) (r f m : ℕ) (hf : 1 ≤ f) (hm : 1 ≤ m) :
    ((residueOrderUnit l r f m hf hm : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) =
    ((l : ZMod (l ^ r)) ^ f) ^ m - 1 := rfl
/-- **Quillen residue-field localization bijectivity mod `l ^ r`**: in an exact localization
sequence `G₁ →[α] K_int →[ι] K_loc →[∂] G₂` of `ZMod (l ^ r)`-modules (`1 ≤ f`, `1 ≤ m`), if
`G₁` is trivial (modeling `K_{2i - 2}(𝔽_{q_v}) = 0`) and `G₂` is annihilated by `q_v^m - 1`
with `q_v = l ^ f` (modeling `|K_{2i - 3}(𝔽_{q_v})| = q_v^{i - 1} - 1` for `i ≥ 2`), then
`G₂` vanishes and `ι : K_int →ₗ[ZMod (l ^ r)] K_loc` is bijective. -/
theorem quillen_localization_mod_prime_pow_bijective
    {G₁ Kint Kloc G₂ : Type*} (l r f m : ℕ) (hf : 1 ≤ f) (hm : 1 ≤ m)
    [AddCommGroup G₁] [Module (ZMod (l ^ r)) G₁]
    [AddCommGroup Kint] [Module (ZMod (l ^ r)) Kint]
    [AddCommGroup Kloc] [Module (ZMod (l ^ r)) Kloc]
    [AddCommGroup G₂] [Module (ZMod (l ^ r)) G₂]
    (α : G₁ →ₗ[ZMod (l ^ r)] Kint) (ι : Kint →ₗ[ZMod (l ^ r)] Kloc)
    (δ : Kloc →ₗ[ZMod (l ^ r)] G₂) (hex₁ : Function.Exact α ι) (hex₂ : Function.Exact ι δ)
    (hG₁ : ∀ z : G₁, z = 0)
    (hG₂ : ∀ w : G₂, ((((l : ZMod (l ^ r)) ^ f) ^ m - 1 : ZMod (l ^ r))) • w = 0) :
    (∀ w : G₂, w = 0) ∧ Function.Bijective ι := by
  have hw0 : ∀ w : G₂, w = 0 := fun w ↦ by
    have hsmul : ((residueOrderUnit l r f m hf hm : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) • w = 0 := by
      rw [residueOrderUnit_val]
      exact hG₂ w
    calc
      w = (1 : ZMod (l ^ r)) • w := (one_smul _ w).symm
      _ = ((residueOrderUnit l r f m hf hm).inv *
            ((residueOrderUnit l r f m hf hm : (ZMod (l ^ r))ˣ) : ZMod (l ^ r))) • w := by
          rw [(residueOrderUnit l r f m hf hm).inv_val]
      _ = (residueOrderUnit l r f m hf hm).inv •
            (((residueOrderUnit l r f m hf hm : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) • w) :=
          mul_smul _ _ w
      _ = 0 := by
          rw [hsmul, smul_zero]
  refine ⟨hw0, ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨z, hz⟩ := (hex₁ x).mp hx
    rw [← hz, hG₁ z, map_zero]
  · intro y
    exact (hex₂ y).mp (hw0 (δ y))

/-! ### 3. Collapse of the fourth-quadrant `E_2` spectral sequence under `cd_l ≤ 2` -/
/-- An `E_2`-cohomological spectral sequence `E` is **étale-truncated** (`cd_l ≤ 2`) if every
`E_2`-term outside the motivic cohomological degree band `0 ≤ motivicDegree pq ≤ 2` is zero. -/
def IsEtaleTruncated {C : Type*} [Category* C] [Abelian C]
    (E : E₂CohomologicalSpectralSequence C) : Prop :=
  ∀ pq : ℤ × ℤ, motivicDegree pq < 0 ∨ 2 < motivicDegree pq → IsZero ((E.page 2 le_rfl).X pq)
/-- An `E_2`-cohomological spectral sequence `E` **collapses at `E_2`** (`E_2 = E_∞`) if all
differentials on every page `u ≥ 2` vanish identically. -/
def IsEtaleCollapsed {C : Type*} [Category* C] [Abelian C]
    (E : E₂CohomologicalSpectralSequence C) : Prop :=
  ∀ (u : ℤ) (hu : 2 ≤ u) (pq pq' : ℤ × ℤ), (E.page u hu).d pq pq' = 0
/-- **Bloch–Lichtenbaum / Levine / Weibel `E_2`-collapse theorem**: every `E_2`-cohomological
spectral sequence satisfying `IsEtaleTruncated E` (`E_2^{p, q} = 0` outside `0 ≤ p - q ≤ 2`)
collapses unconditionally at page `2` (`IsEtaleCollapsed E`), because every differential on
page `u ≥ 2` shifts `motivicDegree` by `2u - 1 ≥ 3`, jumping strictly across `{0, 1, 2}`. -/
theorem isEtaleCollapsed_of_truncated {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (htr : IsEtaleTruncated E) :
    IsEtaleCollapsed E := by
  intro u hu pq pq'
  by_cases hrel : (ComplexShape.up' (⟨u, 1 - u⟩ : ℤ × ℤ)).Rel pq pq'
  · have hpq' : pq' = pq + cohomologicalShift u := by
      dsimp [ComplexShape.up'] at hrel
      exact hrel.symm
    have hjump : motivicDegree pq + 3 ≤ motivicDegree pq' := by
      rw [hpq']
      exact motivicDegree_jump_ge_three pq hu
    have hor : IsZero ((E.page 2 le_rfl).X pq) ∨ IsZero ((E.page 2 le_rfl).X pq') := by
      by_cases hneg : motivicDegree pq < 0
      · exact Or.inl (htr pq (Or.inl hneg))
      · exact Or.inr (htr pq' (Or.inr (by omega)))
    exact E.page_d_eq_zero_of_le le_rfl hor u hu
  · exact (E.page u hu).shape pq pq' hrel
/-- **Canonical page survival isomorphism** `(E.page u hu).X pq ≅ (E.page 2 le_rfl).X pq` for
all `u ≥ 2` and all `pq : ℤ × ℤ` whenever `E` collapses at page `2` (`IsEtaleCollapsed E`). -/
noncomputable def motivicPageIso {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (hcol : IsEtaleCollapsed E)
    (pq : ℤ × ℤ) (u : ℤ) (hu : 2 ≤ u) : (E.page u hu).X pq ≅ (E.page 2 le_rfl).X pq :=
  Int.leInduction
    (motive := fun u hu ↦ (E.page u hu).X pq ≅ (E.page 2 le_rfl).X pq)
    (Iso.refl ((E.page 2 le_rfl).X pq))
    (fun s hs e ↦ (E.iso s (s + 1) pq rfl hs).symm ≪≫
        ((E.page s hs).isoHomologyπ (pq - (s, 1 - s)) pq
          ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).prev_eq' (sub_add_cancel pq (s, 1 - s)))
          (hcol s hs (pq - (s, 1 - s)) pq)).symm ≪≫
        (E.page s hs).iCyclesIso pq (pq + (s, 1 - s))
          ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).next_eq' rfl)
          (hcol s hs pq (pq + (s, 1 - s))) ≪≫ e)
    u hu
/-- At the initial page `u = 2`, `motivicPageIso` is the identity isomorphism. -/
@[scoped simp] theorem motivicPageIso_two {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (hcol : IsEtaleCollapsed E) (pq : ℤ × ℤ) :
    motivicPageIso hcol pq 2 le_rfl = Iso.refl ((E.page 2 le_rfl).X pq) :=
  Int.leInduction_base _ _
/-- One-step inductive characterization of `motivicPageIso` from page `s` to `s + 1` (`2 ≤ s`). -/
theorem motivicPageIso_step {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (hcol : IsEtaleCollapsed E)
    (pq : ℤ × ℤ) (s : ℤ) (hs : 2 ≤ s) : motivicPageIso hcol pq (s + 1) (Int.le_add_one hs) =
    (E.iso s (s + 1) pq rfl hs).symm ≪≫ ((E.page s hs).isoHomologyπ (pq - (s, 1 - s)) pq
    ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).prev_eq' (sub_add_cancel pq (s, 1 - s)))
    (hcol s hs (pq - (s, 1 - s)) pq)).symm ≪≫ (E.page s hs).iCyclesIso pq (pq + (s, 1 - s))
    ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).next_eq' rfl) (hcol s hs pq (pq + (s, 1 - s))) ≪≫
    motivicPageIso hcol pq s hs :=
  Int.leInduction_add_one _ _ s hs
/-- Off-band vanishing propagates to every page `u ≥ 2` under `IsEtaleTruncated E`. -/
theorem isZero_page_of_off_band {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (htr : IsEtaleTruncated E)
    (pq : ℤ × ℤ) (hoff : motivicDegree pq < 0 ∨ 2 < motivicDegree pq) (u : ℤ) (hu : 2 ≤ u) :
    IsZero ((E.page u hu).X pq) :=
  E.isZero_page_X_of_le le_rfl (htr pq hoff) u hu
/-- **Odd-diagonal concentration on all pages `u ≥ 2`**: under `IsEtaleTruncated E`, every entry
on the odd total-degree diagonal `kTheoryDegree pq = 2 * i - 1` except `fromWeightCohomology
i 1` vanishes on every page `u ≥ 2`. -/
theorem isZero_page_of_odd_diagonal_ne {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (htr : IsEtaleTruncated E)
    {pq : ℤ × ℤ} {i : ℤ} (hk : kTheoryDegree pq = 2 * i - 1)
    (hne : pq ≠ fromWeightCohomology i 1) (u : ℤ) (hu : 2 ≤ u) :
    IsZero ((E.page u hu).X pq) := by
  apply isZero_page_of_off_band htr pq _ u hu
  by_contra hband
  push Not at hband
  exact hne (odd_diagonal_eq_fromWeightCohomology hband.1 hband.2 hk)
/-- **Even-diagonal two-term concentration on all pages `u ≥ 2`**: under `IsEtaleTruncated E`,
every entry on the even total-degree diagonal `kTheoryDegree pq = 2 * i` outside
`fromWeightCohomology i 0` and `fromWeightCohomology (i + 1) 2` vanishes on every page `u ≥
2`. -/
theorem isZero_page_of_even_diagonal_ne {C : Type*} [Category* C] [Abelian C]
    {E : E₂CohomologicalSpectralSequence C} (htr : IsEtaleTruncated E)
    {pq : ℤ × ℤ} {i : ℤ} (hk : kTheoryDegree pq = 2 * i)
    (hne0 : pq ≠ fromWeightCohomology i 0) (hne2 : pq ≠ fromWeightCohomology (i + 1) 2)
    (u : ℤ) (hu : 2 ≤ u) : IsZero ((E.page u hu).X pq) := by
  apply isZero_page_of_off_band htr pq _ u hu
  by_contra hband
  push Not at hband
  rcases even_diagonal_eq_fromWeightCohomology hband.1 hband.2 hk with h0 | h2
  · exact hne0 h0
  · exact hne2 h2
/-- **Single-step `SpectralObject` abutment isomorphism**: for an `EInt`-indexed spectral object
`X` whose abutment filtration in degree `n` vanishes at `q₀` (`IsZero (X.abutmentFiltration
q₀ n)`) and exhausts at `q₀ + 1` (`IsIso (X.abutmentFiltrationι (q₀ + 1) n)`), the limit
piece `X.EInfty q₀ n` is canonically isomorphic to `X.abutment n`. -/
noncomputable def singleFiltrationAbutmentIso {C : Type*} [Category* C] [Abelian C]
    (X : Abelian.SpectralObject C EInt) (q₀ n : ℤ) (hbot : IsZero (X.abutmentFiltration q₀ n))
    (htop : IsIso (X.abutmentFiltrationι (q₀ + 1) n)) : X.EInfty q₀ n ≅ X.abutment n :=
  X.EInftyIsoCokernel q₀ n ≪≫
    cokernelIsoOfEq (hbot.eq_of_src (X.abutmentFiltrationMap q₀ n) 0) ≪≫
    cokernelZeroIsoTarget ≪≫
    asIso (X.abutmentFiltrationι (q₀ + 1) n)
/-- Factorization identity characterizing `singleFiltrationAbutmentIso` along the quotient map
`cokernel.π (X.abutmentFiltrationMap q₀ n)`. -/
theorem cokernel_comp_singleFiltrationAbutmentIso_hom {C : Type*} [Category* C] [Abelian C]
    (X : Abelian.SpectralObject C EInt) (q₀ n : ℤ) (hbot : IsZero (X.abutmentFiltration q₀ n))
    (htop : IsIso (X.abutmentFiltrationι (q₀ + 1) n)) :
    (X.EInftyIsoCokernel q₀ n).inv ≫ (singleFiltrationAbutmentIso X q₀ n hbot htop).hom =
    (cokernelIsoOfEq (hbot.eq_of_src (X.abutmentFiltrationMap q₀ n) 0)).hom ≫
    cokernelZeroIsoTarget.hom ≫ X.abutmentFiltrationι (q₀ + 1) n := by
  dsimp [singleFiltrationAbutmentIso]
  simp only [Iso.inv_hom_id_assoc]

/-! ### 4. Truncated Suslin–Voevodsky comparison and mod-`l^r` higher `K`-group edge sequences -/
/-- **Suslin–Voevodsky truncated étale–motivic comparison**: bigraded `R`-linear cycle-class
maps `cyc i s : Hmot i s →ₗ[R] Het i s` satisfy Beilinson–Lichtenbaum comparison if for
every positive weight `i ≥ 1`, `cyc i s` is bijective in the truncated range `s ≤ i`, `Hmot
i s` vanishes above weight (`i < s`), and `Hmot i s` vanishes in negative cohomological
degrees (`s < 0`). -/
def IsMotivicComparison {R : Type*} [CommRing R] {Hmot Het : ℤ → ℤ → Type*}
    [∀ i s, AddCommGroup (Hmot i s)] [∀ i s, Module R (Hmot i s)]
    [∀ i s, AddCommGroup (Het i s)] [∀ i s, Module R (Het i s)]
    (cyc : ∀ i s, Hmot i s →ₗ[R] Het i s) : Prop :=
  (∀ i s : ℤ, 1 ≤ i → s ≤ i → Function.Bijective (cyc i s)) ∧
    (∀ i s : ℤ, 1 ≤ i → i < s → ∀ x : Hmot i s, x = 0) ∧
    (∀ i s : ℤ, s < 0 → ∀ x : Hmot i s, x = 0)
/-- **Étale cohomological dimension `≤ 2` (`cd_l ≤ 2`)**: bigraded étale cohomology groups `Het
i s` vanish outside the cohomological band `0 ≤ s ≤ 2`. -/
def IsBoundedEtale (Het : ℤ → ℤ → Type*) [∀ i s, Zero (Het i s)] : Prop :=
  ∀ i s : ℤ, (s < 0 ∨ 2 < s) → ∀ y : Het i s, y = 0
/-- **Global motivic vanishing outside `{0, 1, 2}` for twists `i ≥ 2`**: combining
`IsMotivicComparison cyc` (`s ≤ i` isomorphism and `s > i` motivic vanishing) with
`IsBoundedEtale Het` (`cd_l ≤ 2`) forces `Hmot i s = 0` for all `i ≥ 2` and all `s < 0 ∨ 2 <
s`. -/
theorem motivic_zero_outside_etale_band {R : Type*} [CommRing R] {Hmot Het : ℤ → ℤ → Type*}
    [∀ i s, AddCommGroup (Hmot i s)] [∀ i s, Module R (Hmot i s)]
    [∀ i s, AddCommGroup (Het i s)] [∀ i s, Module R (Het i s)]
    {cyc : ∀ i s, Hmot i s →ₗ[R] Het i s}
    (hc : IsMotivicComparison cyc) (hd : IsBoundedEtale Het)
    {i s : ℤ} (hi : 2 ≤ i) (hoff : s < 0 ∨ 2 < s) (x : Hmot i s) : x = 0 := by
  rcases hoff with hneg | hgt
  · exact hc.2.2 i s hneg x
  · by_cases hsi : s ≤ i
    · apply (hc.1 i s (by omega) hsi).1
      rw [map_zero]
      exact hd i s (Or.inr hgt) (cyc i s x)
    · exact hc.2.1 i s (by omega) (by omega) x
/-- **Étale–motivic cycle-class linear equivalence in the band `s ≤ 2` (`i ≥ 2`)**: because `s ≤
2` and `2 ≤ i` imply `s ≤ i`, `cyc i s` is an `R`-linear isomorphism across `{0, 1, 2}`. -/
noncomputable def etaleBandEquiv {R : Type*} [CommRing R] {Hmot Het : ℤ → ℤ → Type*}
    [∀ i s, AddCommGroup (Hmot i s)] [∀ i s, Module R (Hmot i s)]
    [∀ i s, AddCommGroup (Het i s)] [∀ i s, Module R (Het i s)]
    (cyc : ∀ i s, Hmot i s →ₗ[R] Het i s) (hc : IsMotivicComparison cyc)
    (i s : ℤ) (hi : 2 ≤ i) (hs : s ≤ 2) : Hmot i s ≃ₗ[R] Het i s :=
  LinearEquiv.ofBijective (cyc i s) (hc.1 i s (by omega) (by omega))
/-- Evaluation of `etaleBandEquiv` agrees with the cycle-class map `cyc i s`. -/
@[scoped simp] theorem etaleBandEquiv_apply {R : Type*} [CommRing R] {Hmot Het : ℤ → ℤ → Type*}
    [∀ i s, AddCommGroup (Hmot i s)] [∀ i s, Module R (Hmot i s)]
    [∀ i s, AddCommGroup (Het i s)] [∀ i s, Module R (Het i s)]
    (cyc : ∀ i s, Hmot i s →ₗ[R] Het i s) (hc : IsMotivicComparison cyc)
    (i s : ℤ) (hi : 2 ≤ i) (hs : s ≤ 2) (x : Hmot i s) :
    etaleBandEquiv cyc hc i s hi hs x = cyc i s x := rfl
/-- Graded filtration quotient step: `q : M →ₗ[R] G` is surjective with kernel `S`. -/
def IsGradedStep {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup G] [Module R G] (S : Submodule R M) (q : M →ₗ[R] G) : Prop :=
  Function.Surjective q ∧ LinearMap.ker q = S
/-- Bottom filtration edge step: `j : G →ₗ[R] M` is injective with range `S`. -/
def IsBottomStep {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup G] [Module R G] (S : Submodule R M) (j : G →ₗ[R] M) : Prop :=
  Function.Injective j ∧ LinearMap.range j = S
/-- On a three-step filtered `R`-module `K` (`F₂ ≤ F₁ ≤ K`), vanishing of `E₀` and `E₂` forces
`F₁ = ⊤` and `F₂ = ⊥`. -/
theorem odd_filtration_submodules_top_bot {R K E₀ E₂ : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup E₀] [Module R E₀]
    [AddCommGroup E₂] [Module R E₂] {F₁ F₂ : Submodule R K} {q₀ : K →ₗ[R] E₀} {j₂ : E₂ →ₗ[R] K}
    (h₀ : IsGradedStep F₁ q₀) (h₂ : IsBottomStep F₂ j₂)
    (hE₀ : ∀ x : E₀, x = 0) (hE₂ : ∀ z : E₂, z = 0) : F₁ = ⊤ ∧ F₂ = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [← h₀.2, Submodule.eq_top_iff']
    intro k
    rw [LinearMap.mem_ker]
    exact hE₀ (q₀ k)
  · rw [← h₂.2, Submodule.eq_bot_iff]
    rintro k ⟨z, rfl⟩
    rw [hE₂ z, map_zero]
/-- **Single-surviving middle filtration isomorphism** `K ≃ₗ[R] E₁` when `E₀` and `E₂` vanish in
a three-step filtration `(F₁, F₂, q₀, q₁, j₂)`. -/
noncomputable def oddFiltrationEquiv {R K E₀ E₁ E₂ : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup E₀] [Module R E₀]
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    {F₁ F₂ : Submodule R K} {q₀ : K →ₗ[R] E₀} {q₁ : F₁ →ₗ[R] E₁} {j₂ : E₂ →ₗ[R] K}
    (h₀ : IsGradedStep F₁ q₀) (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁)
    (h₂ : IsBottomStep F₂ j₂) (hE₀ : ∀ x : E₀, x = 0) (hE₂ : ∀ z : E₂, z = 0) : K ≃ₗ[R] E₁ :=
  let liftF₁ : K →ₗ[R] F₁ :=
    { toFun k := ⟨k, by
        rw [← h₀.2, LinearMap.mem_ker]
        exact hE₀ (q₀ k)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  LinearEquiv.ofBijective (q₁.comp liftF₁) (by
    obtain ⟨_, hF₂⟩ := odd_filtration_submodules_top_bot h₀ h₂ hE₀ hE₂
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro k hk
      have hmem : liftF₁ k ∈ LinearMap.ker q₁ := hk
      rw [h₁.2, hF₂, Submodule.mem_comap, Submodule.mem_bot] at hmem
      exact hmem
    · obtain ⟨⟨k, _⟩, hqk⟩ := h₁.1 y
      exact ⟨k, hqk⟩)
/-- On an even total-degree diagonal `2i` where the middle `s = 1` diagonal term `E₁` vanishes,
the filtration submodules `F₂ ≤ F₁` coincide (`F₂ = F₁`). -/
theorem even_filtration_submodules_eq {R K E₁ : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup E₁] [Module R E₁]
    {F₁ F₂ : Submodule R K} {q₁ : F₁ →ₗ[R] E₁}
    (hle : F₂ ≤ F₁) (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁) (hE₁ : ∀ y : E₁, y = 0) :
    F₂ = F₁ := by
  apply le_antisymm hle
  intro k hk
  have hmem : (⟨k, hk⟩ : F₁) ∈ LinearMap.ker q₁ := by
    rw [LinearMap.mem_ker]
    exact hE₁ (q₁ ⟨k, hk⟩)
  rw [h₁.2, Submodule.mem_comap] at hmem
  exact hmem

section EdgeSequences
variable {K E₀ E₁ E₂ : Type*} (l r : ℕ) {Hmot Het : ℤ → ℤ → Type*}
  [AddCommGroup K] [Module (ZMod (l ^ r)) K] [AddCommGroup E₀] [Module (ZMod (l ^ r)) E₀]
  [AddCommGroup E₁] [Module (ZMod (l ^ r)) E₁] [AddCommGroup E₂] [Module (ZMod (l ^ r)) E₂]
  [∀ i s, AddCommGroup (Hmot i s)] [∀ i s, Module (ZMod (l ^ r)) (Hmot i s)]
  [∀ i s, AddCommGroup (Het i s)] [∀ i s, Module (ZMod (l ^ r)) (Het i s)]
/-- **Odd mod-`l^r` higher `K`-group isomorphism** (Weibel Ch. VI Cor. 8.4): for `i ≥ 2`, on the
odd total-degree diagonal `2i - 1` where `s = 0` and `s = 2` vanish, the three-step spectral
filtration and Suslin–Voevodsky cycle-class comparison identify `K_{2i - 1}(𝓞_F[1 / l], ℤ /
l^r) ≃ₗ[ZMod (l ^ r)] H^1_{ét}(𝓞_F[1 / l], μ_{l^r}^{⊗ i})`. -/
noncomputable def oddEtaleEquiv
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 2 ≤ i) {F₁ F₂ : Submodule (ZMod (l ^ r)) K}
    {q₀ : K →ₗ[ZMod (l ^ r)] E₀} {q₁ : F₁ →ₗ[ZMod (l ^ r)] Hmot i 1}
    {j₂ : E₂ →ₗ[ZMod (l ^ r)] K}
    (h₀ : IsGradedStep F₁ q₀) (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁)
    (h₂ : IsBottomStep F₂ j₂) (hE₀ : ∀ x : E₀, x = 0) (hE₂ : ∀ z : E₂, z = 0) :
    K ≃ₗ[ZMod (l ^ r)] Het i 1 :=
  (oddFiltrationEquiv h₀ h₁ h₂ hE₀ hE₂).trans
    (etaleBandEquiv cyc hc i 1 hi (by decide))
/-- Action of `oddEtaleEquiv` on elements in `F₁` sends `k` to `cyc i 1 (q₁ ⟨k, hk⟩)`. -/
theorem oddEtaleEquiv_apply_of_mem
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 2 ≤ i) {F₁ F₂ : Submodule (ZMod (l ^ r)) K}
    {q₀ : K →ₗ[ZMod (l ^ r)] E₀} {q₁ : F₁ →ₗ[ZMod (l ^ r)] Hmot i 1}
    {j₂ : E₂ →ₗ[ZMod (l ^ r)] K}
    (h₀ : IsGradedStep F₁ q₀) (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁)
    (h₂ : IsBottomStep F₂ j₂) (hE₀ : ∀ x : E₀, x = 0) (hE₂ : ∀ z : E₂, z = 0)
    (k : K) (hk : k ∈ F₁) :
    oddEtaleEquiv l r cyc hc i hi h₀ h₁ h₂ hE₀ hE₂ k = cyc i 1 (q₁ ⟨k, hk⟩) := rfl
/-- **Bottom-edge monomorphism** `H^2_{ét}(𝓞_F[1 / l], μ_{l^r}^{⊗ (i + 1)}) →ₗ K_{2i}` (`i ≥ 1`)
induced by `j₂ : H^2_{mot}(i + 1) →ₗ K_{2i}` and `(etaleBandEquiv ... (i + 1) 2).symm`. -/
noncomputable def evenEdgeIn
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 1 ≤ i) (j₂ : Hmot (i + 1) 2 →ₗ[ZMod (l ^ r)] K) :
    Het (i + 1) 2 →ₗ[ZMod (l ^ r)] K :=
  j₂.comp (etaleBandEquiv cyc hc (i + 1) 2 (by omega) le_rfl).symm.toLinearMap
/-- **Top-edge epimorphism** `K_{2i} →ₗ H^0_{ét}(𝓞_F[1 / l], μ_{l^r}^{⊗ i})` (`i ≥ 2`) induced
by `q₀ : K_{2i} →ₗ H^0_{mot}(i)` and `etaleBandEquiv ... i 0`. -/
noncomputable def evenEdgeOut
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 2 ≤ i) (q₀ : K →ₗ[ZMod (l ^ r)] Hmot i 0) : K →ₗ[ZMod (l ^ r)] Het i 0 :=
  (etaleBandEquiv cyc hc i 0 hi (by decide)).toLinearMap.comp q₀
/-- **Even mod-`l^r` higher `K`-group short exact edge sequence** (Weibel Ch. VI Thm. 8.3 and
Cor. 8.4): for `i ≥ 2`, vanishing of the `s = 1` diagonal term yields exactness of `0 →
H^2_{ét}(μ_{l^r}^{⊗ (i + 1)}) →[evenEdgeIn] K_{2i} →[evenEdgeOut] H^0_{ét}(μ_{l^r}^{⊗ i})`. -/
theorem evenEdge_shortExact
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 2 ≤ i) {F₁ F₂ : Submodule (ZMod (l ^ r)) K}
    {q₀ : K →ₗ[ZMod (l ^ r)] Hmot i 0} {q₁ : F₁ →ₗ[ZMod (l ^ r)] E₁}
    {j₂ : Hmot (i + 1) 2 →ₗ[ZMod (l ^ r)] K} (hle : F₂ ≤ F₁) (h₀ : IsGradedStep F₁ q₀)
    (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁) (h₂ : IsBottomStep F₂ j₂)
    (hE₁ : ∀ y : E₁, y = 0) : Function.Injective (evenEdgeIn l r cyc hc i (by omega) j₂) ∧
    Function.Surjective (evenEdgeOut l r cyc hc i hi q₀) ∧
    Function.Exact (evenEdgeIn l r cyc hc i (by omega) j₂)
    (evenEdgeOut l r cyc hc i hi q₀) := by
  have hF : F₂ = F₁ := even_filtration_submodules_eq hle h₁ hE₁
  refine ⟨?_, ?_, ?_⟩
  · exact h₂.1.comp (etaleBandEquiv cyc hc (i + 1) 2 (by omega) le_rfl).symm.injective
  · exact (etaleBandEquiv cyc hc i 0 hi (by decide)).surjective.comp h₀.1
  · rw [LinearMap.exact_iff]
    have hker : LinearMap.ker (evenEdgeOut l r cyc hc i hi q₀) = F₁ := by
      ext k
      simp only [evenEdgeOut, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        map_eq_zero_iff _ (etaleBandEquiv cyc hc i 0 hi (by decide)).injective]
      rw [← LinearMap.mem_ker, h₀.2]
    have hran : LinearMap.range (evenEdgeIn l r cyc hc i (by omega) j₂) = F₂ := by
      ext k
      simp only [evenEdgeIn, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hk ↦ ?_⟩
      · rw [← h₂.2]
        exact ⟨_, hu⟩
      · rw [← h₂.2] at hk
        obtain ⟨w, rfl⟩ := hk
        refine ⟨etaleBandEquiv cyc hc (i + 1) 2 (by omega) le_rfl w, ?_⟩
        rw [LinearEquiv.symm_apply_apply]
    rw [hker, hran, hF]
/-- **Direct even mod-`l^r` higher `K`-group isomorphism when `H^0_{ét}(μ_{l^r}^{⊗ i}) = 0`**:
under invariant vanishing `∀ z : Het i 0, z = 0`, `evenEdgeIn` upgrades to an explicit
linear equivalence `H^2_{ét}(𝓞_F[1 / l], μ_{l^r}^{⊗ (i + 1)}) ≃ₗ[ZMod (l ^ r)] K_{2i}` (`i ≥
2`). -/
noncomputable def evenEtaleEquiv
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 2 ≤ i) {F₁ F₂ : Submodule (ZMod (l ^ r)) K}
    {q₀ : K →ₗ[ZMod (l ^ r)] Hmot i 0} {q₁ : F₁ →ₗ[ZMod (l ^ r)] E₁}
    {j₂ : Hmot (i + 1) 2 →ₗ[ZMod (l ^ r)] K} (hle : F₂ ≤ F₁) (h₀ : IsGradedStep F₁ q₀)
    (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁) (h₂ : IsBottomStep F₂ j₂)
    (hE₁ : ∀ y : E₁, y = 0) (hHet0 : ∀ z : Het i 0, z = 0) : Het (i + 1) 2 ≃ₗ[ZMod (l ^ r)] K :=
  LinearEquiv.ofBijective (evenEdgeIn l r cyc hc i (by omega) j₂) (by
    obtain ⟨hinj, _, hex⟩ := evenEdge_shortExact l r cyc hc i hi hle h₀ h₁ h₂ hE₁
    exact ⟨hinj, fun k ↦ (hex k).mp (hHet0 (evenEdgeOut l r cyc hc i hi q₀ k))⟩)
/-- Underlying map of `evenEtaleEquiv` agrees with `evenEdgeIn`. -/
@[scoped simp] theorem evenEtaleEquiv_apply
    (cyc : ∀ i s, Hmot i s →ₗ[ZMod (l ^ r)] Het i s) (hc : IsMotivicComparison cyc)
    (i : ℤ) (hi : 2 ≤ i) {F₁ F₂ : Submodule (ZMod (l ^ r)) K}
    {q₀ : K →ₗ[ZMod (l ^ r)] Hmot i 0} {q₁ : F₁ →ₗ[ZMod (l ^ r)] E₁}
    {j₂ : Hmot (i + 1) 2 →ₗ[ZMod (l ^ r)] K} (hle : F₂ ≤ F₁) (h₀ : IsGradedStep F₁ q₀)
    (h₁ : IsGradedStep (F₂.comap F₁.subtype) q₁) (h₂ : IsBottomStep F₂ j₂)
    (hE₁ : ∀ y : E₁, y = 0) (hHet0 : ∀ z : Het i 0, z = 0) (u : Het (i + 1) 2) :
    evenEtaleEquiv l r cyc hc i hi hle h₀ h₁ h₂ hE₁ hHet0 u =
    evenEdgeIn l r cyc hc i (by omega) j₂ u := rfl

end EdgeSequences

/-! ### 5. Roots of unity in `𝓞_F[1 / l]`, Tate invariants, and `l`-adic Chern bijectivity -/
/-- Cyclotomic `i`-th Tate-twist invariant submodule `H^0(G, ℤ / m(i))` of a subgroup `G ≤ (ZMod
m)ˣ` acting on `ZMod m` via `g • x = g^i * x`. -/
def tateInvariants (m i : ℕ) (G : Subgroup (ZMod m)ˣ) : Submodule (ZMod m) (ZMod m) where
  carrier := {x : ZMod m | ∀ g ∈ G, ((g ^ i : (ZMod m)ˣ) : ZMod m) * x = x}
  add_mem' {x y} hx hy g hg := by rw [mul_add, hx g hg, hy g hg]
  zero_mem' _ _ := mul_zero _
  smul_mem' c x hx g hg := by
    dsimp only [smul_eq_mul]
    rw [← mul_assoc, mul_comm (((g ^ i : (ZMod m)ˣ) : ZMod m)) c, mul_assoc, hx g hg]
/-- Membership criterion for `tateInvariants m i G`. -/
@[scoped simp] theorem mem_tateInvariants {m i : ℕ} {G : Subgroup (ZMod m)ˣ} {x : ZMod m} :
    x ∈ tateInvariants m i G ↔ ∀ g ∈ G, ((g ^ i : (ZMod m)ˣ) : ZMod m) * x = x := Iff.rfl
/-- **Cyclotomic vanishing criterion for `H^0(G, ℤ / m(i))`**: if `G` contains an element `g`
such that `g^i - 1` is a unit in `ZMod m`, then `tateInvariants m i G = ⊥`. -/
theorem tateInvariants_eq_bot_of_unit_diff {m i : ℕ} {G : Subgroup (ZMod m)ˣ}
    (hg : ∃ g ∈ G, IsUnit (((g ^ i : (ZMod m)ˣ) : ZMod m) - 1)) : tateInvariants m i G = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨g, hgG, hu⟩ := hg
  have hdiff : ((((g ^ i : (ZMod m)ˣ) : ZMod m) - 1) * x) = 0 := by
    rw [sub_mul, one_mul, hx g hgG, sub_self]
  calc
    x = 1 * x := (one_mul x).symm
    _ = (hu.unit.inv * (hu.unit : ZMod m)) * x := by rw [hu.unit.inv_val]
    _ = hu.unit.inv * ((((g ^ i : (ZMod m)ˣ) : ZMod m) - 1) * x) := by
          rw [IsUnit.unit_spec, mul_assoc]
    _ = 0 := by rw [hdiff, mul_zero]
/-- **Uniform `l`-power exponent bound on `μ_{l^m}(𝓞 F)`**: for every number field `F`, prime
`l`, level `m : ℕ`, and `ζ ∈ rootsOfUnity (l ^ m) (𝓞 F)`, `ζ ^ (l ^ Units.torsionOrder F) =
1`. -/
theorem rootsOfUnity_ringOfIntegers_uniform_pow (F : Type*) [Field F] [NumberField F]
    (l : ℕ) [hlp : Fact l.Prime] (m : ℕ) (ζ : (RingOfIntegers F)ˣ)
    (hζ : ζ ∈ rootsOfUnity (l ^ m) (RingOfIntegers F)) :
    ζ ^ (l ^ Units.torsionOrder F) = 1 := by
  have hpow : ζ ^ (l ^ m) = 1 := (mem_rootsOfUnity (l ^ m) ζ).mp hζ
  have hdvd1 : orderOf ζ ∣ l ^ m := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hlp.out).mp hdvd1
  have htors : ζ ∈ Units.torsion F := by
    rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨l ^ m, pow_pos hlp.out.pos m, hpow⟩
  have hdvd2 : orderOf ζ ∣ Units.torsionOrder F :=
    orderOf_dvd_of_pow_eq_one (Units.pow_torsionOrder_eq_one F htors)
  have hle1 : l ^ k ≤ Units.torsionOrder F :=
    hk ▸ Nat.le_of_dvd (Units.torsionOrder_pos F) hdvd2
  have hle2 : k ≤ l ^ k :=
    le_of_lt (lt_of_lt_of_le k.lt_two_pow_self (Nat.pow_le_pow_left hlp.out.two_le k))
  exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ pow_dvd_pow l (le_trans hle2 hle1))
/-- **Integral descent of roots of unity from `𝓞_F[1 / l]` to `𝓞 F`**: inverting `l` introduces
no new roots of unity, so every `ζ ∈ rootsOfUnity n (𝓞_F[1 / l])` (`1 ≤ n`) lifts to `𝓞 F`. -/
theorem rootsOfUnity_awayPrime_lift (F : Type*) [Field F] [NumberField F]
    (l : ℕ) [Fact l.Prime] {n : ℕ} (hn : 1 ≤ n)
    (ζ : (Localization.Away (l : RingOfIntegers F))ˣ)
    (hζ : ζ ∈ rootsOfUnity n (Localization.Away (l : RingOfIntegers F))) :
    ∃ ζ₀ : (RingOfIntegers F)ˣ, ζ₀ ∈ rootsOfUnity n (RingOfIntegers F) ∧
    Units.map (algebraMap (RingOfIntegers F)
    (Localization.Away (l : RingOfIntegers F))).toMonoidHom ζ₀ = ζ := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have hpow : ζ ^ n = 1 := (mem_rootsOfUnity n ζ).mp hζ
  let z : F := awayPrimeToField F l ζ
  let w : F := awayPrimeToField F l ζ.inv
  have hz_pow : z ^ n = 1 := by
    change (awayPrimeToField F l ζ) ^ n = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
  have hw_pow : w ^ n = 1 := by
    have hinv_pow : ζ.inv ^ n = 1 := by
      have hmul_pow : (ζ : Localization.Away (l : RingOfIntegers F)) ^ n * ζ.inv ^ n = 1 := by
        rw [← mul_pow, ζ.val_inv, one_pow]
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one, one_mul] at hmul_pow
      exact hmul_pow
    change (awayPrimeToField F l ζ.inv) ^ n = 1
    rw [← map_pow, hinv_pow, map_one]
  have hz_int : IsIntegral ℤ z :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) hne, by simp [hz_pow]⟩
  have hw_int : IsIntegral ℤ w :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) hne, by simp [hw_pow]⟩
  let a : RingOfIntegers F := ⟨z, hz_int⟩
  let b : RingOfIntegers F := ⟨w, hw_int⟩
  have hab : a * b = 1 := by
    apply RingOfIntegers.coe_injective
    change awayPrimeToField F l ζ * awayPrimeToField F l ζ.inv = 1
    rw [← map_mul, ζ.val_inv, map_one]
  let ζ₀ : (RingOfIntegers F)ˣ := ⟨a, b, hab, mul_comm b a ▸ hab⟩
  have hmap : Units.map (algebraMap (RingOfIntegers F)
      (Localization.Away (l : RingOfIntegers F))).toMonoidHom ζ₀ = ζ := by
    rw [Units.ext_iff]
    apply (awayPrimeToField_injective F l).1
    change awayPrimeToField F l (algebraMap (RingOfIntegers F) _ a) = z
    rw [awayPrimeToField_algebraMap]
    rfl
  refine ⟨ζ₀, ?_, hmap⟩
  rw [mem_rootsOfUnity, Units.ext_iff]
  apply (awayPrimeToField_injective F l).2
  rw [Units.val_pow_eq_pow_val, map_pow, show algebraMap (RingOfIntegers F)
      (Localization.Away (l : RingOfIntegers F)) ↑ζ₀ = ↑ζ from congrArg Units.val hmap,
    ← Units.val_pow_eq_pow_val, hpow, Units.val_one, Units.val_one, map_one]
/-- **Uniform `l`-power exponent bound on `μ_{l^m}(𝓞_F[1 / l])`**: for every number field `F`,
prime `l`, level `m : ℕ`, and `ζ ∈ rootsOfUnity (l ^ m) (𝓞_F[1 / l])`, `ζ ^ (l ^
Units.torsionOrder F) = 1`. -/
theorem rootsOfUnity_awayPrime_uniform_pow (F : Type*) [Field F] [NumberField F]
    (l : ℕ) [hlp : Fact l.Prime] (m : ℕ) (ζ : (Localization.Away (l : RingOfIntegers F))ˣ)
    (hζ : ζ ∈ rootsOfUnity (l ^ m) (Localization.Away (l : RingOfIntegers F))) :
    ζ ^ (l ^ Units.torsionOrder F) = 1 := by
  obtain ⟨ζ₀, hζ₀, rfl⟩ := rootsOfUnity_awayPrime_lift F l (Nat.one_le_pow m l hlp.out.pos) ζ hζ
  rw [← map_pow, rootsOfUnity_ringOfIntegers_uniform_pow F l m ζ₀ hζ₀, map_one]
/-- **Vanishing of `μ_{l^r}(𝓞_F[1 / l])` away from cyclotomic torsion**: if `l` is coprime to
`Units.torsionOrder F`, then `rootsOfUnity (l ^ r) (𝓞_F[1 / l])` is trivial for all `r : ℕ`. -/
theorem rootsOfUnity_awayPrime_eq_one_of_coprime {F : Type*} [Field F] [NumberField F]
    (l : ℕ) [hlp : Fact l.Prime] (hc : Nat.Coprime l (Units.torsionOrder F)) (r : ℕ)
    (ζ : (Localization.Away (l : RingOfIntegers F))ˣ)
    (hζ : ζ ∈ rootsOfUnity (l ^ r) (Localization.Away (l : RingOfIntegers F))) : ζ = 1 := by
  obtain ⟨ζ₀, hζ₀, rfl⟩ := rootsOfUnity_awayPrime_lift F l (Nat.one_le_pow r l hlp.out.pos) ζ hζ
  have hcop : Nat.Coprime (⟨l ^ r, pow_pos hlp.out.pos r⟩ : ℕ+) (Units.torsionOrder F) :=
    hc.pow_left r
  rw [(Units.rootsOfUnity_eq_one F hcop).mp hζ₀, map_one]
/-- **Vanishing of `μ_{l^r}(ℤ[1 / l])` over `ℚ` for odd primes `l ≥ 3`**: every `l^r`-th root of
unity in `Localization.Away (l : 𝓞 ℚ)` equals `1`. -/
theorem rootsOfUnity_rat_awayPrime_eq_one (l : ℕ) [hlp : Fact l.Prime] (hl : 3 ≤ l) (r : ℕ)
    (ζ : (Localization.Away (l : RingOfIntegers ℚ))ˣ)
    (hζ : ζ ∈ rootsOfUnity (l ^ r) (Localization.Away (l : RingOfIntegers ℚ))) : ζ = 1 := by
  have hodd : Odd (Module.finrank ℚ ℚ) := by
    rw [Module.finrank_self]
    exact odd_one
  have htor2 : Units.torsionOrder ℚ = 2 := Units.torsionOrder_eq_two_of_odd_finrank hodd
  refine rootsOfUnity_awayPrime_eq_one_of_coprime l ?_ r ζ hζ
  rw [htor2, Nat.Coprime, Nat.gcd_comm]
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro hdvd
  rcases (Nat.Prime.dvd_iff_eq hlp.out (by decide : 2 ≠ 1)).mp hdvd with heq
  omega
/-- Iterated `d`-step transition map `M (r + d) → M r` of an inverse system `π : ∀ r, M (r + 1)
→ₗ[ℤ] M r`. -/
def transitionIter {M : ℕ → Type*} [∀ r, AddCommGroup (M r)]
    (π : ∀ r, M (r + 1) →ₗ[ℤ] M r) : ∀ (d r : ℕ), M (r + d) → M r
  | 0, _, x => x
  | d + 1, r, x => transitionIter π d r (π (r + d) x)
/-- Projective limit submodule `lim_← M_r ≤ ∏_r M_r` of an inverse system `(M, π)`. -/
def projLimSubmodule {M : ℕ → Type*} [∀ r, AddCommGroup (M r)]
    (π : ∀ r, M (r + 1) →ₗ[ℤ] M r) : Submodule ℤ (∀ r : ℕ, M r) where
  carrier := {x : ∀ r : ℕ, M r | ∀ r : ℕ, π r (x (r + 1)) = x r}
  add_mem' {x y} hx hy r := by rw [Pi.add_apply, map_add, hx r, hy r, Pi.add_apply]
  zero_mem' r := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  smul_mem' c x hx r := by rw [Pi.smul_apply, map_smul, hx r, Pi.smul_apply]
/-- Membership criterion for `projLimSubmodule π`. -/
@[scoped simp] theorem mem_projLimSubmodule {M : ℕ → Type*} [∀ r, AddCommGroup (M r)]
    {π : ∀ r, M (r + 1) →ₗ[ℤ] M r} {x : ∀ r : ℕ, M r} :
    x ∈ projLimSubmodule π ↔ ∀ r : ℕ, π r (x (r + 1)) = x r := Iff.rfl
/-- Iterating `transitionIter π d r` on `x ∈ projLimSubmodule π` recovers `x r`. -/
theorem transitionIter_eq_of_mem_projLim {M : ℕ → Type*} [∀ r, AddCommGroup (M r)]
    {π : ∀ r, M (r + 1) →ₗ[ℤ] M r} {x : ∀ r : ℕ, M r} (hx : x ∈ projLimSubmodule π) :
    ∀ (d r : ℕ), transitionIter π d r (x (r + d)) = x r
  | 0, _ => rfl
  | d + 1, r => by
    change transitionIter π d r (π (r + d) (x (r + d + 1))) = x r
    rw [hx (r + d)]
    exact transitionIter_eq_of_mem_projLim hx d r
/-- **Bounded-exponent nilpotence kills the projective limit**: if some uniform `d`-step
transition `transitionIter π d r` vanishes for all `r`, then `projLimSubmodule π = ⊥`. -/
theorem projLimSubmodule_eq_bot_of_iter_zero {M : ℕ → Type*} [∀ r, AddCommGroup (M r)]
    {π : ∀ r, M (r + 1) →ₗ[ℤ] M r} (d : ℕ)
    (hzero : ∀ (r : ℕ) (z : M (r + d)), transitionIter π d r z = 0) :
    projLimSubmodule π = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext r
  rw [← transitionIter_eq_of_mem_projLim hx d r, hzero r (x (r + d)), Pi.zero_apply]
/-- Compatible tower of exact sequences `0 → A_r →[f_r] B_r →[g_r] C_r` over `r : ℕ`. -/
def IsExactTower {A B C : ℕ → Type*}
    [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)] [∀ r, AddCommGroup (C r)]
    (πA : ∀ r, A (r + 1) →ₗ[ℤ] A r) (πB : ∀ r, B (r + 1) →ₗ[ℤ] B r)
    (πC : ∀ r, C (r + 1) →ₗ[ℤ] C r) (f : ∀ r, A r →ₗ[ℤ] B r) (g : ∀ r, B r →ₗ[ℤ] C r) : Prop :=
  (∀ r, Function.Injective (f r) ∧ Function.Exact (f r) (g r)) ∧
    (∀ r x, πB r (f (r + 1) x) = f r (πA r x)) ∧
    (∀ r y, πC r (g (r + 1) y) = g r (πB r y))
/-- Induced `ℤ`-linear map `lim_← A_r →ₗ[ℤ] lim_← B_r` of a compatible morphism of towers. -/
def projLimMap {A B : ℕ → Type*} [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)]
    (πA : ∀ r, A (r + 1) →ₗ[ℤ] A r) (πB : ∀ r, B (r + 1) →ₗ[ℤ] B r)
    (f : ∀ r, A r →ₗ[ℤ] B r) (hcomm : ∀ r x, πB r (f (r + 1) x) = f r (πA r x)) :
    projLimSubmodule πA →ₗ[ℤ] projLimSubmodule πB where
  toFun a := ⟨fun r ↦ f r (a.1 r), fun r ↦ by rw [hcomm r, a.2 r]⟩
  map_add' a₁ a₂ := by
    ext r
    exact map_add (f r) (a₁.1 r) (a₂.1 r)
  map_smul' c a := by
    ext r
    exact map_smul (f r) c (a.1 r)
/-- **Bijectivity of `projLimMap` under bounded-exponent quotient nilpotence**: in any
compatible exact tower `0 → A_r →[f_r] B_r →[g_r] C_r` whose quotient transition `πC`
vanishes after `d` steps, `projLimMap πA πB f` upgrades to a `ℤ`-linear equivalence `lim_←
A_r ≃ₗ[ℤ] lim_← B_r`. -/
noncomputable def projLimEquiv {A B C : ℕ → Type*}
    [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)] [∀ r, AddCommGroup (C r)]
    (πA : ∀ r, A (r + 1) →ₗ[ℤ] A r) (πB : ∀ r, B (r + 1) →ₗ[ℤ] B r)
    (πC : ∀ r, C (r + 1) →ₗ[ℤ] C r) (f : ∀ r, A r →ₗ[ℤ] B r) (g : ∀ r, B r →ₗ[ℤ] C r)
    (htow : IsExactTower πA πB πC f g) (d : ℕ)
    (hC : ∀ (r : ℕ) (z : C (r + d)), transitionIter πC d r z = 0) :
    projLimSubmodule πA ≃ₗ[ℤ] projLimSubmodule πB :=
  LinearEquiv.ofBijective (projLimMap πA πB f htow.2.1) (by
    refine ⟨fun a₁ a₂ heq ↦ ?_, fun b ↦ ?_⟩
    · ext r
      exact (htow.1 r).1 (congrFun (congrArg Subtype.val heq) r)
    · have hgb_mem : (fun r ↦ g r (b.1 r)) ∈ projLimSubmodule πC := fun r ↦ by
        rw [htow.2.2 r, b.2 r]
      rw [projLimSubmodule_eq_bot_of_iter_zero d hC, Submodule.mem_bot] at hgb_mem
      have hex_a : ∀ r, ∃ a : A r, f r a = b.1 r := fun r ↦
        ((htow.1 r).2 (b.1 r)).mp (congrFun hgb_mem r)
      choose a ha using hex_a
      refine ⟨⟨a, fun r ↦ (htow.1 r).1 ?_⟩, ?_⟩
      · rw [← htow.2.1 r, ha (r + 1), ha r, b.2 r]
      · ext r
        exact ha r)

section AdicTower
variable {Kquot Kmod Ktors Het2 Het0 : ℕ → Type*}
  [∀ r, AddCommGroup (Kquot r)] [∀ r, AddCommGroup (Kmod r)]
  [∀ r, AddCommGroup (Ktors r)] [∀ r, AddCommGroup (Het2 r)] [∀ r, AddCommGroup (Het0 r)]
/-- **Inverse-limit `l`-adic Quillen–Lichtenbaum Chern character equivalence** (Levine Thm. 11.8
and Weibel Ch. VI Thm. 8.3): combining the universal-coefficient tower `0 → K_{2i - 2}(𝓞_F)
/ l^{r + 1} → K_{2i - 2}(𝓞_F[1 / l], ℤ / l^{r + 1}) → K_{2i - 3}[l^{r + 1}]` and the
collapsed Bloch–Lichtenbaum edge tower `0 → H^2_{ét}(𝓞_F[1 / l], μ_{l^{r + 1}}^{⊗ i}) →
K_{2i - 2}(𝓞_F[1 / l], ℤ / l^{r + 1}) → H^0_{ét}` yields a canonical `ℤ`-linear equivalence
`lim_← (K_{2i - 2}(𝓞_F) / l^{r + 1}) ≃ₗ[ℤ] lim_← H^2_{ét}(Spec 𝓞_F[1 / l], μ_{l^{r + 1}}^{⊗
i})`. -/
noncomputable def adicChernEquiv
    (πKq : ∀ r, Kquot (r + 1) →ₗ[ℤ] Kquot r) (πKm : ∀ r, Kmod (r + 1) →ₗ[ℤ] Kmod r)
    (πKt : ∀ r, Ktors (r + 1) →ₗ[ℤ] Ktors r) (πH2 : ∀ r, Het2 (r + 1) →ₗ[ℤ] Het2 r)
    (πH0 : ∀ r, Het0 (r + 1) →ₗ[ℤ] Het0 r)
    (ucIn : ∀ r, Kquot r →ₗ[ℤ] Kmod r) (ucBok : ∀ r, Kmod r →ₗ[ℤ] Ktors r)
    (edgeIn : ∀ r, Het2 r →ₗ[ℤ] Kmod r) (edgeOut : ∀ r, Kmod r →ₗ[ℤ] Het0 r)
    (hUC : IsExactTower πKq πKm πKt ucIn ucBok)
    (hBL : IsExactTower πH2 πKm πH0 edgeIn edgeOut) (dK dH : ℕ)
    (hKt : ∀ (r : ℕ) (z : Ktors (r + dK)), transitionIter πKt dK r z = 0)
    (hH0 : ∀ (r : ℕ) (w : Het0 (r + dH)), transitionIter πH0 dH r w = 0) :
    projLimSubmodule πKq ≃ₗ[ℤ] projLimSubmodule πH2 :=
  (projLimEquiv πKq πKm πKt ucIn ucBok hUC dK hKt).trans
    (projLimEquiv πH2 πKm πH0 edgeIn edgeOut hBL dH hH0).symm
/-- Bijectivity and levelwise intertwining characterization of `adicChernEquiv`. -/
theorem adicChernEquiv_bijective_and_intertwines
    (πKq : ∀ r, Kquot (r + 1) →ₗ[ℤ] Kquot r) (πKm : ∀ r, Kmod (r + 1) →ₗ[ℤ] Kmod r)
    (πKt : ∀ r, Ktors (r + 1) →ₗ[ℤ] Ktors r) (πH2 : ∀ r, Het2 (r + 1) →ₗ[ℤ] Het2 r)
    (πH0 : ∀ r, Het0 (r + 1) →ₗ[ℤ] Het0 r)
    (ucIn : ∀ r, Kquot r →ₗ[ℤ] Kmod r) (ucBok : ∀ r, Kmod r →ₗ[ℤ] Ktors r)
    (edgeIn : ∀ r, Het2 r →ₗ[ℤ] Kmod r) (edgeOut : ∀ r, Kmod r →ₗ[ℤ] Het0 r)
    (hUC : IsExactTower πKq πKm πKt ucIn ucBok)
    (hBL : IsExactTower πH2 πKm πH0 edgeIn edgeOut) (dK dH : ℕ)
    (hKt : ∀ (r : ℕ) (z : Ktors (r + dK)), transitionIter πKt dK r z = 0)
    (hH0 : ∀ (r : ℕ) (w : Het0 (r + dH)), transitionIter πH0 dH r w = 0) : Function.Bijective
    (adicChernEquiv πKq πKm πKt πH2 πH0 ucIn ucBok edgeIn edgeOut hUC hBL dK dH hKt hH0) ∧
    ∀ (x : projLimSubmodule πKq) (r : ℕ),
    edgeIn r ((adicChernEquiv πKq πKm πKt πH2 πH0 ucIn ucBok edgeIn edgeOut
    hUC hBL dK dH hKt hH0 x).1 r) = ucIn r (x.1 r) := by
  let ch := adicChernEquiv πKq πKm πKt πH2 πH0 ucIn ucBok edgeIn edgeOut hUC hBL dK dH hKt hH0
  refine ⟨ch.bijective, fun x r ↦ ?_⟩
  let eUC := projLimEquiv πKq πKm πKt ucIn ucBok hUC dK hKt
  let eBL := projLimEquiv πH2 πKm πH0 edgeIn edgeOut hBL dH hH0
  have heq : eBL (ch x) = eUC x := eBL.apply_symm_apply (eUC x)
  exact congrFun (congrArg Subtype.val heq) r

end AdicTower
/-- Isomorphism property of the forward morphism of `singleFiltrationAbutmentIso`. -/
theorem singleFiltrationAbutmentIso_isIso {C : Type*} [Category* C] [Abelian C]
    (X : Abelian.SpectralObject C EInt) (q₀ n : ℤ) (hbot : IsZero (X.abutmentFiltration q₀ n))
    (htop : IsIso (X.abutmentFiltrationι (q₀ + 1) n)) :
    IsIso (singleFiltrationAbutmentIso X q₀ n hbot htop).hom := inferInstance

/-! ### 6. Concrete ground realizations and sharpness obstructions -/
/-- Closed ground evaluation of bidegree coordinates and `d_2` shift at weight `i = 2`. -/
theorem bidegree_weight_two_ground_eval : 2 * tateTwist (fromWeightCohomology 2 1) =
    kTheoryDegree (fromWeightCohomology 2 1) + motivicDegree (fromWeightCohomology 2 1) ∧
    fromWeightCohomology 2 0 + cohomologicalShift 2 = fromWeightCohomology 3 3 := by
  decide
/-- Closed ground evaluation of `twoUnitModPrimePow` and `residueOrderUnit` in `ZMod (3 ^ 2)`. -/
theorem mod_nine_units_ground_eval :
    (5 : ZMod (3 ^ 2)) * (twoUnitModPrimePow 3 (by decide) 2 : ZMod (3 ^ 2)) = 1 ∧
    (5 : ZMod (3 ^ 2)) * (residueOrderUnit 3 2 1 1 le_rfl le_rfl : ZMod (3 ^ 2)) = 1 := by
  decide
/-- Closed ground evaluation of `awayPrimeUnit ℚ 3` and `awayPrimeToField ℚ 3` inside `ℚ`. -/
theorem rat_away_three_ground_eval :
    (3 : ℚ) * awayPrimeToField ℚ 3 (awayPrimeUnit ℚ 3).inv = 1 ∧
    IsUnit (awayPrimeToField ℚ 3 (awayPrimeUnit ℚ 3)) := by
  refine ⟨?_, ?_⟩
  · have h3 : (3 : ℚ) = ((3 : ℕ) : ℚ) := by norm_num
    rw [h3, ← awayPrimeToField_awayPrimeUnit ℚ 3, ← map_mul, (awayPrimeUnit ℚ 3).val_inv, map_one]
  · rw [awayPrimeToField_awayPrimeUnit ℚ 3]
    exact IsUnit.mk0 (3 : ℚ) (by norm_num)
/-- Coordinate-swap-and-fixed linear involution `((x, y), z) ↦ ((y, x), z)` on `(R × R) × R`. -/
def swapKeepInvolution (R : Type*) [CommRing R] : ((R × R) × R) →ₗ[R] ((R × R) × R) where
  toFun p := ((p.1.2, p.1.1), p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Closed `0`-binder realization of `involutionMinus`, `involutionPlus`, and
`swapKeepInvolution` exactness over `ZMod (3 ^ 1)`. -/
theorem mod_three_involution_ground_exact :
    Function.Exact (involutionMinus (swapKeepInvolution (ZMod (3 ^ 1))))
    (involutionPlus (swapKeepInvolution (ZMod (3 ^ 1)))) ∧
    Function.Exact (involutionPlus (swapKeepInvolution (ZMod (3 ^ 1))))
    (involutionMinus (swapKeepInvolution (ZMod (3 ^ 1)))) :=
  odd_prime_involution_exact 3 (by decide) 1 (swapKeepInvolution (ZMod (3 ^ 1)))
    (fun ⟨⟨_, _⟩, _⟩ ↦ rfl)
/-- **Sharpness of `3 ≤ l` (real-archimedean `l = 2` obstruction)**: over `ZMod 2`,
`swapKeepInvolution (ZMod 2)` is involutive yet fails exactness of both `(involutionPlus,
involutionMinus)` and `(involutionMinus, involutionPlus)` at `((0, 0), 1)`. -/
theorem two_primary_involution_sharpness :
    (∀ p, swapKeepInvolution (ZMod 2) (swapKeepInvolution (ZMod 2) p) = p) ∧
    ¬ Function.Exact (involutionPlus (swapKeepInvolution (ZMod 2)))
    (involutionMinus (swapKeepInvolution (ZMod 2))) ∧
    ¬ Function.Exact (involutionMinus (swapKeepInvolution (ZMod 2)))
    (involutionPlus (swapKeepInvolution (ZMod 2))) := by
  refine ⟨fun ⟨⟨_, _⟩, _⟩ ↦ rfl, ?_, ?_⟩
  · intro hex
    obtain ⟨⟨⟨_, _⟩, z⟩, hz⟩ := (hex ((0, 0), 1)).mp (by decide)
    have hno : ∀ w : ZMod 2, w + w ≠ 1 := by decide
    exact hno z (congrArg Prod.snd hz)
  · intro hex
    obtain ⟨⟨⟨_, _⟩, z⟩, hz⟩ := (hex ((0, 0), 1)).mp (by decide)
    have hz2 : z - z = (1 : ZMod 2) := congrArg Prod.snd hz
    rw [sub_self] at hz2
    exact zero_ne_one hz2
/-- Zero-differential cohomological page over `ModuleCat.{0} (ZMod 3)`. -/
def zeroCohomPage (X : ℤ × ℤ → ModuleCat.{0} (ZMod 3)) (u : ℤ) :
    HomologicalComplex (ModuleCat.{0} (ZMod 3)) (ComplexShape.up' (⟨u, 1 - u⟩ : ℤ × ℤ)) where
  X := X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero
/-- Object family of `modThreeBandSeq` supported on `0 ≤ s ≤ 2` at weight `i = 2`. -/
def modThreeBandObj (pq : ℤ × ℤ) : ModuleCat.{0} (ZMod 3) :=
  if 0 ≤ motivicDegree pq ∧ motivicDegree pq ≤ 2 ∧ tateTwist pq = 2 then
    ModuleCat.of (ZMod 3) (ZMod 3)
  else ModuleCat.of (ZMod 3) ↥(⊥ : Submodule (ZMod 3) (ZMod 3))
/-- Concrete `ModuleCat.{0} (ZMod 3)` `E_2`-spectral sequence supported at weight `2` across the
full étale band `s ∈ {0, 1, 2}`. -/
noncomputable def modThreeBandSeq :
    E₂CohomologicalSpectralSequence (ModuleCat.{0} (ZMod 3)) where
  page u _ := zeroCohomPage modThreeBandObj u
  iso u _ pq _ _ := ((zeroCohomPage modThreeBandObj u).isoHomologyπ (pq - (u, 1 - u)) pq
      ((ComplexShape.up' (⟨u, 1 - u⟩ : ℤ × ℤ)).prev_eq' (sub_add_cancel pq (u, 1 - u))) rfl).symm ≪≫
    (zeroCohomPage modThreeBandObj u).iCyclesIso pq (pq + (u, 1 - u))
      ((ComplexShape.up' (⟨u, 1 - u⟩ : ℤ × ℤ)).next_eq' rfl) rfl
/-- Closed `0`-binder verification of `IsEtaleTruncated` on `modThreeBandSeq` and nontriviality
of `modThreeBandObj` and `zeroCohomPage`. -/
theorem isEtaleTruncated_modThreeBandSeq : IsEtaleTruncated modThreeBandSeq ∧
    Nontrivial (modThreeBandObj (fromWeightCohomology 2 1)) ∧
    Nontrivial ((zeroCohomPage modThreeBandObj 2).X (fromWeightCohomology 2 1)) := by
  refine ⟨fun pq hoff ↦ ?_, inferInstanceAs (Nontrivial (ZMod 3)),
    inferInstanceAs (Nontrivial (ZMod 3))⟩
  have hne : ¬ (0 ≤ motivicDegree pq ∧ motivicDegree pq ≤ 2 ∧ tateTwist pq = 2) :=
    hoff.elim (fun _ ↦ by omega) (fun _ ↦ by omega)
  dsimp only [modThreeBandSeq, zeroCohomPage, modThreeBandObj]
  simp only [hne, ↓reduceIte, ModuleCat.isZero_iff_subsingleton]
  infer_instance
/-- Closed `0`-binder verification of `IsEtaleCollapsed` and `motivicPageIso` survival on
`modThreeBandSeq`. -/
theorem modThreeBandSeq_collapsed_and_iso : IsEtaleCollapsed modThreeBandSeq ∧
    IsIso (motivicPageIso (isEtaleCollapsed_of_truncated isEtaleTruncated_modThreeBandSeq.1)
    (fromWeightCohomology 2 1) 4 (by decide)).hom :=
  ⟨isEtaleCollapsed_of_truncated isEtaleTruncated_modThreeBandSeq.1, inferInstance⟩
/-- Entry family supported at `(-2, -2)` (`s = 0`) and `(0, -3)` (`s = 3`) for `cd = 3`. -/
private def cdThreeEntry (pq : ℤ × ℤ) : ModuleCat.{0} (ZMod 3) :=
  if pq = (-2, -2) ∨ pq = (0, -3) then ModuleCat.of (ZMod 3) (ZMod 3)
  else ModuleCat.of (ZMod 3) ↥(⊥ : Submodule (ZMod 3) (ZMod 3))
/-- Active `d_2` differential `(-2, -2) ⟶ (0, -3)` on `cdThreeEntry`. -/
private def cdThreeDiff (pq pq' : ℤ × ℤ) : cdThreeEntry pq ⟶ cdThreeEntry pq' :=
  if hp : pq = (-2, -2) then
    if hp' : pq' = (0, -3) then
      (eqToHom (by simp [cdThreeEntry, hp]) :
          cdThreeEntry pq ⟶ ModuleCat.of (ZMod 3) (ZMod 3)) ≫
        (eqToHom (by simp [cdThreeEntry, hp']) :
          ModuleCat.of (ZMod 3) (ZMod 3) ⟶ cdThreeEntry pq')
    else 0
  else 0
/-- Page-`2` complex with non-zero differential jumping from `s = 0` to `s = 3`. -/
private def cdThreePageTwo :
    HomologicalComplex (ModuleCat.{0} (ZMod 3)) (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)) where
  X := cdThreeEntry
  d := cdThreeDiff
  shape pq pq' hrel := by
    dsimp [cdThreeDiff]
    split_ifs with hp hp'
    · exact False.elim (hrel (hp ▸ hp' ▸ by decide))
    · rfl
    · rfl
  d_comp_d' pq1 pq2 pq3 _ _ := by
    by_cases h1 : pq1 = (-2, -2)
    · by_cases h2 : pq2 = (-2, -2)
      · rw [(by simp [cdThreeDiff, h1, h2] : cdThreeDiff pq1 pq2 = 0), zero_comp]
      · rw [(by simp [cdThreeDiff, h2] : cdThreeDiff pq2 pq3 = 0), comp_zero]
    · rw [(by simp [cdThreeDiff, h1] : cdThreeDiff pq1 pq2 = 0), zero_comp]
/-- Acyclicity of `cdThreePageTwo` at every bidegree `pq : ℤ × ℤ`. -/
private theorem isZero_cdThreePageTwo_homology (pq : ℤ × ℤ) :
    IsZero (cdThreePageTwo.homology pq) := by
  by_cases hp1 : pq = (-2, -2)
  · subst hp1
    have hiso : IsIso (cdThreePageTwo.d (-2, -2) (0, -3)) := by
      change IsIso (cdThreeDiff (-2, -2) (0, -3))
      simp only [cdThreeDiff, ↓reduceDIte]
      infer_instance
    have hzc : cdThreePageTwo.iCycles (-2, -2) = 0 := by
      rw [← cancel_mono (cdThreePageTwo.d (-2, -2) (0, -3)), cdThreePageTwo.iCycles_d, zero_comp]
    refine IsZero.of_epi (cdThreePageTwo.homologyπ (-2, -2)) ?_
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (cdThreePageTwo.iCycles (-2, -2)),
      Category.id_comp, zero_comp, hzc]
  · by_cases hp2 : pq = (0, -3)
    · subst hp2
      have hiso : IsIso (cdThreePageTwo.d (-2, -2) (0, -3)) := by
        change IsIso (cdThreeDiff (-2, -2) (0, -3))
        simp only [cdThreeDiff, ↓reduceDIte]
        infer_instance
      have hzo : cdThreePageTwo.pOpcycles (0, -3) = 0 := by
        rw [← cancel_epi (cdThreePageTwo.d (-2, -2) (0, -3)), cdThreePageTwo.d_pOpcycles, comp_zero]
      refine IsZero.of_mono (cdThreePageTwo.homologyι (0, -3)) ?_
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (cdThreePageTwo.pOpcycles (0, -3)),
        Category.comp_id, comp_zero, hzo]
    · have hisz : IsZero (cdThreePageTwo.X pq) := by
        change IsZero (cdThreeEntry pq)
        simp only [cdThreeEntry, hp1, hp2, or_self, ↓reduceIte, ModuleCat.isZero_iff_subsingleton]
        infer_instance
      refine IsZero.of_epi (cdThreePageTwo.homologyπ pq) ?_
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (cdThreePageTwo.iCycles pq),
        Category.id_comp, zero_comp, hisz.eq_of_tgt (cdThreePageTwo.iCycles pq) 0]
/-- **Sharpness of `cd_l ≤ 2`**: relaxing `motivicDegree pq ≤ 2` to `≤ 3` allows an
`E₂CohomologicalSpectralSequence` over `ModuleCat.{0} (ZMod 3)` with non-zero `d_2`. -/
theorem cd_three_d2_differential_sharpness :
    ∃ E : E₂CohomologicalSpectralSequence (ModuleCat.{0} (ZMod 3)),
    (∀ pq : ℤ × ℤ, motivicDegree pq < 0 ∨ 3 < motivicDegree pq →
    IsZero ((E.page 2 le_rfl).X pq)) ∧ ¬ IsEtaleCollapsed E := by
  let Z : ℤ × ℤ → ModuleCat.{0} (ZMod 3) :=
    fun _ ↦ ModuleCat.of (ZMod 3) ↥(⊥ : Submodule (ZMod 3) (ZMod 3))
  let E : E₂CohomologicalSpectralSequence (ModuleCat.{0} (ZMod 3)) :=
    { page u _ := if hu2 : u = 2 then hu2 ▸ cdThreePageTwo else zeroCohomPage Z u
      iso u u' pq hrr' _ := by
        by_cases hu2 : u = 2
        · subst hu2
          have hu' : u' ≠ 2 := by omega
          simp only [↓reduceDIte, hu']
          refine IsZero.iso (isZero_cdThreePageTwo_homology pq) ?_
          change IsZero (Z pq)
          rw [ModuleCat.isZero_iff_subsingleton]
          infer_instance
        · have hu' : u' ≠ 2 := by omega
          simp only [hu2, hu', ↓reduceDIte]
          exact ((zeroCohomPage Z u).isoHomologyπ (pq - (u, 1 - u)) pq
            ((ComplexShape.up' (⟨u, 1 - u⟩ : ℤ × ℤ)).prev_eq' (sub_add_cancel pq (u, 1 - u)))
              rfl).symm ≪≫
            (zeroCohomPage Z u).iCyclesIso pq (pq + (u, 1 - u))
              ((ComplexShape.up' (⟨u, 1 - u⟩ : ℤ × ℤ)).next_eq' rfl) rfl }
  refine ⟨E, fun pq hoff ↦ ?_, fun hcol ↦ ?_⟩
  · change IsZero (cdThreeEntry pq)
    have hne1 : pq ≠ (-2, -2) := fun h ↦
      hoff.elim (fun h1 ↦ absurd (h ▸ h1) (by decide)) (fun h2 ↦ absurd (h ▸ h2) (by decide))
    have hne2 : pq ≠ (0, -3) := fun h ↦
      hoff.elim (fun h1 ↦ absurd (h ▸ h1) (by decide)) (fun h2 ↦ absurd (h ▸ h2) (by decide))
    simp only [cdThreeEntry, hne1, hne2, or_self, ↓reduceIte, ModuleCat.isZero_iff_subsingleton]
    infer_instance
  · have hd0 : cdThreeDiff (-2, -2) (0, -3) = 0 := hcol 2 le_rfl (-2, -2) (0, -3)
    have hd_id : (eqToHom (by simp [cdThreeEntry]) :
        ModuleCat.of (ZMod 3) (ZMod 3) ⟶ cdThreeEntry (-2, -2)) ≫
        cdThreeDiff (-2, -2) (0, -3) ≫
        (eqToHom (by simp [cdThreeEntry]) :
          cdThreeEntry (0, -3) ⟶ ModuleCat.of (ZMod 3) (ZMod 3)) =
        𝟙 (ModuleCat.of (ZMod 3) (ZMod 3)) := by simp [cdThreeDiff]
    rw [hd0, zero_comp, comp_zero] at hd_id
    exact one_ne_zero (congr($(ModuleCat.hom_ext_iff.mp hd_id.symm) (1 : ZMod 3)))
/-- Concrete étale submodule family `0 ≤ s ≤ 2` (`1 ≤ i`) over `ZMod m`. -/
def truncationHetSub (m : ℕ) (i s : ℤ) : Submodule (ZMod m) (ZMod m) :=
  if 1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 then ⊤ else ⊥
/-- Concrete motivic submodule family `0 ≤ s ≤ min(i, 2)` (`1 ≤ i`) over `ZMod m`. -/
def truncationHmotSub (m : ℕ) (i s : ℤ) : Submodule (ZMod m) (ZMod m) :=
  if 1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i then ⊤ else ⊥
/-- Canonical cycle-class inclusion `truncationHmotSub m i s →ₗ truncationHetSub m i s`. -/
def truncationCyc (m : ℕ) (i s : ℤ) :
    ↥(truncationHmotSub m i s) →ₗ[ZMod m] ↥(truncationHetSub m i s) where
  toFun x := ⟨x.1, by
    rcases x with ⟨v, hv⟩
    dsimp only [truncationHmotSub, truncationHetSub] at hv ⊢
    by_cases h : 1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i
    · simp only [h.1, h.2.1, h.2.2.1, and_self, ↓reduceIte, Submodule.mem_top]
    · simp only [h, ↓reduceIte, Submodule.mem_bot] at hv
      exact hv ▸ Submodule.zero_mem _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Verification of `IsMotivicComparison` and `IsBoundedEtale` on `truncationCyc`. -/
theorem truncationCyc_comparison_and_bounded (m : ℕ) : IsMotivicComparison (truncationCyc m) ∧
    IsBoundedEtale (fun i s ↦ ↥(truncationHetSub m i s)) := by
  refine ⟨⟨fun i s hi hsi ↦ ?_, fun i s _ his ⟨v, hv⟩ ↦ Subtype.ext ?_,
    fun i s hs ⟨v, hv⟩ ↦ Subtype.ext ?_⟩, fun i s hoff ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  · refine ⟨fun ⟨v1, _⟩ ⟨v2, _⟩ hxy ↦
      Subtype.ext (congrArg Subtype.val hxy : v1 = v2), fun ⟨v, hv⟩ ↦ ⟨⟨v, ?_⟩, rfl⟩⟩
    dsimp only [truncationHmotSub, truncationHetSub] at hv ⊢
    by_cases hs : 0 ≤ s ∧ s ≤ 2
    · simp only [hi, hs.1, hs.2, hsi, and_self, ↓reduceIte, Submodule.mem_top]
    · have hf : ¬ (1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2) := fun h ↦ hs ⟨h.2.1, h.2.2⟩
      simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
      exact hv ▸ Submodule.zero_mem _
  · dsimp only [truncationHmotSub] at hv
    have hf : ¬ (1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i) := by omega
    simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
    exact hv
  · dsimp only [truncationHmotSub] at hv
    have hf : ¬ (1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i) := by omega
    simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
    exact hv
  · dsimp only [truncationHetSub] at hv
    have hf : ¬ (1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2) := hoff.elim (fun _ ↦ by omega) (fun _ ↦ by omega)
    simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
    exact hv
/-- Closed `0`-binder realization of `truncationHmotSub`, `truncationHetSub`, `truncationCyc`,
and `etaleBandEquiv` over `ZMod (3 ^ 1)`. -/
theorem mod_three_motivic_comparison_ground :
    (1 : ZMod (3 ^ 1)) ∈ truncationHmotSub (3 ^ 1) 2 2 ∧
    (1 : ZMod (3 ^ 1)) ∈ truncationHetSub (3 ^ 1) 2 2 ∧ Function.Bijective
    (etaleBandEquiv (truncationCyc (3 ^ 1))
    (truncationCyc_comparison_and_bounded (3 ^ 1)).1 2 2 le_rfl le_rfl) := by
  refine ⟨by simp [truncationHmotSub], by simp [truncationHetSub], ?_⟩
  exact (etaleBandEquiv (truncationCyc (3 ^ 1))
    (truncationCyc_comparison_and_bounded (3 ^ 1)).1 2 2 le_rfl le_rfl).bijective
/-- **Sharpness of `2 ≤ i` (weight `i = 1`, degree `s = 2` Brauer obstruction)**: at `i = 1, s =
2`, `truncationCyc 3` satisfies `IsMotivicComparison` and `IsBoundedEtale`, yet is not
surjective. -/
theorem weight_one_brauer_truncation_sharpness : IsMotivicComparison (truncationCyc 3) ∧
    IsBoundedEtale (fun i s ↦ ↥(truncationHetSub 3 i s)) ∧
    ¬ Function.Surjective (truncationCyc 3 1 2) := by
  refine ⟨(truncationCyc_comparison_and_bounded 3).1,
    (truncationCyc_comparison_and_bounded 3).2, fun hsurj ↦ ?_⟩
  have hmem : (1 : ZMod 3) ∈ truncationHetSub 3 1 2 := by
    simp [truncationHetSub]
  obtain ⟨⟨v, hv⟩, hx⟩ := hsurj ⟨1, hmem⟩
  dsimp only [truncationHmotSub] at hv
  have hf : ¬ ((1 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 1) := by decide
  simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
  have h01 : (0 : ZMod 3) = 1 := hv ▸ congrArg Subtype.val hx
  exact zero_ne_one h01
/-- Closed `0`-binder realization of `IsGradedStep`, `IsBottomStep`, `oddFiltrationEquiv`, and
`oddEtaleEquiv` over `ZMod (3 ^ 1)`. -/
theorem mod_three_odd_etale_ground :
    ∃ (q₀ : ZMod (3 ^ 1) →ₗ[ZMod (3 ^ 1)] ↥(⊥ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))))
    (q₁ : (⊤ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))) →ₗ[ZMod (3 ^ 1)]
    ↥(truncationHmotSub (3 ^ 1) 2 1))
    (j₂ : ↥(⊥ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))) →ₗ[ZMod (3 ^ 1)] ZMod (3 ^ 1))
    (h₀ : IsGradedStep ⊤ q₀)
    (h₁ : IsGradedStep ((⊥ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))).comap
    (⊤ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))).subtype) q₁) (h₂ : IsBottomStep ⊥ j₂),
    Function.Bijective (oddFiltrationEquiv h₀ h₁ h₂
    (fun z ↦ Subsingleton.elim z 0) (fun z ↦ Subsingleton.elim z 0)) ∧
    Function.Bijective (oddEtaleEquiv 3 1 (truncationCyc (3 ^ 1))
    (truncationCyc_comparison_and_bounded (3 ^ 1)).1 2 le_rfl h₀ h₁ h₂
    (fun z ↦ Subsingleton.elim z 0) (fun z ↦ Subsingleton.elim z 0)) := by
  let R := ZMod (3 ^ 1)
  let q₁ : (⊤ : Submodule R R) →ₗ[R] ↥(truncationHmotSub (3 ^ 1) 2 1) :=
    { toFun x := ⟨x.1, by simp [truncationHmotSub]⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h₀ : IsGradedStep (⊤ : Submodule R R) (0 : R →ₗ[R] ↥(⊥ : Submodule R R)) :=
    ⟨fun z ↦ ⟨0, Subsingleton.elim _ z⟩, LinearMap.ker_zero⟩
  have h₁ : IsGradedStep ((⊥ : Submodule R R).comap (⊤ : Submodule R R).subtype) q₁ := by
    refine ⟨fun y ↦ ⟨⟨y.1, trivial⟩, Subtype.ext rfl⟩, ?_⟩
    ext x
    simp [q₁]
  have h₂ : IsBottomStep (⊥ : Submodule R R) (0 : ↥(⊥ : Submodule R R) →ₗ[R] R) :=
    ⟨fun a b _ ↦ Subsingleton.elim a b, LinearMap.range_zero⟩
  exact ⟨0, q₁, 0, h₀, h₁, h₂, (oddFiltrationEquiv h₀ h₁ h₂ _ _).bijective,
    (oddEtaleEquiv 3 1 (truncationCyc (3 ^ 1)) (truncationCyc_comparison_and_bounded (3 ^ 1)).1
      2 le_rfl h₀ h₁ h₂ _ _).bijective⟩
/-- Closed `0`-binder realization of `evenEtaleEquiv` over `ZMod (3 ^ 1)` with vanishing `H^0`. -/
theorem mod_three_even_etale_ground : ∃ (H : ℤ → ℤ → Type) (_ : ∀ i s, AddCommGroup (H i s))
    (_ : ∀ i s, Module (ZMod (3 ^ 1)) (H i s))
    (cyc : ∀ i s, H i s →ₗ[ZMod (3 ^ 1)] H i s) (hc : IsMotivicComparison cyc)
    (q₀ : ZMod (3 ^ 1) →ₗ[ZMod (3 ^ 1)] H 2 0)
    (q₁ : (⊤ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))) →ₗ[ZMod (3 ^ 1)]
    ↥(⊥ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1)))) (j₂ : H 3 2 →ₗ[ZMod (3 ^ 1)] ZMod (3 ^ 1))
    (h₀ : IsGradedStep ⊤ q₀)
    (h₁ : IsGradedStep ((⊤ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))).comap
    (⊤ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1))).subtype) q₁)
    (h₂ : IsBottomStep ⊤ j₂) (hz0 : ∀ z : H 2 0, z = 0),
    Function.Bijective (evenEtaleEquiv 3 1 cyc hc 2 le_rfl le_rfl h₀ h₁ h₂
    (fun y ↦ Subsingleton.elim y 0) hz0) := by
  let R := ZMod (3 ^ 1)
  let sub : ℤ → ℤ → Submodule R R := fun i s ↦
    if 1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i ∧ ¬ (i = 2 ∧ s = 0) then ⊤ else ⊥
  let cyc : ∀ i s, ↥(sub i s) →ₗ[R] ↥(sub i s) := fun _ _ ↦
    { toFun x := x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hc : IsMotivicComparison cyc := by
    refine ⟨fun _ _ _ _ ↦ ⟨fun _ _ h ↦ h, fun y ↦ ⟨y, rfl⟩⟩,
      fun i s _ his ⟨v, hv⟩ ↦ Subtype.ext ?_, fun i s hs ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    · dsimp only [sub] at hv
      have hf : ¬ (1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i ∧ ¬ (i = 2 ∧ s = 0)) := by omega
      simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
      exact hv
    · dsimp only [sub] at hv
      have hf : ¬ (1 ≤ i ∧ 0 ≤ s ∧ s ≤ 2 ∧ s ≤ i ∧ ¬ (i = 2 ∧ s = 0)) := by omega
      simp only [hf, ↓reduceIte, Submodule.mem_bot] at hv
      exact hv
  have hz0 : ∀ z : ↥(sub 2 0), z = 0 := fun ⟨v, hv⟩ ↦ Subtype.ext (by
    dsimp only [sub] at hv
    simpa using hv)
  let j₂ : ↥(sub 3 2) →ₗ[R] R := { toFun x := x.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h₀ : IsGradedStep (⊤ : Submodule R R) (0 : R →ₗ[R] ↥(sub 2 0)) :=
    ⟨fun z ↦ ⟨0, (hz0 z).symm⟩, LinearMap.ker_zero⟩
  have h₁ : IsGradedStep ((⊤ : Submodule R R).comap (⊤ : Submodule R R).subtype)
      (0 : (⊤ : Submodule R R) →ₗ[R] ↥(⊥ : Submodule R R)) := by
    refine ⟨fun z ↦ ⟨0, Subsingleton.elim _ z⟩, ?_⟩
    ext x
    simp
  have h₂ : IsBottomStep (⊤ : Submodule R R) j₂ := ⟨fun _ _ h ↦ Subtype.ext h, by
      rw [Submodule.eq_top_iff']
      exact fun r ↦ ⟨⟨r, by simp [sub]⟩, rfl⟩⟩
  exact ⟨fun i s ↦ ↥(sub i s), inferInstance, inferInstance, cyc, hc, 0, 0, j₂, h₀, h₁, h₂, hz0,
    (evenEtaleEquiv 3 1 cyc hc 2 le_rfl le_rfl h₀ h₁ h₂
      (fun y ↦ Subsingleton.elim y 0) hz0).bijective⟩
/-- Cyclotomic `ZMod 5` Tate-invariant dichotomy at twists `i = 2` vs `i = 4`. -/
theorem mod_five_tate_invariants_dichotomy :
    tateInvariants 5 2 ⊤ = ⊥ ∧ (1 : ZMod 5) ∈ tateInvariants 5 4 ⊤ := by
  refine ⟨tateInvariants_eq_bot_of_unit_diff
    ⟨ZMod.unitOfCoprime 2 (by decide), Subgroup.mem_top _, ?_⟩, ?_⟩
  · have h3 : (((ZMod.unitOfCoprime 2 (by decide) ^ 2 : (ZMod 5)ˣ) : ZMod 5) - 1) =
        (@ZMod.unitOfCoprime 5 3 (by decide) : ZMod 5) := by decide
    rw [h3]
    exact (@ZMod.unitOfCoprime 5 3 (by decide)).isUnit
  · rw [mem_tateInvariants]
    have hall : ∀ g : (ZMod 5)ˣ, ((g ^ 4 : (ZMod 5)ˣ) : ZMod 5) * 1 = 1 := by decide
    exact fun g _ ↦ hall g
/-- **Sharpness of `H^0 = 0` in `evenEtaleEquiv` (`l = 5, i = 4` quotient obstruction)**: in the
`ZMod (5 ^ 1) × ZMod (5 ^ 1)` filtration satisfying `IsGradedStep` and `IsBottomStep`,
`evenEdgeIn` is not surjective. -/
theorem even_edge_mod_five_quotient_sharpness :
    ∃ (F₁ : Submodule (ZMod (5 ^ 1)) (ZMod (5 ^ 1) × ZMod (5 ^ 1)))
    (q₀ : (ZMod (5 ^ 1) × ZMod (5 ^ 1)) →ₗ[ZMod (5 ^ 1)] ↥(truncationHmotSub (5 ^ 1) 4 0))
    (j₂ : ↥(truncationHmotSub (5 ^ 1) 5 2) →ₗ[ZMod (5 ^ 1)] (ZMod (5 ^ 1) × ZMod (5 ^ 1))),
    IsGradedStep F₁ q₀ ∧ IsBottomStep F₁ j₂ ∧ ¬ Function.Surjective
    (evenEdgeIn 5 1 (truncationCyc (5 ^ 1))
    (truncationCyc_comparison_and_bounded (5 ^ 1)).1 4 (by decide) j₂) := by
  let R := ZMod (5 ^ 1)
  let F₁ : Submodule R (R × R) := LinearMap.range (LinearMap.inl R R R)
  let q₀ : (R × R) →ₗ[R] ↥(truncationHmotSub (5 ^ 1) 4 0) :=
    { toFun p := ⟨p.2, by simp [truncationHmotSub]⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let j₂ : ↥(truncationHmotSub (5 ^ 1) 5 2) →ₗ[R] (R × R) :=
    { toFun x := (x.1, 0),
      map_add' _ _ := Prod.ext rfl (add_zero 0).symm,
      map_smul' c _ := Prod.ext rfl (smul_zero c).symm }
  refine ⟨F₁, q₀, j₂, ⟨fun y ↦ ⟨(0, y.1), Subtype.ext rfl⟩, ?_⟩,
    ⟨fun _ _ hab ↦ Subtype.ext (congrArg Prod.fst hab), ?_⟩, fun hsurj ↦ ?_⟩
  · ext ⟨x, y⟩
    simp only [q₀, F₁, LinearMap.mem_ker, LinearMap.mem_range, LinearMap.inl_apply,
      Subtype.ext_iff, ZeroMemClass.coe_zero, Prod.mk.injEq]
    exact ⟨fun hy ↦ ⟨x, rfl, hy.symm⟩, fun ⟨_, _, hy⟩ ↦ hy.symm⟩
  · ext ⟨x, y⟩
    simp only [F₁, j₂, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, congrArg Prod.fst hu, congrArg Prod.snd hu⟩, ?_⟩
    exact fun ⟨a, hx, hy⟩ ↦ ⟨⟨a, by simp [truncationHmotSub]⟩, Prod.ext hx hy⟩
  · obtain ⟨_, hu⟩ := hsurj ((0 : R), (1 : R))
    have h01 : (0 : R) = (1 : R) := congrArg Prod.snd hu
    exact absurd h01 (by decide)
/-- Closed `0`-binder realization of `transitionIter`, `IsExactTower`, `projLimMap`,
`projLimEquiv`, and `adicChernEquiv` with genuine `2`-step quotient nilpotence on `ZMod 9`. -/
theorem mod_three_adic_tower_ground : ∃ (A B C : ℕ → Type) (_ : ∀ r, AddCommGroup (A r))
    (_ : ∀ r, AddCommGroup (B r)) (_ : ∀ r, AddCommGroup (C r))
    (πA : ∀ r, A (r + 1) →ₗ[ℤ] A r) (πB : ∀ r, B (r + 1) →ₗ[ℤ] B r)
    (πC : ∀ r, C (r + 1) →ₗ[ℤ] C r) (f : ∀ r, A r →ₗ[ℤ] B r) (g : ∀ r, B r →ₗ[ℤ] C r)
    (htow : IsExactTower πA πB πC f g)
    (hC2 : ∀ (r : ℕ) (z : C (r + 2)), transitionIter πC 2 r z = 0) (z1 : C 1),
    transitionIter πC 1 0 z1 ≠ 0 ∧
    Function.Bijective (projLimEquiv πA πB πC f g htow 2 hC2) ∧
    Function.Bijective (adicChernEquiv πA πB πC πA πC f g f g htow htow 2 2 hC2 hC2) := by
  let A : ℕ → Type := fun _ ↦ ZMod 3
  let B : ℕ → Type := fun _ ↦ ZMod 3 × ZMod 9
  let C : ℕ → Type := fun _ ↦ ZMod 9
  let πA : ∀ r, A (r + 1) →ₗ[ℤ] A r := fun _ ↦
    { toFun x := x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let πC : ∀ r, C (r + 1) →ₗ[ℤ] C r := fun _ ↦
    { toFun z := 3 * z, map_add' x y := mul_add 3 x y,
      map_smul' c x := by
        simp only [zsmul_eq_mul, RingHom.id_apply]
        ring }
  let πB : ∀ r, B (r + 1) →ₗ[ℤ] B r := fun _ ↦
    { toFun p := (p.1, 3 * p.2), map_add' p q := Prod.ext rfl (mul_add 3 p.2 q.2),
      map_smul' c p := Prod.ext rfl (by
        change 3 * (c • p.2) = c • (3 * p.2)
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring) }
  let f : ∀ r, A r →ₗ[ℤ] B r := fun _ ↦
    { toFun x := (x, 0), map_add' _ _ := Prod.ext rfl (add_zero 0).symm,
      map_smul' c _ := Prod.ext rfl (smul_zero c).symm }
  let g : ∀ r, B r →ₗ[ℤ] C r := fun _ ↦
    { toFun p := p.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have htow : IsExactTower πA πB πC f g :=
    ⟨fun _ ↦ ⟨fun _ _ h ↦ congrArg Prod.fst h, fun ⟨x, _⟩ ↦
      ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, ha⟩ ↦ congrArg Prod.snd ha.symm⟩⟩,
      fun _ _ ↦ Prod.ext rfl (mul_zero 3), fun _ _ ↦ rfl⟩
  have hC2 : ∀ (r : ℕ) (z : C (r + 2)), transitionIter πC 2 r z = 0 := fun _ z ↦ by
    dsimp [transitionIter, πC]
    rw [show (3 : ZMod 9) * (3 * z) = ((9 : ℕ) : ZMod 9) * z by ring, ZMod.natCast_self, zero_mul]
  exact ⟨A, B, C, inferInstance, inferInstance, inferInstance, πA, πB, πC, f, g, htow, hC2,
    (1 : ZMod 9), by decide, (projLimEquiv πA πB πC f g htow 2 hC2).bijective,
    (adicChernEquiv πA πB πC πA πC f g f g htow htow 2 2 hC2 hC2).bijective⟩
/-- **Sharpness of bounded-exponent quotient nilpotence**: with identity transitions on `ZMod
3`, `IsExactTower` holds while `projLimMap` fails to be surjective. -/
theorem unbounded_quotient_tower_sharpness :
    ∃ (A B : ℕ → Type) (_ : ∀ r, AddCommGroup (A r)) (_ : ∀ r, AddCommGroup (B r))
    (πA : ∀ r, A (r + 1) →ₗ[ℤ] A r) (πB : ∀ r, B (r + 1) →ₗ[ℤ] B r)
    (f : ∀ r, A r →ₗ[ℤ] B r) (g : ∀ r, B r →ₗ[ℤ] A r) (htow : IsExactTower πA πB πA f g),
    ¬ Function.Surjective (projLimMap πA πB f htow.2.1) := by
  let A : ℕ → Type := fun _ ↦ ZMod 3
  let B : ℕ → Type := fun _ ↦ ZMod 3 × ZMod 3
  let πA : ∀ r, A (r + 1) →ₗ[ℤ] A r := fun _ ↦
    { toFun x := x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let πB : ∀ r, B (r + 1) →ₗ[ℤ] B r := fun _ ↦
    { toFun p := p, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let f : ∀ r, A r →ₗ[ℤ] B r := fun _ ↦
    { toFun x := (x, 0), map_add' _ _ := Prod.ext rfl (add_zero 0).symm,
      map_smul' c _ := Prod.ext rfl (smul_zero c).symm }
  let g : ∀ r, B r →ₗ[ℤ] A r := fun _ ↦
    { toFun p := p.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have htow : IsExactTower πA πB πA f g :=
    ⟨fun _ ↦ ⟨fun _ _ h ↦ congrArg Prod.fst h, fun ⟨x, _⟩ ↦
      ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, ha⟩ ↦ congrArg Prod.snd ha.symm⟩⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨A, B, inferInstance, inferInstance, πA, πB, f, g, htow, fun hsurj ↦ ?_⟩
  obtain ⟨_, ha⟩ := hsurj ⟨fun _ ↦ ((0 : ZMod 3), (1 : ZMod 3)), fun _ ↦ rfl⟩
  have h01 : (0 : ZMod 3) = 1 := congrArg Prod.snd (congrFun (congrArg Subtype.val ha) 0)
  exact absurd h01 (by decide)

end Algebra.KTheory.AtiyahHirzebruchK
