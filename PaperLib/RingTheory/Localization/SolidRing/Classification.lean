module

public import PaperLib.RingTheory.Localization.SolidRing.Colimit
public import Mathlib.Algebra.CharP.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.RingTheory.Int.Basic

/-!
# Classification of Solid Commutative Rings (Bousfield–Kan, Benabent Guerrero)

This module proves the complete classification theorem for solid commutative rings due to
Bousfield and Kan (1972) and presented with complete modern details by Benabent Guerrero (2025):

1. **Finite characteristic (`ringChar R ≠ 0`)**: every solid commutative ring `R` of nonzero
   characteristic `n = ringChar R ≥ 1` satisfies `R ≃+* ZMod n`
   (`PaperLib.Ring.IsSolid.ringEquivZModOfRingCharNeZero`). Along the way we prove that in *any*
   solid ring `R`, reducing modulo `(n : R)` (`n ≠ 0`) produces a cyclic ring
   (`PaperLib.Ring.IsSolid.exists_eq_intCast_add_natCast_mul`).
2. **Characteristic zero, unified form (`PaperLib.Ring.IsSolid.classification_unified`)**: if
   `ringChar R = 0`, let `T = PaperLib.Ring.intTorsionIdeal R` be the `ℤ`-torsion ideal.
   Localizing at nonzero integers yields `ℚ`, embedding `R ⧸ T` as a subring of `ℚ` isomorphic to
   `PaperLib.Ring.IntInvPrimes J`. Tensor-square rigidity `1 ⊗ x = x ⊗ 1` forces every torsion
   element `x ∈ T` to be annihilated by an integer in `PaperLib.Ring.primeSubmonoid J`, so the set
   `K = {p | PaperLib.Ring.pPrimaryTorsion R p ≠ ⊥}` of torsion primes satisfies `K ⊆ J`. At every
   `p ∈ J`, primary Bezout splitting produces a canonical idempotent `f_p` generating
   `pPrimaryTorsion R p` such that `(p : R)` divides `1 - f_p` and
   `R ⧸ Ideal.span {1 - f_p} ≃+* ZMod (p ^ e p)` with `0 < e p` for `p ∈ K`. Assembling finite
   subsets `F ⊆ K` yields a ring isomorphism `R ≃+* PaperLib.Ring.SolidColimit J K e`.
3. **Four-way Bousfield–Kan classification (`PaperLib.Ring.IsSolid.classification`)**: specializing
   `K` to `∅`, a nonempty finite set, or a countably infinite set yields the four mutually
   exclusive normal forms: `ZMod n` (`1 ≤ n`), `IntInvPrimes J`, `IntInvPrimes J × ZMod n`
   (`2 ≤ n` with all prime factors of `n` in `J`), or `SolidTowerColimit J q hq e`
   (`Set.range q ⊆ J`, `0 < e i`).

## Main definitions

- `PaperLib.Ring.intTorsionIdeal`, `PaperLib.Ring.pPrimaryTorsion`,
  `PaperLib.Ring.IsSolid.ringEquivZModOfRingCharNeZero`,
  `PaperLib.Ring.IsSolid.localizationNonZeroIntEquivRat`: torsion ideals, finite-characteristic
  isomorphism, and rational localization.

## Main results

- `PaperLib.Ring.IsSolid.exists_eq_intCast_add_natCast_mul`,
  `PaperLib.Ring.IsSolid.intCast_surjective_of_natCast_eq_zero`: cyclic quotients of solid rings.
- `PaperLib.Ring.IsSolid.exists_quotientIntTorsion_equiv`,
  `PaperLib.Ring.IsSolid.existsUnique_quotientIntTorsion_equiv`,
  `PaperLib.Ring.IsSolid.exists_ringEquiv_intInvPrimes_of_noZeroSMulDivisors`,
  `PaperLib.Ring.IsSolid.exists_mem_primeSubmonoid_mul_eq_zero`,
  `PaperLib.Ring.IsSolid.pPrimaryTorsion_subset_J`: torsion-free quotient classification and
  `primeSubmonoid J` annihilation.
- `PaperLib.Ring.IsSolid.exists_ringEquiv_solidColimit_of_ringChar_eq_zero`,
  `PaperLib.Ring.IsSolid.classification_unified`, `PaperLib.Ring.IsSolid.classification`: unified
  colimit classification and the four-case Bousfield–Kan classification theorem.

## References

- A. K. Bousfield and D. M. Kan, *The core of a ring*, J. Pure Appl. Algebra **2** (1972), 73–81,
  DOI `10.1016/0022-4049(72)90023-0`.
- J. Benabent Guerrero, *All solid rings*, arXiv:2502.02484 (2025).
-/

public section

open scoped TensorProduct nonZeroDivisors

universe u

namespace PaperLib

namespace Ring

/-! ### Finite-characteristic solid rings and cyclic integer quotients -/

namespace IsSolid

private theorem exists_eq_intCast_add_prime_mul {R : Type u} [CommRing R] [IsSolid R]
    {p : ℕ} (hp : p.Prime) (x : R) :
    ∃ (a : ℤ) (y : R), x = (a : R) + (p : R) * y := by
  let I : Ideal R := Ideal.span {(p : R)}
  let Q := R ⧸ I
  have hpQ : (p : Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let ψ₀ : ℤ ⧸ Ideal.span {(p : ℤ)} →+* Q :=
    Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) (Int.castRingHom Q) fun z hz ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
      change (((p : ℤ) * b : ℤ) : Q) = 0
      rw [Int.cast_mul, Int.cast_natCast, hpQ, zero_mul]
  let φ : ZMod p →+* Q := ψ₀.comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have hφ_comp : φ.comp (Int.castRingHom (ZMod p)) = Int.castRingHom Q := RingHom.ext_int _ _
  have hφ_epi : φ.IsEpimorphism :=
    RingHom.IsEpimorphism.of_comp (hφ_comp.symm ▸ isSolid_iff.mp (inferInstance : IsSolid Q))
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := hφ_epi.surjective_of_field (Ideal.Quotient.mk I x)
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
  have haQ : φ (a : ZMod p) = Ideal.Quotient.mk I (a : R) := by
    calc φ (a : ZMod p) = (φ.comp (Int.castRingHom (ZMod p))) a := rfl
      _ = (a : Q) := by rw [hφ_comp]; rfl
      _ = Ideal.Quotient.mk I (a : R) := (map_intCast (Ideal.Quotient.mk I) a).symm
  have hmem : x - (a : R) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc, haQ, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨a, y, by linear_combination hy⟩

/-- In any solid commutative ring `R`, every element modulo `(n : R)` (`n ≠ 0`) is represented by
an integer cast: `x = (a : R) + (n : R) * y`. -/
theorem exists_eq_intCast_add_natCast_mul {R : Type u} [CommRing R] [IsSolid R]
    {n : ℕ} (hn : n ≠ 0) (x : R) :
    ∃ (a : ℤ) (y : R), x = (a : R) + (n : R) * y := by
  revert x
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, x, by simp⟩
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmn : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      obtain ⟨a₁, z, rfl⟩ := exists_eq_intCast_add_prime_mul hp x
      obtain ⟨a₂, y, rfl⟩ := ih m hmn hm0 z
      exact ⟨a₁ + (p : ℤ) * a₂, y, by push_cast; ring⟩

/-- If a nonzero natural number `n ≠ 0` maps to `0` in a solid commutative ring `R`, then
`Int.castRingHom R : ℤ →+* R` is surjective. -/
theorem intCast_surjective_of_natCast_eq_zero {R : Type u} [CommRing R] [IsSolid R]
    {n : ℕ} (hn : n ≠ 0) (hnR : (n : R) = 0) :
    Function.Surjective (Int.castRingHom R) := fun x ↦ by
  obtain ⟨a, y, hx⟩ := exists_eq_intCast_add_natCast_mul hn x
  exact ⟨a, by rw [hx, hnR, zero_mul, add_zero]; rfl⟩

/-- Every solid commutative ring `R` of nonzero characteristic `ringChar R ≠ 0` is canonically
ring-isomorphic to `ZMod (ringChar R)`. -/
noncomputable def ringEquivZModOfRingCharNeZero {R : Type u} [CommRing R] [IsSolid R]
    (hchar : ringChar R ≠ 0) : R ≃+* ZMod (ringChar R) := by
  have hsurj : Function.Surjective (Int.castRingHom R) :=
    intCast_surjective_of_natCast_eq_zero hchar ringChar.Nat.cast_ringChar
  have _ : CharP R (ringChar R) := ringChar.charP R
  have hker : RingHom.ker (Int.castRingHom R) = Ideal.span {((ringChar R : ℕ) : ℤ)} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change (z : R) = 0 ↔ _
    exact CharP.intCast_eq_zero_iff R (ringChar R) z
  exact (RingHom.quotientKerEquivOfSurjective hsurj).symm.trans
    ((Ideal.quotEquivOfEq hker).trans (Int.quotientSpanNatEquivZMod (ringChar R)))

end IsSolid

/-! ### `ℤ`-torsion ideal, `p`-primary torsion, and rational localization -/

/-- The `ℤ`-torsion ideal of a commutative ring `R`, defined as the kernel of localizing `R` at the
multiplicative submonoid of nonzero integer casts. -/
@[expose] def intTorsionIdeal (R : Type u) [CommRing R] : Ideal R :=
  RingHom.ker (algebraMap R (Localization ((nonZeroDivisors ℤ).map (Int.castRingHom R))))

/-- Definitional unfolding of `Ring.intTorsionIdeal`. -/
theorem intTorsionIdeal_def (R : Type u) [CommRing R] :
    intTorsionIdeal R =
      RingHom.ker (algebraMap R (Localization ((nonZeroDivisors ℤ).map (Int.castRingHom R)))) :=
  rfl

/-- Membership in `intTorsionIdeal R` holds iff some nonzero natural number annihilates `x`. -/
@[grind =]
theorem mem_intTorsionIdeal_iff {R : Type u} [CommRing R] {x : R} :
    x ∈ intTorsionIdeal R ↔ ∃ n : ℕ, n ≠ 0 ∧ (n : R) * x = 0 := by
  rw [intTorsionIdeal_def, RingHom.mem_ker,
    IsLocalization.map_eq_zero_iff ((nonZeroDivisors ℤ).map (Int.castRingHom R)) _]
  refine ⟨fun ⟨⟨_, z, hz, rfl⟩, hzx⟩ ↦ ?_, fun ⟨n, hn, hnx⟩ ↦ ?_⟩
  · have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
    refine ⟨z.natAbs, Int.natAbs_ne_zero.mpr hz0, ?_⟩
    rcases Int.natAbs_eq z with h | h
    · have : (z : R) = (z.natAbs : R) := by conv_lhs => rw [h, Int.cast_natCast]
      rwa [← this]
    · have : (z : R) = -(z.natAbs : R) := by conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      have hneg : -(z.natAbs : R) * x = 0 := by rwa [← this]
      linear_combination -hneg
  · refine ⟨⟨(n : R), (n : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn), ?_⟩, hnx⟩
    exact Int.cast_natCast n

/-- The `p`-primary `ℤ`-torsion ideal `{x : R | ∃ m : ℕ, (p ^ m : R) * x = 0}` of `R`. -/
def pPrimaryTorsion (R : Type u) [CommRing R] (p : Nat.Primes) : Ideal R where
  carrier := {x : R | ∃ m : ℕ, (((p : ℕ) ^ m : ℕ) : R) * x = 0}
  add_mem' {a b} := by
    rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    rw [pow_add, Nat.cast_mul, mul_add]
    have h1 : (((p : ℕ) ^ m₁ : ℕ) : R) * (((p : ℕ) ^ m₂ : ℕ) : R) * a =
        (((p : ℕ) ^ m₂ : ℕ) : R) * ((((p : ℕ) ^ m₁ : ℕ) : R) * a) := by ring
    have h2 : (((p : ℕ) ^ m₁ : ℕ) : R) * (((p : ℕ) ^ m₂ : ℕ) : R) * b =
        (((p : ℕ) ^ m₁ : ℕ) : R) * ((((p : ℕ) ^ m₂ : ℕ) : R) * b) := by ring
    rw [h1, hm₁, mul_zero, h2, hm₂, mul_zero, add_zero]
  zero_mem' := ⟨0, mul_zero _⟩
  smul_mem' r {a} := by
    rintro ⟨m, hm⟩
    exact ⟨m, by rw [smul_eq_mul, mul_left_comm, hm, mul_zero]⟩

/-- Membership in `pPrimaryTorsion R p` holds iff some power of `p` annihilates `x`. -/
@[grind =]
theorem mem_pPrimaryTorsion_iff {R : Type u} [CommRing R] {p : Nat.Primes} {x : R} :
    x ∈ pPrimaryTorsion R p ↔ ∃ m : ℕ, (((p : ℕ) ^ m : ℕ) : R) * x = 0 := Iff.rfl

/-- Every `p`-primary torsion element belongs to `Ring.intTorsionIdeal R`. -/
theorem pPrimaryTorsion_le_intTorsionIdeal (R : Type u) [CommRing R] (p : Nat.Primes) :
    pPrimaryTorsion R p ≤ intTorsionIdeal R := fun _ ⟨m, hm⟩ ↦
  mem_intTorsionIdeal_iff.mpr ⟨(p : ℕ) ^ m, pow_ne_zero m p.prop.ne_zero, hm⟩

namespace IsSolid

/-- Localizing a solid commutative ring `R` of characteristic zero at nonzero integers yields a
canonical ring isomorphism with `ℚ`. -/
noncomputable def localizationNonZeroIntEquivRat {R : Type u} [CommRing R] [IsSolid R]
    (hchar : ringChar R = 0) :
    Localization ((nonZeroDivisors ℤ).map (Int.castRingHom R)) ≃+* ℚ := by
  have _ : CharP R 0 := hchar ▸ ringChar.charP R
  have _ : CharZero R := CharP.charP_to_charZero R
  let M₀ : Submonoid R := (nonZeroDivisors ℤ).map (Int.castRingHom R)
  let RQ := Localization M₀
  have hRQ_nontriv : Nontrivial RQ := by
    refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
    obtain ⟨z, hz, hz0⟩ := (IsLocalization.subsingleton_iff (M := M₀) (S := RQ)).mp hsub
    exact mem_nonZeroDivisors_iff_ne_zero.mp hz (Int.cast_eq_zero.mp hz0)
  have hunit : ∀ z : ℤ⁰, IsUnit (Int.castRingHom RQ z.1) := fun z ↦ by
    have hcomp : (algebraMap R RQ).comp (Int.castRingHom R) = Int.castRingHom RQ :=
      RingHom.ext_int _ _
    rw [← hcomp, RingHom.comp_apply]
    exact IsLocalization.map_units RQ (⟨Int.castRingHom R z.1, z.1, z.2, rfl⟩ : M₀)
  let φ : ℚ →+* RQ := IsLocalization.lift (M := ℤ⁰) hunit
  have hφ_comp : φ.comp (Int.castRingHom ℚ) = Int.castRingHom RQ := RingHom.ext_int _ _
  have hφ_epi : φ.IsEpimorphism :=
    RingHom.IsEpimorphism.of_comp (hφ_comp.symm ▸ isSolid_iff.mp (inferInstance : IsSolid RQ))
  exact (RingEquiv.ofBijective φ ⟨φ.injective, hφ_epi.surjective_of_field⟩).symm

/-- For every solid commutative ring `R` of characteristic zero, the torsion-free quotient
`R ⧸ intTorsionIdeal R` is ring-isomorphic to `IntInvPrimes J` for some `J : Set Nat.Primes`. -/
theorem exists_quotientIntTorsion_equiv {R : Type u} [CommRing R] [IsSolid R]
    (hchar : ringChar R = 0) :
    ∃ J : Set Nat.Primes, Nonempty ((R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J) := by
  let M₀ : Submonoid R := (nonZeroDivisors ℤ).map (Int.castRingHom R)
  let RQ := Localization M₀
  let eRQ : RQ ≃+* ℚ := localizationNonZeroIntEquivRat hchar
  let qHom : R →+* ℚ := eRQ.toRingHom.comp (algebraMap R RQ)
  have hker : RingHom.ker qHom = intTorsionIdeal R := by
    ext x
    rw [RingHom.mem_ker, intTorsionIdeal_def, RingHom.mem_ker]
    change eRQ (algebraMap R RQ x) = 0 ↔ algebraMap R RQ x = 0
    rw [← eRQ.map_zero, eRQ.injective.eq_iff]
  let emb : R ⧸ intTorsionIdeal R →+* ℚ :=
    Ideal.Quotient.lift (intTorsionIdeal R) qHom fun _ hx ↦ RingHom.mem_ker.mp (hker.symm ▸ hx)
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ RingHom.mem_ker.mpr hq)
  let eRange : (R ⧸ intTorsionIdeal R) ≃+* emb.range :=
    RingEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b hab ↦ hemb_inj (congrArg Subtype.val hab), emb.rangeRestrict_surjective⟩
  exact ⟨_, ⟨eRange.trans (subringRatEquivIntInvPrimes emb.range)⟩⟩

/-- For every solid commutative ring `R` of characteristic zero, there exists a unique prime set
`J : Set Nat.Primes` such that `(R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J`. -/
theorem existsUnique_quotientIntTorsion_equiv {R : Type u} [CommRing R] [IsSolid R]
    (hchar : ringChar R = 0) :
    ∃! J : Set Nat.Primes, Nonempty ((R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J) := by
  obtain ⟨J, ⟨e⟩⟩ := exists_quotientIntTorsion_equiv hchar
  exact ⟨J, ⟨e⟩, fun _ ⟨e'⟩ ↦ IntInvPrimes.nonempty_ringEquiv_iff.mp ⟨e'.symm.trans e⟩⟩

/-- Every `ℤ`-torsion-free solid ring of characteristic zero is isomorphic to `Ring.IntInvPrimes J`
for some set of primes `J`. -/
theorem exists_ringEquiv_intInvPrimes_of_noZeroSMulDivisors {R : Type u} [CommRing R] [IsSolid R]
    (hchar : ringChar R = 0) [NoZeroSMulDivisors ℤ R] :
    ∃ J : Set Nat.Primes, Nonempty (R ≃+* IntInvPrimes J) := by
  obtain ⟨J, ⟨ψ⟩⟩ := exists_quotientIntTorsion_equiv hchar
  have hbot : intTorsionIdeal R = ⊥ := by
    ext x
    rw [mem_intTorsionIdeal_iff, Ideal.mem_bot]
    refine ⟨fun ⟨n, hn, hnx⟩ ↦ ?_, fun hx ↦ ⟨1, one_ne_zero, by simp [hx]⟩⟩
    have hsmul : (n : ℤ) • x = 0 := by rwa [zsmul_eq_mul, Int.cast_natCast]
    exact (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr hn)
  exact ⟨J, ⟨(RingEquiv.quotientBot R).symm.trans ((Ideal.quotEquivOfEq hbot).symm.trans ψ)⟩⟩

/-! ### Annihilation of torsion by `primeSubmonoid J` and primary idempotent splitting -/

/-- In a solid commutative ring `R` with `(R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J`, every
element `x ∈ intTorsionIdeal R` is annihilated by some `s ∈ primeSubmonoid J`. -/
theorem exists_mem_primeSubmonoid_mul_eq_zero {R : Type u} [CommRing R] [IsSolid R]
    {J : Set Nat.Primes} (ψ : (R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J)
    {x : R} (hx : x ∈ intTorsionIdeal R) :
    ∃ s ∈ primeSubmonoid J, (s : R) * x = 0 := by
  let MJ : Submonoid R := (primeSubmonoid J).map (Int.castRingHom R)
  let RJ := Localization MJ
  have hunitJ : ∀ s : primeSubmonoid J, IsUnit (Int.castRingHom RJ s.1) := fun s ↦ by
    have hcomp : (algebraMap R RJ).comp (Int.castRingHom R) = Int.castRingHom RJ :=
      RingHom.ext_int _ _
    rw [← hcomp, RingHom.comp_apply]
    exact IsLocalization.map_units RJ (⟨Int.castRingHom R s.1, s.1, s.2, rfl⟩ : MJ)
  let ιJ : IntInvPrimes J →+* RJ := IsLocalization.lift (M := primeSubmonoid J) hunitJ
  let g₁ : R →+* RJ := ιJ.comp (ψ.toRingHom.comp (Ideal.Quotient.mk (intTorsionIdeal R)))
  let g₂ : R →+* RJ := algebraMap R RJ
  have hg₁x : g₁ x = 0 := by
    simp only [g₁, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let B : R →+ R →+ RJ :=
    { toFun r₁ := { toFun r₂ := g₁ r₁ * g₂ r₂
                    map_zero' := by rw [map_zero, mul_zero]
                    map_add' _ _ := by rw [map_add, mul_add] }
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp [add_mul] }
  have hB (z : ℤ) (r₁ r₂ : R) : B (z • r₁) r₂ = B r₁ (z • r₂) := by
    dsimp [B]; simp only [zsmul_eq_mul, map_mul, map_intCast]; ring
  have hμ := congrArg (TensorProduct.liftAddHom B hB) (one_tmul_eq x)
  simp only [TensorProduct.liftAddHom_tmul, B, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one,
    one_mul, hg₁x, zero_mul] at hμ
  obtain ⟨⟨_, s, hsJ, rfl⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff MJ RJ x).mp hμ
  exact ⟨s, hsJ, hsx⟩

/-- In a solid commutative ring `R` with `(R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J`, every
prime `p` with nontrivial `p`-primary torsion belongs to `J`. -/
theorem pPrimaryTorsion_subset_J {R : Type u} [CommRing R] [IsSolid R]
    {J : Set Nat.Primes} (ψ : (R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J) :
    {p : Nat.Primes | pPrimaryTorsion R p ≠ ⊥} ⊆ J := by
  intro p hp
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨m, hm⟩ := mem_pPrimaryTorsion_iff.mp hx_mem
  obtain ⟨s, hsJ, hsx⟩ :=
    exists_mem_primeSubmonoid_mul_eq_zero ψ (pPrimaryTorsion_le_intTorsionIdeal R p hx_mem)
  obtain ⟨_, hsdiv⟩ := mem_primeSubmonoid_iff.mp hsJ
  by_contra hpJ
  have hndvd : ¬ ((p : ℕ) ∣ s.natAbs) := fun hd ↦ hpJ (hsdiv p hd)
  have hcop_nat : Nat.Coprime ((p : ℕ) ^ m) s.natAbs :=
    (p.prop.coprime_iff_not_dvd.mpr hndvd).pow_left m
  have hcop : IsCoprime (((p : ℕ) ^ m : ℕ) : ℤ) s :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
  obtain ⟨a, b, hab⟩ := hcop
  have habR : (a : R) * (((p : ℕ) ^ m : ℕ) : R) + (b : R) * (s : R) = 1 := by
    simpa using congrArg (Int.castRingHom R) hab
  apply hx0
  calc x = 1 * x := (one_mul x).symm
    _ = (a : R) * ((((p : ℕ) ^ m : ℕ) : R) * x) + (b : R) * ((s : R) * x) := by
        rw [← habR]; ring
    _ = 0 := by rw [hm, hsx, mul_zero, mul_zero, add_zero]

private theorem mul_one_sub_pow_eq_zero {R : Type u} [CommRing R] {x y : R}
    (h : x * (1 - y) = 0) : ∀ m : ℕ, x * (1 - y ^ m) = 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : x * (1 - y ^ (m + 1)) = x * (1 - y ^ m) + y ^ m * (x * (1 - y)) := by ring
    rw [hsplit, ih, h, mul_zero, add_zero]

private theorem idempotent_pow {R : Type u} [CommRing R] {e : R} (he : e * e = e) :
    ∀ {d : ℕ}, d ≠ 0 → e ^ d = e := by
  intro d hd
  induction d with
  | zero => exact absurd rfl hd
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d => rw [pow_succ, ih (Nat.succ_ne_zero d), he]

private theorem exists_idempotent_at_prime {R : Type u} [CommRing R] [IsSolid R]
    {J : Set Nat.Primes} (ψ : (R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J)
    {p : Nat.Primes} (hp : p ∈ J) :
    ∃ (f : R) (k : ℕ), 1 ≤ k ∧ f * f = f ∧ pPrimaryTorsion R p = Ideal.span {f} ∧
      (((p : ℕ) ^ k : ℕ) : R) * f = 0 ∧ ∃ d : R, 1 - f = ((p : ℕ) : R) * d := by
  have hu_inv : IsUnit ((p : ℕ) : R ⧸ intTorsionIdeal R) := by
    simpa only [map_natCast] using (IntInvPrimes.isUnit_prime_iff.mpr hp).map ψ.symm.toRingHom
  obtain ⟨uQ, huQ⟩ := hu_inv
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((uQ⁻¹ : (R ⧸ intTorsionIdeal R)ˣ) :
    R ⧸ intTorsionIdeal R)
  let t : R := 1 - ((p : ℕ) : R) * a
  have ht_mem : t ∈ intTorsionIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [t, map_sub, map_one, map_mul, map_natCast, ha, ← huQ, Units.mul_inv, sub_self]
  obtain ⟨s, hsJ, hst⟩ := exists_mem_primeSubmonoid_mul_eq_zero ψ ht_mem
  obtain ⟨hs0, -⟩ := mem_primeSubmonoid_iff.mp hsJ
  let N : ℕ := s.natAbs
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr hs0.ne'
  have hNt : (N : R) * t = 0 := by
    have hsN : (N : ℤ) = s := Int.natAbs_of_nonneg hs0.le
    simpa [← hsN] using hst
  let v : ℕ := N.factorization (p : ℕ)
  let u : ℕ := ordCompl[(p : ℕ)] N
  have hv_mul : (p : ℕ) ^ v * u = N := Nat.ordProj_mul_ordCompl_eq_self N (p : ℕ)
  let k : ℕ := v + 1
  have hk_mul : (((p : ℕ) ^ k : ℕ) : R) * (u : R) * t = 0 := by
    have h1 : (p : ℕ) ^ k * u = (p : ℕ) * N := by
      calc (p : ℕ) ^ (v + 1) * u = (p : ℕ) * ((p : ℕ) ^ v * u) := by ring
        _ = (p : ℕ) * N := by rw [hv_mul]
    calc (((p : ℕ) ^ k : ℕ) : R) * (u : R) * t
        = (((p : ℕ) ^ k * u : ℕ) : R) * t := by push_cast; ring
      _ = ((p : ℕ) : R) * ((N : R) * t) := by rw [h1]; push_cast; ring
      _ = 0 := by rw [hNt, mul_zero]
  have hcop : IsCoprime (((p : ℕ) ^ k : ℕ) : ℤ) (u : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using (Nat.coprime_ordCompl p.prop hN0).pow_left k)
  obtain ⟨α, β, hαβ⟩ := hcop
  have hαβR : (α : R) * (((p : ℕ) ^ k : ℕ) : R) + (β : R) * (u : R) = 1 := by
    simpa using congrArg (Int.castRingHom R) hαβ
  let c : R := a + (α : R) * (((p : ℕ) ^ v : ℕ) : R) * t
  have h1pc : 1 - ((p : ℕ) : R) * c = (β : R) * (u : R) * t := by
    have hpk : (((p : ℕ) ^ k : ℕ) : R) = ((p : ℕ) : R) * (((p : ℕ) ^ v : ℕ) : R) := by
      change (((p : ℕ) ^ (v + 1) : ℕ) : R) = _; push_cast; ring
    calc 1 - ((p : ℕ) : R) * c
        = t - (α : R) * (((p : ℕ) ^ k : ℕ) : R) * t := by rw [hpk]; dsimp [c, t]; ring
      _ = (1 - (α : R) * (((p : ℕ) ^ k : ℕ) : R)) * t := by ring
      _ = (β : R) * (u : R) * t := by linear_combination -t * hαβR
  have hkill_1pc : (((p : ℕ) ^ k : ℕ) : R) * (1 - ((p : ℕ) : R) * c) = 0 := by
    rw [h1pc]
    calc (((p : ℕ) ^ k : ℕ) : R) * ((β : R) * (u : R) * t)
        = (β : R) * ((((p : ℕ) ^ k : ℕ) : R) * (u : R) * t) := by ring
      _ = 0 := by rw [hk_mul, mul_zero]
  let η : R := (((p : ℕ) : R) * c) ^ k
  let f : R := 1 - η
  have hkill_f : (((p : ℕ) ^ k : ℕ) : R) * f = 0 :=
    mul_one_sub_pow_eq_zero hkill_1pc k
  have hη_eq : η = (((p : ℕ) ^ k : ℕ) : R) * c ^ k := by
    dsimp [η]; rw [mul_pow, Nat.cast_pow]
  have hηf : η * f = 0 := by
    calc η * f = c ^ k * ((((p : ℕ) ^ k : ℕ) : R) * f) := by rw [hη_eq]; ring
      _ = 0 := by rw [hkill_f, mul_zero]
  have hff : f * f = f := by
    calc f * f = (1 - η) * f := rfl
      _ = f - η * f := by ring
      _ = f := by rw [hηf, sub_zero]
  have h1f_div : ∃ d : R, 1 - f = ((p : ℕ) : R) * d := by
    refine ⟨((p : ℕ) : R) ^ v * c ^ k, ?_⟩
    have h1f : 1 - f = η := by dsimp [f]; ring
    rw [h1f]
    change (((p : ℕ) : R) * c) ^ (v + 1) = ((p : ℕ) : R) * (((p : ℕ) : R) ^ v * c ^ (v + 1))
    rw [mul_pow, pow_succ' ((p : ℕ) : R) v, mul_assoc]
  refine ⟨f, k, Nat.succ_le_succ (Nat.zero_le v), hff, ?_, hkill_f, h1f_div⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨m, hm⟩ := mem_pPrimaryTorsion_iff.mp hx
    by_cases hm0 : m = 0
    · subst hm0; simp only [pow_zero, Nat.cast_one, one_mul] at hm; simp [hm]
    · obtain ⟨d₀, hd₀⟩ := h1f_div
      have h1f_idem : (1 - f) * (1 - f) = 1 - f := by
        calc (1 - f) * (1 - f) = 1 - 2 * f + f * f := by ring
          _ = 1 - f := by rw [hff]; ring
      have h1fx : (1 - f) * x = 0 := by
        calc (1 - f) * x = (1 - f) ^ m * x := by rw [idempotent_pow h1f_idem hm0]
          _ = (((p : ℕ) : R) * d₀) ^ m * x := by rw [hd₀]
          _ = d₀ ^ m * ((((p : ℕ) ^ m : ℕ) : R) * x) := by rw [mul_pow, Nat.cast_pow]; ring
          _ = 0 := by rw [hm, mul_zero]
      rw [Ideal.mem_span_singleton]
      refine ⟨x, ?_⟩
      calc x = f * x + (1 - f) * x := by ring
        _ = f * x := by rw [h1fx, add_zero]
  · rw [Ideal.span_singleton_le_iff_mem, mem_pPrimaryTorsion_iff]
    exact ⟨k, hkill_f⟩

private theorem orthogonal_of_pPrimaryTorsion {R : Type u} [CommRing R]
    {p q : Nat.Primes} (hpq : p ≠ q) {x y : R}
    (hx : x ∈ pPrimaryTorsion R p) (hy : y ∈ pPrimaryTorsion R q) :
    x * y = 0 := by
  obtain ⟨m₁, hm₁⟩ := mem_pPrimaryTorsion_iff.mp hx
  obtain ⟨m₂, hm₂⟩ := mem_pPrimaryTorsion_iff.mp hy
  have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  have hcop : IsCoprime (((p : ℕ) ^ m₁ : ℕ) : ℤ) (((q : ℕ) ^ m₂ : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using ((Nat.coprime_primes p.prop q.prop).mpr hne).pow m₁ m₂)
  obtain ⟨a, b, hab⟩ := hcop
  have habR : (a : R) * (((p : ℕ) ^ m₁ : ℕ) : R) + (b : R) * (((q : ℕ) ^ m₂ : ℕ) : R) = 1 := by
    simpa using congrArg (Int.castRingHom R) hab
  calc x * y = 1 * (x * y) := (one_mul _).symm
    _ = (a : R) * ((((p : ℕ) ^ m₁ : ℕ) : R) * x) * y +
          (b : R) * x * ((((q : ℕ) ^ m₂ : ℕ) : R) * y) := by rw [← habR]; ring
    _ = 0 := by rw [hm₁, hm₂, mul_zero, zero_mul, mul_zero, add_zero]

/-- Orthogonal idempotent product decomposition: if `e₀` and `(f i)_{i : ι}` (`[Fintype ι]`) are
pairwise orthogonal idempotents summing to `1`, then `R` is ring-isomorphic to
`(R ⧸ Ideal.span {1 - e₀}) × ∀ i, R ⧸ Ideal.span {1 - f i}`. -/
private noncomputable def ringEquivOfOrthogonalIdempotents {R : Type u} [CommRing R]
    {ι : Type} [Fintype ι] (e₀ : R) (f : ι → R)
    (he₀ : e₀ * e₀ = e₀) (hf : ∀ i, f i * f i = f i)
    (hef : ∀ i, e₀ * f i = 0) (hff : ∀ i j, i ≠ j → f i * f j = 0)
    (hsum : e₀ + ∑ i, f i = 1) :
    R ≃+* (R ⧸ Ideal.span {1 - e₀}) × (∀ i : ι, R ⧸ Ideal.span {1 - f i}) := by
  classical
  let diag : R →+* (R ⧸ Ideal.span {1 - e₀}) × (∀ i : ι, R ⧸ Ideal.span {1 - f i}) :=
    RingHom.prod (Ideal.Quotient.mk (Ideal.span {1 - e₀}))
      (RingHom.pi fun i ↦ Ideal.Quotient.mk (Ideal.span {1 - f i}))
  refine RingEquiv.ofBijective diag ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro r hr
    have hr₀ : r ∈ Ideal.span {1 - e₀} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hr)
    obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_singleton.mp hr₀
    have hre₀ : r * e₀ = 0 := by
      calc r * e₀ = (1 - e₀) * a₀ * e₀ := by rw [ha₀]
        _ = a₀ * (e₀ - e₀ * e₀) := by ring
        _ = 0 := by rw [he₀, sub_self, mul_zero]
    have hrfi : ∀ i, r * f i = 0 := fun i ↦ by
      have hri : r ∈ Ideal.span {1 - f i} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.snd hr) i)
      obtain ⟨ai, hai⟩ := Ideal.mem_span_singleton.mp hri
      calc r * f i = (1 - f i) * ai * f i := by rw [hai]
        _ = ai * (f i - f i * f i) := by ring
        _ = 0 := by rw [hf i, sub_self, mul_zero]
    calc r = r * 1 := (mul_one r).symm
      _ = r * (e₀ + ∑ i, f i) := by rw [hsum]
      _ = r * e₀ + ∑ i, r * f i := by rw [mul_add, Finset.mul_sum]
      _ = 0 := by simp [hre₀, hrfi]
  · rintro ⟨u₀, u⟩
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective u₀
    let rOf (i : ι) : R := Classical.choose (Ideal.Quotient.mk_surjective (u i))
    have hrOf (i : ι) : Ideal.Quotient.mk (Ideal.span {1 - f i}) (rOf i) = u i :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective (u i))
    refine ⟨r₀ * e₀ + ∑ i, rOf i * f i, Prod.ext ?_ (funext fun j ↦ ?_)⟩
    · change Ideal.Quotient.mk (Ideal.span {1 - e₀}) (r₀ * e₀ + ∑ i, rOf i * f i) =
        Ideal.Quotient.mk (Ideal.span {1 - e₀}) r₀
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have h1 : ∀ i, f i = (1 - e₀) * f i := fun i ↦ by
        calc f i = 1 * f i - e₀ * f i := by rw [hef i, sub_zero, one_mul]
          _ = (1 - e₀) * f i := by ring
      have hsub : r₀ * e₀ + (∑ i, rOf i * f i) - r₀ =
          (1 - e₀) * (-r₀ + ∑ i, rOf i * f i) := by
        have hsum_eq : ∑ i, rOf i * f i = (1 - e₀) * ∑ i, rOf i * f i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [h1 i]
          ring
        calc r₀ * e₀ + (∑ i, rOf i * f i) - r₀
            = (1 - e₀) * (-r₀) + (1 - e₀) * ∑ i, rOf i * f i := by rw [← hsum_eq]; ring
          _ = (1 - e₀) * (-r₀ + ∑ i, rOf i * f i) := by ring
      exact Ideal.mem_span_singleton.mpr ⟨_, hsub⟩
    · change Ideal.Quotient.mk (Ideal.span {1 - f j}) (r₀ * e₀ + ∑ i, rOf i * f i) = u j
      rw [← hrOf j, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have he0j : e₀ = (1 - f j) * e₀ := by
        calc e₀ = 1 * e₀ - e₀ * f j := by rw [hef j, sub_zero, one_mul]
          _ = (1 - f j) * e₀ := by ring
      have hfij : ∀ i, i ≠ j → f i = (1 - f j) * f i := fun i hij ↦ by
        calc f i = 1 * f i - f i * f j := by rw [hff i j hij, sub_zero, one_mul]
          _ = (1 - f j) * f i := by ring
      have hsplit_sum : ∑ i, rOf i * f i =
          rOf j * f j + (1 - f j) * ∑ i ∈ Finset.univ.erase j, rOf i * f i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        conv_lhs => rw [hfij i (Finset.ne_of_mem_erase hi)]
        ring
      have hsub : r₀ * e₀ + (∑ i, rOf i * f i) - rOf j =
          (1 - f j) * (r₀ * e₀ - rOf j + ∑ i ∈ Finset.univ.erase j, rOf i * f i) := by
        rw [hsplit_sum]
        conv_lhs => enter [1, 1, 2]; rw [he0j]
        ring
      exact Ideal.mem_span_singleton.mpr ⟨_, hsub⟩

private theorem sum_intTorsion_mem_span_finset {R : Type u} [CommRing R] [IsSolid R]
    {J : Set Nat.Primes} (ψ : (R ⧸ intTorsionIdeal R) ≃+* IntInvPrimes J)
    (f : ∀ p ∈ J, R) (hf_span : ∀ (p : Nat.Primes) (hp : p ∈ J),
      pPrimaryTorsion R p = Ideal.span {f p hp})
    {t : R} (ht : t ∈ intTorsionIdeal R) :
    ∃ F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆
        {p : Nat.Primes | pPrimaryTorsion R p ≠ ⊥}},
      t ∈ Ideal.span (Set.range fun p : F.1 ↦ f p.1 (pPrimaryTorsion_subset_J ψ (F.2 p.2))) := by
  classical
  obtain ⟨s, hsJ, hst⟩ := exists_mem_primeSubmonoid_mul_eq_zero ψ ht
  obtain ⟨hs0, -⟩ := mem_primeSubmonoid_iff.mp hsJ
  let N : ℕ := s.natAbs
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr hs0.ne'
  have hNt : (N : R) * t = 0 := by
    have hsN : (N : ℤ) = s := Int.natAbs_of_nonneg hs0.le
    simpa [← hsN] using hst
  suffices hgen : ∀ (M : ℕ) (x : R), M ≠ 0 → (M : R) * x = 0 →
      ∃ F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆
          {p : Nat.Primes | pPrimaryTorsion R p ≠ ⊥}},
        x ∈ Ideal.span (Set.range fun p : F.1 ↦ f p.1 (pPrimaryTorsion_subset_J ψ (F.2 p.2))) from
    hgen N t hN0 hNt
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro x hM0 hMx
    by_cases hM1 : M = 1
    · subst hM1
      simp only [Nat.cast_one, one_mul] at hMx
      exact ⟨⟨∅, by simp⟩, by simp [hMx]⟩
    · obtain ⟨p, hp, hdivM⟩ := Nat.exists_prime_and_dvd hM1
      let P : Nat.Primes := ⟨p, hp⟩
      let v : ℕ := M.factorization p
      let u : ℕ := ordCompl[p] M
      have hvu : p ^ v * u = M := Nat.ordProj_mul_ordCompl_eq_self M p
      have hv_pos : 0 < v := Nat.Prime.factorization_pos_of_dvd hp hM0 hdivM
      have hu0 : u ≠ 0 := right_ne_zero_of_mul (hvu.symm ▸ hM0)
      have hu_lt : u < M := by
        rw [← hvu]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu0) (one_lt_pow₀ hp.one_lt hv_pos.ne')
      have hcop : IsCoprime ((p ^ v : ℕ) : ℤ) (u : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr
          (by simpa using (Nat.coprime_ordCompl hp hM0).pow_left v)
      obtain ⟨a, b, hab⟩ := hcop
      have habR : (a : R) * ((p ^ v : ℕ) : R) + (b : R) * (u : R) = 1 := by
        simpa using congrArg (Int.castRingHom R) hab
      let t₁ : R := (b : R) * (u : R) * x
      let t₂ : R := (a : R) * ((p ^ v : ℕ) : R) * x
      have ht_sum : x = t₁ + t₂ := by
        calc x = 1 * x := (one_mul x).symm
          _ = ((a : R) * ((p ^ v : ℕ) : R) + (b : R) * (u : R)) * x := by rw [habR]
          _ = t₁ + t₂ := by dsimp [t₁, t₂]; ring
      have ht₁_mem : t₁ ∈ pPrimaryTorsion R P := by
        refine mem_pPrimaryTorsion_iff.mpr ⟨v, ?_⟩
        calc ((p ^ v : ℕ) : R) * ((b : R) * (u : R) * x)
            = (b : R) * (((p ^ v * u : ℕ) : R) * x) := by push_cast; ring
          _ = 0 := by rw [hvu, hMx, mul_zero]
      have hut₂ : (u : R) * t₂ = 0 := by
        calc (u : R) * ((a : R) * ((p ^ v : ℕ) : R) * x)
            = (a : R) * (((p ^ v * u : ℕ) : R) * x) := by push_cast; ring
          _ = 0 := by rw [hvu, hMx, mul_zero]
      obtain ⟨F₂, hF₂⟩ := ih u hu_lt t₂ hu0 hut₂
      by_cases hP_bot : pPrimaryTorsion R P = ⊥
      · have ht₁0 : t₁ = 0 := by rwa [hP_bot, Ideal.mem_bot] at ht₁_mem
        exact ⟨F₂, by rwa [ht_sum, ht₁0, zero_add]⟩
      · let F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆
            {q : Nat.Primes | pPrimaryTorsion R q ≠ ⊥}} :=
          ⟨insert P F₂.1, fun q hq ↦
            (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ hP_bot) (F₂.2 ·)⟩
        refine ⟨F, ?_⟩
        rw [ht_sum]
        refine Ideal.add_mem _ ?_ ?_
        · rw [hf_span P (pPrimaryTorsion_subset_J ψ hP_bot), Ideal.mem_span_singleton] at ht₁_mem
          rcases ht₁_mem with ⟨r, hr⟩
          rw [hr]
          exact Ideal.mul_mem_right r _
            (Ideal.subset_span ⟨⟨P, Finset.mem_insert_self P F₂.1⟩, rfl⟩)
        · refine Ideal.span_mono ?_ hF₂
          rintro _ ⟨q, rfl⟩
          exact ⟨⟨q.1, Finset.mem_insert_of_mem q.2⟩, rfl⟩

/-! ### Characteristic-zero unified theorem and four-way classification -/

/-- Every solid commutative ring `R` of characteristic zero is ring-isomorphic to
`Ring.SolidColimit J K e` for prime sets `K ⊆ J` and exponents `e : Nat.Primes → ℕ` satisfying
`0 < e p` for all `p ∈ K`. -/
theorem exists_ringEquiv_solidColimit_of_ringChar_eq_zero {R : Type u} [CommRing R] [IsSolid R]
    (hchar : ringChar R = 0) :
    ∃ (J K : Set Nat.Primes) (e : Nat.Primes → ℕ),
      K ⊆ J ∧ (∀ p ∈ K, 0 < e p) ∧ Nonempty (R ≃+* SolidColimit J K e) := by
  classical
  obtain ⟨J, ⟨ψ⟩⟩ := exists_quotientIntTorsion_equiv hchar
  let K : Set Nat.Primes := {p : Nat.Primes | pPrimaryTorsion R p ≠ ⊥}
  have hKJ : K ⊆ J := pPrimaryTorsion_subset_J ψ
  let fOf (p : Nat.Primes) (hp : p ∈ J) : R :=
    Classical.choose (exists_idempotent_at_prime ψ hp)
  have hfOf_spec (p : Nat.Primes) (hp : p ∈ J) :=
    Classical.choose_spec (exists_idempotent_at_prime ψ hp)
  have hf_idem (p : Nat.Primes) (hp : p ∈ J) : fOf p hp * fOf p hp = fOf p hp :=
    (hfOf_spec p hp).choose_spec.2.1
  have hf_span (p : Nat.Primes) (hp : p ∈ J) :
      pPrimaryTorsion R p = Ideal.span {fOf p hp} :=
    (hfOf_spec p hp).choose_spec.2.2.1
  have hf_div (p : Nat.Primes) (hp : p ∈ J) :
      ∃ d : R, 1 - fOf p hp = ((p : ℕ) : R) * d :=
    (hfOf_spec p hp).choose_spec.2.2.2.2
  have hf_mem (p : Nat.Primes) (hp : p ∈ J) : fOf p hp ∈ pPrimaryTorsion R p := by
    rw [hf_span p hp]; exact Ideal.subset_span rfl
  have hf_orth : ∀ {p q : Nat.Primes} (hp : p ∈ J) (hq : q ∈ J), p ≠ q →
      fOf p hp * fOf q hq = 0 := fun hp hq hpq ↦
    orthogonal_of_pPrimaryTorsion hpq (hf_mem _ hp) (hf_mem _ hq)
  have hRp_primePow : ∀ (p : Nat.Primes) (hpK : p ∈ K),
      ∃ ep : ℕ, 0 < ep ∧ ringChar (R ⧸ Ideal.span {1 - fOf p (hKJ hpK)}) = (p : ℕ) ^ ep := by
    intro p hpK
    let fp := fOf p (hKJ hpK)
    let Rp := R ⧸ Ideal.span {1 - fp}
    let k := (hfOf_spec p (hKJ hpK)).choose
    have hkill : (((p : ℕ) ^ k : ℕ) : R) * fp = 0 :=
      (hfOf_spec p (hKJ hpK)).choose_spec.2.2.2.1
    have hRp_nontriv : Nontrivial Rp := by
      refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ hpK ?_
      have h1 : (1 : R) ∈ Ideal.span {1 - fp} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim (1 : Rp) 0)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
      have hfp0 : fp = 0 := by
        have hmul : 1 * fp = (1 - fp) * r * fp := congrArg (· * fp) hr
        calc fp = 1 * fp := (one_mul fp).symm
          _ = (1 - fp) * r * fp := hmul
          _ = r * (fp - fp * fp) := by ring
          _ = 0 := by rw [hf_idem p (hKJ hpK), sub_self, mul_zero]
      rw [hf_span p (hKJ hpK)]
      change Ideal.span {fp} = ⊥
      rw [hfp0, Ideal.span_singleton_zero]
    have hpk_Rp : (((p : ℕ) ^ k : ℕ) : Rp) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {1 - fp})),
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(((p : ℕ) ^ k : ℕ) : R), by linear_combination hkill⟩
    have hdvd : ringChar Rp ∣ (p : ℕ) ^ k := ringChar.dvd hpk_Rp
    obtain ⟨ep, -, hep_eq⟩ := (Nat.dvd_prime_pow p.prop).mp hdvd
    have hep_pos : 0 < ep := by
      refine Nat.pos_of_ne_zero fun hep0 ↦ ?_
      rw [hep0, pow_zero] at hep_eq
      have h10 : (1 : Rp) = 0 := by
        simpa only [hep_eq, Nat.cast_one] using (ringChar.Nat.cast_ringChar (R := Rp))
      exact one_ne_zero h10
    exact ⟨ep, hep_pos, hep_eq⟩
  let e : Nat.Primes → ℕ := fun p ↦
    if hpK : p ∈ K then Classical.choose (hRp_primePow p hpK) else 0
  have he_pos : ∀ p ∈ K, 0 < e p := fun p hpK ↦ by
    simp only [e, hpK, ↓reduceDIte]
    exact (Classical.choose_spec (hRp_primePow p hpK)).1
  have he_char : ∀ (p : Nat.Primes) (hpK : p ∈ K),
      ringChar (R ⧸ Ideal.span {1 - fOf p (hKJ hpK)}) = (p : ℕ) ^ e p := fun p hpK ↦ by
    simp only [e, hpK, ↓reduceDIte]
    exact (Classical.choose_spec (hRp_primePow p hpK)).2
  let fF (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (p : F.1) : R :=
    fOf p.1 (hKJ (F.2 p.2))
  let e₀ (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) : R :=
    1 - ∑ p : F.1, fF F p
  have hfF_idem (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (p : F.1) :
      fF F p * fF F p = fF F p := hf_idem p.1 (hKJ (F.2 p.2))
  have hfF_orth (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (p q : F.1)
      (hpq : p ≠ q) : fF F p * fF F q = 0 :=
    hf_orth (hKJ (F.2 p.2)) (hKJ (F.2 q.2)) fun h ↦ hpq (Subtype.ext h)
  have he₀_idem (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
      e₀ F * e₀ F = e₀ F := by
    have hsum_idem : (∑ p : F.1, fF F p) * (∑ p : F.1, fF F p) = ∑ p : F.1, fF F p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single p]
      · exact hfF_idem F p
      · intro q _ hqp; exact hfF_orth F p q hqp.symm
      · intro hp_abs; exact absurd (Finset.mem_univ p) hp_abs
    calc e₀ F * e₀ F
        = 1 - 2 * (∑ p : F.1, fF F p) + (∑ p : F.1, fF F p) * (∑ p : F.1, fF F p) := by
          dsimp [e₀]; ring
      _ = e₀ F := by rw [hsum_idem]; dsimp [e₀]; ring
  have he₀_orth (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (p : F.1) :
      e₀ F * fF F p = 0 := by
    have hsf : (∑ q : F.1, fF F q) * fF F p = fF F p := by
      rw [Finset.sum_mul, Finset.sum_eq_single p]
      · exact hfF_idem F p
      · intro q _ hqp; exact hfF_orth F q p hqp
      · intro hp_abs; exact absurd (Finset.mem_univ p) hp_abs
    calc e₀ F * fF F p = fF F p - (∑ q : F.1, fF F q) * fF F p := by dsimp [e₀]; ring
      _ = 0 := by rw [hsf, sub_self]
  have he₀_sum (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
      e₀ F + ∑ p : F.1, fF F p = 1 := sub_add_cancel 1 _
  have hunit_Re₀ (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K})
      (m : primeSubmonoid ((J \ K) ∪ (F.1 : Set Nat.Primes))) :
      IsUnit (Int.castRingHom (R ⧸ Ideal.span {1 - e₀ F}) m.1) := by
    have hprime_unit : ∀ p ∈ (J \ K) ∪ (F.1 : Set Nat.Primes),
        IsUnit ((p : ℕ) : R ⧸ Ideal.span {1 - e₀ F}) := by
      rintro p (⟨hpJ, hpnotK⟩ | hpF)
      · have hbot : pPrimaryTorsion R p = ⊥ := not_ne_iff.mp hpnotK
        have hf0 : fOf p hpJ = 0 :=
          Ideal.span_singleton_eq_bot.mp ((hf_span p hpJ).symm.trans hbot)
        obtain ⟨d, hd⟩ := hf_div p hpJ
        rw [hf0, sub_zero] at hd
        exact (isUnit_iff_exists_inv.mpr ⟨d, hd.symm⟩).map (Ideal.Quotient.mk _)
      · obtain ⟨d, hd⟩ := hf_div p (hKJ (F.2 hpF))
        refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ d, ?_⟩
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {1 - e₀ F})), ← map_mul, ← hd,
          eq_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        have hsub1 : (1 : R) - (1 - fF F ⟨p, hpF⟩) = fF F ⟨p, hpF⟩ := sub_sub_cancel 1 _
        rw [hsub1, Ideal.mem_span_singleton]
        refine ⟨fF F ⟨p, hpF⟩, ?_⟩
        have h1e₀ : 1 - e₀ F = ∑ q : F.1, fF F q := sub_sub_cancel 1 _
        rw [h1e₀, Finset.sum_mul, Finset.sum_eq_single ⟨p, hpF⟩]
        · exact (hfF_idem F ⟨p, hpF⟩).symm
        · intro q _ hqp; exact hfF_orth F q ⟨p, hpF⟩ hqp
        · intro habs; exact absurd (Finset.mem_univ _) habs
    obtain ⟨m, hm2⟩ := m
    dsimp only
    rw [primeSubmonoid_def] at hm2
    refine Submonoid.closure_induction ?_ (by rw [map_one]; exact isUnit_one) ?_ hm2
    · rintro _ ⟨p, hpU, rfl⟩
      change IsUnit (((p : ℕ) : ℤ) : R ⧸ Ideal.span {1 - e₀ F})
      rw [Int.cast_natCast]
      exact hprime_unit p hpU
    · intro a b _ _ ha hb
      rw [map_mul]
      exact ha.mul hb
  let αF (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
      IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)) →+* (R ⧸ Ideal.span {1 - e₀ F}) :=
    IsLocalization.lift (hunit_Re₀ F)
  let βF (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (p : F.1) :
      ZMod ((p.1 : ℕ) ^ e p.1) ≃+* (R ⧸ Ideal.span {1 - fF F p}) :=
    (ZMod.ringEquivCongr (he_char p.1 (F.2 p.2)).symm).trans
      (ringEquivZModOfRingCharNeZero (by
        rw [he_char p.1 (F.2 p.2)]
        exact pow_ne_zero _ p.1.prop.ne_zero)).symm
  let decomp (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
      R ≃+* (R ⧸ Ideal.span {1 - e₀ F}) × (∀ p : F.1, R ⧸ Ideal.span {1 - fF F p}) :=
    ringEquivOfOrthogonalIdempotents (e₀ F) (fF F) (he₀_idem F) (hfF_idem F) (he₀_orth F)
      (hfF_orth F) (he₀_sum F)
  let stageHom (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
      SolidStage J K e F →+* R :=
    (decomp F).symm.toRingHom.comp
      (RingHom.prod ((αF F).comp (SolidStage.fst J K e F))
        (RingHom.pi fun p : F.1 ↦ (βF F p).toRingHom.comp (SolidStage.snd J K e F p)))
  have hstage_inj : ∀ F, Function.Injective (stageHom F) := by
    intro F
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : ((RingHom.prod ((αF F).comp (SolidStage.fst J K e F))
        (RingHom.pi fun p : F.1 ↦ (βF F p).toRingHom.comp (SolidStage.snd J K e F p))) z) = 0 :=
      (decomp F).symm.injective (hz.trans (map_zero _).symm)
    have hz1 : αF F (SolidStage.fst J K e F z) = 0 := congrArg Prod.fst hz'
    have hz2 := congrArg Prod.snd hz'
    refine SolidStage.ext ?_ fun p ↦ ?_
    · have h1e₀_le : Ideal.span {1 - e₀ F} ≤ intTorsionIdeal R := by
        intro x hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
        have h1 : 1 - e₀ F = ∑ q : F.1, fF F q := sub_sub_cancel 1 _
        rw [h1]
        exact Ideal.mul_mem_right c _ (Ideal.sum_mem _ fun q _ ↦
          pPrimaryTorsion_le_intTorsionIdeal R q.1 (hf_mem q.1 (hKJ (F.2 q.2))))
      let toQuotT : (R ⧸ Ideal.span {1 - e₀ F}) →+* IntInvPrimes J :=
        ψ.toRingHom.comp (Ideal.Quotient.factor h1e₀_le)
      have hcomp_eq : toQuotT.comp (αF F) =
          intInvPrimesMapOfSubset (Set.union_subset Set.sdiff_subset (F.2.trans hKJ)) :=
        ringHom_ext _ _
      have hmap0 : intInvPrimesMapOfSubset (Set.union_subset Set.sdiff_subset (F.2.trans hKJ))
          (SolidStage.fst J K e F z) = 0 := by
        rw [← hcomp_eq, RingHom.comp_apply]
        exact (congrArg toQuotT hz1).trans (map_zero toQuotT)
      rw [map_zero]
      exact intInvPrimesMapOfSubset_injective _ (hmap0.trans (map_zero _).symm)
    · have hp0 : βF F p (SolidStage.snd J K e F p z) = 0 := congrFun hz2 p
      rw [map_zero]
      exact (βF F p).injective (hp0.trans (map_zero _).symm)
  let Φ : SolidColimit J K e →+* R := SolidColimit.liftOfStage stageHom
  have hΦ_inj : Function.Injective Φ := SolidColimit.liftOfStage_injective stageHom hstage_inj
  have hΦ_surj : Function.Surjective Φ := by
    intro r
    obtain ⟨z₁, hz₁⟩ := SolidColimit.toIntInvPrimes_surjective hKJ e
      (ψ (Ideal.Quotient.mk (intTorsionIdeal R) r))
    have hcomm : (ψ.toRingHom.comp (Ideal.Quotient.mk (intTorsionIdeal R))).comp Φ =
        SolidColimit.toIntInvPrimes hKJ e := ringHom_ext _ _
    have hrz₁ : r - Φ z₁ ∈ intTorsionIdeal R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply ψ.injective
      rw [map_zero, map_sub, map_sub]
      have h1 : ψ (Ideal.Quotient.mk (intTorsionIdeal R) (Φ z₁)) =
          SolidColimit.toIntInvPrimes hKJ e z₁ := RingHom.congr_fun hcomm z₁
      rw [h1, hz₁, sub_self]
    obtain ⟨F, ht_span⟩ := sum_intTorsion_mem_span_finset ψ fOf hf_span hrz₁
    have ht_e₀ : (r - Φ z₁) * e₀ F = 0 := by
      refine Submodule.span_induction ?_ (zero_mul _)
        (fun x y _ _ hx hy ↦ by rw [add_mul, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [smul_eq_mul, mul_assoc, hx, mul_zero]) ht_span
      rintro _ ⟨p, rfl⟩
      change fF F p * e₀ F = 0
      rw [mul_comm, he₀_orth F p]
    have hmem_1e₀ : r - Φ z₁ ∈ Ideal.span {1 - e₀ F} :=
      Ideal.mem_span_singleton.mpr ⟨r - Φ z₁, by linear_combination ht_e₀⟩
    let y : ∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1) := fun p ↦
      (βF F p).symm (Ideal.Quotient.mk (Ideal.span {1 - fF F p}) (r - Φ z₁))
    let z₂ : SolidColimit J K e := SolidColimit.of J K e F (SolidStage.mk 0 y)
    have hΦz₂ : Φ z₂ = r - Φ z₁ := by
      rw [show Φ z₂ = stageHom F (SolidStage.mk 0 y) from SolidColimit.liftOfStage_of stageHom F _]
      apply (decomp F).injective
      change decomp F ((decomp F).symm
        ((RingHom.prod ((αF F).comp (SolidStage.fst J K e F))
          (RingHom.pi fun p : F.1 ↦ (βF F p).toRingHom.comp (SolidStage.snd J K e F p)))
          (SolidStage.mk 0 y))) = decomp F (r - Φ z₁)
      rw [RingEquiv.apply_symm_apply]
      refine Prod.ext ?_ (funext fun p ↦ ?_)
      · simp only [RingHom.prod_apply, RingHom.comp_apply, SolidStage.fst_mk, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem_1e₀).symm
      · simp only [RingHom.prod_apply, RingHom.pi_apply, RingHom.comp_apply, SolidStage.snd_mk,
          RingEquiv.toRingHom_eq_coe, y]
        exact (βF F p).apply_symm_apply _
    exact ⟨z₁ + z₂, by rw [map_add, hΦz₂, add_sub_cancel]⟩
  exact ⟨J, K, e, hKJ, he_pos, ⟨(RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm⟩⟩

/-- **Unified classification of solid commutative rings**: every solid commutative ring `R` either
has nonzero characteristic `n = ringChar R ≥ 1` with `R ≃+* ZMod n`, or has characteristic zero
with `R ≃+* SolidColimit J K e` (`K ⊆ J`, `∀ p ∈ K, 0 < e p`). -/
theorem classification_unified (R : Type u) [CommRing R] [IsSolid R] :
    (ringChar R ≠ 0 ∧ 1 ≤ ringChar R ∧ Nonempty (R ≃+* ZMod (ringChar R))) ∨
      (ringChar R = 0 ∧ ∃ (J K : Set Nat.Primes) (e : Nat.Primes → ℕ),
        K ⊆ J ∧ (∀ p ∈ K, 0 < e p) ∧ Nonempty (R ≃+* SolidColimit J K e)) := by
  by_cases hchar : ringChar R = 0
  · exact Or.inr ⟨hchar, exists_ringEquiv_solidColimit_of_ringChar_eq_zero hchar⟩
  · exact Or.inl ⟨hchar, Nat.one_le_iff_ne_zero.mpr hchar,
      ⟨ringEquivZModOfRingCharNeZero hchar⟩⟩

/-- **Bousfield–Kan / Benabent Guerrero Classification of Solid Commutative Rings**: every solid
commutative ring `R` belongs to one of the four canonical classes:
1. `ZMod n` for some `1 ≤ n`;
2. `IntInvPrimes J` for some `J : Set Nat.Primes`;
3. `IntInvPrimes J × ZMod n` for some `J : Set Nat.Primes` and `2 ≤ n` whose prime divisors lie
   in `J`;
4. `SolidTowerColimit J q hq e` for some `J : Set Nat.Primes`, injective sequence
   `q : ℕ → Nat.Primes` with `Set.range q ⊆ J`, and `e : ℕ → ℕ` with `∀ i, 0 < e i`. -/
theorem classification (R : Type u) [CommRing R] [IsSolid R] :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (R ≃+* ZMod n)) ∨
      (∃ J : Set Nat.Primes, Nonempty (R ≃+* IntInvPrimes J)) ∨
      (∃ (J : Set Nat.Primes) (n : ℕ), 2 ≤ n ∧
        (∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J) ∧
        Nonempty (R ≃+* (IntInvPrimes J × ZMod n))) ∨
      (∃ (J : Set Nat.Primes) (q : ℕ → Nat.Primes) (hq : Function.Injective q) (e : ℕ → ℕ),
        Set.range q ⊆ J ∧ (∀ i, 0 < e i) ∧ Nonempty (R ≃+* SolidTowerColimit J q hq e)) := by
  classical
  rcases classification_unified R with ⟨_, h1, ⟨eR⟩⟩ | ⟨_, J, K, e, hKJ, he_pos, ⟨eR⟩⟩
  · exact Or.inl ⟨ringChar R, h1, ⟨eR⟩⟩
  · by_cases hK_emp : K = ∅
    · subst hK_emp
      exact Or.inr (Or.inl ⟨J, ⟨eR.trans (solidColimitEmptyEquiv J e)⟩⟩)
    · by_cases hK_fin : K.Finite
      · let F₀ : Finset Nat.Primes := hK_fin.toFinset
        have hF₀_coe : (F₀ : Set Nat.Primes) = K := hK_fin.coe_toFinset
        have hF₀_sub : (F₀ : Set Nat.Primes) ⊆ J := hF₀_coe.symm ▸ hKJ
        let n : ℕ := ∏ p : F₀, (p.1 : ℕ) ^ e p.1
        obtain ⟨p₀, hp₀K⟩ := Set.nonempty_iff_ne_empty.mpr hK_emp
        have hp₀F : p₀ ∈ F₀ := hK_fin.mem_toFinset.mpr hp₀K
        have hn_ge2 : 2 ≤ n := by
          have hdvd : (p₀ : ℕ) ^ e p₀ ∣ n :=
            Finset.dvd_prod_of_mem (fun q : F₀ ↦ (q.1 : ℕ) ^ e q.1) (Finset.mem_univ ⟨p₀, hp₀F⟩)
          have hpos : 0 < n := Finset.prod_pos fun q _ ↦ pow_pos q.1.prop.pos _
          have h2le : 2 ≤ (p₀ : ℕ) ^ e p₀ :=
            le_trans p₀.prop.two_le (Nat.le_self_pow (he_pos p₀ hp₀K).ne' (p₀ : ℕ))
          exact le_trans h2le (Nat.le_of_dvd hpos hdvd)
        have hn_div : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J := fun p hp ↦ by
          obtain ⟨q, -, hqp⟩ := Prime.exists_mem_finset_dvd p.prop.prime hp
          have heq : p = q.1 := Subtype.ext
            ((Nat.prime_dvd_prime_iff_eq p.prop q.1.prop).mp (p.prop.dvd_of_dvd_pow hqp))
          exact hF₀_sub (heq ▸ q.2)
        have eColim : SolidColimit J K e ≃+* IntInvPrimes J × ZMod n :=
          (hF₀_coe ▸ solidColimitFinsetEquiv J F₀ hF₀_sub e)
        exact Or.inr (Or.inr (Or.inl ⟨J, n, hn_ge2, hn_div, ⟨eR.trans eColim⟩⟩))
      · have hK_inf : K.Infinite := hK_fin
        let S : Set ℕ := Subtype.val '' K
        have hS_inf : S.Infinite := hK_inf.image Subtype.val_injective.injOn
        have hnth_mem : ∀ i : ℕ, Nat.nth (· ∈ S) i ∈ S := Nat.nth_mem_of_infinite hS_inf
        let q : ℕ → Nat.Primes := fun i ↦
          ⟨Nat.nth (· ∈ S) i, by
            rcases hnth_mem i with ⟨p, -, hp_eq⟩
            exact hp_eq ▸ p.prop⟩
        have hq_inj : Function.Injective q := fun i j hij ↦
          (Nat.nth_strictMono hS_inf).injective (congrArg Subtype.val hij)
        have hrange_nth : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hS_inf
        have hq_range : Set.range q = K := by
          ext p
          refine ⟨?_, fun hpK ↦ ?_⟩
          · rintro ⟨i, rfl⟩
            rcases hnth_mem i with ⟨r, hrK, hr_eq⟩
            have hrq : r = q i := Subtype.ext hr_eq
            exact hrq ▸ hrK
          · have hpS : (p : ℕ) ∈ Set.range (Nat.nth (· ∈ S)) := by
              rw [hrange_nth]; exact ⟨p, hpK, rfl⟩
            rcases hpS with ⟨i, hi⟩
            exact ⟨i, Subtype.ext hi⟩
        let eSeq : ℕ → ℕ := fun i ↦ e (q i)
        have heSeq_pos : ∀ i, 0 < eSeq i := fun i ↦ he_pos (q i) (hq_range ▸ ⟨i, rfl⟩)
        let eTower : SolidColimit J K e ≃+* SolidTowerColimit J q hq_inj eSeq :=
          hq_range ▸ solidColimitEquivTower J q hq_inj e
        exact Or.inr (Or.inr (Or.inr
          ⟨J, q, hq_inj, eSeq, hq_range.symm ▸ hKJ, heSeq_pos, ⟨eR.trans eTower⟩⟩))

end IsSolid

end Ring

end PaperLib
