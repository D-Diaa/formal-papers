module

public import PaperLib.RingTheory.RingHom.Epimorphism
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Solid Commutative Rings and Prime-Inverted Subrings of $\mathbb{Q}$

A commutative ring $R$ is *solid* (in the sense of Bousfield and Kan, 1971) if its unique ring
homomorphism $\mathbb{Z} \to R$ is an epimorphism in the category of commutative rings, or
equivalently if there is at most one ring homomorphism $R \to A$ into any commutative ring $A$
(equivalently, if $1 \otimes x = x \otimes 1$ in $R \otimes_{\mathbb{Z}} R$ for all $x \in R$, or
multiplication $R \otimes_{\mathbb{Z}} R \to R$ is bijective).

This module defines `PaperLib.Ring.IsSolid`, develops its permanence properties (ring equivalences,
epimorphisms, quotients, localizations, annihilated-unit binary products, and directed colimits),
provides canonical positive and negative witnesses ($\mathbb{Z}$, $\mathbb{Q}$,
$\mathbb{Z}/n\mathbb{Z}$, $\mathbb{Z} \times \mathbb{Z}$, and $\mathbb{Z}[X]$), and constructs the
prime-inverted subrings $\mathbb{Z}[J^{-1}]$ (`PaperLib.Ring.IntInvPrimes J`), proving that every
subring of $\mathbb{Q}$ has this form and establishing Type (3) solid products
`IntInvPrimes J × ZMod n`.

## Main definitions

- `PaperLib.Ring.IsSolid`, `PaperLib.Ring.primeSubmonoid`, `PaperLib.Ring.IntInvPrimes`,
  `PaperLib.Ring.ratInvPrimesSubring`, `PaperLib.Ring.intInvPrimesEquivSubringRat`,
  `PaperLib.Ring.subringRatEquivIntInvPrimes`, `PaperLib.Ring.intInvPrimesMapOfSubset`,
  `PaperLib.Ring.intInvPrimesToZMod`: solid commutative rings and prime-inverted rings
  $\mathbb{Z}[J^{-1}]$.

## Main results

- `PaperLib.Ring.isSolid_iff_isEpi_int`, `PaperLib.Ring.isSolid_iff_forall_subsingleton_ringHom`,
  `PaperLib.Ring.isSolid_iff_forall_one_tmul_eq`, `PaperLib.Ring.isSolid_iff_bijective_lmul'`:
  characterizations of solid commutative rings.
- `PaperLib.Ring.IsSolid.of_ringEquiv`, `PaperLib.Ring.IsSolid.of_isEpimorphism`,
  `PaperLib.Ring.IsSolid.of_surjective`, `PaperLib.Ring.IsSolid.of_isLocalization`,
  `PaperLib.Ring.IsSolid.prod_of_isUnit_of_eq_zero`, `PaperLib.Ring.IsSolid.directLimit`,
  `PaperLib.Ring.not_isSolid_int_prod_int`, `PaperLib.Ring.not_isSolid_polynomial_int`: permanence
  properties and positive/negative witnesses.
- `PaperLib.Ring.eq_ratInvPrimesSubring`, `PaperLib.Ring.IsSolid.intInvPrimes_prod_zmod`:
  classification of subrings of $\mathbb{Q}$ and Type (3) solid products.

## References

- A. K. Bousfield and D. M. Kan, *The core of a ring*, J. Pure Appl. Algebra **2** (1972), 73–81,
  DOI `10.1016/0022-4049(72)90023-0`.
- J. Benabent Guerrero, *All solid rings*, arXiv:2502.02484 (2025).
-/

public section

open scoped TensorProduct nonZeroDivisors

universe u v w

namespace PaperLib

namespace Ring

/-! ### Definition and characterizations of solid commutative rings -/

/-- A commutative ring `R` is *solid* (Bousfield–Kan, 1971) if the canonical ring homomorphism
`Int.castRingHom R : ℤ →+* R` is an epimorphism of commutative rings. -/
class IsSolid (R : Type u) [CommRing R] : Prop where
  /-- The unique ring homomorphism `ℤ →+* R` is a ring epimorphism. -/
  isEpimorphism_intCast : (Int.castRingHom R).IsEpimorphism

/-- Definitional unfolding of `PaperLib.Ring.IsSolid`. -/
theorem isSolid_def (R : Type u) [CommRing R] :
    IsSolid R ↔ (Int.castRingHom R).IsEpimorphism :=
  ⟨fun h ↦ h.isEpimorphism_intCast, fun h ↦ ⟨h⟩⟩

/-- A commutative ring `R` is solid iff `Int.castRingHom R` is a ring epimorphism. -/
@[grind =]
theorem isSolid_iff {R : Type u} [CommRing R] :
    IsSolid R ↔ (Int.castRingHom R).IsEpimorphism :=
  isSolid_def R

/-- A commutative ring `R` is solid if and only if `Algebra.IsEpi ℤ R` holds. -/
theorem isSolid_iff_isEpi_int {R : Type u} [CommRing R] :
    IsSolid R ↔ Algebra.IsEpi ℤ R := by
  rw [isSolid_iff, ← RingHom.isEpimorphism_algebraMap]
  rfl

namespace IsSolid

/-- Every solid commutative ring is epimorphic as a `ℤ`-algebra. -/
theorem isEpi_int {R : Type u} [CommRing R] [IsSolid R] : Algebra.IsEpi ℤ R :=
  isSolid_iff_isEpi_int.mp ‹_›

/-- Any two ring homomorphisms from a solid commutative ring into a commutative ring are equal. -/
theorem ringHom_ext {R : Type u} {A : Type v} [CommRing R] [CommRing A] [IsSolid R]
    (f g : R →+* A) : f = g :=
  (isSolid_iff.mp ‹_›).ext (RingHom.ext_int (f.comp (Int.castRingHom R))
    (g.comp (Int.castRingHom R)))

/-- The type of ring homomorphisms out of a solid commutative ring is a `Subsingleton`. -/
theorem subsingleton_ringHom {R : Type u} {A : Type v} [CommRing R] [CommRing A] [IsSolid R] :
    Subsingleton (R →+* A) :=
  ⟨ringHom_ext⟩

/-- Any pair of ring homomorphisms in opposite directions between two solid commutative rings are
mutually inverse ring equivalences. -/
def ringEquivOfRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsSolid R] [IsSolid S]
    (f : R →+* S) (g : S →+* R) : R ≃+* S :=
  RingEquiv.ofRingHom f g (ringHom_ext (f.comp g) (RingHom.id S))
    (ringHom_ext (g.comp f) (RingHom.id R))

@[simp]
theorem ringEquivOfRingHom_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsSolid R] [IsSolid S] (f : R →+* S) (g : S →+* R) (x : R) :
    ringEquivOfRingHom f g x = f x := by rfl

@[simp]
theorem ringEquivOfRingHom_symm_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsSolid R] [IsSolid S] (f : R →+* S) (g : S →+* R) (y : S) :
    (ringEquivOfRingHom f g).symm y = g y := by rfl

/-- In a solid commutative ring `R`, `1 ⊗ₜ[ℤ] x = x ⊗ₜ[ℤ] 1` holds for every `x : R`. -/
theorem one_tmul_eq {R : Type u} [CommRing R] [IsSolid R] (x : R) :
    (1 : R) ⊗ₜ[ℤ] x = x ⊗ₜ[ℤ] (1 : R) :=
  (Algebra.isEpi_iff_forall_one_tmul_eq ℤ R).mp isEpi_int x

end IsSolid

/-- A commutative ring `R` is solid if and only if `R →+* A` is a `Subsingleton` for every
commutative ring `A` in the same universe. -/
theorem isSolid_iff_forall_subsingleton_ringHom {R : Type u} [CommRing R] :
    IsSolid R ↔ ∀ (A : Type u) [CommRing A], Subsingleton (R →+* A) := by
  refine ⟨fun _ A _ ↦ IsSolid.subsingleton_ringHom, fun h ↦ ?_⟩
  rw [isSolid_iff_isEpi_int, Algebra.isEpi_iff_forall_one_tmul_eq]
  intro x
  exact (RingHom.congr_fun ((h (R ⊗[ℤ] R)).elim
    Algebra.TensorProduct.includeLeftRingHom
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := R)).toRingHom) x).symm

/-- A commutative ring `R` is solid if and only if `1 ⊗ₜ[ℤ] x = x ⊗ₜ[ℤ] 1` for all `x : R`. -/
theorem isSolid_iff_forall_one_tmul_eq {R : Type u} [CommRing R] :
    IsSolid R ↔ ∀ x : R, (1 : R) ⊗ₜ[ℤ] x = x ⊗ₜ[ℤ] (1 : R) := by
  rw [isSolid_iff_isEpi_int, Algebra.isEpi_iff_forall_one_tmul_eq]

/-- A commutative ring `R` is solid if and only if the multiplication map `R ⊗[ℤ] R →ₐ[ℤ] R` is
bijective. -/
theorem isSolid_iff_bijective_lmul' {R : Type u} [CommRing R] :
    IsSolid R ↔ Function.Bijective (Algebra.TensorProduct.lmul' ℤ (S := R)) := by
  rw [isSolid_iff_isEpi_int, Algebra.isEpi_iff_bijective_lmul']

/-! ### Permanence properties and basic instances -/

namespace IsSolid

/-- Targets of ring epimorphisms out of solid commutative rings are solid. -/
theorem of_isEpimorphism {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsEpimorphism) [IsSolid R] : IsSolid S := by
  rw [isSolid_iff]
  have hcomp : f.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext_int _ _
  exact hcomp ▸ hf.comp (isSolid_iff.mp ‹_›)

/-- Surjective ring images of solid commutative rings are solid. -/
theorem of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) [IsSolid R] : IsSolid S :=
  of_isEpimorphism (.of_surjective hf)

/-- Quotients of solid commutative rings by ideals are solid. -/
instance instQuotient {R : Type u} [CommRing R] [IsSolid R] (I : Ideal R) : IsSolid (R ⧸ I) :=
  of_surjective Ideal.Quotient.mk_surjective

/-- Ring equivalences preserve solidity of commutative rings. -/
theorem of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsSolid R]
    (e : R ≃+* S) : IsSolid S :=
  of_surjective (f := e.toRingHom) e.surjective

/-- Localizations of solid commutative rings are solid. -/
theorem of_isLocalization {R : Type u} [CommRing R] (M : Submonoid R) (S : Type v) [CommRing S]
    [Algebra R S] [IsLocalization M S] [IsSolid R] : IsSolid S :=
  of_isEpimorphism (RingHom.IsEpimorphism.algebraMap_isLocalization M)

/-- The canonical localization `Localization M` of a solid commutative ring is solid. -/
instance instLocalization {R : Type u} [CommRing R] (M : Submonoid R) [IsSolid R] :
    IsSolid (Localization M) :=
  of_isLocalization M (Localization M)

/-- Every `Subsingleton` commutative ring is solid. -/
instance (priority := 100) of_subsingleton {R : Type u} [CommRing R] [Subsingleton R] :
    IsSolid R :=
  ⟨RingHom.IsEpimorphism.of_surjective fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩

/-- The ring of integers `ℤ` is solid. -/
instance instInt : IsSolid ℤ :=
  ⟨by simpa only [Int.castRingHom_int] using RingHom.IsEpimorphism.id ℤ⟩

/-- The field of rational numbers `ℚ` is solid. -/
instance instRat : IsSolid ℚ := of_isLocalization ℤ⁰ ℚ

/-- Every modular ring `ZMod n` (`n : ℕ`) is solid. -/
instance instZMod (n : ℕ) : IsSolid (ZMod n) :=
  of_surjective (f := Int.castRingHom (ZMod n)) ZMod.intCast_surjective

private theorem away_idempotent_eq_one {A : Type w} [CommRing A] {e : A} (he : e * e = e) :
    algebraMap A (Localization.Away e) e = 1 := by
  obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e
  calc algebraMap A (Localization.Away e) e
      = ↑v⁻¹ * (↑v * ↑v) := by rw [← mul_assoc, Units.inv_mul, one_mul, hv]
    _ = ↑v⁻¹ * ↑v := by rw [hv, ← map_mul, he]
    _ = 1 := Units.inv_mul v

private theorem eq_of_away_idempotent {A : Type w} [CommRing A] {e x y : A}
    (hx : e * x = x) (hy : e * y = y)
    (heq : algebraMap A (Localization.Away e) x = algebraMap A (Localization.Away e) y) :
    x = y := by
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers e) _).mp heq
  dsimp only at hk
  have hpow : ∀ (m : ℕ) (z : A), e * z = z → e ^ m * z = z := by
    intro m z hz; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, hz]
  rwa [hpow k x hx, hpow k y hy] at hk

/-- If `R₁` and `R₂` are solid commutative rings and there exists `n : ℤ` whose image is a unit in
`R₁` and `0` in `R₂`, then `R₁ × R₂` is solid. -/
theorem prod_of_isUnit_of_eq_zero {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    [IsSolid R₁] [IsSolid R₂] (h : ∃ n : ℤ, IsUnit (n : R₁) ∧ (n : R₂) = 0) :
    IsSolid (R₁ × R₂) := by
  refine isSolid_iff_forall_subsingleton_ringHom.mpr fun A _ ↦ ⟨fun f g ↦ ?_⟩
  obtain ⟨n, ⟨u, hu⟩, hz⟩ := h
  let e₁ : R₁ × R₂ := (1, 0)
  let e₂ : R₁ × R₂ := (0, 1)
  let uinv : R₁ × R₂ := ((u⁻¹ : R₁ˣ), 0)
  have he12 : e₁ + e₂ = 1 := by ext <;> simp [e₁, e₂]
  have hn1 : e₁ = (n : R₁ × R₂) * uinv :=
    Prod.ext (by change (1 : R₁) = (n : R₁) * (u⁻¹ : R₁ˣ); rw [← hu, Units.mul_inv])
      (mul_zero _).symm
  have hn2 : (n : R₁ × R₂) * e₂ = 0 := by ext <;> simp [e₂, hz]
  have horth : ∀ (φ ψ : R₁ × R₂ →+* A), φ e₁ * ψ e₂ = 0 := fun φ ψ ↦ by
    calc φ e₁ * ψ e₂ = φ ((n : R₁ × R₂) * uinv) * ψ e₂ := by rw [← hn1]
      _ = φ uinv * (ψ (n : R₁ × R₂) * ψ e₂) := by simp [map_intCast]; ring
      _ = φ uinv * ψ ((n : R₁ × R₂) * e₂) := by rw [← map_mul]
      _ = 0 := by rw [hn2, map_zero, mul_zero]
  have hfe : f e₁ = g e₁ := by
    calc f e₁ = f e₁ * g (e₁ + e₂) := by rw [he12, map_one, mul_one]
      _ = f e₁ * g e₁ := by rw [map_add, mul_add, horth f g, add_zero]
      _ = f (e₁ + e₂) * g e₁ := by rw [map_add, add_mul, mul_comm (f e₂), horth g f, add_zero]
      _ = g e₁ := by rw [he12, map_one, one_mul]
  have hfe2 : f e₂ = g e₂ := by
    have hsum : f e₁ + f e₂ = g e₁ + g e₂ := by rw [← map_add, ← map_add, he12, map_one, map_one]
    exact add_left_cancel (hfe ▸ hsum)
  have hidem1 : f e₁ * f e₁ = f e₁ := by rw [← map_mul]; congr 1; ext <;> simp [e₁]
  have hidem2 : f e₂ * f e₂ = f e₂ := by rw [← map_mul]; congr 1; ext <;> simp [e₂]
  let mkHom₁ (φ : R₁ × R₂ →+* A) (hφ : φ e₁ = f e₁) : R₁ →+* Localization.Away (f e₁) :=
    { toFun r := algebraMap A _ (φ (r, 0))
      map_one' := by change algebraMap A _ (φ e₁) = 1; rw [hφ, away_idempotent_eq_one hidem1]
      map_mul' a b := by
        rw [← map_mul, ← map_mul]; congr 2; exact Prod.ext rfl (mul_zero 0).symm
      map_zero' := by change algebraMap A _ (φ 0) = 0; rw [map_zero, map_zero]
      map_add' a b := by
        rw [← map_add, ← map_add]; congr 2; exact Prod.ext rfl (add_zero 0).symm }
  let mkHom₂ (φ : R₁ × R₂ →+* A) (hφ : φ e₂ = f e₂) : R₂ →+* Localization.Away (f e₂) :=
    { toFun r := algebraMap A _ (φ (0, r))
      map_one' := by change algebraMap A _ (φ e₂) = 1; rw [hφ, away_idempotent_eq_one hidem2]
      map_mul' a b := by
        rw [← map_mul, ← map_mul]; congr 2; exact Prod.ext (mul_zero 0).symm rfl
      map_zero' := by change algebraMap A _ (φ 0) = 0; rw [map_zero, map_zero]
      map_add' a b := by
        rw [← map_add, ← map_add]; congr 2; exact Prod.ext (add_zero 0).symm rfl }
  have h1 := ringHom_ext (mkHom₁ f rfl) (mkHom₁ g hfe.symm)
  have h2 := ringHom_ext (mkHom₂ f rfl) (mkHom₂ g hfe2.symm)
  refine RingHom.ext fun ⟨r₁, r₂⟩ ↦ ?_
  have hr1 : f (r₁, 0) = g (r₁, 0) := eq_of_away_idempotent
    (by rw [← map_mul]; congr 1; exact Prod.ext (one_mul r₁) (mul_zero 0))
    (by rw [hfe, ← map_mul]; congr 1; exact Prod.ext (one_mul r₁) (mul_zero 0))
    (RingHom.congr_fun h1 r₁)
  have hr2 : f (0, r₂) = g (0, r₂) := eq_of_away_idempotent
    (by rw [← map_mul]; congr 1; exact Prod.ext (mul_zero 0) (one_mul r₂))
    (by rw [hfe2, ← map_mul]; congr 1; exact Prod.ext (mul_zero 0) (one_mul r₂))
    (RingHom.congr_fun h2 r₂)
  have hsplit : ((r₁, r₂) : R₁ × R₂) = (r₁, 0) + (0, r₂) := by ext <;> simp
  rw [hsplit, map_add, map_add, hr1, hr2]

/-- A directed colimit `Ring.DirectLimit G f` of solid commutative rings is solid. -/
instance directLimit {ι : Type u} [Preorder ι]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, IsSolid (G i)]
    (f : ∀ i j, i ≤ j → G i → G j) : IsSolid (Ring.DirectLimit G f) :=
  isSolid_iff_forall_subsingleton_ringHom.mpr fun A _ ↦
    ⟨fun _ _ ↦ Ring.DirectLimit.hom_ext A fun _ ↦ ringHom_ext _ _⟩

end IsSolid

/-- Ring equivalence invariance of `Ring.IsSolid`. -/
theorem isSolid_iff_of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsSolid R ↔ IsSolid S :=
  ⟨fun _ ↦ IsSolid.of_ringEquiv e, fun _ ↦ IsSolid.of_ringEquiv e.symm⟩

/-- The product ring `ℤ × ℤ` is not solid (`RingHom.fst ℤ ℤ ≠ RingHom.snd ℤ ℤ`). -/
theorem not_isSolid_int_prod_int : ¬ IsSolid (ℤ × ℤ) := fun h ↦
  have heq := @IsSolid.ringHom_ext _ _ _ _ h (RingHom.fst ℤ ℤ) (RingHom.snd ℤ ℤ)
  one_ne_zero (RingHom.congr_fun heq (1, 0))

/-- The polynomial ring `Polynomial ℤ` is not solid (`eval 0 ≠ eval 1`). -/
theorem not_isSolid_polynomial_int : ¬ IsSolid (Polynomial ℤ) := fun h ↦ by
  have hx := RingHom.congr_fun
    (@IsSolid.ringHom_ext _ _ _ _ h (Polynomial.evalRingHom 0) (Polynomial.evalRingHom 1))
    Polynomial.X
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at hx
  exact zero_ne_one hx

/-! ### Prime-inverted rings `ℤ[J⁻¹]` and subrings of `ℚ` -/

/-- Multiplicative submonoid of `ℤ` generated by positive rational primes in `J : Set Nat.Primes`.
-/
def primeSubmonoid (J : Set Nat.Primes) : Submonoid ℤ :=
  Submonoid.closure {x : ℤ | ∃ p ∈ J, x = ((p : ℕ) : ℤ)}

/-- Definitional unfolding of `PaperLib.Ring.primeSubmonoid`. -/
theorem primeSubmonoid_def (J : Set Nat.Primes) :
    primeSubmonoid J = Submonoid.closure {x : ℤ | ∃ p ∈ J, x = ((p : ℕ) : ℤ)} := by rfl

/-- Every prime `p ∈ J` belongs to `Ring.primeSubmonoid J` upon coercion to `ℤ`. -/
theorem prime_mem_primeSubmonoid {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ J) :
    ((p : ℕ) : ℤ) ∈ primeSubmonoid J :=
  Submonoid.subset_closure ⟨p, hp, rfl⟩

/-- Monotonicity of `Ring.primeSubmonoid` with respect to set inclusion. -/
theorem primeSubmonoid_mono {J₁ J₂ : Set Nat.Primes} (h : J₁ ⊆ J₂) :
    primeSubmonoid J₁ ≤ primeSubmonoid J₂ :=
  Submonoid.closure_mono fun _ ⟨p, hp, hx⟩ ↦ ⟨p, h hp, hx⟩

/-- Every element of `Ring.primeSubmonoid J` is a non-zero-divisor of `ℤ`. -/
theorem primeSubmonoid_le_nonZeroDivisors (J : Set Nat.Primes) :
    primeSubmonoid J ≤ nonZeroDivisors ℤ := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨p, -, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr p.prop.ne_zero)

private theorem natCast_mem_primeSubmonoid_of_forall {J : Set Nat.Primes} :
    ∀ {n : ℕ}, n ≠ 0 → (∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J) → (n : ℤ) ∈ primeSubmonoid J := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn0 hdiv
    by_cases hn1 : n = 1
    · subst hn1; exact (primeSubmonoid J).one_mem
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
      have hmn : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      rw [Nat.cast_mul]
      exact (primeSubmonoid J).mul_mem
        (prime_mem_primeSubmonoid (hdiv ⟨p, hp⟩ (dvd_mul_right p m)))
        (ih m hmn hm0 fun q hqm ↦ hdiv q (dvd_mul_of_dvd_right hqm p))

/-- Exact arithmetic characterization of membership in `Ring.primeSubmonoid J`: an integer `x`
belongs to `primeSubmonoid J` if and only if `0 < x` and all prime factors of `x.natAbs` lie in `J`.
-/
theorem mem_primeSubmonoid_iff {J : Set Nat.Primes} {x : ℤ} :
    x ∈ primeSubmonoid J ↔ 0 < x ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ x.natAbs → p ∈ J := by
  refine ⟨fun hx ↦ ?_, fun ⟨hpos, hdiv⟩ ↦ ?_⟩
  · refine Submonoid.closure_induction ?_ ⟨Int.zero_lt_one, fun p hp ↦ ?_⟩ ?_ hx
    · rintro _ ⟨p, hpJ, rfl⟩
      refine ⟨Nat.cast_pos.mpr p.prop.pos, fun q hq ↦ ?_⟩
      rw [Int.natAbs_natCast] at hq
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hq) ▸ hpJ
    · exact absurd hp p.prop.not_dvd_one
    · intro a b _ _ ⟨ha0, hadiv⟩ ⟨hb0, hbdiv⟩
      refine ⟨mul_pos ha0 hb0, fun p hp ↦ ?_⟩
      rw [Int.natAbs_mul] at hp
      exact (p.prop.dvd_mul.mp hp).elim (hadiv p) (hbdiv p)
  · rw [← Int.natAbs_of_nonneg hpos.le]
    exact natCast_mem_primeSubmonoid_of_forall (Int.natAbs_ne_zero.mpr hpos.ne') hdiv

/-- A natural number belongs to `primeSubmonoid J` iff it is positive and all its prime factors lie
in `J`. -/
@[grind =]
theorem natCast_mem_primeSubmonoid_iff {J : Set Nat.Primes} {n : ℕ} :
    (n : ℤ) ∈ primeSubmonoid J ↔ 0 < n ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J := by
  rw [mem_primeSubmonoid_iff, Int.natCast_pos, Int.natAbs_natCast]

/-- The prime-inverted ring `ℤ[J⁻¹]`, defined as the localization of `ℤ` at
`PaperLib.Ring.primeSubmonoid J`. -/
@[expose] def IntInvPrimes (J : Set Nat.Primes) : Type := Localization (primeSubmonoid J)

namespace IntInvPrimes

/-- Commutative ring structure on `PaperLib.Ring.IntInvPrimes J`. -/
instance instCommRing (J : Set Nat.Primes) : CommRing (IntInvPrimes J) :=
  inferInstanceAs (CommRing (Localization (primeSubmonoid J)))

/-- Canonical `ℤ`-algebra structure on `PaperLib.Ring.IntInvPrimes J`. -/
instance instAlgebraInt (J : Set Nat.Primes) : Algebra ℤ (IntInvPrimes J) :=
  inferInstanceAs (Algebra ℤ (Localization (primeSubmonoid J)))

/-- Localization universal property `IsLocalization (primeSubmonoid J) (IntInvPrimes J)`. -/
instance instIsLocalization (J : Set Nat.Primes) :
    IsLocalization (primeSubmonoid J) (IntInvPrimes J) :=
  inferInstanceAs (IsLocalization (primeSubmonoid J) (Localization (primeSubmonoid J)))

/-- `Ring.IntInvPrimes J` is an integral domain. -/
instance instIsDomain (J : Set Nat.Primes) : IsDomain (IntInvPrimes J) :=
  IsLocalization.isDomain_localization (primeSubmonoid_le_nonZeroDivisors J)

/-- `Ring.IntInvPrimes J` has characteristic zero. -/
instance instCharZero (J : Set Nat.Primes) : CharZero (IntInvPrimes J) :=
  ⟨fun a b hab ↦ Int.ofNat.inj <|
    IsLocalization.injective (IntInvPrimes J) (primeSubmonoid_le_nonZeroDivisors J)
      (by change algebraMap ℤ (IntInvPrimes J) (a : ℤ) = algebraMap ℤ (IntInvPrimes J) (b : ℤ)
          simpa only [map_natCast] using hab)⟩

/-- `Ring.IntInvPrimes J` is a solid commutative ring for every `J : Set Nat.Primes`. -/
instance instIsSolid (J : Set Nat.Primes) : IsSolid (IntInvPrimes J) :=
  IsSolid.of_isLocalization (primeSubmonoid J) (IntInvPrimes J)

/-- An integer `(z : IntInvPrimes J)` is a unit iff `z ≠ 0` and all prime divisors of `z.natAbs`
belong to `J`. -/
theorem isUnit_intCast_iff {J : Set Nat.Primes} {z : ℤ} :
    IsUnit (z : IntInvPrimes J) ↔ z ≠ 0 ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ z.natAbs → p ∈ J := by
  rw [← eq_intCast (algebraMap ℤ (IntInvPrimes J)) z,
    IsLocalization.algebraMap_isUnit_iff (primeSubmonoid J)]
  refine ⟨fun ⟨m, hm, hdvd⟩ ↦ ?_, fun ⟨hz0, hdiv⟩ ↦ ?_⟩
  · obtain ⟨hm0, hmdiv⟩ := mem_primeSubmonoid_iff.mp hm
    exact ⟨fun h0 ↦ hm0.ne' (zero_dvd_iff.mp (h0 ▸ hdvd)),
      fun p hp ↦ hmdiv p (hp.trans (Int.natAbs_dvd_natAbs.mpr hdvd))⟩
  · exact ⟨z.natAbs, natCast_mem_primeSubmonoid_iff.mpr ⟨Int.natAbs_pos.mpr hz0, hdiv⟩,
      Int.dvd_natAbs_self⟩

/-- A natural number `(n : IntInvPrimes J)` is a unit iff `0 < n` and all prime divisors of `n`
belong to `J`. -/
theorem isUnit_natCast_iff {J : Set Nat.Primes} {n : ℕ} :
    IsUnit (n : IntInvPrimes J) ↔ 0 < n ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J := by
  rw [← Int.cast_natCast, isUnit_intCast_iff, Nat.cast_ne_zero, Int.natAbs_natCast,
    Nat.pos_iff_ne_zero]

@[simp]
theorem isUnit_prime_iff {J : Set Nat.Primes} {p : Nat.Primes} :
    IsUnit ((p : ℕ) : IntInvPrimes J) ↔ p ∈ J := by
  rw [isUnit_natCast_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h p dvd_rfl, fun hp ↦ ⟨p.prop.pos, fun q hq ↦ ?_⟩⟩
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hq) ▸ hp

/-- Two prime-inverted rings `IntInvPrimes J₁` and `IntInvPrimes J₂` are ring-isomorphic if and
only if `J₁ = J₂`. -/
theorem nonempty_ringEquiv_iff {J₁ J₂ : Set Nat.Primes} :
    Nonempty (IntInvPrimes J₁ ≃+* IntInvPrimes J₂) ↔ J₁ = J₂ := by
  refine ⟨fun ⟨e⟩ ↦ Set.ext fun p ↦ ?_, fun h ↦ ⟨h ▸ RingEquiv.refl _⟩⟩
  rw [← isUnit_prime_iff, ← isUnit_prime_iff]
  exact ⟨fun hu ↦ by simpa only [map_natCast] using hu.map e.toRingHom,
    fun hu ↦ by simpa only [map_natCast] using hu.map e.symm.toRingHom⟩

end IntInvPrimes

/-- The subring `{q : ℚ | ∀ p : Nat.Primes, (p : ℕ) ∣ q.den → p ∈ J}` of `ℚ` consisting of
rationals whose reduced denominator has all prime factors in `J`. -/
def ratInvPrimesSubring (J : Set Nat.Primes) : Subring ℚ where
  carrier := {q : ℚ | ∀ p : Nat.Primes, (p : ℕ) ∣ q.den → p ∈ J}
  mul_mem' {a b} ha hb p hp := (p.prop.dvd_mul.mp (hp.trans (Rat.mul_den_dvd a b))).elim (ha p)
    (hb p)
  one_mem' p hp := absurd hp p.prop.not_dvd_one
  add_mem' {a b} ha hb p hp := (p.prop.dvd_mul.mp (hp.trans (Rat.add_den_dvd a b))).elim (ha p)
    (hb p)
  zero_mem' p hp := absurd hp p.prop.not_dvd_one
  neg_mem' {a} ha p hp := ha p (by simpa only [Rat.neg_den] using hp)

/-- Membership in `ratInvPrimesSubring J` holds iff every prime factor of `q.den` lies in `J`. -/
@[grind =]
theorem mem_ratInvPrimesSubring_iff {J : Set Nat.Primes} {q : ℚ} :
    q ∈ ratInvPrimesSubring J ↔ ∀ p : Nat.Primes, (p : ℕ) ∣ q.den → p ∈ J := Iff.rfl

/-- `Ring.ratInvPrimesSubring J` satisfies `IsLocalization (Ring.primeSubmonoid J) _`. -/
instance instIsLocalizationRatInvPrimesSubring (J : Set Nat.Primes) :
    IsLocalization (primeSubmonoid J) (ratInvPrimesSubring J) where
  map_units := by
    rintro ⟨m, hm⟩
    obtain ⟨hm0, hmdiv⟩ := mem_primeSubmonoid_iff.mp hm
    have hmnz : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0.ne'
    have hinv_mem : ((m : ℚ)⁻¹ : ℚ) ∈ ratInvPrimesSubring J := by
      intro p hp
      set r : ℚ := (m : ℚ)⁻¹
      have hrm : (r.num : ℚ) * (m : ℚ) = (r.den : ℚ) := by
        rw [← Rat.mul_den_eq_num r, mul_right_comm, inv_mul_cancel₀ hmnz, one_mul]
      have hrm_int : r.num * m = (r.den : ℤ) := by exact_mod_cast hrm
      have hdvd_m : r.den ∣ r.num.natAbs * m.natAbs := by
        rw [← Int.natAbs_mul, hrm_int, Int.natAbs_natCast]
      exact hmdiv p (hp.trans (r.reduced.symm.dvd_of_dvd_mul_left hdvd_m))
    refine ⟨⟨⟨m, fun p hp ↦ absurd (by simpa using hp) p.prop.not_dvd_one⟩,
      ⟨(m : ℚ)⁻¹, hinv_mem⟩, ?_, ?_⟩, rfl⟩
    · ext; exact mul_inv_cancel₀ hmnz
    · ext; exact inv_mul_cancel₀ hmnz
  surj := by
    rintro ⟨q, hq⟩
    refine ⟨⟨q.num, ⟨(q.den : ℤ), natCast_mem_primeSubmonoid_iff.mpr ⟨q.pos, hq⟩⟩⟩, ?_⟩
    ext; exact Rat.mul_den_eq_num q
  exists_of_eq {x y} hxy := ⟨1, by simp [Int.cast_inj.mp (congrArg Subtype.val hxy)]⟩

/-- Canonical ring isomorphism identifying `Ring.IntInvPrimes J` with the subring
`Ring.ratInvPrimesSubring J` of `ℚ`. -/
noncomputable def intInvPrimesEquivSubringRat (J : Set Nat.Primes) :
    IntInvPrimes J ≃+* ratInvPrimesSubring J :=
  (IsLocalization.algEquiv (primeSubmonoid J) (IntInvPrimes J) (ratInvPrimesSubring J)).toRingEquiv

/-- Every subring `S : Subring ℚ` coincides with `Ring.ratInvPrimesSubring` for the set of primes
`p` with `(p : ℚ)⁻¹ ∈ S`. -/
theorem eq_ratInvPrimesSubring (S : Subring ℚ) :
    S = ratInvPrimesSubring {p : Nat.Primes | ((p : ℕ) : ℚ)⁻¹ ∈ S} := by
  ext q
  rw [mem_ratInvPrimesSubring_iff]
  refine ⟨fun hq p hpdiv ↦ ?_, fun hq ↦ ?_⟩
  · change ((p : ℕ) : ℚ)⁻¹ ∈ S
    have hcop_int : IsCoprime q.num ((p : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.coprime_dvd_right hpdiv)
    obtain ⟨m, hden⟩ := hpdiv
    obtain ⟨a, b, hab⟩ := hcop_int
    have hp0 : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    have hq_mul : (q.num : ℚ) = q * ((p : ℕ) : ℚ) * (m : ℚ) := by
      have h1 := (Rat.mul_den_eq_num q).symm
      rw [hden, Nat.cast_mul, ← mul_assoc] at h1
      exact h1
    have hinv_eq : ((p : ℕ) : ℚ)⁻¹ = (a : ℚ) * (m : ℚ) * q + (b : ℚ) := by
      apply mul_right_cancel₀ hp0
      rw [inv_mul_cancel₀ hp0, add_mul]
      have hab_q : (a : ℚ) * (q.num : ℚ) + (b : ℚ) * ((p : ℕ) : ℚ) = 1 := by exact_mod_cast hab
      rw [← hab_q, hq_mul]; ring
    rw [hinv_eq]
    exact S.add_mem (S.mul_mem (S.mul_mem (intCast_mem S a) (natCast_mem S m)) hq) (intCast_mem S b)
  · suffices hden_inv : ∀ {d : ℕ}, d ≠ 0 →
        (∀ p : Nat.Primes, (p : ℕ) ∣ d → ((p : ℕ) : ℚ)⁻¹ ∈ S) → ((d : ℚ)⁻¹ : ℚ) ∈ S by
      have h1 : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by rw [← div_eq_mul_inv, Rat.num_div_den]
      rw [h1]
      exact S.mul_mem (intCast_mem S q.num) (hden_inv q.den_nz hq)
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd0 hdiv
      by_cases hd1 : d = 1
      · subst hd1; simp [S.one_mem]
      · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hd1
        have hm0 : m ≠ 0 := right_ne_zero_of_mul hd0
        have hmd : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
        rw [Nat.cast_mul, mul_inv]
        exact S.mul_mem (hdiv ⟨p, hp⟩ (dvd_mul_right p m))
          (ih m hmd hm0 fun r hrm ↦ hdiv r (dvd_mul_of_dvd_right hrm p))

/-- Every subring `S : Subring ℚ` is canonically ring-isomorphic to
`Ring.IntInvPrimes {p : Nat.Primes | ((p : ℕ) : ℚ)⁻¹ ∈ S}`. -/
noncomputable def subringRatEquivIntInvPrimes (S : Subring ℚ) :
    S ≃+* IntInvPrimes {p : Nat.Primes | ((p : ℕ) : ℚ)⁻¹ ∈ S} :=
  (RingEquiv.subringCongr (eq_ratInvPrimesSubring S)).trans (intInvPrimesEquivSubringRat _).symm

/-! ### Canonical homomorphisms of prime-inverted rings and Type (3) products -/

/-- Inclusion `J₁ ⊆ J₂` gives `primeSubmonoid J₁ ≤ (primeSubmonoid J₂).comap (RingHom.id ℤ)`. -/
theorem primeSubmonoid_le_comap_id {J₁ J₂ : Set Nat.Primes} (h : J₁ ⊆ J₂) :
    primeSubmonoid J₁ ≤ (primeSubmonoid J₂).comap (RingHom.id ℤ) :=
  fun _ hx ↦ primeSubmonoid_mono h hx

/-- Canonical ring homomorphism `IntInvPrimes J₁ →+* IntInvPrimes J₂` induced by `J₁ ⊆ J₂`. -/
noncomputable def intInvPrimesMapOfSubset {J₁ J₂ : Set Nat.Primes} (h : J₁ ⊆ J₂) :
    IntInvPrimes J₁ →+* IntInvPrimes J₂ :=
  IsLocalization.map (IntInvPrimes J₂) (RingHom.id ℤ) (primeSubmonoid_le_comap_id h)

/-- Definitional unfolding of `PaperLib.Ring.intInvPrimesMapOfSubset`. -/
theorem intInvPrimesMapOfSubset_def {J₁ J₂ : Set Nat.Primes} (h : J₁ ⊆ J₂) :
    intInvPrimesMapOfSubset h =
      IsLocalization.map (IntInvPrimes J₂) (RingHom.id ℤ) (primeSubmonoid_le_comap_id h) := by
  rfl

theorem intInvPrimesMapOfSubset_algebraMap {J₁ J₂ : Set Nat.Primes} (h : J₁ ⊆ J₂) (z : ℤ) :
    intInvPrimesMapOfSubset h (algebraMap ℤ (IntInvPrimes J₁) z) =
      algebraMap ℤ (IntInvPrimes J₂) z := by
  rw [intInvPrimesMapOfSubset_def, IsLocalization.map_eq, RingHom.id_apply]

/-- The inclusion-induced homomorphism `Ring.intInvPrimesMapOfSubset h` is always injective. -/
theorem intInvPrimesMapOfSubset_injective {J₁ J₂ : Set Nat.Primes} (h : J₁ ⊆ J₂) :
    Function.Injective (intInvPrimesMapOfSubset h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeSubmonoid J₁) x
  dsimp only at hs
  have ha0 : intInvPrimesMapOfSubset h (algebraMap ℤ (IntInvPrimes J₁) a) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  rw [intInvPrimesMapOfSubset_def, IsLocalization.map_eq, RingHom.id_apply] at ha0
  have ha : a = 0 :=
    IsLocalization.injective (IntInvPrimes J₂) (primeSubmonoid_le_nonZeroDivisors J₂)
      (ha0.trans (map_zero _).symm)
  subst ha
  exact IsLocalization.eq_zero_of_fst_eq_zero hs rfl

/-- Canonical ring equivalence `IntInvPrimes J₁ ≃+* IntInvPrimes J₂` from `J₁ = J₂`. -/
noncomputable def intInvPrimesEquivOfEq {J₁ J₂ : Set Nat.Primes} (h : J₁ = J₂) :
    IntInvPrimes J₁ ≃+* IntInvPrimes J₂ :=
  IsSolid.ringEquivOfRingHom (intInvPrimesMapOfSubset h.subset)
    (intInvPrimesMapOfSubset h.symm.subset)

/-- Every element of `primeSubmonoid J` maps to a unit in `ZMod (p ^ k)` when `p ∉ J`. -/
theorem isUnit_zmod_pow_of_mem_primeSubmonoid {J : Set Nat.Primes} {p : Nat.Primes}
    (hp : p ∉ J) (k : ℕ) (m : primeSubmonoid J) :
    IsUnit (Int.castRingHom (ZMod ((p : ℕ) ^ k)) m.1) := by
  obtain ⟨hm0, hmdiv⟩ := mem_primeSubmonoid_iff.mp m.2
  have hndvd : ¬ ((p : ℕ) ∣ m.1.natAbs) := fun hd ↦ hp (hmdiv p hd)
  have hcop : m.1.natAbs.Coprime ((p : ℕ) ^ k) :=
    (p.prop.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hm_eq : (m.1 : ZMod ((p : ℕ) ^ k)) = (m.1.natAbs : ZMod ((p : ℕ) ^ k)) := by
    conv_lhs => rw [← Int.natAbs_of_nonneg hm0.le, Int.cast_natCast]
  change IsUnit (m.1 : ZMod ((p : ℕ) ^ k))
  rw [hm_eq]
  exact (ZMod.isUnit_iff_coprime m.1.natAbs ((p : ℕ) ^ k)).mpr hcop

/-- Canonical surjective reduction `IntInvPrimes J →+* ZMod (p ^ k)` when `p ∉ J`. -/
noncomputable def intInvPrimesToZMod {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) (k : ℕ) :
    IntInvPrimes J →+* ZMod ((p : ℕ) ^ k) :=
  IsLocalization.lift (M := primeSubmonoid J) (isUnit_zmod_pow_of_mem_primeSubmonoid hp k)

/-- Definitional unfolding of `PaperLib.Ring.intInvPrimesToZMod`. -/
theorem intInvPrimesToZMod_def {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) (k : ℕ) :
    intInvPrimesToZMod hp k =
      IsLocalization.lift (M := primeSubmonoid J) (isUnit_zmod_pow_of_mem_primeSubmonoid hp k) := by
  rfl

/-- `Ring.intInvPrimesToZMod hp k` is surjective for all `p ∉ J` and `k : ℕ`. -/
theorem intInvPrimesToZMod_surjective {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J)
    (k : ℕ) : Function.Surjective (intInvPrimesToZMod hp k) := fun y ↦
  let ⟨a, ha⟩ := ZMod.intCast_surjective y
  ⟨(a : IntInvPrimes J), ha ▸ map_intCast (intInvPrimesToZMod hp k) a⟩

/-- The kernel of `Ring.intInvPrimesToZMod hp k` is generated by `(p : IntInvPrimes J) ^ k`. -/
theorem ker_intInvPrimesToZMod {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) (k : ℕ) :
    RingHom.ker (intInvPrimesToZMod hp k) = Ideal.span {((p : ℕ) : IntInvPrimes J) ^ k} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeSubmonoid J) x
    dsimp only at hs
    have hsa : intInvPrimesToZMod hp k (algebraMap ℤ (IntInvPrimes J) a) = 0 := by
      rw [← hs, map_mul, hx, zero_mul]
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a ((p : ℕ) ^ k)).mp (by simpa using hsa)
    obtain ⟨u, hu⟩ := IsLocalization.map_units (IntInvPrimes J) s
    refine Ideal.mem_span_singleton.mpr ⟨algebraMap ℤ _ b * ↑u⁻¹, (Units.mul_left_inj u).mp ?_⟩
    have hs' : x * u = algebraMap ℤ (IntInvPrimes J) (((p : ℕ) ^ k : ℕ) * b) := by
      simpa [hu] using hs
    rw [hs']; push_cast; rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast, ← Nat.cast_pow,
      ZMod.natCast_self]

/-- Type (3) solid rings: `IntInvPrimes J × ZMod n` is solid whenever `n ≠ 0` and all prime factors
of `n` belong to `J`. -/
theorem IsSolid.intInvPrimes_prod_zmod (J : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0)
    (hJ : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J) :
    IsSolid (IntInvPrimes J × ZMod n) :=
  IsSolid.prod_of_isUnit_of_eq_zero ⟨(n : ℤ),
    by simpa using IntInvPrimes.isUnit_natCast_iff.mpr ⟨Nat.pos_of_ne_zero hn, hJ⟩, by simp⟩

end Ring

end PaperLib
