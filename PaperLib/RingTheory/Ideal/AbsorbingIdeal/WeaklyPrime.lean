module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Weakly Prime Ideals

This module develops the theory of weakly prime ideals in commutative semirings and commutative
rings in the sense of D. D. Anderson and E. Smith:

- **Definition and foundational API** (`PaperLib.Ideal.IsWeaklyPrime`,
  `PaperLib.Ideal.isWeaklyPrime_def`, `PaperLib.Ideal.isWeaklyPrime_iff`,
  `PaperLib.Ideal.IsWeaklyPrime.ne_top`, `PaperLib.Ideal.IsWeaklyPrime.one_notMem`,
  `PaperLib.Ideal.IsWeaklyPrime.nontrivial`, `PaperLib.Ideal.IsWeaklyPrime.mem_or_mem`): a proper
  ideal `I ≠ ⊤` of a commutative semiring `R` is weakly prime if `a * b ≠ 0` and `a * b ∈ I` imply
  `a ∈ I ∨ b ∈ I`.
- **Boundary ideals, domains, homomorphisms, and colons** (`PaperLib.Ideal.not_isWeaklyPrime_top`,
  `PaperLib.Ideal.not_exists_isWeaklyPrime_of_subsingleton`, `PaperLib.Ideal.isWeaklyPrime_bot`,
  `PaperLib.Ideal.isWeaklyPrime_bot_iff_nontrivial`, `PaperLib.Ideal.IsPrime.isWeaklyPrime`,
  `PaperLib.Ideal.IsWeaklyPrime.isPrime_of_noZeroDivisors`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_of_noZeroDivisors`,
  `PaperLib.Ideal.IsWeaklyPrime.comap_of_injective`,
  `PaperLib.Ideal.IsWeaklyPrime.of_comap_surjective`,
  `PaperLib.Ideal.IsWeaklyPrime.comap_of_isWeaklyPrime_ker`,
  `PaperLib.Ideal.isWeaklyPrime_comap_iff_of_surjective_of_isWeaklyPrime_ker`,
  `PaperLib.Ideal.IsWeaklyPrime.map_of_surjective_of_ker_le`,
  `PaperLib.Ideal.isWeaklyPrime_map_equiv_iff`, `PaperLib.Ideal.isWeaklyPrime_comap_equiv_iff`,
  `PaperLib.Ideal.IsWeaklyPrime.colon_singleton`): characterization of
  `PaperLib.Ideal.IsWeaklyPrime (⊥ : Ideal R)` by `Nontrivial R`, equivalence with `Ideal.IsPrime`
  over `[NoZeroDivisors R]`, surjective pullback descent and kernel-guarded pullback, invariance
  under ring equivalences, and preservation under singleton colons by right-regular elements outside
  the ideal.
- **Twin-zero annihilation, square-zero non-prime dichotomy, and reduced rings**
  (`PaperLib.Ideal.IsWeaklyPrime.mul_mem_eq_zero_of_mul_eq_zero`,
  `PaperLib.Ideal.IsWeaklyPrime.mem_mul_eq_zero_of_mul_eq_zero`,
  `PaperLib.Ideal.IsWeaklyPrime.pow_two_eq_bot_of_not_isPrime`,
  `PaperLib.Ideal.IsWeaklyPrime.le_nilradical_of_not_isPrime`,
  `PaperLib.Ideal.IsWeaklyPrime.radical_eq_nilradical_of_not_isPrime`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_of_nilradical_le`,
  `PaperLib.Ideal.IsWeaklyPrime.isPrime_of_isReduced`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_of_isReduced`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_or_eq_bot_of_isReduced`): over a commutative ring `R`,
  any weakly prime ideal `I` that fails to be prime satisfies `I ^ 2 = ⊥`, `I ≤ nilradical R`, and
  `I.radical = nilradical R`; consequently, when `nilradical R` is prime and contained in `I`, or
  when `R` is reduced and `I ≠ ⊥`, weak primality coincides with primality.
- **Local ring characterization** (`PaperLib.Ideal.isWeaklyPrime_of_maximalIdeal_pow_two_eq_bot`,
  `PaperLib.Ideal.forall_isWeaklyPrime_iff_maximalIdeal_pow_two_eq_bot`): over a commutative local
  ring `(R, 𝔪)`, every proper ideal of `R` is weakly prime if and only if `𝔪 ^ 2 = ⊥`.
- **Idealizations and concrete separating witnesses**
  (`PaperLib.Ideal.isWeaklyPrime_of_ne_top_trivSqZeroExt`,
  `PaperLib.Ideal.span_inr_fst_trivSqZeroExt_ne_bot`,
  `PaperLib.Ideal.isWeaklyPrime_span_inr_fst_trivSqZeroExt`,
  `PaperLib.Ideal.not_isPrime_span_inr_fst_trivSqZeroExt`,
  `PaperLib.Ideal.not_isPrime_bot_zmod4`, `PaperLib.Ideal.not_isPrime_bot_zmod8`,
  `PaperLib.Ideal.span_four_zmod8_pow_two_eq_bot`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_four_zmod8`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_four_zmod12`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_six_int`,
  `PaperLib.Ideal.not_isWeaklyPrime_colon_bot_two_zmod12`): every proper ideal of a trivial
  square-zero extension `TrivSqZeroExt K M` over a field `K` is weakly prime, yielding a concrete
  nonzero weakly prime ideal in `TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` that is not prime,
  alongside sharp counterexamples in `ℤ`, `ZMod 8`, and `ZMod 12`.

## Main declarations

* `PaperLib.Ideal.IsWeaklyPrime`, `PaperLib.Ideal.isWeaklyPrime_def`,
  `PaperLib.Ideal.isWeaklyPrime_iff`: weakly prime ideals and their definitional and logical
  characterizations.
* `PaperLib.Ideal.not_isWeaklyPrime_top`,
  `PaperLib.Ideal.not_exists_isWeaklyPrime_of_subsingleton`, `PaperLib.Ideal.isWeaklyPrime_bot`,
  `PaperLib.Ideal.isWeaklyPrime_bot_iff_nontrivial`, `PaperLib.Ideal.IsPrime.isWeaklyPrime`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_of_noZeroDivisors`: boundary ideals and equivalence
  with `Ideal.IsPrime` in the absence of zero divisors.
* `PaperLib.Ideal.IsWeaklyPrime.comap_of_injective`,
  `PaperLib.Ideal.IsWeaklyPrime.of_comap_surjective`,
  `PaperLib.Ideal.IsWeaklyPrime.comap_of_isWeaklyPrime_ker`,
  `PaperLib.Ideal.isWeaklyPrime_comap_iff_of_surjective_of_isWeaklyPrime_ker`,
  `PaperLib.Ideal.IsWeaklyPrime.map_of_surjective_of_ker_le`,
  `PaperLib.Ideal.isWeaklyPrime_map_equiv_iff`, `PaperLib.Ideal.isWeaklyPrime_comap_equiv_iff`,
  `PaperLib.Ideal.IsWeaklyPrime.colon_singleton`: homomorphism transport, ring-equivalence
  invariance, and regular singleton colon preservation.
* `PaperLib.Ideal.IsWeaklyPrime.mul_mem_eq_zero_of_mul_eq_zero`,
  `PaperLib.Ideal.IsWeaklyPrime.mem_mul_eq_zero_of_mul_eq_zero`,
  `PaperLib.Ideal.IsWeaklyPrime.pow_two_eq_bot_of_not_isPrime`,
  `PaperLib.Ideal.IsWeaklyPrime.le_nilradical_of_not_isPrime`,
  `PaperLib.Ideal.IsWeaklyPrime.radical_eq_nilradical_of_not_isPrime`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_of_nilradical_le`,
  `PaperLib.Ideal.IsWeaklyPrime.isPrime_of_isReduced`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_of_isReduced`,
  `PaperLib.Ideal.isWeaklyPrime_iff_isPrime_or_eq_bot_of_isReduced`: twin-zero annihilation,
  square-zero non-prime theorems, prime-nilradical criterion, and reduced-ring classifications.
* `PaperLib.Ideal.isWeaklyPrime_of_maximalIdeal_pow_two_eq_bot`,
  `PaperLib.Ideal.forall_isWeaklyPrime_iff_maximalIdeal_pow_two_eq_bot`: Anderson–Smith
  characterization of local rings whose proper ideals are all weakly prime by
  `IsLocalRing.maximalIdeal R ^ 2 = ⊥`.
* `PaperLib.Ideal.isWeaklyPrime_of_ne_top_trivSqZeroExt`,
  `PaperLib.Ideal.span_inr_fst_trivSqZeroExt_ne_bot`,
  `PaperLib.Ideal.isWeaklyPrime_span_inr_fst_trivSqZeroExt`,
  `PaperLib.Ideal.not_isPrime_span_inr_fst_trivSqZeroExt`, `PaperLib.Ideal.not_isPrime_bot_zmod4`,
  `PaperLib.Ideal.not_isPrime_bot_zmod8`, `PaperLib.Ideal.span_four_zmod8_pow_two_eq_bot`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_four_zmod8`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_four_zmod12`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_six_int`,
  `PaperLib.Ideal.not_isWeaklyPrime_colon_bot_two_zmod12`: trivial square-zero extension criterion
  and concrete separating witnesses.
-/

public section

open Ideal

namespace PaperLib.Ideal

/-! ### Definition and foundational API over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A proper ideal `I` of a commutative semiring `R` is *weakly prime* (in the sense of
D. D. Anderson and E. Smith) if whenever `a * b ≠ 0` and `a * b ∈ I`, either `a ∈ I` or
`b ∈ I`. -/
def IsWeaklyPrime (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ≠ 0 → a * b ∈ I → a ∈ I ∨ b ∈ I

/-- Definitional equality for `PaperLib.Ideal.IsWeaklyPrime`. -/
theorem isWeaklyPrime_def (I : Ideal R) :
    IsWeaklyPrime I = (I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ≠ 0 → a * b ∈ I → a ∈ I ∨ b ∈ I) := by
  rfl

/-- Logical characterization of `PaperLib.Ideal.IsWeaklyPrime`: `I` is weakly prime if and only if
`I ≠ ⊤` and every nonzero product lying in `I` has a factor in `I`. -/
theorem isWeaklyPrime_iff {I : Ideal R} :
    IsWeaklyPrime I ↔ I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ≠ 0 → a * b ∈ I → a ∈ I ∨ b ∈ I :=
  Iff.rfl

/-- A weakly prime ideal is proper (`I ≠ ⊤`). -/
theorem IsWeaklyPrime.ne_top {I : Ideal R} (hI : IsWeaklyPrime I) : I ≠ ⊤ :=
  hI.1

/-- A weakly prime ideal does not contain `1`. -/
theorem IsWeaklyPrime.one_notMem {I : Ideal R} (hI : IsWeaklyPrime I) : (1 : R) ∉ I :=
  fun h1 ↦ hI.ne_top (I.eq_top_of_isUnit_mem h1 isUnit_one)

/-- Any commutative semiring admitting a weakly prime ideal is nontrivial. -/
theorem IsWeaklyPrime.nontrivial {I : Ideal R} (hI : IsWeaklyPrime I) : Nontrivial R :=
  nontrivial_of_ne 0 1 fun h01 ↦ hI.one_notMem (h01 ▸ I.zero_mem)

/-- If `I` is weakly prime and `0 ≠ a * b ∈ I`, then `a ∈ I` or `b ∈ I`. -/
theorem IsWeaklyPrime.mem_or_mem {I : Ideal R} (hI : IsWeaklyPrime I) {a b : R}
    (hab0 : a * b ≠ 0) (hab : a * b ∈ I) : a ∈ I ∨ b ∈ I :=
  hI.2 hab0 hab

/-- The unit ideal `⊤` is never weakly prime. -/
@[simp]
theorem not_isWeaklyPrime_top : ¬IsWeaklyPrime (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton commutative semiring has no weakly prime ideals. -/
theorem not_exists_isWeaklyPrime_of_subsingleton [Subsingleton R] :
    ¬∃ I : Ideal R, IsWeaklyPrime I := by
  rintro ⟨I, hI⟩
  have := hI.nontrivial
  exact false_of_nontrivial_of_subsingleton R

/-- In any nontrivial commutative semiring, the zero ideal `⊥` is weakly prime. -/
@[simp]
theorem isWeaklyPrime_bot [Nontrivial R] : IsWeaklyPrime (⊥ : Ideal R) := by
  refine ⟨bot_ne_top, fun _ _ hab0 hab ↦ ?_⟩
  rw [Submodule.mem_bot] at hab
  exact (hab0 hab).elim

/-- The zero ideal `⊥` of a commutative semiring `R` is weakly prime if and only if `R` is
nontrivial. -/
theorem isWeaklyPrime_bot_iff_nontrivial : IsWeaklyPrime (⊥ : Ideal R) ↔ Nontrivial R :=
  ⟨IsWeaklyPrime.nontrivial, fun _ ↦ isWeaklyPrime_bot⟩

/-- Every prime ideal of a commutative semiring is weakly prime. -/
theorem IsPrime.isWeaklyPrime {I : Ideal R} (hI : I.IsPrime) : IsWeaklyPrime I :=
  ⟨hI.ne_top, fun _ _ _ hab ↦ hI.mem_or_mem hab⟩

/-- Over a commutative semiring with no zero divisors, every weakly prime ideal is prime. -/
theorem IsWeaklyPrime.isPrime_of_noZeroDivisors [NoZeroDivisors R] {I : Ideal R}
    (hI : IsWeaklyPrime I) : I.IsPrime := by
  refine ⟨hI.ne_top, fun {a b} hab ↦ ?_⟩
  by_cases hab0 : a * b = 0
  · rcases mul_eq_zero.mp hab0 with rfl | rfl
    · exact Or.inl I.zero_mem
    · exact Or.inr I.zero_mem
  · exact hI.mem_or_mem hab0 hab

/-- Over a commutative semiring with no zero divisors, weak primality coincides with primality for
every ideal. -/
theorem isWeaklyPrime_iff_isPrime_of_noZeroDivisors [NoZeroDivisors R] {I : Ideal R} :
    IsWeaklyPrime I ↔ I.IsPrime :=
  ⟨IsWeaklyPrime.isPrime_of_noZeroDivisors, IsPrime.isWeaklyPrime⟩

/-- If `c ∉ I` is right-regular (`x * c = 0 → x = 0`) and `I` is weakly prime, then the singleton
colon ideal `I.colon {c}` is weakly prime. -/
theorem IsWeaklyPrime.colon_singleton {I : Ideal R} {c : R} (hI : IsWeaklyPrime I)
    (hc : c ∉ I) (hreg : ∀ ⦃x : R⦄, x * c = 0 → x = 0) :
    IsWeaklyPrime (I.colon {c}) := by
  refine ⟨?_, fun a b hab0 hab ↦ ?_⟩
  · intro htop
    apply hc
    have h1 : (1 : R) ∈ I.colon {c} := htop ▸ Submodule.mem_top
    simpa [Submodule.mem_colon_singleton] using h1
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc] at hab
    have habc0 : a * (b * c) ≠ 0 := by
      rw [← mul_assoc]
      exact fun h0 ↦ hab0 (hreg h0)
    rcases hI.mem_or_mem habc0 hab with ha | hbc
    · exact Or.inl (Submodule.mem_colon_singleton.mpr (smul_eq_mul a c ▸ I.mul_mem_right c ha))
    · exact Or.inr (Submodule.mem_colon_singleton.mpr (smul_eq_mul b c ▸ hbc))

end CommSemiring

/-! ### Functoriality along injective homomorphisms and ring equivalences -/

section RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The preimage of a weakly prime ideal under an injective ring homomorphism is weakly prime. -/
theorem IsWeaklyPrime.comap_of_injective {f : R →+* S} {J : Ideal S} (hf : Function.Injective f)
    (hJ : IsWeaklyPrime J) : IsWeaklyPrime (J.comap f) := by
  refine ⟨comap_ne_top f hJ.ne_top, fun a b hab0 hab ↦ ?_⟩
  have hfab0 : f a * f b ≠ 0 := by
    rw [← map_mul]
    exact fun h0 ↦ hab0 (hf (h0.trans (map_zero f).symm))
  rw [mem_comap, map_mul] at hab
  exact hJ.mem_or_mem hfab0 hab

/-- If `f : R →+* S` is surjective and `J.comap f` is weakly prime, then `J` is weakly prime. -/
theorem IsWeaklyPrime.of_comap_surjective {f : R →+* S} {J : Ideal S}
    (hf : Function.Surjective f) (hJ : IsWeaklyPrime (J.comap f)) : IsWeaklyPrime J := by
  refine ⟨fun htop ↦ hJ.ne_top (by simp [htop]), fun x y hxy0 hxy ↦ ?_⟩
  rcases hf x with ⟨a, rfl⟩
  rcases hf y with ⟨b, rfl⟩
  have hab0 : a * b ≠ 0 := by
    rintro hab0
    exact hxy0 (by rw [← map_mul, hab0, map_zero])
  have hab : a * b ∈ J.comap f := by
    simpa [mem_comap, map_mul] using hxy
  exact hJ.mem_or_mem hab0 hab

/-- If `RingHom.ker f` is weakly prime, then pulling back any weakly prime ideal along `f`
preserves weak primality. -/
theorem IsWeaklyPrime.comap_of_isWeaklyPrime_ker {f : R →+* S} {J : Ideal S}
    (hker : IsWeaklyPrime (RingHom.ker f)) (hJ : IsWeaklyPrime J) :
    IsWeaklyPrime (J.comap f) := by
  refine ⟨comap_ne_top f hJ.ne_top, fun a b hab0 hab ↦ ?_⟩
  rw [mem_comap, map_mul] at hab
  by_cases hfab0 : f a * f b = 0
  · have hmem_ker : a * b ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_mul]
      exact hfab0
    rcases hker.mem_or_mem hab0 hmem_ker with ha | hb
    · rw [RingHom.mem_ker] at ha
      exact Or.inl (by simp [mem_comap, ha])
    · rw [RingHom.mem_ker] at hb
      exact Or.inr (by simp [mem_comap, hb])
  · exact hJ.mem_or_mem hfab0 hab

/-- Along a surjective ring homomorphism with weakly prime kernel, `J.comap f` is weakly prime if
and only if `J` is weakly prime. -/
theorem isWeaklyPrime_comap_iff_of_surjective_of_isWeaklyPrime_ker {f : R →+* S} {J : Ideal S}
    (hf : Function.Surjective f) (hker : IsWeaklyPrime (RingHom.ker f)) :
    IsWeaklyPrime (J.comap f) ↔ IsWeaklyPrime J :=
  ⟨IsWeaklyPrime.of_comap_surjective hf, IsWeaklyPrime.comap_of_isWeaklyPrime_ker hker⟩

/-- Weak primality is invariant under mapping an ideal along a ring equivalence. -/
@[simp]
theorem isWeaklyPrime_map_equiv_iff (e : R ≃+* S) {I : Ideal R} :
    IsWeaklyPrime (I.map e) ↔ IsWeaklyPrime I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : (I.map e).comap (e : R →+* S) = I := by
      ext x
      simp
    exact heq ▸ h.comap_of_injective (f := (e : R →+* S)) e.injective
  · rw [← comap_symm]
    exact h.comap_of_injective (f := (e.symm : S →+* R)) e.symm.injective

/-- Weak primality is invariant under pulling an ideal back along a ring equivalence. -/
@[simp]
theorem isWeaklyPrime_comap_equiv_iff (e : R ≃+* S) {J : Ideal S} :
    IsWeaklyPrime (J.comap e) ↔ IsWeaklyPrime J := by
  rw [← map_symm, isWeaklyPrime_map_equiv_iff]

end RingEquiv

section SurjectiveMap

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Over commutative rings, mapping a weakly prime ideal containing `RingHom.ker f` along a
surjective ring homomorphism `f` preserves weak primality. -/
theorem IsWeaklyPrime.map_of_surjective_of_ker_le {f : R →+* S} {I : Ideal R}
    (hf : Function.Surjective f) (hI : IsWeaklyPrime I) (hker : RingHom.ker f ≤ I) :
    IsWeaklyPrime (I.map f) := by
  refine IsWeaklyPrime.of_comap_surjective hf ?_
  rwa [comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

end SurjectiveMap

/-! ### Twin-zero annihilation, square-zero non-prime ideals, and reduced rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Left twin-zero annihilation (Anderson–Smith): if `I` is a weakly prime ideal of a commutative
ring `R` and `a * b = 0` with `a ∉ I` and `b ∉ I`, then `a * x = 0` for every `x ∈ I`. -/
theorem IsWeaklyPrime.mul_mem_eq_zero_of_mul_eq_zero {I : Ideal R} {a b x : R}
    (hI : IsWeaklyPrime I) (hab0 : a * b = 0) (ha : a ∉ I) (hb : b ∉ I) (hx : x ∈ I) :
    a * x = 0 := by
  by_contra hax0
  have hprod : a * (b + x) = a * x := by
    rw [mul_add, hab0, zero_add]
  have hne : a * (b + x) ≠ 0 := hprod ▸ hax0
  have hmem : a * (b + x) ∈ I := hprod ▸ I.mul_mem_left a hx
  rcases hI.mem_or_mem hne hmem with haI | hbxI
  · exact ha haI
  · exact hb (by simpa using I.sub_mem hbxI hx)

/-- Right twin-zero annihilation (Anderson–Smith): if `I` is a weakly prime ideal of a commutative
ring `R` and `a * b = 0` with `a ∉ I` and `b ∉ I`, then `x * b = 0` for every `x ∈ I`. -/
theorem IsWeaklyPrime.mem_mul_eq_zero_of_mul_eq_zero {I : Ideal R} {a b x : R}
    (hI : IsWeaklyPrime I) (hab0 : a * b = 0) (ha : a ∉ I) (hb : b ∉ I) (hx : x ∈ I) :
    x * b = 0 := by
  rw [mul_comm]
  exact hI.mul_mem_eq_zero_of_mul_eq_zero (mul_comm b a ▸ hab0) hb ha hx

/-- Anderson–Smith square-zero theorem: if `I` is a weakly prime ideal of a commutative ring `R`
that is not prime, then `I ^ 2 = ⊥`. -/
theorem IsWeaklyPrime.pow_two_eq_bot_of_not_isPrime {I : Ideal R} (hI : IsWeaklyPrime I)
    (hnp : ¬I.IsPrime) : I ^ 2 = ⊥ := by
  rcases (not_isPrime_iff.mp hnp).resolve_left hI.ne_top with ⟨a, ha, b, hb, hab⟩
  have hab0 : a * b = 0 := by
    by_contra hab_ne
    exact (hI.mem_or_mem hab_ne hab).elim ha hb
  rw [eq_bot_iff, pow_two, mul_le]
  intro x hx y hy
  rw [Submodule.mem_bot]
  by_contra hxy0
  have hay0 : a * y = 0 := hI.mul_mem_eq_zero_of_mul_eq_zero hab0 ha hb hy
  have hxb0 : x * b = 0 := hI.mem_mul_eq_zero_of_mul_eq_zero hab0 ha hb hx
  have hprod : (a + x) * (b + y) = x * y := by
    calc
      (a + x) * (b + y) = a * b + a * y + x * b + x * y := by ring
      _ = x * y := by rw [hab0, hay0, hxb0, add_zero, zero_add, zero_add]
  have hne : (a + x) * (b + y) ≠ 0 := hprod ▸ hxy0
  have hmem : (a + x) * (b + y) ∈ I := hprod ▸ I.mul_mem_left x hy
  rcases hI.mem_or_mem hne hmem with haxI | hbyI
  · exact ha (by simpa using I.sub_mem haxI hx)
  · exact hb (by simpa using I.sub_mem hbyI hy)

/-- If `I` is a weakly prime ideal of a commutative ring `R` that is not prime, then the radical
of `I` equals `nilradical R`. -/
theorem IsWeaklyPrime.radical_eq_nilradical_of_not_isPrime {I : Ideal R} (hI : IsWeaklyPrime I)
    (hnp : ¬I.IsPrime) : I.radical = nilradical R := by
  rw [← I.radical_pow (n := 2) two_ne_zero, hI.pow_two_eq_bot_of_not_isPrime hnp]
  rfl

/-- Every non-prime weakly prime ideal of a commutative ring `R` is contained in `nilradical R`. -/
theorem IsWeaklyPrime.le_nilradical_of_not_isPrime {I : Ideal R} (hI : IsWeaklyPrime I)
    (hnp : ¬I.IsPrime) : I ≤ nilradical R :=
  hI.radical_eq_nilradical_of_not_isPrime hnp ▸ I.le_radical

/-- If `nilradical R` is prime and contained in `I`, then `I` is weakly prime if and only if `I`
is prime. -/
theorem isWeaklyPrime_iff_isPrime_of_nilradical_le {I : Ideal R} (hnil : (nilradical R).IsPrime)
    (hle : nilradical R ≤ I) : IsWeaklyPrime I ↔ I.IsPrime := by
  refine ⟨fun hI ↦ ?_, IsPrime.isWeaklyPrime⟩
  by_contra hnp
  exact hnp (le_antisymm (hI.le_nilradical_of_not_isPrime hnp) hle ▸ hnil)

/-- Over a reduced commutative ring, every nonzero weakly prime ideal is prime. -/
theorem IsWeaklyPrime.isPrime_of_isReduced [IsReduced R] {I : Ideal R} (hI : IsWeaklyPrime I)
    (hI₀ : I ≠ ⊥) : I.IsPrime := by
  by_contra hnp
  apply hI₀
  have hrad : I.radical = ⊥ := by
    rw [hI.radical_eq_nilradical_of_not_isPrime hnp, nilradical_eq_zero]
    rfl
  exact le_bot_iff.mp (hrad ▸ I.le_radical)

/-- Over a reduced commutative ring, a nonzero ideal is weakly prime if and only if it is prime. -/
theorem isWeaklyPrime_iff_isPrime_of_isReduced [IsReduced R] {I : Ideal R} (hI₀ : I ≠ ⊥) :
    IsWeaklyPrime I ↔ I.IsPrime :=
  ⟨fun hI ↦ hI.isPrime_of_isReduced hI₀, IsPrime.isWeaklyPrime⟩

/-- Over a nontrivial reduced commutative ring, the weakly prime ideals are precisely the prime
ideals together with `⊥`. -/
theorem isWeaklyPrime_iff_isPrime_or_eq_bot_of_isReduced [Nontrivial R] [IsReduced R]
    {I : Ideal R} : IsWeaklyPrime I ↔ I.IsPrime ∨ I = ⊥ := by
  by_cases hI₀ : I = ⊥
  · subst hI₀
    simp
  · simp [hI₀, isWeaklyPrime_iff_isPrime_of_isReduced hI₀]

end CommRing

/-! ### Characterization of local rings whose proper ideals are all weakly prime -/

section LocalRing

/-- In a commutative local semiring `(R, 𝔪)` satisfying `𝔪 ^ 2 = ⊥`, every proper ideal is weakly
prime. -/
theorem isWeaklyPrime_of_maximalIdeal_pow_two_eq_bot {R : Type*} [CommSemiring R] [IsLocalRing R]
    {I : Ideal R} (hm : IsLocalRing.maximalIdeal R ^ 2 = ⊥) (hI : I ≠ ⊤) :
    IsWeaklyPrime I := by
  refine ⟨hI, fun a b hab0 hab ↦ ?_⟩
  by_cases ha : a ∈ IsLocalRing.maximalIdeal R
  · by_cases hb : b ∈ IsLocalRing.maximalIdeal R
    · exfalso
      apply hab0
      have hmem : a * b ∈ (⊥ : Ideal R) := by
        rw [← hm, pow_two]
        exact mul_mem_mul ha hb
      rwa [Submodule.mem_bot] at hmem
    · rcases IsLocalRing.notMem_maximalIdeal.mp hb with ⟨u, rfl⟩
      exact Or.inl (by simpa using I.mul_mem_right (↑u⁻¹ : R) hab)
  · rcases IsLocalRing.notMem_maximalIdeal.mp ha with ⟨u, rfl⟩
    exact Or.inr (by simpa using I.mul_mem_left (↑u⁻¹ : R) hab)

private lemma eq_zero_of_mem_span_mul_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (hb : b ∈ IsLocalRing.maximalIdeal R) (ha : a ∈ span {a * b}) : a = 0 := by
  rcases mem_span_singleton.mp ha with ⟨r, hr⟩
  have hbr : b * r ∈ nonunits R :=
    (IsLocalRing.mem_maximalIdeal (b * r)).mp ((IsLocalRing.maximalIdeal R).mul_mem_right r hb)
  rcases IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (b * r) hbr with ⟨u, hu⟩
  have hau : a * u = 0 := by
    rw [hu, mul_sub, mul_one, ← mul_assoc, ← hr, sub_self]
  calc
    a = a * (u * ↑u⁻¹) := by simp
    _ = (a * u) * ↑u⁻¹ := (mul_assoc a u ↑u⁻¹).symm
    _ = 0 := by rw [hau, zero_mul]

/-- Anderson–Smith local ring theorem: over a commutative local ring `(R, 𝔪)`, every proper ideal
of `R` is weakly prime if and only if `𝔪 ^ 2 = ⊥`. -/
theorem forall_isWeaklyPrime_iff_maximalIdeal_pow_two_eq_bot {R : Type*} [CommRing R]
    [IsLocalRing R] :
    (∀ I : Ideal R, I ≠ ⊤ → IsWeaklyPrime I) ↔ IsLocalRing.maximalIdeal R ^ 2 = ⊥ := by
  refine ⟨fun h ↦ ?_, fun hm _ hI ↦ isWeaklyPrime_of_maximalIdeal_pow_two_eq_bot hm hI⟩
  rw [eq_bot_iff, pow_two, mul_le]
  intro a ha b hb
  rw [Submodule.mem_bot]
  by_contra hab0
  have hab_mem : a * b ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).mul_mem_right b ha
  have hspan_ne : span {a * b} ≠ ⊤ := by
    intro htop
    apply (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    refine top_unique ?_
    rw [← htop, span_singleton_le_iff_mem]
    exact hab_mem
  have hwp : IsWeaklyPrime (span {a * b}) := h (span {a * b}) hspan_ne
  rcases hwp.mem_or_mem hab0 (mem_span_singleton_self (a * b)) with ha_span | hb_span
  · have ha0 : a = 0 := eq_zero_of_mem_span_mul_of_mem_maximalIdeal hb ha_span
    exact hab0 (by rw [ha0, zero_mul])
  · have hb0 : b = 0 := eq_zero_of_mem_span_mul_of_mem_maximalIdeal ha (mul_comm a b ▸ hb_span)
    exact hab0 (by rw [hb0, mul_zero])

end LocalRing

/-! ### Trivial square-zero extensions and concrete separating witnesses -/

section Witnesses

/-- Every proper ideal of the trivial square-zero extension `TrivSqZeroExt K M` over a field `K`
is weakly prime. -/
theorem isWeaklyPrime_of_ne_top_trivSqZeroExt {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] {I : Ideal (TrivSqZeroExt K M)} (hI : I ≠ ⊤) :
    IsWeaklyPrime I := by
  refine ⟨hI, fun a b hab0 hab ↦ ?_⟩
  by_cases ha0 : a.fst = 0
  · by_cases hb0 : b.fst = 0
    · exfalso
      apply hab0
      have ha_inr : a = TrivSqZeroExt.inr a.snd := TrivSqZeroExt.ext ha0 rfl
      have hb_inr : b = TrivSqZeroExt.inr b.snd := TrivSqZeroExt.ext hb0 rfl
      rw [ha_inr, hb_inr, TrivSqZeroExt.inr_mul_inr]
    · have hb_unit : IsUnit b := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 b.fst hb0)
      rcases hb_unit with ⟨u, rfl⟩
      exact Or.inl (by simpa using I.mul_mem_right (↑u⁻¹ : TrivSqZeroExt K M) hab)
  · have ha_unit : IsUnit a := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 a.fst ha0)
    rcases ha_unit with ⟨u, rfl⟩
    exact Or.inr (by simpa using I.mul_mem_left (↑u⁻¹ : TrivSqZeroExt K M) hab)

/-- The principal ideal generated by `inr (1, 0)` in `TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` is
nonzero. -/
theorem span_inr_fst_trivSqZeroExt_ne_bot :
    span {TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2))} ≠ ⊥ := by
  intro hbot
  have hmem : TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2)) ∈
      (⊥ : Ideal (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2))) :=
    hbot ▸ mem_span_singleton_self _
  rw [Submodule.mem_bot] at hmem
  have h10 : (1 : ZMod 2) = 0 := by
    simpa using congrArg (fun z : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) ↦ z.snd.1) hmem
  exact one_ne_zero h10

/-- The principal ideal generated by `inr (1, 0)` in `TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` is
weakly prime. -/
theorem isWeaklyPrime_span_inr_fst_trivSqZeroExt :
    IsWeaklyPrime (span {TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2))}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isWeaklyPrime_of_ne_top_trivSqZeroExt (K := ZMod 2) (M := ZMod 2 × ZMod 2) ?_
  intro htop
  have h1 : (1 : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) ∈
      span {TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2))} :=
    htop ▸ Submodule.mem_top
  rcases mem_span_singleton.mp h1 with ⟨r, hr⟩
  have hfst : (1 : ZMod 2) = 0 := by
    simpa using congrArg TrivSqZeroExt.fst hr.symm
  exact one_ne_zero hfst

/-- The nonzero weakly prime ideal `span {inr (1, 0)}` in
`TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` is not prime, witnessed by `inr (0, 1) ^ 2 = 0`. -/
theorem not_isPrime_span_inr_fst_trivSqZeroExt :
    ¬(span {TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2))}).IsPrime := by
  intro hp
  let y : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) := TrivSqZeroExt.inr (0, 1)
  have hy2 : y * y ∈
      span {TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2))} := by
    simp [y]
  have hy : y ∈ span {TrivSqZeroExt.inr (R := ZMod 2) ((1 : ZMod 2), (0 : ZMod 2))} :=
    (hp.mem_or_mem hy2).elim id id
  rcases mem_span_singleton.mp hy with ⟨r, hr⟩
  have h := congrArg (fun z : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) ↦ z.snd.2) hr.symm
  simp [y] at h

/-- In `ZMod 4`, the zero ideal `⊥` is weakly prime (`isWeaklyPrime_bot`) but not prime. -/
theorem not_isPrime_bot_zmod4 : ¬(⊥ : Ideal (ZMod 4)).IsPrime := by
  intro hp
  have h22 : (2 : ZMod 4) * 2 ∈ (⊥ : Ideal (ZMod 4)) := by
    rw [Submodule.mem_bot]
    decide
  have h2 : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) :=
    (hp.mem_or_mem h22).elim id id
  rw [Submodule.mem_bot] at h2
  exact (by decide : (2 : ZMod 4) ≠ 0) h2

/-- In `ZMod 8`, the zero ideal `⊥` is weakly prime (`isWeaklyPrime_bot`) but not prime. -/
theorem not_isPrime_bot_zmod8 : ¬(⊥ : Ideal (ZMod 8)).IsPrime := by
  intro hp
  have h24 : (2 : ZMod 8) * 4 ∈ (⊥ : Ideal (ZMod 8)) := by
    rw [Submodule.mem_bot]
    decide
  rcases hp.mem_or_mem h24 with h2 | h4
  · rw [Submodule.mem_bot] at h2
    exact (by decide : (2 : ZMod 8) ≠ 0) h2
  · rw [Submodule.mem_bot] at h4
    exact (by decide : (4 : ZMod 8) ≠ 0) h4

/-- In `ZMod 8`, the ideal `span {4}` satisfies `span {4} ^ 2 = ⊥`. -/
theorem span_four_zmod8_pow_two_eq_bot : span {(4 : ZMod 8)} ^ 2 = ⊥ := by
  rw [pow_two, span_singleton_mul_span_singleton]
  have h16 : (4 : ZMod 8) * 4 = 0 := by decide
  rw [h16, span_singleton_eq_bot]

/-- In `ZMod 8`, the ideal `span {4}` is not weakly prime (even though `span {4} ^ 2 = ⊥`), since
`2 * 2 = 4 ≠ 0` with `2 ∉ span {4}`. -/
theorem not_isWeaklyPrime_span_four_zmod8 : ¬IsWeaklyPrime (span {(4 : ZMod 8)}) := by
  intro hwp
  have h22_ne : (2 : ZMod 8) * 2 ≠ 0 := by decide
  have h22_mem : (2 : ZMod 8) * 2 ∈ span {(4 : ZMod 8)} := by
    have h4 : (2 : ZMod 8) * 2 = 4 := by decide
    rw [h4]
    exact mem_span_singleton_self 4
  have h2_mem : (2 : ZMod 8) ∈ span {(4 : ZMod 8)} :=
    (hwp.mem_or_mem h22_ne h22_mem).elim id id
  rcases mem_span_singleton.mp h2_mem with ⟨r, hr⟩
  exact (by decide : ∀ r : ZMod 8, 4 * r ≠ 2) r hr.symm

/-- In `ZMod 12`, the ideal `span {4}` is not weakly prime, since `2 * 2 = 4 ≠ 0` with
`2 ∉ span {4}`. -/
theorem not_isWeaklyPrime_span_four_zmod12 : ¬IsWeaklyPrime (span {(4 : ZMod 12)}) := by
  intro hwp
  have h22_ne : (2 : ZMod 12) * 2 ≠ 0 := by decide
  have h22_mem : (2 : ZMod 12) * 2 ∈ span {(4 : ZMod 12)} := by
    have h4 : (2 : ZMod 12) * 2 = 4 := by decide
    rw [h4]
    exact mem_span_singleton_self 4
  have h2_mem : (2 : ZMod 12) ∈ span {(4 : ZMod 12)} :=
    (hwp.mem_or_mem h22_ne h22_mem).elim id id
  rcases mem_span_singleton.mp h2_mem with ⟨r, hr⟩
  exact (by decide : ∀ r : ZMod 12, 4 * r ≠ 2) r hr.symm

/-- In `ℤ`, the ideal `span {6}` (the pullback of `⊥` along `ℤ →+* ZMod 6`) is not weakly prime,
showing that kernel-guarded pullback fails without weak primality of `RingHom.ker f`. -/
theorem not_isWeaklyPrime_span_six_int : ¬IsWeaklyPrime (span {(6 : ℤ)}) := by
  intro hwp
  have h23_ne : (2 : ℤ) * 3 ≠ 0 := by decide
  have h23_mem : (2 : ℤ) * 3 ∈ span {(6 : ℤ)} := mem_span_singleton_self 6
  rcases hwp.mem_or_mem h23_ne h23_mem with h2 | h3
  · rcases mem_span_singleton.mp h2 with ⟨r, hr⟩
    omega
  · rcases mem_span_singleton.mp h3 with ⟨r, hr⟩
    omega

/-- In `ZMod 12`, the colon ideal `(⊥ : Ideal (ZMod 12)).colon {2}` is not weakly prime, showing
that right-regularity of `c` in `IsWeaklyPrime.colon_singleton` cannot be omitted. -/
theorem not_isWeaklyPrime_colon_bot_two_zmod12 :
    ¬IsWeaklyPrime ((⊥ : Ideal (ZMod 12)).colon {(2 : ZMod 12)}) := by
  intro hwp
  have h23_ne : (2 : ZMod 12) * 3 ≠ 0 := by decide
  have h23_mem : (2 : ZMod 12) * 3 ∈ (⊥ : Ideal (ZMod 12)).colon {(2 : ZMod 12)} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
    decide
  rcases hwp.mem_or_mem h23_ne h23_mem with h2 | h3
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at h2
    exact (by decide : (2 : ZMod 12) * 2 ≠ 0) h2
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at h3
    exact (by decide : (3 : ZMod 12) * 2 ≠ 0) h3

end Witnesses

end PaperLib.Ideal
