module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.LinearAlgebra.LinearMap.CyclicAtMaximal
import TauCeti.RingTheory.Localization.Module

/-!
# Locally Cyclic Modules, Endomorphism Commutativity, and Annihilator Inverses

An `R`-module `M` over a commutative semiring `R` is *cyclic at an ideal* `q` (`Module.IsCyclicAt`)
when some `m : M` generates `M` up to scalar denominators outside `q`: for every `x : M` there
exist `s ∉ q` and `a : R` such that `s • x = a • m`. It is *locally cyclic*
(`Module.IsLocallyCyclic`) when it is cyclic at every maximal ideal of `R`. Over a commutative ring
and prime ideal `p`, cyclicity at `p` is equivalent to `LocalizedModule p.primeCompl M` being a
cyclic `Localization p.primeCompl`-module
(`Module.isCyclicAt_iff_exists_span_localizedModule_eq_top`).
Over `ℤ`, the torsion direct sum `⨁ p : Nat.Primes, ZMod p.1` is locally cyclic yet neither cyclic
nor finitely generated, whereas neither `ℤ × ℤ` nor `ℚ` is locally cyclic.

Bridging `TauCeti.LinearAlgebra.LinearMap.CyclicAtMaximal`, any nonzero `R`-linear map from a
locally cyclic `R`-module over an integral domain `R` into a torsion-free `R`-module is injective
(`LinearMap.injective_of_isLocallyCyclic_of_ne_zero`), hence uniquely determined by its value at
any single nonzero vector (`LinearMap.eq_of_apply_eq_of_ne_zero`,
`LinearMap.injective_applyₗ_of_ne_zero`). When `M`
itself is torsion-free and locally cyclic over a domain `R`, any two `R`-linear endomorphisms of
`M` commute (`Module.End.commute_of_isLocallyCyclic`), endowing `Module.End R M` with a canonical
`CommRing` structure (`Module.End.commRingOfIsLocallyCyclic`) without zero divisors (and an
integral domain structure iff `Nontrivial M`).

Finally, we extend `TauCeti.LinearAlgebra.LinearMap.Cardinality` with the composite-kernel
counting formula `Nat.card (ker (g.comp f)) = Nat.card ↥(range f ⊓ ker g) * Nat.card (ker f)`,
kernel-cardinality divisibility, and `[Finite M]`-guarded equal-cardinality pigeonhole bijectivity
equivalences (together with an infinite-module sharpness witness on `ℤ`), and extend
`TauCeti.LinearAlgebra.Isomorphisms` (`LinearMap.exists_comp_eq_lsmul_of_mem_annihilator`) with
unique scalar-annihilator inverses under `IsSMulRegular M (b * c)`, a compiling counterexample
showing `IsSMulRegular N (b * c)` alone does not suffice, and the canonical away-localization
linear equivalence `LinearMap.localizedAwayEquivOfMemAnnihilator`.

## Main declarations

* `Module.IsCyclicAt`, `Module.IsLocallyCyclic`: cyclicity at an ideal `q` and local cyclicity at
  every maximal ideal of `R`.
* `Module.isCyclicAt_iff_exists_span_localizedModule_eq_top`: equivalence between `IsCyclicAt R p M`
  and cyclicity of `LocalizedModule p.primeCompl M` over `Localization p.primeCompl`.
* `Module.instIsLocallyCyclicIntDirectSumPrimesZMod`, `Module.not_isLocallyCyclic_int_prod`,
  `Module.not_isLocallyCyclic_int_rat`: non-vacuity and sharpness witnesses over `ℤ`.
* `LinearMap.injective_of_isLocallyCyclic_of_ne_zero`, `LinearMap.eq_of_apply_eq_of_ne_zero`,
  `LinearMap.injective_applyₗ_of_ne_zero`: homomorphism rigidity on locally cyclic modules.
* `Module.End.commute_of_isLocallyCyclic`, `Module.End.commRingOfIsLocallyCyclic`,
  `Module.End.instNoZeroDivisorsOfIsLocallyCyclic`, `Module.End.isDomain_iff_nontrivial`:
  commutativity and domain structure of `Module.End R M`.
* `LinearMap.card_ker_comp_eq_card_inf_mul_card_ker`,
  `LinearMap.injective_iff_surjective_of_card_eq`: composite-kernel cardinality and finite
  equal-cardinality bijectivity.
* `LinearMap.existsUnique_comp_eq_lsmul_of_mem_annihilator`,
  `LinearMap.localizedAwayEquivOfMemAnnihilator`: unique scalar-annihilator inverses and
  away-localization linear equivalence.
-/

public section
/-! ### Cyclicity at an ideal and locally cyclic modules -/

namespace Module

/-- An `R`-module `M` is *cyclic at an ideal* `q` of `R` if there exists `m : M` such that every
`x : M` satisfies `s • x = a • m` for some `s ∉ q` and `a : R`. -/
@[expose]
def IsCyclicAt (R : Type*) [CommSemiring R] (q : Ideal R)
    (M : Type*) [AddCommMonoid M] [Module R M] : Prop :=
  ∃ m : M, ∀ x : M, ∃ s ∉ q, ∃ a : R, s • x = a • m

/-- An `R`-module `M` is *locally cyclic* if it is cyclic at every maximal ideal of `R`. -/
class IsLocallyCyclic (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Cyclicity of `M` at each maximal ideal `q` of `R`. -/
  isCyclicAt_of_isMaximal : ∀ ⦃q : Ideal R⦄, q.IsMaximal → IsCyclicAt R q M

section CommSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Unfolding characterization of `Module.IsCyclicAt`. -/
theorem isCyclicAt_def (q : Ideal R) :
    IsCyclicAt R q M ↔ ∃ m : M, ∀ x : M, ∃ s ∉ q, ∃ a : R, s • x = a • m := Iff.rfl

/-- Equational characterization of `Module.IsCyclicAt` for an implicit ideal `q`. -/
@[grind =]
theorem isCyclicAt_iff {q : Ideal R} :
    IsCyclicAt R q M ↔ ∃ m : M, ∀ x : M, ∃ s ∉ q, ∃ a : R, s • x = a • m := Iff.rfl

/-- Unfolding characterization of `Module.IsLocallyCyclic`. -/
@[grind =]
theorem isLocallyCyclic_iff :
    IsLocallyCyclic R M ↔ ∀ ⦃q : Ideal R⦄, q.IsMaximal → IsCyclicAt R q M :=
  ⟨fun h ↦ h.isCyclicAt_of_isMaximal, fun h ↦ ⟨h⟩⟩

/-- Cyclicity at `q` forces `q` to be a proper ideal (`q ≠ ⊤`), witnessed at `0 : M`. -/
theorem IsCyclicAt.ne_top {q : Ideal R} (h : IsCyclicAt R q M) : q ≠ ⊤ := by
  obtain ⟨_, hm⟩ := h; obtain ⟨s, hs, _⟩ := hm 0; rintro rfl; exact hs Submodule.mem_top

/-- No module is cyclic at the unit ideal `⊤`. -/
@[simp]
theorem not_isCyclicAt_top : ¬ IsCyclicAt R (⊤ : Ideal R) M := fun h ↦ h.ne_top rfl

/-- Any subsingleton module is cyclic at every proper ideal `q ≠ ⊤`. -/
theorem isCyclicAt_of_subsingleton [Subsingleton M] {q : Ideal R} (hq : q ≠ ⊤) :
    IsCyclicAt R q M :=
  ⟨0, fun _ ↦ ⟨1, fun h1 ↦ hq ((Ideal.eq_top_iff_one q).mpr h1), 0, Subsingleton.elim _ _⟩⟩

/-- The base semiring `R` is cyclic at every proper ideal `q ≠ ⊤`. -/
theorem isCyclicAt_self {q : Ideal R} (hq : q ≠ ⊤) : IsCyclicAt R q R :=
  ⟨1, fun x ↦ ⟨1, fun h1 ↦ hq ((Ideal.eq_top_iff_one q).mpr h1), x, by simp⟩⟩

/-- The base semiring `R` is cyclic at an ideal `q` if and only if `q ≠ ⊤`. -/
@[simp, grind =]
theorem isCyclicAt_self_iff {q : Ideal R} : IsCyclicAt R q R ↔ q ≠ ⊤ :=
  ⟨IsCyclicAt.ne_top, isCyclicAt_self⟩

/-- Every commutative semiring is locally cyclic as a module over itself. -/
instance instIsLocallyCyclicSelf : IsLocallyCyclic R R where
  isCyclicAt_of_isMaximal _ hq := isCyclicAt_self hq.ne_top

/-- Every subsingleton module is locally cyclic. -/
instance instIsLocallyCyclicOfSubsingleton [Subsingleton M] : IsLocallyCyclic R M where
  isCyclicAt_of_isMaximal _ hq := isCyclicAt_of_subsingleton hq.ne_top

/-- Cyclicity at `q` descends along surjective `R`-linear maps. -/
theorem IsCyclicAt.of_surjective {q : Ideal R} (h : IsCyclicAt R q M)
    {f : M →ₗ[R] N} (hf : Function.Surjective f) : IsCyclicAt R q N := by
  obtain ⟨m, hm⟩ := h
  refine ⟨f m, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨s, hs, a, ha⟩ := hm x
  exact ⟨s, hs, a, by rw [← map_smul, ha, map_smul]⟩

/-- Local cyclicity descends along surjective `R`-linear maps. -/
theorem IsLocallyCyclic.of_surjective [IsLocallyCyclic R M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsLocallyCyclic R N where
  isCyclicAt_of_isMaximal _ hq :=
    (IsLocallyCyclic.isCyclicAt_of_isMaximal (M := M) hq).of_surjective hf

/-- Any globally cyclic module (`Submodule.span R {m} = ⊤`) is cyclic at every proper ideal
`q ≠ ⊤`. -/
theorem IsCyclicAt.of_span_singleton_eq_top {q : Ideal R} (hq : q ≠ ⊤) {m : M}
    (hm : Submodule.span R {m} = ⊤) : IsCyclicAt R q M := by
  have h1 : (1 : R) ∉ q := fun h1 ↦ hq ((Ideal.eq_top_iff_one q).mpr h1)
  refine ⟨m, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span R {m} := hm ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨1, h1, a, one_smul R (a • m)⟩

/-- Any globally cyclic module (`Submodule.span R {m} = ⊤`) is locally cyclic. -/
theorem IsLocallyCyclic.of_span_singleton_eq_top {m : M}
    (hm : Submodule.span R {m} = ⊤) : IsLocallyCyclic R M where
  isCyclicAt_of_isMaximal _ hq := IsCyclicAt.of_span_singleton_eq_top hq.ne_top hm

end CommSemiring

section QuotientAndLocalization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every cyclic quotient `R ⧸ I` of a commutative ring by an ideal `I` is locally cyclic. -/
instance instIsLocallyCyclicQuotient (I : Ideal R) : IsLocallyCyclic R (R ⧸ I) :=
  IsLocallyCyclic.of_surjective (Submodule.mkQ I) (Submodule.Quotient.mk_surjective I)

/-- Over a commutative ring `R` and prime ideal `p`, `M` is cyclic at `p` if and only if
`LocalizedModule p.primeCompl M` is a cyclic `Localization p.primeCompl`-module. -/
theorem isCyclicAt_iff_exists_span_localizedModule_eq_top (p : Ideal R) [p.IsPrime] :
    IsCyclicAt R p M ↔ ∃ z : LocalizedModule p.primeCompl M,
      Submodule.span (Localization p.primeCompl) {z} = ⊤ := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨LocalizedModule.mk m 1, eq_top_iff.mpr fun w _ ↦ ?_⟩
    induction w using LocalizedModule.induction_on with
    | h x t =>
      obtain ⟨s, hs, a, ha⟩ := hm x
      let s' : p.primeCompl := ⟨s, hs⟩
      refine Submodule.mem_span_singleton.mpr ⟨Localization.mk a (s' * t), ?_⟩
      rw [LocalizedModule.mk_smul_mk, mul_one, ← ha]
      exact LocalizedModule.mk_cancel_common_left s' t x
  · rintro ⟨z, hz⟩
    induction z using LocalizedModule.induction_on with
    | h m u =>
      refine ⟨m, fun x ↦ ?_⟩
      have hx : LocalizedModule.mk x 1 ∈
          Submodule.span (Localization p.primeCompl) {LocalizedModule.mk m u} :=
        hz ▸ Submodule.mem_top
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hx
      induction q using Localization.induction_on with
      | H data =>
        rcases data with ⟨b, v⟩
        obtain ⟨w, hw⟩ := LocalizedModule.mk_eq.mp (by simpa [LocalizedModule.mk_smul_mk] using hq)
        refine ⟨(w : R) * ((v : R) * (u : R)), (w * (v * u)).2, (w : R) * b, ?_⟩
        have hw' : (w : R) • (1 : R) • b • m = (w : R) • ((v : R) * (u : R)) • x := hw
        simpa [mul_smul, mul_assoc] using hw'.symm

end QuotientAndLocalization

/-! ### Non-vacuity and sharpness witnesses over `ℤ` -/

section IntWitnesses

open scoped DirectSum

private theorem intCast_zsmul_zmod_self (n : ℕ) (y : ZMod n) : (n : ℤ) • y = 0 := by
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private theorem comp_prod_smul_eq_zero (S : Finset Nat.Primes)
    (x : ⨁ p : Nat.Primes, ZMod p.1) (p : Nat.Primes)
    (hmem : DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p x ≠ 0 → p ∈ S) :
    DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p
      ((∏ r ∈ S, (r.1 : ℤ)) • x) = 0 := by
  rw [map_smul]
  by_cases hxp : DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p x = 0
  · rw [hxp, smul_zero]
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ (r.1 : ℤ)) (hmem hxp)
    rw [hk, mul_comm, mul_smul, intCast_zsmul_zmod_self p.1, smul_zero]

private theorem isMaximal_int_span_two : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ by rw [Ideal.mem_span_singleton] at h1; omega, fun J x hle hxnot hxJ ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at hxnot
  have hmod : x - (x / 2) * 2 = 1 := by omega
  have h2J : (2 : ℤ) ∈ J := hle (Ideal.mem_span_singleton_self 2)
  rw [← hmod]
  exact J.sub_mem hxJ (J.mul_mem_left (x / 2) h2J)

private theorem isCyclicAt_int_directSum_primes_zmod (q : Ideal ℤ) [hq : q.IsPrime] :
    IsCyclicAt ℤ q (⨁ p : Nat.Primes, ZMod p.1) := by
  classical
  have hcoprime : ∀ {p₁ p₂ : Nat.Primes}, p₁ ≠ p₂ → (p₁.1 : ℤ) ∈ q → (p₂.1 : ℤ) ∉ q := by
    intro p₁ p₂ hne hp₁ hp₂
    have hcop : Nat.Coprime p₁.1 p₂.1 :=
      (Nat.coprime_primes p₁.2 p₂.2).mpr (Subtype.val_injective.ne hne)
    have hbez : (1 : ℤ) = (p₁.1 : ℤ) * Nat.gcdA p₁.1 p₂.1 + (p₂.1 : ℤ) * Nat.gcdB p₁.1 p₂.1 := by
      have hg := Nat.gcd_eq_gcd_ab p₁.1 p₂.1; rw [hcop.gcd_eq_one] at hg; simpa using hg
    have h1q : (1 : ℤ) ∈ q := hbez ▸ q.add_mem (q.mul_mem_right _ hp₁) (q.mul_mem_right _ hp₂)
    exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1q)
  by_cases hex : ∃ p₀ : Nat.Primes, (p₀.1 : ℤ) ∈ q
  · obtain ⟨p₀, hp₀⟩ := hex
    let m : ⨁ p : Nat.Primes, ZMod p.1 := DirectSum.lof ℤ Nat.Primes (fun p ↦ ZMod p.1) p₀ 1
    refine ⟨m, fun x ↦ ?_⟩
    let S : Finset Nat.Primes := x.support.erase p₀
    let s : ℤ := ∏ p ∈ S, (p.1 : ℤ)
    have hs : s ∉ q :=
      show s ∈ q.primeCompl from prod_mem fun p hp ↦
        hcoprime (Ne.symm (Finset.mem_erase.mp hp).1) hp₀
    have : NeZero p₀.1 := ⟨p₀.2.ne_zero⟩
    let comp := DirectSum.component ℤ Nat.Primes (fun r : Nat.Primes ↦ ZMod r.1)
    let a : ℤ := (comp p₀ (s • x)).val
    refine ⟨s, hs, a, DirectSum.ext_iff.mpr fun p ↦ ?_⟩
    change comp p (s • x) = comp p (a • m)
    by_cases hp : p = p₀
    · subst hp
      have hm1 : comp p (a • m) = a • (1 : ZMod p.1) := by
        rw [map_smul]; refine congrArg (a • ·) ?_
        change DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p
          (DirectSum.lof ℤ Nat.Primes (fun r ↦ ZMod r.1) p 1) = 1
        rw [DirectSum.component.of, dite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rw [hm1, zsmul_eq_mul, mul_one]
      simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hm0 : comp p (a • m) = 0 := by
        rw [map_smul, show comp p m = 0 by
          change DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p
            (DirectSum.lof ℤ Nat.Primes (fun r ↦ ZMod r.1) p₀ 1) = 0
          rw [DirectSum.component.of, dite_eq_right_iff.mpr fun h ↦ (hp h.symm).elim], smul_zero]
      rw [hm0]
      exact comp_prod_smul_eq_zero S x p fun hxp ↦
        Finset.mem_erase.mpr ⟨hp, DFinsupp.mem_support_iff.mpr hxp⟩
  · push Not at hex
    refine ⟨0, fun x ↦ ⟨∏ p ∈ x.support, (p.1 : ℤ),
      show (∏ p ∈ x.support, (p.1 : ℤ)) ∈ q.primeCompl from prod_mem fun p _ ↦ hex p, 0,
      DirectSum.ext_iff.mpr fun p ↦ ?_⟩⟩
    change DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p
      ((∏ r ∈ x.support, (r.1 : ℤ)) • x) =
      DirectSum.component ℤ Nat.Primes (fun r ↦ ZMod r.1) p ((0 : ℤ) • 0)
    rw [smul_zero, map_zero]
    exact comp_prod_smul_eq_zero x.support x p DFinsupp.mem_support_iff.mpr

/-- The direct sum `⨁ p : Nat.Primes, ZMod p.1` over all rational primes is locally cyclic as a
`ℤ`-module. -/
scoped instance instIsLocallyCyclicIntDirectSumPrimesZMod :
    IsLocallyCyclic ℤ (⨁ p : Nat.Primes, ZMod p.1) where
  isCyclicAt_of_isMaximal q hq :=
    have := hq.isPrime
    isCyclicAt_int_directSum_primes_zmod q

/-- `⨁ p : Nat.Primes, ZMod p.1` is not finitely generated over `ℤ`. -/
theorem not_finite_int_directSum_primes_zmod :
    ¬ Module.Finite ℤ (⨁ p : Nat.Primes, ZMod p.1) := by
  classical
  rintro ⟨⟨G, hG⟩⟩
  let bound : ℕ := G.sup fun g ↦ g.support.sup Subtype.val
  obtain ⟨q, hq_gt, hq_prime⟩ := Nat.exists_infinite_primes (bound + 1)
  let q₀ : Nat.Primes := ⟨q, hq_prime⟩
  have hle : Submodule.span ℤ (G : Set (⨁ p : Nat.Primes, ZMod p.1)) ≤
      LinearMap.ker (DirectSum.component ℤ Nat.Primes (fun p ↦ ZMod p.1) q₀) := by
    rw [Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_contra hne
    have hq_supp : q₀ ∈ g.support := DFinsupp.mem_support_iff.mpr hne
    have hle1 : q ≤ g.support.sup Subtype.val := Finset.le_sup (f := Subtype.val) hq_supp
    have hle2 : g.support.sup Subtype.val ≤ bound :=
      Finset.le_sup (f := fun x : (⨁ p : Nat.Primes, ZMod p.1) ↦ x.support.sup Subtype.val) hg
    omega
  have : Fact q₀.1.Prime := ⟨hq_prime⟩
  have h1 : DirectSum.component ℤ Nat.Primes (fun p ↦ ZMod p.1) q₀
      (DirectSum.lof ℤ Nat.Primes (fun p ↦ ZMod p.1) q₀ 1) = 0 :=
    LinearMap.mem_ker.mp (hle (hG ▸ Submodule.mem_top))
  rw [DirectSum.component.of, dite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h1
  exact one_ne_zero h1

/-- Although `⨁ p : Nat.Primes, ZMod p.1` is locally cyclic over `ℤ`, no single element spans it
over `ℤ`. -/
theorem span_singleton_ne_top_int_directSum_primes_zmod (z : ⨁ p : Nat.Primes, ZMod p.1) :
    Submodule.span ℤ {z} ≠ ⊤ :=
  fun htop ↦ not_finite_int_directSum_primes_zmod ⟨⟨{z}, by simpa using htop⟩⟩

/-- Rank-two free abelian group `ℤ × ℤ` is not cyclic at the maximal ideal `(2)` of `ℤ`. -/
theorem not_isCyclicAt_int_span_two_prod :
    ¬ IsCyclicAt ℤ (Ideal.span {(2 : ℤ)}) (ℤ × ℤ) := by
  rintro ⟨⟨m₁, m₂⟩, hm⟩
  obtain ⟨s₁, hs₁, a₁, ha₁⟩ := hm (1, 0)
  obtain ⟨s₂, hs₂, a₂, ha₂⟩ := hm (0, 1)
  have hs₁0 : s₁ ≠ 0 := fun h0 ↦ hs₁ (h0 ▸ Ideal.zero_mem _)
  have hs₂0 : s₂ ≠ 0 := fun h0 ↦ hs₂ (h0 ▸ Ideal.zero_mem _)
  have h11 : s₁ = a₁ * m₁ := by simpa using congrArg Prod.fst ha₁
  have h12 : (0 : ℤ) = a₁ * m₂ := by simpa using congrArg Prod.snd ha₁
  have h22 : s₂ = a₂ * m₂ := by simpa using congrArg Prod.snd ha₂
  have ha₁0 : a₁ ≠ 0 := fun h0 ↦ hs₁0 (by simp [h11, h0])
  have hm₂0 : m₂ = 0 := (mul_eq_zero.mp h12.symm).resolve_left ha₁0
  exact hs₂0 (by simp [h22, hm₂0])

/-- Rank-two free abelian group `ℤ × ℤ` is not locally cyclic over `ℤ`. -/
theorem not_isLocallyCyclic_int_prod : ¬ IsLocallyCyclic ℤ (ℤ × ℤ) :=
  fun hloc ↦ not_isCyclicAt_int_span_two_prod (hloc.isCyclicAt_of_isMaximal isMaximal_int_span_two)

/-- The additive group `ℚ` of rational numbers is not locally cyclic over `ℤ` (fails cyclicity at
the maximal ideal `(2)`). -/
theorem not_isLocallyCyclic_int_rat : ¬ IsLocallyCyclic ℤ ℚ := by
  intro hloc
  obtain ⟨m, hm⟩ := hloc.isCyclicAt_of_isMaximal isMaximal_int_span_two
  by_cases hm0 : m = 0
  · obtain ⟨s, hs, a, ha⟩ := hm 1
    have hs0 : (s : ℚ) = 0 := by simpa [hm0, zsmul_eq_mul] using ha
    exact hs (Int.cast_eq_zero.mp hs0 ▸ Ideal.zero_mem _)
  · obtain ⟨s, hs, a, ha⟩ := hm (m / 2)
    have hq : (s : ℚ) * (m / 2) = (a : ℚ) * m := by simpa [zsmul_eq_mul] using ha
    have hq2 : (s : ℚ) * m = (2 * a : ℚ) * m := by
      calc (s : ℚ) * m = 2 * ((s : ℚ) * (m / 2)) := by ring
        _ = (2 * a : ℚ) * m := by rw [hq]; ring
    have hscast : (s : ℚ) = ((2 * a : ℤ) : ℚ) := by simpa using mul_right_cancel₀ hm0 hq2
    have hs2 : s = 2 * a := Int.cast_injective hscast
    exact hs (Ideal.mem_span_singleton.mpr ⟨a, hs2⟩)

end IntWitnesses

end Module

/-! ### Homomorphism rigidity and endomorphism commutativity on locally cyclic modules -/

namespace LinearMap

section LocallyCyclicRigidity

variable {R M N : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.IsLocallyCyclic R M]
  [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N]

/-- Bridging `LinearMap.injective_of_ne_zero_of_forall_isMaximal_exists_smul_eq_smul`: over an
integral domain `R`, every nonzero `R`-linear map from a locally cyclic `R`-module into a
torsion-free `R`-module is injective. -/
theorem injective_of_isLocallyCyclic_of_ne_zero {f : M →ₗ[R] N} (hf : f ≠ 0) :
    Function.Injective f :=
  injective_of_ne_zero_of_forall_isMaximal_exists_smul_eq_smul f hf fun _ hq ↦
    Module.IsLocallyCyclic.isCyclicAt_of_isMaximal hq

/-- Two `R`-linear maps from a locally cyclic module `M` over a domain `R` into a torsion-free
module `N` that agree at a single nonzero element `x₀ ≠ 0` are equal. -/
theorem eq_of_apply_eq_of_ne_zero {x₀ : M} (hx₀ : x₀ ≠ 0) {f g : M →ₗ[R] N}
    (hfg : f x₀ = g x₀) : f = g := by
  by_contra hne
  exact hx₀ (injective_of_isLocallyCyclic_of_ne_zero (sub_ne_zero.mpr hne) (by simp [hfg]))

/-- Evaluation `LinearMap.applyₗ x₀ : (M →ₗ[R] N) →ₗ[R] N` at any nonzero element `x₀ ≠ 0` of a
locally cyclic module over a domain into a torsion-free module is injective. -/
theorem injective_applyₗ_of_ne_zero {x₀ : M} (hx₀ : x₀ ≠ 0) :
    Function.Injective (LinearMap.applyₗ x₀ : (M →ₗ[R] N) →ₗ[R] N) :=
  fun _ _ hfg ↦ eq_of_apply_eq_of_ne_zero hx₀ hfg

end LocallyCyclicRigidity

end LinearMap

namespace Module.End

section Commutativity

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.IsLocallyCyclic R M] [Module.IsTorsionFree R M]

/-- Any two `R`-linear endomorphisms of a torsion-free locally cyclic module `M` over an integral
domain `R` commute. -/
theorem commute_of_isLocallyCyclic (f g : Module.End R M) : Commute f g := by
  by_cases hsub : Subsingleton M
  · exact Subsingleton.elim (f * g) (g * f)
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
    obtain ⟨q, hq⟩ := Ideal.exists_maximal R
    obtain ⟨m, hm⟩ := Module.IsLocallyCyclic.isCyclicAt_of_isMaximal (R := R) (M := M) hq
    have hm0 : m ≠ 0 := fun hm0 ↦ by
      obtain ⟨s, hs, a, ha⟩ := hm x₀
      rw [hm0, smul_zero] at ha
      exact hx₀ ((smul_eq_zero.mp ha).resolve_left fun h0 ↦ hs (h0 ▸ q.zero_mem))
    obtain ⟨s₁, hs₁, a₁, ha₁⟩ := hm (f m)
    obtain ⟨s₂, hs₂, a₂, ha₂⟩ := hm (g m)
    have hs₁0 : s₁ ≠ 0 := fun h0 ↦ hs₁ (h0 ▸ q.zero_mem)
    have hs₂0 : s₂ ≠ 0 := fun h0 ↦ hs₂ (h0 ▸ q.zero_mem)
    have hsmul : (s₁ * s₂) • (f (g m)) = (s₁ * s₂) • (g (f m)) := by
      calc
        (s₁ * s₂) • f (g m) = s₁ • f (s₂ • g m) := by rw [mul_smul, map_smul]
        _ = s₁ • f (a₂ • m) := by rw [ha₂]
        _ = a₂ • (s₁ • f m) := by rw [map_smul, smul_comm]
        _ = (a₂ * a₁) • m := by rw [ha₁, mul_smul]
        _ = (a₁ * a₂) • m := by rw [mul_comm]
        _ = a₁ • (s₂ • g m) := by rw [mul_smul, ha₂]
        _ = s₂ • g (a₁ • m) := by rw [smul_comm, map_smul]
        _ = s₂ • g (s₁ • f m) := by rw [ha₁]
        _ = (s₁ * s₂) • g (f m) := by rw [map_smul, ← mul_smul, mul_comm]
    have hfgm : (f * g) m = (g * f) m :=
      smul_right_injective M (mul_ne_zero hs₁0 hs₂0) hsmul
    exact LinearMap.eq_of_apply_eq_of_ne_zero hm0 hfgm

end Commutativity

end Module.End

namespace LinearMap

section Commutativity

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.IsLocallyCyclic R M] [Module.IsTorsionFree R M]

/-- `LinearMap.comp` version of `Module.End.commute_of_isLocallyCyclic`. -/
theorem comp_comm_of_isLocallyCyclic (f g : M →ₗ[R] M) : f ∘ₗ g = g ∘ₗ f :=
  Module.End.commute_of_isLocallyCyclic f g

end Commutativity

end LinearMap

namespace Module.End

section Commutativity

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.IsLocallyCyclic R M] [Module.IsTorsionFree R M]

/-- The endomorphism ring of a torsion-free locally cyclic module over a domain has no zero
divisors. -/
scoped instance instNoZeroDivisorsOfIsLocallyCyclic : NoZeroDivisors (Module.End R M) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hf, hg⟩
    obtain ⟨x, hfx⟩ : ∃ x : M, f x ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (LinearMap.ext hall)
    have hx0 : x ≠ 0 := fun h0 ↦ hfx (by simp [h0])
    have hgx : g x ≠ 0 :=
      fun hgx0 ↦ hx0 (LinearMap.injective_of_isLocallyCyclic_of_ne_zero hg (by simp [hgx0]))
    have hfgx : f (g x) ≠ 0 :=
      fun hfgx0 ↦ hgx (LinearMap.injective_of_isLocallyCyclic_of_ne_zero hf (by simp [hfgx0]))
    exact hfgx (by simpa using DFunLike.congr_fun hfg x)

/-- Canonical `CommRing` structure on `Module.End R M` for a torsion-free locally cyclic module `M`
over a domain `R`, extending the standard `Ring (Module.End R M)` structure. -/
@[expose, instance_reducible]
def commRingOfIsLocallyCyclic : CommRing (Module.End R M) where
  __ := (inferInstance : Ring (Module.End R M))
  mul_comm f g := commute_of_isLocallyCyclic f g

/-- The underlying `Ring` projection of `Module.End.commRingOfIsLocallyCyclic` coincides with the
canonical `Ring (Module.End R M)` instance. -/
theorem commRingOfIsLocallyCyclic_def :
    (commRingOfIsLocallyCyclic (R := R) (M := M)).toRing =
      (inferInstance : Ring (Module.End R M)) :=
  rfl

/-- `Module.End R M` is a domain if and only if `M` is nontrivial. -/
theorem isDomain_iff_nontrivial : IsDomain (Module.End R M) ↔ Nontrivial M := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨fun ⟨_, hnt⟩ ↦ ?_, fun hnt ↦ ⟨inferInstance, ?_⟩⟩
  · obtain ⟨f, g, hfg⟩ := hnt
    obtain ⟨x, hx⟩ : ∃ x : M, f x ≠ g x := by
      by_contra hall; push Not at hall; exact hfg (LinearMap.ext hall)
    exact ⟨⟨x, 0, fun h0 ↦ hx (by simp [h0])⟩⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact ⟨⟨1, 0, fun h10 ↦ hx (by simpa using DFunLike.congr_fun h10 x)⟩⟩

/-- When `M` is nontrivial, torsion-free, and locally cyclic over a domain `R`, `Module.End R M` is
a domain. -/
theorem isDomain_of_isLocallyCyclic [Nontrivial M] : IsDomain (Module.End R M) :=
  isDomain_iff_nontrivial.mpr ‹_›

end Commutativity

end Module.End

/-! ### Composite kernel cardinality, finite equal-cardinality bijectivity, and scalar inverses -/

namespace LinearMap

section Cardinality

variable {R R₂ R₃ M N P : Type*} [Semiring R] [Semiring R₂] [Semiring R₃]
  {τ₁₂ : R →+* R₂} {τ₂₃ : R₂ →+* R₃} {τ₁₃ : R →+* R₃}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R₂ N] [AddCommGroup P] [Module R₃ P]

/-- Extending `LinearMap.card_eq_card_range_mul_card_ker`: for composable semilinear maps `f` and
`g`, the cardinality of `ker (g.comp f)` equals `Nat.card ↥(range f ⊓ ker g) * Nat.card (ker f)`
(holding for both finite and infinite modules via `Nat.card = 0`). -/
theorem card_ker_comp_eq_card_inf_mul_card_ker [RingHomSurjective τ₁₂]
    [RingHomCompTriple τ₁₂ τ₂₃ τ₁₃] (f : M →ₛₗ[τ₁₂] N) (g : N →ₛₗ[τ₂₃] P) :
    Nat.card (ker (g.comp f)) = Nat.card ↥(range f ⊓ ker g) * Nat.card (ker f) := by
  let K : AddSubgroup M := (g.comp f).toAddMonoidHom.ker
  let ψ : K →+ N := f.toAddMonoidHom.comp K.subtype
  have hcard : Nat.card K = Nat.card ψ.range * Nat.card ψ.ker := by
    rw [← AddSubgroup.card_ker_mul_card_range ψ, mul_comm]
  have eK : ↥(ker (g.comp f)) ≃ ↥K := Equiv.refl _
  have eRange : ↥ψ.range ≃ ↥(range f ⊓ ker g) :=
    Equiv.subtypeEquivRight fun y ↦ by
      simp only [AddMonoidHom.mem_range, Subtype.exists, Submodule.mem_inf, mem_range, mem_ker]
      refine ⟨fun ⟨m, hm, hfm⟩ ↦ ⟨⟨m, hfm⟩, ?_⟩, fun ⟨⟨m, hfm⟩, hgy⟩ ↦ ⟨m, ?_, hfm⟩⟩
      · have hm' : g (f m) = 0 := hm; have hfm' : f m = y := hfm; exact hfm' ▸ hm'
      · change g (f m) = 0; exact hfm.symm ▸ hgy
  have eKer : ↥ψ.ker ≃ ↥(ker f) :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun x ↦ ⟨⟨x.1, by simp [K, AddMonoidHom.mem_ker, mem_ker.mp x.2]⟩, x.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr eK, hcard, Nat.card_congr eRange, Nat.card_congr eKer]

/-- For composable semilinear maps `f` and `g`, `Nat.card (ker f)` divides
`Nat.card (ker (g.comp f))`. -/
theorem card_ker_dvd_card_ker_comp [RingHomSurjective τ₁₂] [RingHomCompTriple τ₁₂ τ₂₃ τ₁₃]
    (f : M →ₛₗ[τ₁₂] N) (g : N →ₛₗ[τ₂₃] P) :
    Nat.card (ker f) ∣ Nat.card (ker (g.comp f)) :=
  ⟨Nat.card ↥(range f ⊓ ker g), by rw [card_ker_comp_eq_card_inf_mul_card_ker, mul_comm]⟩

/-- When `M` is finite and `Nat.card M = Nat.card N`, `ker f = ⊥` if and only if `range f = ⊤`
(proved via `LinearMap.card_eq_card_range_mul_card_ker`). -/
theorem ker_eq_bot_iff_range_eq_top_of_card_eq [RingHomSurjective τ₁₂] [Finite M]
    (f : M →ₛₗ[τ₁₂] N) (hcard : Nat.card M = Nat.card N) :
    ker f = ⊥ ↔ range f = ⊤ := by
  have hposN : 0 < Nat.card N := hcard ▸ Nat.card_pos
  have : Finite N := Nat.finite_of_card_ne_zero hposN.ne'
  have hmul : Nat.card N = Nat.card (range f) * Nat.card (ker f) :=
    hcard.symm.trans (card_eq_card_range_mul_card_ker f)
  constructor
  · intro hker
    have hker1 : Nat.card (ker f) = 1 := hker ▸ Nat.card_unique
    rw [hker1, mul_one] at hmul
    classical
    let _ := Fintype.ofFinite N; let _ := Fintype.ofFinite ↥(range f)
    refine eq_top_iff.mpr fun y _ ↦ by_contra fun hy ↦ ?_
    have hlt : Fintype.card ↥(range f) < Fintype.card N :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        fun hsurj ↦ hy (let ⟨z, hz⟩ := hsurj y; hz ▸ z.2)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
    omega
  · intro hran
    have hranN : Nat.card (range f) = Nat.card N := by
      rw [hran]; exact Nat.card_congr (Equiv.Set.univ N)
    rw [hranN] at hmul
    have hker1 : Nat.card (ker f) = 1 :=
      Nat.eq_of_mul_eq_mul_left hposN (by simpa [mul_comm] using hmul.symm)
    rw [eq_bot_iff]
    intro x hx
    have hsub : Subsingleton (ker f) := Finite.card_le_one_iff_subsingleton.mp hker1.le
    exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)

/-- When `M` is finite and `Nat.card M = Nat.card N`, a semilinear map `f : M →ₛₗ[τ₁₂] N` is
injective if and only if it is surjective. -/
theorem injective_iff_surjective_of_card_eq [Finite M] (f : M →ₛₗ[τ₁₂] N)
    (hcard : Nat.card M = Nat.card N) :
    Function.Injective f ↔ Function.Surjective f := by
  have hpos : 0 < Nat.card N := hcard ▸ Nat.card_pos
  have : Finite N := Nat.finite_of_card_ne_zero hpos.ne'
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite N
  exact Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard))

/-- When `M` is finite and `Nat.card M = Nat.card N`, a semilinear map `f : M →ₛₗ[τ₁₂] N` is
bijective if and only if it is injective. -/
theorem bijective_iff_injective_of_card_eq [Finite M] (f : M →ₛₗ[τ₁₂] N)
    (hcard : Nat.card M = Nat.card N) :
    Function.Bijective f ↔ Function.Injective f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (injective_iff_surjective_of_card_eq f hcard).mp h⟩⟩

/-- Sharpness of `[Finite M]` in `LinearMap.injective_iff_surjective_of_card_eq`: on the infinite
module `ℤ`, `Nat.card ℤ = Nat.card ℤ` (`= 0`), yet doubling is injective without being
surjective. -/
theorem exists_injective_not_surjective_int_of_card_eq :
    ∃ f : ℤ →ₗ[ℤ] ℤ, Nat.card ℤ = Nat.card ℤ ∧ Function.Injective f ∧ ¬ Function.Surjective f :=
  ⟨lsmul ℤ ℤ 2, rfl, fun _ _ hab ↦ by change (2 : ℤ) * _ = 2 * _ at hab; omega,
    fun hsurj ↦ let ⟨k, hk⟩ := hsurj 1; by change (2 : ℤ) * k = 1 at hk; omega⟩

end Cardinality

section AnnihilatorInverses

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Upgrading `LinearMap.exists_comp_eq_lsmul_of_mem_annihilator`: if `c` annihilates `ker f`, `b`
annihilates `N ⧸ range f`, and `b * c` is `M`-regular (`IsSMulRegular M (b * c)`), then there is a
unique `A`-linear map `g : N →ₗ[A] M` satisfying `f ∘ₗ g = lsmul A N (b * c)` and
`g ∘ₗ f = lsmul A M (b * c)`. -/
theorem existsUnique_comp_eq_lsmul_of_mem_annihilator (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f))
    (hreg : IsSMulRegular M (b * c)) :
    ∃! g : N →ₗ[A] M, f ∘ₗ g = lsmul A N (b * c) ∧ g ∘ₗ f = lsmul A M (b * c) := by
  obtain ⟨g, hfg, hgf⟩ := f.exists_comp_eq_lsmul_of_mem_annihilator hker hcoker
  refine ⟨g, ⟨hfg, hgf⟩, fun g' ⟨hfg', hgf'⟩ ↦ ?_⟩
  ext n
  apply hreg
  have h1 : (g' ∘ₗ (f ∘ₗ g)) n = (b * c) • g' n := by rw [hfg]; simp [map_smul]
  have h2 : ((g' ∘ₗ f) ∘ₗ g) n = (b * c) • g n := by rw [hgf']; rfl
  exact h1.symm.trans h2

/-- Sharpness of `IsSMulRegular M (b * c)` in `existsUnique_comp_eq_lsmul_of_mem_annihilator`:
even when `IsSMulRegular N (b * c)` holds on the codomain `N = ℤ` (`b = 2`, `c = 2`, `b * c = 4`),
the map `f : ZMod 2 × ℤ →ₗ[ℤ] ℤ` sending `(x, y) ↦ 2 * y` admits two distinct `4`-inverses. -/
theorem exists_ne_comp_eq_lsmul_of_isSMulRegular_codomain :
    ∃ (f : (ZMod 2 × ℤ) →ₗ[ℤ] ℤ) (g₁ g₂ : ℤ →ₗ[ℤ] (ZMod 2 × ℤ)),
      (2 : ℤ) ∈ Module.annihilator ℤ (ker f) ∧
      (2 : ℤ) ∈ Module.annihilator ℤ (ℤ ⧸ range f) ∧
      IsSMulRegular ℤ ((2 : ℤ) * 2) ∧
      g₁ ≠ g₂ ∧
      (f ∘ₗ g₁ = lsmul ℤ ℤ ((2 : ℤ) * 2) ∧ g₁ ∘ₗ f = lsmul ℤ (ZMod 2 × ℤ) ((2 : ℤ) * 2)) ∧
      (f ∘ₗ g₂ = lsmul ℤ ℤ ((2 : ℤ) * 2) ∧ g₂ ∘ₗ f = lsmul ℤ (ZMod 2 × ℤ) ((2 : ℤ) * 2)) := by
  let f : (ZMod 2 × ℤ) →ₗ[ℤ] ℤ := lsmul ℤ ℤ 2 ∘ₗ snd ℤ (ZMod 2) ℤ
  let proj : ℤ →ₗ[ℤ] ZMod 2 :=
    { toFun := fun n ↦ (n : ZMod 2)
      map_add' := fun a b ↦ by push_cast; rfl
      map_smul' := fun r a ↦ by simp [zsmul_eq_mul] }
  let g₁ : ℤ →ₗ[ℤ] (ZMod 2 × ℤ) := LinearMap.prod 0 (lsmul ℤ ℤ 2)
  let g₂ : ℤ →ₗ[ℤ] (ZMod 2 × ℤ) := LinearMap.prod proj (lsmul ℤ ℤ 2)
  have h2zmod : ∀ x : ZMod 2, (2 : ℤ) • x = 0 := fun x ↦ by rw [zsmul_eq_mul]; exact zero_mul x
  have h4zmod : ∀ x : ZMod 2, ((2 : ℤ) * 2) • x = 0 := fun x ↦ by
    rw [zsmul_eq_mul]; exact zero_mul x
  refine ⟨f, g₁, g₂, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Module.mem_annihilator]
    rintro ⟨⟨x, y⟩, hxy⟩
    have hy0 : y = 0 := by change (2 : ℤ) * y = 0 at hxy; omega
    exact Subtype.ext (Prod.ext (h2zmod x) (by simp [hy0]))
  · rw [Module.mem_annihilator]
    exact fun q ↦ Submodule.Quotient.induction_on _ q fun n ↦ by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_range]
      exact ⟨(0, n), rfl⟩
  · exact fun a b hab ↦ by change ((2 : ℤ) * 2) * a = (2 * 2) * b at hab; omega
  · exact fun heq ↦ zero_ne_one (congrArg Prod.fst (DFunLike.congr_fun heq 1))
  · exact LinearMap.ext fun n ↦ by change (2 : ℤ) * (2 * n) = (2 * 2) * n; ring
  · exact LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (h4zmod x).symm
      (by change (2 : ℤ) * (2 * y) = (2 * 2) * y; ring)
  · exact LinearMap.ext fun n ↦ by change (2 : ℤ) * (2 * n) = (2 * 2) * n; ring
  · refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_
      (by change (2 : ℤ) * (2 * y) = (2 * 2) * y; ring)
    change (((2 : ℤ) * y : ℤ) : ZMod 2) = ((2 : ℤ) * 2) • x
    rw [h4zmod x, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]

/-- If `c` annihilates `ker f` and `b` annihilates `N ⧸ range f`, then localizing `f` away from
`b * c` produces a bijective `Localization.Away (b * c)`-linear map. -/
theorem bijective_localizedModule_map_powers_of_mem_annihilator (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f)) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers (b * c)) f) := by
  let S : Submonoid A := Submonoid.powers (b * c)
  have hmem : b * c ∈ S := Submonoid.mem_powers (b * c)
  obtain ⟨g, hfg, hgf⟩ := f.exists_comp_eq_lsmul_of_mem_annihilator hker hcoker
  have hbijM : Function.Bijective (LocalizedModule.map S (g ∘ₗ f)) :=
    hgf ▸ LocalizedModule.bijective_map_lsmul M hmem
  have hbijN : Function.Bijective (LocalizedModule.map S (f ∘ₗ g)) :=
    hfg ▸ LocalizedModule.bijective_map_lsmul N hmem
  rw [LocalizedModule.map_comp, coe_comp] at hbijM hbijN
  exact ⟨hbijM.1.of_comp, hbijN.2.of_comp⟩

/-- Explicit `Localization.Away (b * c)`-linear equivalence between
`LocalizedModule (Submonoid.powers (b * c)) M` and `LocalizedModule (Submonoid.powers (b * c)) N`
when `c ∈ Module.annihilator A (ker f)` and `b ∈ Module.annihilator A (N ⧸ range f)`. -/
@[expose]
noncomputable def localizedAwayEquivOfMemAnnihilator (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f)) :
    LocalizedModule (Submonoid.powers (b * c)) M ≃ₗ[Localization.Away (b * c)]
      LocalizedModule (Submonoid.powers (b * c)) N :=
  LinearEquiv.ofBijective (LocalizedModule.map (Submonoid.powers (b * c)) f)
    (bijective_localizedModule_map_powers_of_mem_annihilator f hker hcoker)

/-- Underlying linear map of `LinearMap.localizedAwayEquivOfMemAnnihilator`. -/
theorem localizedAwayEquivOfMemAnnihilator_def (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f)) :
    (localizedAwayEquivOfMemAnnihilator f hker hcoker).toLinearMap =
      LocalizedModule.map (Submonoid.powers (b * c)) f := rfl

/-- Forward evaluation of `LinearMap.localizedAwayEquivOfMemAnnihilator` coincides with
`LocalizedModule.map (Submonoid.powers (b * c)) f`. -/
@[simp, grind =]
theorem localizedAwayEquivOfMemAnnihilator_apply (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f))
    (z : LocalizedModule (Submonoid.powers (b * c)) M) :
    localizedAwayEquivOfMemAnnihilator f hker hcoker z =
      LocalizedModule.map (Submonoid.powers (b * c)) f z :=
  rfl

/-- Forward evaluation of `LinearMap.localizedAwayEquivOfMemAnnihilator` on a localized fraction
`LocalizedModule.mk m s`. -/
@[grind =]
theorem localizedAwayEquivOfMemAnnihilator_mk (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f))
    (m : M) (s : Submonoid.powers (b * c)) :
    localizedAwayEquivOfMemAnnihilator f hker hcoker (LocalizedModule.mk m s) =
      LocalizedModule.mk (f m) s :=
  LocalizedModule.map_mk (Submonoid.powers (b * c)) f m s

/-- Explicit inverse evaluation of `LinearMap.localizedAwayEquivOfMemAnnihilator`: whenever
`f m = b • n`, the inverse maps `LocalizedModule.mk n s` to
`LocalizedModule.mk (c • m) (⟨b * c, Submonoid.mem_powers (b * c)⟩ * s)`. -/
theorem localizedAwayEquivOfMemAnnihilator_symm_mk_of_map_eq_smul (f : M →ₗ[A] N) {b c : A}
    (hker : c ∈ Module.annihilator A (ker f)) (hcoker : b ∈ Module.annihilator A (N ⧸ range f))
    {m : M} {n : N} (hmn : f m = b • n) (s : Submonoid.powers (b * c)) :
    (localizedAwayEquivOfMemAnnihilator f hker hcoker).symm (LocalizedModule.mk n s) =
      LocalizedModule.mk (c • m) (⟨b * c, Submonoid.mem_powers (b * c)⟩ * s) := by
  apply (localizedAwayEquivOfMemAnnihilator f hker hcoker).injective
  rw [LinearEquiv.apply_symm_apply, localizedAwayEquivOfMemAnnihilator_mk, map_smul, hmn,
    smul_smul, mul_comm c b]
  exact (LocalizedModule.mk_cancel_common_left ⟨b * c, Submonoid.mem_powers (b * c)⟩ s n).symm

end AnnihilatorInverses

end LinearMap

namespace LinearEquiv

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Linear equivalences preserve `Module.IsCyclicAt`. -/
theorem isCyclicAt_iff (e : M ≃ₗ[R] N) (q : Ideal R) :
    Module.IsCyclicAt R q M ↔ Module.IsCyclicAt R q N :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_surjective e.symm.surjective⟩

/-- Linear equivalences preserve `Module.IsLocallyCyclic`. -/
theorem isLocallyCyclic_iff (e : M ≃ₗ[R] N) :
    Module.IsLocallyCyclic R M ↔ Module.IsLocallyCyclic R N :=
  ⟨fun _ ↦ Module.IsLocallyCyclic.of_surjective e.toLinearMap e.surjective,
    fun _ ↦ Module.IsLocallyCyclic.of_surjective e.symm.toLinearMap e.symm.surjective⟩

end LinearEquiv
