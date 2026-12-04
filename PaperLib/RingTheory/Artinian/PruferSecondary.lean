/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Prime.Int
public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.RingTheory.Artinian.SecondaryRepresentation

import Mathlib.Data.ZMod.QuotientRing
import PaperLib.CategoryTheory.Abelian.NoetherianObject

/-!
# Arithmetic Witnesses and the Prüfer $p$-Group for Secondary Representations

Concrete domain-authentic $\mathbb{Z}$-module witnesses illustrating cosupport, attached primes,
$\mathfrak{p}$-secondary modules, and finite-length obstructions, verified under standard Lean
axioms:

1. **Finite torsion and polynomial-free rings over $\mathbb{Z}$**:
   $\mathrm{Cosupp}_{\mathbb{Z}}(\mathbb{Z}/12\mathbb{Z}) =
   \mathrm{Att}_{\mathbb{Z}}(\mathbb{Z}/12\mathbb{Z}) = \{(2), (3)\}$
   (`Int.cosupport_zmod_twelve`, `Int.attachedPrimes_zmod_twelve`,
   `Int.isFiniteLength_zmod_twelve`, `Int.attachedPrimes_zmod_twelve_quotient_two`),
   $(2)$-secondaryness of $\mathbb{Z}/4\mathbb{Z}$ (`Int.isPSecondary_zmod_four`),
   non-secondaryness and attached primes of $\mathbb{Z}$
   (`Int.not_isSecondary_self`, `Int.attachedPrimes_self`), and $(0)$-secondaryness of $\mathbb{Q}$
   (`Int.isPSecondary_rat`).
2. **Prüfer $p$-group** (`Rat.PruferGroup`): for every prime $p$, the canonical Prüfer $p$-group
   $\mathbb{Z}[1/p]/\mathbb{Z}$ is Artinian (`Rat.PruferGroup.isArtinian`), not finitely
   generated (`Rat.PruferGroup.not_moduleFinite`), $(0)$-secondary
   (`Rat.PruferGroup.isPSecondary`) with $\mathrm{Att}_{\mathbb{Z}}(\mathbb{Z}/p^\infty) = \{(0)\}$
   (`Rat.PruferGroup.attachedPrimes_eq`), and fails to have finite length
   (`Rat.PruferGroup.not_isFiniteLength`).

## Main results

- `Int.cosupport_zmod_twelve`, `Int.attachedPrimes_zmod_twelve`, `Int.isFiniteLength_zmod_twelve`,
  `Int.isPSecondary_zmod_four`, `Int.not_isSecondary_self`, `Int.isPSecondary_rat`,
  `Int.attachedPrimes_self`, `Int.attachedPrimes_zmod_twelve_quotient_two`
- `Rat.PruferGroup.isPSecondary`, `Rat.PruferGroup.isArtinian`,
  `Rat.PruferGroup.not_moduleFinite`, `Rat.PruferGroup.attachedPrimes_eq`,
  `Rat.PruferGroup.not_isFiniteLength`

## References

* [R. Y. Sharp, *Secondary representations for injective modules over commutative Noetherian
  rings*][sharp1976] (1976), Proc. Edinburgh Math. Soc., doi:10.1017/s0013091500010658.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  doi:10.1017/cbo9781139171762.
* [L. Melkersson, *Cohomological Properties of Modules with Secondary
  Representations*][melkersson1995] (1995), Math. Scand., doi:10.7146/math.scand.a-12561.

## Tags

secondary representation, attached prime, cosupport, Prüfer group, Artinian module, finite length
-/

public section

open scoped Pointwise

namespace Int

private lemma lsmul_pow_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (n : ℕ) (m : M) : (LinearMap.lsmul R M r ^ n) m = r ^ n • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.lsmul_apply, ih, pow_succ', mul_smul]

private lemma annihilator_zmod (n : ℕ) :
    Module.annihilator ℤ (ZMod n) = Ideal.span {(n : ℤ)} := by
  ext r
  rw [Module.mem_annihilator, Ideal.mem_span_singleton]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ x ↦ ?_⟩
  · have h1 : r • (1 : ZMod n) = 0 := h 1
    rw [zsmul_eq_mul, mul_one] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r n).mp h1
  · rw [hk, mul_smul, zsmul_eq_mul, Int.cast_natCast, CharP.cast_eq_zero (ZMod n) n, zero_mul]

private lemma isPrime_span_nat_prime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)

private lemma isMaximal_span_nat_prime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

/-- Over $\mathbb{Z}$, the cosupport of $\mathbb{Z}/12\mathbb{Z}$ is $\{(2), (3)\}$. -/
theorem cosupport_zmod_twelve :
    Module.cosupport ℤ (ZMod 12) =
      ({⟨Ideal.span {(2 : ℤ)}, Ideal.isPrime_span_singleton_of_prime Int.prime_two⟩,
        ⟨Ideal.span {(3 : ℤ)},
          Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp Nat.prime_three)⟩} :
          Set (PrimeSpectrum ℤ)) := by
  ext q
  rw [Module.mem_cosupport_iff, annihilator_zmod 12, Ideal.span_singleton_le_iff_mem,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h12 ↦ ?_, ?_⟩
  · have hmul : ((2 : ℤ) * 2) * 3 ∈ q.asIdeal := by norm_num; exact h12
    rcases q.isPrime.mem_or_mem hmul with h4 | h3
    · have h2 : (2 : ℤ) ∈ q.asIdeal := q.isPrime.mem_of_pow_mem 2 (by simpa [sq] using h4)
      exact Or.inl (PrimeSpectrum.ext ((isMaximal_span_nat_prime Nat.prime_two).eq_of_le
        q.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h2)).symm)
    · exact Or.inr (PrimeSpectrum.ext ((isMaximal_span_nat_prime Nat.prime_three).eq_of_le
        q.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h3)).symm)
  · rintro (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨6, by decide⟩
    · exact Ideal.mem_span_singleton.mpr ⟨4, by decide⟩

private lemma span_prime_attached_zmod_twelve {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 12) :
    Ideal.span {(p : ℤ)} ∈ Module.attachedPrimes ℤ (ZMod 12) := by
  rw [Module.mem_attachedPrimes_iff, Module.isAttachedPrime_def]
  refine ⟨isPrime_span_nat_prime hp, Submodule.span ℤ {(p : ZMod 12)}, ?_⟩
  have hle : Ideal.span {(p : ℤ)} ≤
      Module.annihilator ℤ (ZMod 12 ⧸ Submodule.span ℤ {(p : ZMod 12)}) := by
    rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      show (p : ℤ) • x = (x.val : ℤ) • (p : ZMod 12) by simp [zsmul_eq_mul, mul_comm]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hne_top : Submodule.span ℤ {(p : ZMod 12)} ≠ ⊤ := by
    intro htop
    obtain ⟨k, hk⟩ :=
      Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 12) ∈ _)
    have hdvd1 : (p : ℤ) ∣ 1 := by
      have h12_zmod : ((k * (p : ℤ) - 1 : ℤ) : ZMod 12) = 0 := by
        simpa [zsmul_eq_mul, sub_eq_zero] using hk
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp h12_zmod
      obtain ⟨q, hq⟩ := hdvd
      have hq' : ((12 : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      refine ⟨k - m * q, ?_⟩
      calc (1 : ℤ) = k * (p : ℤ) - (k * (p : ℤ) - 1) := by ring
        _ = k * (p : ℤ) - (p : ℤ) * (q : ℤ) * m := by rw [hm, hq']
        _ = (p : ℤ) * (k - m * q) := by ring
    have hp1 := Int.natAbs_eq_of_dvd_dvd hdvd1 (one_dvd _)
    rw [Int.natAbs_natCast] at hp1
    exact hp.ne_one hp1
  exact (isMaximal_span_nat_prime hp).eq_of_le (by
    rw [ne_eq, Module.annihilator_eq_top_iff, Submodule.Quotient.subsingleton_iff]
    exact hne_top) hle

/-- Over $\mathbb{Z}$, the attached primes of $\mathbb{Z}/12\mathbb{Z}$ are $(2)$ and $(3)$. -/
theorem attachedPrimes_zmod_twelve :
    Module.attachedPrimes ℤ (ZMod 12) = {Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}} := by
  ext p
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨_, hmem⟩ := Module.attachedPrimes_subset_cosupport hp
    rw [cosupport_zmod_twelve, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem.elim (fun h2 ↦ Or.inl (congrArg PrimeSpectrum.asIdeal h2))
      fun h3 ↦ Or.inr (congrArg PrimeSpectrum.asIdeal h3)
  · rintro (rfl | rfl)
    · exact span_prime_attached_zmod_twelve Nat.prime_two ⟨6, by decide⟩
    · exact span_prime_attached_zmod_twelve Nat.prime_three ⟨4, by decide⟩

/-- Over $\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$ has finite length. -/
theorem isFiniteLength_zmod_twelve : IsFiniteLength ℤ (ZMod 12) :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite ℤ (ZMod 12), isArtinian_of_finite⟩

/-- Over $\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$ is $(2)$-secondary: multiplication by any
integer is either surjective or nilpotent, and $\sqrt{(4)} = (2)$. -/
theorem isPSecondary_zmod_four : Module.IsPSecondary (Ideal.span {(2 : ℤ)}) (ZMod 4) := by
  have hnt : Nontrivial (ZMod 4) := ⟨⟨1, 0, by decide⟩⟩
  rw [Module.isPSecondary_def, Module.isSecondary_def]
  refine ⟨isPrime_span_nat_prime Nat.prime_two, ⟨hnt, fun r ↦ ?_⟩, ?_⟩
  · by_cases h2 : (2 : ℤ) ∣ r
    · right
      refine ⟨2, LinearMap.ext fun x ↦ ?_⟩
      obtain ⟨k, rfl⟩ := h2
      rw [lsmul_pow_apply, zsmul_eq_mul]
      have h4 : (((2 * k) ^ 2 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨k ^ 2, by ring⟩
      change (((2 * k) ^ 2 : ℤ) : ZMod 4) * x = 0
      rw [h4, zero_mul]
    · left
      intro x
      have h2r : IsCoprime (2 : ℤ) r :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mpr h2
      have hcop : IsCoprime r (4 : ℤ) := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
        exact h2r.pow_left.symm
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨u • x, ?_⟩
      change r • (u • x) = x
      have h4x : (4 : ℤ) • x = 0 := by
        rw [zsmul_eq_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
      calc r • (u • x) = (u * r) • x := by rw [← mul_smul, mul_comm]
        _ = (1 - v * 4) • x := by rw [eq_sub_of_add_eq huv]
        _ = x - v • ((4 : ℤ) • x) := by rw [sub_smul, one_smul, mul_smul]
        _ = x := by rw [h4x, smul_zero, sub_zero]
  · rw [annihilator_zmod 4]
    refine le_antisymm ?_
      ((Ideal.span_singleton_le_iff_mem _).mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩)
    rintro r ⟨n, hn⟩
    rw [Ideal.mem_span_singleton] at hn ⊢
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (dvd_trans ⟨2, by decide⟩ hn)

/-- Over $\mathbb{Z}$, the regular module $\mathbb{Z}$ is not secondary: multiplication by $2$ is
neither surjective nor nilpotent on $\mathbb{Z}$. -/
theorem not_isSecondary_self : ¬ Module.IsSecondary ℤ ℤ := by
  rw [Module.isSecondary_def]
  rintro ⟨_, h⟩
  rcases h 2 with hsurj | ⟨n, hn⟩
  · obtain ⟨k, hk⟩ := hsurj 1; change (2 : ℤ) * k = 1 at hk; omega
  · have h0 := LinearMap.congr_fun hn 1
    rw [lsmul_pow_apply, smul_eq_mul, mul_one] at h0
    exact pow_ne_zero n (by decide) h0

/-- Over $\mathbb{Z}$, the field $\mathbb{Q}$ is $(0)$-secondary. -/
theorem isPSecondary_rat : Module.IsPSecondary (⊥ : Ideal ℤ) ℚ := by
  rw [Module.isPSecondary_def, Module.isSecondary_def]
  refine ⟨Ideal.isPrime_bot, ⟨inferInstance, fun r ↦ ?_⟩, ?_⟩
  · by_cases hr : r = 0
    · exact Or.inr ⟨1, LinearMap.ext fun x ↦ by simp [hr]⟩
    · exact Or.inl fun q ↦ ⟨q / r, by
        change r • (q / r) = q; rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hr)]⟩
  · rw [eq_bot_iff]
    rintro r ⟨n, hn⟩
    rw [Submodule.mem_bot]
    by_contra hr
    have h0 : (r ^ n : ℤ) • (1 : ℚ) = 0 := Module.mem_annihilator.mp hn 1
    rw [zsmul_eq_mul, mul_one, Int.cast_pow, pow_eq_zero_iff'] at h0
    exact hr (Int.cast_eq_zero.mp h0.1)

/-- Over $\mathbb{Z}$, every prime ideal is an attached prime of the non-Artinian module
$\mathbb{Z}$, illustrating that `[IsArtinian R M]` is sharp in `IsArtinian.finite_attachedPrimes`.
-/
theorem attachedPrimes_self : Module.attachedPrimes ℤ ℤ = {p : Ideal ℤ | p.IsPrime} := by
  ext p
  rw [Module.mem_attachedPrimes_iff, Module.isAttachedPrime_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hp, _⟩ ↦ hp, fun hp ↦ ⟨hp, p, p.annihilator_quotient.symm⟩⟩

/-- Over $\mathbb{Z}$, quotienting $\mathbb{Z}/12\mathbb{Z}$ by $2(\mathbb{Z}/12\mathbb{Z})$
retains only $(2)$ among the attached primes, illustrating
`Module.attachedPrimes_quotientSMulTop_singleton`. -/
theorem attachedPrimes_zmod_twelve_quotient_two :
    Module.attachedPrimes ℤ (ZMod 12 ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ (ZMod 12)))) =
      {Ideal.span {(2 : ℤ)}} := by
  rw [Module.attachedPrimes_quotientSMulTop_singleton (2 : ℤ), attachedPrimes_zmod_twelve]
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨Or.inl h, h ▸ Ideal.subset_span rfl⟩⟩
  rintro ⟨rfl | rfl, hp⟩
  · rfl
  · exfalso
    rw [Ideal.mem_span_singleton] at hp
    omega

end Int

namespace Rat.PruferGroup

/-- Over $\mathbb{Z}$, for any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is
$(0)$-secondary. -/
theorem isPSecondary {p : ℕ} (hp : p.Prime) :
    Module.IsPSecondary (⊥ : Ideal ℤ) (Rat.PruferGroup p) := by
  have hnt : Nontrivial (Rat.PruferGroup p) := Rat.PruferGroup.nontrivial hp
  rw [Module.isPSecondary_def, Module.isSecondary_def]
  refine ⟨Ideal.isPrime_bot, ⟨hnt, fun r ↦ ?_⟩, ?_⟩
  · by_cases hr : r = 0
    · exact Or.inr ⟨1, LinearMap.ext fun x ↦ by simp [hr]⟩
    · exact Or.inl fun x ↦ Rat.PruferGroup.divisibleBy_int hp x hr
  · rw [eq_bot_iff]
    rintro r ⟨n, hn⟩
    rw [Submodule.mem_bot]
    by_contra hr
    obtain ⟨x, hx⟩ := exists_ne (0 : Rat.PruferGroup p)
    obtain ⟨y, hy⟩ := Rat.PruferGroup.divisibleBy_int hp x (pow_ne_zero n hr)
    exact hx (hy.symm.trans (Module.mem_annihilator.mp hn y))

/-- Over $\mathbb{Z}$, for any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is an
Artinian $\mathbb{Z}$-module. -/
theorem isArtinian {p : ℕ} (hp : p.Prime) : IsArtinian ℤ (Rat.PruferGroup p) :=
  (ModuleCat.isArtinianObject_iff (ModuleCat.of ℤ (Rat.PruferGroup p))).mp
    (ModuleCat.isArtinianObject_pruferGroup hp)

/-- Over $\mathbb{Z}$, for any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is not
finitely generated. -/
theorem not_moduleFinite {p : ℕ} (hp : p.Prime) : ¬ Module.Finite ℤ (Rat.PruferGroup p) := by
  intro hfin
  have hnoeth : IsNoetherian ℤ (Rat.PruferGroup p) := inferInstance
  exact ModuleCat.not_isNoetherianObject_pruferGroup hp
    ((ModuleCat.isNoetherianObject_iff (ModuleCat.of ℤ (Rat.PruferGroup p))).mpr hnoeth)

/-- Over $\mathbb{Z}$, for any prime $p$, the unique attached prime of the Prüfer $p$-group
$\mathbb{Z}/p^\infty$ is $(0)$. -/
theorem attachedPrimes_eq {p : ℕ} (hp : p.Prime) :
    Module.attachedPrimes ℤ (Rat.PruferGroup p) = {(⊥ : Ideal ℤ)} := by
  ext q
  rw [Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hbot ↦ hbot ▸ (isPSecondary hp).mem_attachedPrimes⟩
  rw [Module.mem_attachedPrimes_iff, Module.isAttachedPrime_def] at hq
  obtain ⟨hprime, N, rfl⟩ := hq
  by_cases hN : N = ⊤
  · subst hN
    exact absurd (Module.annihilator_eq_top_iff.mpr inferInstance) hprime.ne_top
  · exact le_bot_iff.mp
      (Ideal.le_radical.trans
        ((isPSecondary hp).quotient (lt_of_le_of_ne le_top hN)).radical_annihilator.le)

/-- Over $\mathbb{Z}$, for any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is Artinian
and $(0)$-secondary, yet does not have finite length, illustrating `IsArtinian.isFiniteLength_tfae`.
-/
theorem not_isFiniteLength {p : ℕ} (hp : p.Prime) : ¬ IsFiniteLength ℤ (Rat.PruferGroup p) := by
  have : IsArtinian ℤ (Rat.PruferGroup p) := isArtinian hp
  rw [IsArtinian.isFiniteLength_iff_attachedPrimeSpectrum_subset_maximal]
  intro hmax
  have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∈
      Module.attachedPrimeSpectrum ℤ (Rat.PruferGroup p) := by
    rw [Module.mem_attachedPrimeSpectrum_iff, attachedPrimes_eq hp]
    rfl
  have hbot_max : (⊥ : Ideal ℤ).IsMaximal := hmax hmem
  have heq : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} :=
    hbot_max.eq_of_le (Int.isMaximal_span_nat_prime Nat.prime_two).ne_top bot_le
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ Ideal.subset_span rfl
  rw [Submodule.mem_bot] at h2
  omega

end Rat.PruferGroup
