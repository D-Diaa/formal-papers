module

public import PaperLib.RingTheory.Ideal.KIdeal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Tactic.TFAE

/-!
# $k$-Maximal, $k$-Prime, $k$-Semiprime, and $k$-Radical Ideals

This module develops maximal, prime, semiprime, radical, and weak Noetherian ideal theory for
$k$-ideals (subtractive ideals) over semirings and commutative semirings, building on
`PaperLib.RingTheory.Ideal.KIdeal.Basic`:

1. **$k$-maximal ideals (`PaperLib.Ideal.IsKMaximal`, `PaperLib.Ideal.KIdeal.IsKMaximal`)**: Zorn
   existence of $k$-maximal overideals for proper $k$-ideals over semirings, coatomicity of
   `PaperLib.Ideal.KIdeal R`, ordinary maximal $k$-ideals (`PaperLib.Ideal.IsMaximal.isKMaximal`),
   and primality of $k$-maximal ideals over commutative semirings
   (`PaperLib.Ideal.IsKMaximal.isPrime`).
2. **$k$-prime ideals, minimal $k$-primes, and prime avoidance (`PaperLib.Ideal.IsKPrime`,
   `PaperLib.Ideal.KIdeal.IsKPrime`)**: the exchange theorem
   `PaperLib.Ideal.isKPrime_iff_isPrime_and_isKIdeal`, spectra `PaperLib.Ideal.kPrimeSpectrum` and
   `PaperLib.Ideal.KIdeal.specK`, minimal $k$-primes `PaperLib.Ideal.minimalKPrimes` and
   `PaperLib.Ideal.KIdeal.minimalKPrimes`, and prime avoidance for $k$-ideals with up to two
   non-prime exceptions (`PaperLib.Ideal.subset_biUnion_kPrime_iff`,
   `PaperLib.Ideal.le_biUnion_kPrime_iff`).
3. **$k$-semiprime ideals, Krull separation, $k$-radicals, contraction, and weak Noetherian
   finiteness (`PaperLib.Ideal.IsSemiprime`, `PaperLib.Ideal.IsKSemiprime`,
   `PaperLib.Ideal.kRadical`, `PaperLib.Ring.IsWeaklyNoetherian`)**: semiprime exchange, Krull
   multiplicative separation, equality of the $k$-radical and ordinary radical on $k$-ideals
   (`PaperLib.Ideal.IsKIdeal.kRadical_eq_radical`) and minimal $k$-prime intersection
   (`PaperLib.Ideal.kRadical_eq_sInf_minimalKPrimes`), four-way equivalence
   `PaperLib.Ideal.isKSemiprime_tfae`, contraction equality (`PaperLib.Ideal.radical_comap`,
   `PaperLib.Ideal.kRadical_comap`), and finiteness of minimal $k$-primes
   (`PaperLib.Ring.IsWeaklyNoetherian.finite_minimalKPrimes`).
4. **Witnesses on `ℕ`**: concrete separation on `Ideal.span {(2 : ℕ)}`,
   `Ideal.span {(6 : ℕ)}`, `PaperLib.Ideal.minimalKPrimes (⊥ : Ideal ℕ) = {⊥}`, and weak
   Noetherianity of `ℕ`.

## Main declarations

* `PaperLib.Ideal.IsKMaximal`, `PaperLib.Ideal.isKMaximal_def`, `PaperLib.Ideal.isKMaximal_iff`,
  `PaperLib.Ideal.IsMaximal.isKMaximal`, `PaperLib.Ideal.exists_le_isKMaximal`,
  `PaperLib.Ideal.exists_isKMaximal`, `PaperLib.Ideal.IsKMaximal.isPrime`,
  `PaperLib.Ideal.KIdeal.IsKMaximal`, `PaperLib.Ideal.KIdeal.isKMaximal_iff_toIdeal`,
  `PaperLib.Ideal.KIdeal.exists_le_isKMaximal`,
  `PaperLib.Ideal.KIdeal.IsKMaximal.isPrime_toIdeal`.
* `PaperLib.Ideal.IsKPrime`, `PaperLib.Ideal.isKPrime_iff_isPrime_and_isKIdeal`,
  `PaperLib.Ideal.kPrimeSpectrum`, `PaperLib.Ideal.KIdeal.IsKPrime`,
  `PaperLib.Ideal.KIdeal.isKPrime_iff_toIdeal`, `PaperLib.Ideal.KIdeal.specK`,
  `PaperLib.Ideal.IsMinimalKPrime`, `PaperLib.Ideal.minimalKPrimes`,
  `PaperLib.Ideal.exists_minimalKPrimes_le`,
  `PaperLib.Ideal.nonempty_minimalKPrimes_of_nontrivial`,
  `PaperLib.Ideal.KIdeal.minimalKPrimes`, `PaperLib.Ideal.subset_biUnion_kPrime_iff`,
  `PaperLib.Ideal.le_biUnion_kPrime_iff`.
* `PaperLib.Ideal.IsSemiprime`, `PaperLib.Ideal.IsSemiprime.iff_sq_mem`,
  `PaperLib.Ideal.IsPrime.isSemiprime`, `PaperLib.Ideal.IsKSemiprime`,
  `PaperLib.Ideal.KIdeal.IsKSemiprime`,
  `PaperLib.Ideal.isKSemiprime_iff_isSemiprime_and_isKIdeal`,
  `PaperLib.Ideal.exists_isKPrime_le_disjoint`, `PaperLib.Ideal.kRadical`,
  `PaperLib.Ideal.KIdeal.kRadical`, `PaperLib.Ideal.IsKRadical`,
  `PaperLib.Ideal.IsKIdeal.kRadical_eq_radical`,
  `PaperLib.Ideal.kRadical_eq_radical_kClosure`,
  `PaperLib.Ideal.kRadical_eq_sInf_minimalKPrimes`, `PaperLib.Ideal.isKSemiprime_tfae`,
  `PaperLib.Ideal.radical_comap`, `PaperLib.Ideal.kRadical_comap`.
* `PaperLib.Ring.IsWeaklyNoetherian`, `PaperLib.Ring.isWeaklyNoetherian_iff_acc`,
  `PaperLib.Ring.isWeaklyNoetherian_iff_monotone_stabilizes`,
  `PaperLib.Ring.IsWeaklyNoetherian.of_isNoetherianRing`,
  `PaperLib.Ring.IsWeaklyNoetherian.finite_minimalKPrimes`.
* `PaperLib.Ideal.nat_isKMaximal_span_two`, `PaperLib.Ideal.nat_not_isMaximal_span_two`,
  `PaperLib.Ideal.nat_isKPrime_span_two`, `PaperLib.Ideal.nat_isKSemiprime_span_six`,
  `PaperLib.Ideal.nat_minimalKPrimes_bot`, `PaperLib.Ideal.nat_isWeaklyNoetherian`.
-/

public section

namespace PaperLib

namespace Ideal

private lemma isKIdeal_sSup_of_directed {R : Type*} [Semiring R] {C : Set (Ideal R)}
    (hne : C.Nonempty) (hdir : DirectedOn (· ≤ ·) C) (hC : ∀ J ∈ C, IsKIdeal J) :
    IsKIdeal (sSup C) := by
  rw [isKIdeal_iff]
  intro x y hx hxy
  rw [Submodule.mem_sSup_of_directed hne hdir] at hx hxy ⊢
  obtain ⟨J₁, hJ₁, hxJ₁⟩ := hx
  obtain ⟨J₂, hJ₂, hxyJ₂⟩ := hxy
  obtain ⟨J, hJC, hJ₁J, hJ₂J⟩ := hdir J₁ hJ₁ J₂ hJ₂
  exact ⟨J, hJC, (hC J hJC).mem_of_add_mem_left (hJ₁J hxJ₁) (hJ₂J hxyJ₂)⟩

/-! ### 1. $k$-Maximal Ideals (`PaperLib.Ideal.IsKMaximal` and `KIdeal.IsKMaximal`) -/

section KMaximalSemiring

variable {R : Type*} [Semiring R]

/-- A left ideal `I : Ideal R` is *$k$-maximal* if it is a proper $k$-ideal not properly
contained in any other proper $k$-ideal of `R`. -/
@[expose]
def IsKMaximal (I : Ideal R) : Prop :=
  IsKIdeal I ∧ I ≠ ⊤ ∧ ∀ ⦃J : Ideal R⦄, IsKIdeal J → J ≠ ⊤ → I ≤ J → I = J

/-- Definitional unfolding of `PaperLib.Ideal.IsKMaximal`. -/
lemma isKMaximal_def (I : Ideal R) :
    IsKMaximal I ↔ IsKIdeal I ∧ I ≠ ⊤ ∧ ∀ ⦃J : Ideal R⦄, IsKIdeal J → J ≠ ⊤ → I ≤ J → I = J :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKMaximal`. -/
@[grind =]
theorem isKMaximal_iff {I : Ideal R} :
    IsKMaximal I ↔ IsKIdeal I ∧ I ≠ ⊤ ∧ ∀ ⦃J : Ideal R⦄, IsKIdeal J → J ≠ ⊤ → I ≤ J → I = J :=
  Iff.rfl

/-- Every $k$-maximal ideal is a $k$-ideal. -/
theorem IsKMaximal.isKIdeal {I : Ideal R} (hI : IsKMaximal I) : IsKIdeal I := hI.1

/-- Every $k$-maximal ideal is proper. -/
theorem IsKMaximal.ne_top {I : Ideal R} (hI : IsKMaximal I) : I ≠ ⊤ := hI.2.1

/-- A $k$-maximal ideal coincides with any proper $k$-ideal containing it. -/
theorem IsKMaximal.eq_of_le {I J : Ideal R} (hI : IsKMaximal I) (hJk : IsKIdeal J)
    (hJne : J ≠ ⊤) (hIJ : I ≤ J) : I = J := hI.2.2 hJk hJne hIJ

/-- Any $k$-ideal strictly containing a $k$-maximal ideal equals `⊤`. -/
theorem IsKMaximal.eq_top_of_lt {I J : Ideal R} (hI : IsKMaximal I) (hJk : IsKIdeal J)
    (hIJ : I < J) : J = ⊤ :=
  by_contra fun hJne ↦ hIJ.ne (hI.eq_of_le hJk hJne hIJ.le)

/-- Every maximal ideal that is a $k$-ideal is $k$-maximal. The converse requires additional
hypotheses (such as additive inverses): a $k$-maximal ideal need not be maximal among all ideals,
as witnessed in `ℕ` by `Ideal.span {(2 : ℕ)}`, which is strictly contained in
`Ideal.span {(2 : ℕ), 3}`. -/
theorem IsMaximal.isKMaximal {M : Ideal R} (hM : M.IsMaximal) (hMk : IsKIdeal M) :
    IsKMaximal M :=
  ⟨hMk, hM.ne_top, fun _ _ hJne hMJ ↦ hM.eq_of_le hJne hMJ⟩

/-- **Existence of $k$-maximal overideals**: every proper $k$-ideal `I` of a semiring is
contained in a $k$-maximal ideal `M`. -/
theorem exists_le_isKMaximal {I : Ideal R} (hIk : IsKIdeal I) (hIne : I ≠ ⊤) :
    ∃ M : Ideal R, IsKMaximal M ∧ I ≤ M := by
  let ℱ : Set (Ideal R) := {J : Ideal R | I ≤ J ∧ IsKIdeal J ∧ J ≠ ⊤}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ≤ ·) C → ∀ J ∈ C, ∃ ub ∈ ℱ, ∀ K ∈ C, K ≤ ub := by
    intro C hCF hC J₀ hJ₀
    refine ⟨sSup C, ⟨(hCF hJ₀).1.trans (le_sSup hJ₀),
      isKIdeal_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn fun J hJC ↦ (hCF hJC).2.1,
      fun htop ↦ ?_⟩, fun _ hK ↦ le_sSup hK⟩
    obtain ⟨J, hJC, h1J⟩ :=
      (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp (htop ▸ Submodule.mem_top)
    exact (hCF hJC).2.2 ((_root_.Ideal.eq_top_iff_one J).mpr h1J)
  obtain ⟨M, hIM, hMmax⟩ := zorn_le_nonempty₀ ℱ hchain I ⟨le_rfl, hIk, hIne⟩
  exact ⟨M, ⟨hMmax.prop.2.1, hMmax.prop.2.2,
    fun J hJk hJne hMJ ↦ hMmax.eq_of_le ⟨hIM.trans hMJ, hJk, hJne⟩ hMJ⟩, hIM⟩

/-- Every nontrivial semiring possesses a $k$-maximal ideal. -/
theorem exists_isKMaximal [Nontrivial R] : ∃ M : Ideal R, IsKMaximal M :=
  let ⟨M, hM, _⟩ := exists_le_isKMaximal isKIdeal_bot bot_ne_top
  ⟨M, hM⟩

/-- An ideal `I` has proper $k$-closure if and only if it is contained in a $k$-maximal ideal. -/
theorem kClosure_ne_top_iff_exists_isKMaximal {I : Ideal R} :
    kClosure I ≠ ⊤ ↔ ∃ M : Ideal R, IsKMaximal M ∧ I ≤ M := by
  refine ⟨fun hne ↦ ?_, fun ⟨M, hM, hIM⟩ htop ↦
    hM.ne_top (top_unique (htop ▸ (kClosure_le_iff hM.isKIdeal).mpr hIM))⟩
  obtain ⟨M, hM, hle⟩ := exists_le_isKMaximal (kClosure_isKIdeal I) hne
  exact ⟨M, hM, (le_kClosure I).trans hle⟩

namespace KIdeal

/-- A bundled $k$-ideal `I : KIdeal R` is *$k$-maximal* if it is a coatom in `KIdeal R`. -/
@[expose]
def IsKMaximal (I : KIdeal R) : Prop := IsCoatom I

/-- Definitional unfolding of `KIdeal.IsKMaximal`. -/
lemma isKMaximal_def (I : KIdeal R) : I.IsKMaximal ↔ IsCoatom I := Iff.rfl

/-- Equivalence characterization of `KIdeal.IsKMaximal`. -/
@[simp, grind =]
theorem isKMaximal_iff {I : KIdeal R} : I.IsKMaximal ↔ IsCoatom I := Iff.rfl

/-- Order-theoretic characterization of `KIdeal.IsKMaximal` via proper upper bounds. -/
theorem isKMaximal_iff_ne_top_and_le {I : KIdeal R} :
    I.IsKMaximal ↔ I ≠ ⊤ ∧ ∀ ⦃J : KIdeal R⦄, J ≠ ⊤ → I ≤ J → I = J := by
  rw [isKMaximal_def, IsCoatom]
  exact and_congr_right fun _ ↦
    ⟨fun h J hJne hIJ ↦ by_contra fun hne ↦ hJne (h J (lt_of_le_of_ne hIJ hne)),
     fun h J hIJ ↦ by_contra fun hJne ↦ hIJ.ne (h hJne hIJ.le)⟩

/-- A bundled $k$-ideal `I : KIdeal R` is $k$-maximal iff `I.toIdeal` is $k$-maximal. -/
theorem isKMaximal_iff_toIdeal {I : KIdeal R} : I.IsKMaximal ↔ Ideal.IsKMaximal I.toIdeal := by
  rw [isKMaximal_iff_ne_top_and_le, Ideal.isKMaximal_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨I.isKIdeal', fun htop ↦ hne (toIdeal_inj.mp htop),
    fun J hJk hJne hIJ ↦ congrArg toIdeal (hmax (J := ⟨J, hJk⟩)
      (fun htop ↦ hJne (congrArg toIdeal htop)) hIJ)⟩,
    fun ⟨_, hne, hmax⟩ ↦ ⟨fun htop ↦ hne (congrArg toIdeal htop),
      fun J hJne hIJ ↦ toIdeal_injective (hmax J.isKIdeal' (fun htop ↦ hJne (toIdeal_inj.mp htop))
        hIJ)⟩⟩

/-- Every bundled $k$-maximal ideal is proper. -/
theorem IsKMaximal.ne_top {I : KIdeal R} (hI : I.IsKMaximal) : I ≠ ⊤ := hI.1

/-- Underlying-ideal projection of `KIdeal.IsKMaximal`. -/
theorem IsKMaximal.toIdeal {I : KIdeal R} (hI : I.IsKMaximal) : Ideal.IsKMaximal I.toIdeal :=
  isKMaximal_iff_toIdeal.mp hI

/-- Every proper bundled $k$-ideal is contained in a bundled $k$-maximal ideal. -/
theorem exists_le_isKMaximal {I : KIdeal R} (hI : I ≠ ⊤) :
    ∃ M : KIdeal R, M.IsKMaximal ∧ I ≤ M := by
  obtain ⟨M, hM, hIM⟩ :=
    Ideal.exists_le_isKMaximal I.isKIdeal' (fun htop ↦ hI (toIdeal_inj.mp htop))
  exact ⟨⟨M, hM.isKIdeal⟩, isKMaximal_iff_toIdeal.mpr hM, hIM⟩

/-- Every nontrivial semiring has a bundled $k$-maximal ideal. -/
theorem exists_isKMaximal [Nontrivial R] : ∃ M : KIdeal R, M.IsKMaximal :=
  let ⟨M, hM⟩ := Ideal.exists_isKMaximal (R := R)
  ⟨⟨M, hM.isKIdeal⟩, isKMaximal_iff_toIdeal.mpr hM⟩

/-- Every proper $k$-ideal lies below a coatom ($k$-maximal ideal) in `KIdeal R`. -/
instance instIsCoatomic : IsCoatomic (KIdeal R) where
  eq_top_or_exists_le_coatom I := by
    by_cases h : I = ⊤
    · exact Or.inl h
    · obtain ⟨M, hM, hIM⟩ := exists_le_isKMaximal h
      exact Or.inr ⟨M, hM, hIM⟩

end KIdeal

end KMaximalSemiring

section KMaximalCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, every $k$-maximal ideal is prime. -/
theorem IsKMaximal.isPrime {M : Ideal R} (hM : IsKMaximal M) : M.IsPrime := by
  refine ⟨hM.ne_top, fun {a b} hab ↦ or_iff_not_imp_left.mpr fun ha ↦ ?_⟩
  let K : Ideal R := kClosure (M ⊔ _root_.Ideal.span {a})
  have hMK : M ≤ K := le_sup_left.trans (le_kClosure _)
  have hMneK : M ≠ K := fun heq ↦
    ha (heq ▸ le_kClosure _ (Submodule.mem_sup_right (_root_.Ideal.subset_span rfl)))
  have hKtop : K = ⊤ := hM.eq_top_of_lt (kClosure_isKIdeal _) (lt_of_le_of_ne hMK hMneK)
  have hle_colon : K ≤ M.colon {b} := by
    rw [kClosure_le_iff (hM.isKIdeal.colon_set {b}), sup_le_iff,
      _root_.Ideal.span_singleton_le_iff_mem]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [Submodule.mem_colon_singleton, smul_eq_mul]; exact M.mul_mem_right b hm
    · rw [Submodule.mem_colon_singleton, smul_eq_mul]; exact hab
  have h1 : (1 : R) ∈ M.colon {b} := hle_colon (hKtop ▸ Submodule.mem_top)
  rwa [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1

/-- Over a commutative semiring, the underlying ideal of a bundled $k$-maximal ideal is prime. -/
theorem KIdeal.IsKMaximal.isPrime_toIdeal {M : KIdeal R} (hM : M.IsKMaximal) :
    M.toIdeal.IsPrime :=
  hM.toIdeal.isPrime

end KMaximalCommSemiring

/-! ### 2. $k$-Prime Ideals, Exchange Principle, Minimal $k$-Primes, and Prime Avoidance -/

private lemma finset_nonempty_prod_mem {R ι : Type*} [CommSemiring R] {S : Set R}
    (hSmul : ∀ ⦃x y : R⦄, x ∈ S → y ∈ S → x * y ∈ S) {t : Finset ι} (ht : t.Nonempty)
    {x : ι → R} (hx : ∀ i ∈ t, x i ∈ S) : t.prod x ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at ht
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht'
    · simpa using hx i (Finset.mem_insert_self i ∅)
    · rw [Finset.prod_insert hi]
      exact hSmul (hx i (Finset.mem_insert_self i t))
        (ih ht' fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

section KPrime

variable {R : Type*} [CommSemiring R]

/-- An ideal `P : Ideal R` of a commutative semiring is *$k$-prime* if it is a proper $k$-ideal
such that `kClosure (A * B) ≤ P` implies `A ≤ P` or `B ≤ P` for all $k$-ideals `A, B`. -/
@[expose]
def IsKPrime (P : Ideal R) : Prop :=
  IsKIdeal P ∧ P ≠ ⊤ ∧
    ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → kClosure (A * B) ≤ P → A ≤ P ∨ B ≤ P

/-- Definitional unfolding of `PaperLib.Ideal.IsKPrime`. -/
lemma isKPrime_def (P : Ideal R) :
    IsKPrime P ↔ IsKIdeal P ∧ P ≠ ⊤ ∧
      ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → kClosure (A * B) ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKPrime`. -/
@[grind =]
theorem isKPrime_iff {P : Ideal R} :
    IsKPrime P ↔ IsKIdeal P ∧ P ≠ ⊤ ∧
      ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → kClosure (A * B) ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Every $k$-prime ideal is a $k$-ideal. -/
theorem IsKPrime.isKIdeal {P : Ideal R} (hP : IsKPrime P) : IsKIdeal P := hP.1

/-- Every $k$-prime ideal is proper. -/
theorem IsKPrime.ne_top {P : Ideal R} (hP : IsKPrime P) : P ≠ ⊤ := hP.2.1

/-- If `P` is $k$-prime and `A, B` are $k$-ideals with `kClosure (A * B) ≤ P`, then
`A ≤ P ∨ B ≤ P`. -/
theorem IsKPrime.le_or_le_of_kMul_le {P A B : Ideal R} (hP : IsKPrime P) (hA : IsKIdeal A)
    (hB : IsKIdeal B) (hAB : kClosure (A * B) ≤ P) : A ≤ P ∨ B ≤ P := hP.2.2 hA hB hAB

/-- If `P` is $k$-prime and `A, B` are $k$-ideals with `A * B ≤ P`, then `A ≤ P ∨ B ≤ P`. -/
theorem IsKPrime.le_or_le_of_mul_le {P A B : Ideal R} (hP : IsKPrime P) (hA : IsKIdeal A)
    (hB : IsKIdeal B) (hAB : A * B ≤ P) : A ≤ P ∨ B ≤ P :=
  hP.le_or_le_of_kMul_le hA hB ((kClosure_le_iff hP.isKIdeal).mpr hAB)

/-- **Exchange theorem for $k$-prime ideals**: an ideal `P : Ideal R` is $k$-prime if and only if
it is both prime and a $k$-ideal. -/
theorem isKPrime_iff_isPrime_and_isKIdeal {P : Ideal R} : IsKPrime P ↔ P.IsPrime ∧ IsKIdeal P := by
  refine ⟨fun hP ↦ ⟨⟨hP.ne_top, fun {a b} hab ↦ ?_⟩, hP.isKIdeal⟩,
    fun ⟨hP, hPk⟩ ↦ ⟨hPk, hP.ne_top, fun A B _ _ hAB ↦ hP.mul_le.mp ((le_kClosure _).trans hAB)⟩⟩
  have hcl :
      kClosure (kClosure (_root_.Ideal.span {a}) * kClosure (_root_.Ideal.span {b})) ≤ P := by
    rw [kClosure_kClosure_mul_kClosure, _root_.Ideal.span_singleton_mul_span_singleton,
      kClosure_le_iff hP.isKIdeal, _root_.Ideal.span_singleton_le_iff_mem]
    exact hab
  exact (hP.le_or_le_of_kMul_le (kClosure_isKIdeal _) (kClosure_isKIdeal _) hcl).imp
    (fun h ↦ h (le_kClosure _ (_root_.Ideal.subset_span rfl)))
    (fun h ↦ h (le_kClosure _ (_root_.Ideal.subset_span rfl)))

/-- Every $k$-prime ideal is a prime ideal. -/
theorem IsKPrime.isPrime {P : Ideal R} (hP : IsKPrime P) : P.IsPrime :=
  (isKPrime_iff_isPrime_and_isKIdeal.mp hP).1

/-- Any prime ideal that is a $k$-ideal is $k$-prime. -/
theorem IsPrime.isKPrime_of_isKIdeal {P : Ideal R} (hP : P.IsPrime) (hPk : IsKIdeal P) :
    IsKPrime P := isKPrime_iff_isPrime_and_isKIdeal.mpr ⟨hP, hPk⟩

/-- Every $k$-maximal ideal of a commutative semiring is $k$-prime. -/
theorem IsKMaximal.isKPrime {M : Ideal R} (hM : IsKMaximal M) : IsKPrime M :=
  IsPrime.isKPrime_of_isKIdeal hM.isPrime hM.isKIdeal

/-- Elementwise characterization of multiplication membership in a $k$-prime ideal. -/
theorem IsKPrime.mul_mem_iff_mem_or_mem {P : Ideal R} (hP : IsKPrime P) {x y : R} :
    x * y ∈ P ↔ x ∈ P ∨ y ∈ P := hP.isPrime.mul_mem_iff_mem_or_mem

/-- If `x ^ n ∈ P` for a $k$-prime ideal `P`, then `x ∈ P`. -/
theorem IsKPrime.mem_of_pow_mem {P : Ideal R} (hP : IsKPrime P) {x : R} (n : ℕ) (hx : x ^ n ∈ P) :
    x ∈ P := hP.isPrime.mem_of_pow_mem n hx

variable (R) in
/-- The set of all $k$-prime ideals of `R`. -/
@[expose]
def kPrimeSpectrum : Set (Ideal R) := {P : Ideal R | IsKPrime P}

/-- Membership in `PaperLib.Ideal.kPrimeSpectrum R`. -/
@[simp, grind =]
theorem mem_kPrimeSpectrum {P : Ideal R} : P ∈ kPrimeSpectrum R ↔ IsKPrime P := Iff.rfl

namespace KIdeal

/-- A bundled $k$-ideal `P : KIdeal R` is *$k$-prime* if `P ≠ ⊤` and `A * B ≤ P` implies
`A ≤ P ∨ B ≤ P` for all `A, B : KIdeal R`. -/
@[expose]
def IsKPrime (P : KIdeal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A * B ≤ P → A ≤ P ∨ B ≤ P

/-- Definitional unfolding of `KIdeal.IsKPrime`. -/
lemma isKPrime_def (P : KIdeal R) :
    P.IsKPrime ↔ P ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A * B ≤ P → A ≤ P ∨ B ≤ P := Iff.rfl

/-- Equivalence characterization of `KIdeal.IsKPrime`. -/
@[grind =]
theorem isKPrime_iff {P : KIdeal R} :
    P.IsKPrime ↔ P ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A * B ≤ P → A ≤ P ∨ B ≤ P := Iff.rfl

/-- Every bundled $k$-prime ideal is proper. -/
theorem IsKPrime.ne_top {P : KIdeal R} (hP : P.IsKPrime) : P ≠ ⊤ := hP.1

/-- If `P` is bundled $k$-prime and `A * B ≤ P`, then `A ≤ P ∨ B ≤ P`. -/
theorem IsKPrime.le_or_le {P A B : KIdeal R} (hP : P.IsKPrime) (hAB : A * B ≤ P) :
    A ≤ P ∨ B ≤ P := hP.2 hAB

/-- A bundled $k$-ideal `P : KIdeal R` is $k$-prime iff `P.toIdeal` is $k$-prime. -/
theorem isKPrime_iff_toIdeal {P : KIdeal R} : P.IsKPrime ↔ Ideal.IsKPrime P.toIdeal :=
  ⟨fun ⟨hne, hmul⟩ ↦ ⟨P.isKIdeal', fun htop ↦ hne (toIdeal_inj.mp htop),
    fun A B hAk hBk hAB ↦ hmul (A := ⟨A, hAk⟩) (B := ⟨B, hBk⟩) hAB⟩,
   fun hP ↦ ⟨fun htop ↦ hP.ne_top (congrArg toIdeal htop),
    fun A B hAB ↦ hP.le_or_le_of_kMul_le A.isKIdeal' B.isKIdeal' hAB⟩⟩

/-- A bundled $k$-ideal `P : KIdeal R` is $k$-prime iff `P.toIdeal` is prime. -/
theorem isKPrime_iff_isPrime_toIdeal {P : KIdeal R} : P.IsKPrime ↔ P.toIdeal.IsPrime := by
  rw [isKPrime_iff_toIdeal, Ideal.isKPrime_iff_isPrime_and_isKIdeal]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, P.isKIdeal'⟩⟩

/-- Every bundled $k$-maximal ideal is $k$-prime. -/
theorem IsKMaximal.isKPrime {M : KIdeal R} (hM : M.IsKMaximal) : M.IsKPrime :=
  isKPrime_iff_isPrime_toIdeal.mpr hM.isPrime_toIdeal

/-- Elementwise characterization of multiplication membership in a bundled $k$-prime ideal. -/
theorem IsKPrime.mul_mem_iff_mem_or_mem {P : KIdeal R} (hP : P.IsKPrime) {x y : R} :
    x * y ∈ P ↔ x ∈ P ∨ y ∈ P := (isKPrime_iff_toIdeal.mp hP).mul_mem_iff_mem_or_mem

variable (R) in
/-- The set of all bundled $k$-prime ideals of `R`. -/
@[expose]
def specK : Set (KIdeal R) := {P : KIdeal R | P.IsKPrime}

/-- Membership in `KIdeal.specK R`. -/
@[grind =]
theorem mem_specK {P : KIdeal R} : P ∈ specK R ↔ P.IsKPrime := Iff.rfl

end KIdeal

/-- `IsMinimalKPrime I P` holds when `P` is minimal among $k$-prime ideals containing `I`. -/
@[expose]
def IsMinimalKPrime (I P : Ideal R) : Prop :=
  Minimal (fun Q ↦ IsKPrime Q ∧ I ≤ Q) P

/-- Definitional unfolding of `PaperLib.Ideal.IsMinimalKPrime`. -/
lemma isMinimalKPrime_def (I P : Ideal R) :
    IsMinimalKPrime I P ↔ Minimal (fun Q ↦ IsKPrime Q ∧ I ≤ Q) P := Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsMinimalKPrime`. -/
@[grind =]
theorem isMinimalKPrime_iff {I P : Ideal R} :
    IsMinimalKPrime I P ↔
      IsKPrime P ∧ I ≤ P ∧ ∀ ⦃Q : Ideal R⦄, IsKPrime Q → I ≤ Q → Q ≤ P → Q = P :=
  ⟨fun ⟨⟨hP, hIP⟩, hmin⟩ ↦ ⟨hP, hIP, fun _ hQ hIQ hQP ↦ le_antisymm hQP (hmin ⟨hQ, hIQ⟩ hQP)⟩,
   fun ⟨hP, hIP, hmin⟩ ↦ ⟨⟨hP, hIP⟩, fun _ ⟨hQ, hIQ⟩ hQP ↦ (hmin hQ hIQ hQP).symm.le⟩⟩

/-- Every minimal $k$-prime over `I` is $k$-prime. -/
theorem IsMinimalKPrime.isKPrime {I P : Ideal R} (h : IsMinimalKPrime I P) : IsKPrime P := h.1.1

/-- Every minimal $k$-prime over `I` contains `I`. -/
theorem IsMinimalKPrime.le {I P : Ideal R} (h : IsMinimalKPrime I P) : I ≤ P := h.1.2

/-- A minimal $k$-prime over `I` equals any $k$-prime ideal between `I` and itself. -/
theorem IsMinimalKPrime.eq_of_le {I P Q : Ideal R} (hP : IsMinimalKPrime I P) (hQ : IsKPrime Q)
    (hIQ : I ≤ Q) (hQP : Q ≤ P) : Q = P := (isMinimalKPrime_iff.mp hP).2.2 hQ hIQ hQP

/-- The set of minimal $k$-prime ideals containing `I`. -/
abbrev minimalKPrimes (I : Ideal R) : Set (Ideal R) := {P : Ideal R | IsMinimalKPrime I P}

/-- Membership characterization of `PaperLib.Ideal.minimalKPrimes`. -/
theorem mem_minimalKPrimes_iff {I P : Ideal R} : P ∈ minimalKPrimes I ↔ IsMinimalKPrime I P :=
  Iff.rfl

/-- Taking $k$-closure preserves the set of minimal $k$-primes over an ideal. -/
@[simp]
theorem minimalKPrimes_kClosure (I : Ideal R) : minimalKPrimes (kClosure I) = minimalKPrimes I := by
  ext P
  simp only [mem_minimalKPrimes_iff, isMinimalKPrime_iff]
  refine ⟨fun ⟨hP, hIP, hmin⟩ ↦ ⟨hP, (le_kClosure I).trans hIP, fun Q hQ hIQ hQP ↦
      hmin hQ ((kClosure_le_iff hQ.isKIdeal).mpr hIQ) hQP⟩,
    fun ⟨hP, hIP, hmin⟩ ↦ ⟨hP, (kClosure_le_iff hP.isKIdeal).mpr hIP, fun Q hQ hIQ hQP ↦
      hmin hQ ((le_kClosure I).trans hIQ) hQP⟩⟩

/-- The improper ideal `⊤` has no minimal $k$-primes. -/
@[simp]
theorem minimalKPrimes_top : minimalKPrimes (⊤ : Ideal R) = ∅ := by
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hP ↦ hP.isKPrime.ne_top (top_le_iff.mp hP.le)

/-- Every $k$-prime ideal `P` containing `I` contains a minimal $k$-prime ideal over `I`. -/
theorem exists_minimalKPrimes_le {I P : Ideal R} (hP : IsKPrime P) (hIP : I ≤ P) :
    ∃ Q ∈ minimalKPrimes I, Q ≤ P := by
  let S : Set (Ideal R)ᵒᵈ :=
    {Q : (Ideal R)ᵒᵈ | IsKPrime (OrderDual.ofDual Q) ∧ I ≤ OrderDual.ofDual Q}
  suffices h : ∃ m, OrderDual.toDual P ≤ m ∧ Maximal (· ∈ S) m by
    obtain ⟨Q, hPQ, hQmax⟩ := h
    exact ⟨OrderDual.ofDual Q, ⟨hQmax.prop, fun R' hR' hle ↦ hQmax.le_of_ge hR' hle⟩, hPQ⟩
  refine zorn_le_nonempty₀ S ?_ (OrderDual.toDual P) ⟨hP, hIP⟩
  rintro (c : Set (Ideal R)) hc hc' Q' hQ'
  refine ⟨OrderDual.toDual (sInf c), ⟨?_, ?_⟩, ?_⟩
  · rw [OrderDual.ofDual_toDual, isKPrime_iff_isPrime_and_isKIdeal]
    exact ⟨_root_.Ideal.sInf_isPrime_of_isChain ⟨Q', hQ'⟩ hc'.symm fun x hx ↦ (hc hx).1.isPrime,
      IsKIdeal.sInf fun x hx ↦ (hc hx).1.isKIdeal⟩
  · rw [OrderDual.ofDual_toDual, le_sInf_iff]
    exact fun x hx ↦ (hc hx).2
  · intro z hz
    rw [OrderDual.le_toDual]
    exact sInf_le hz

/-- Any ideal `I` with proper $k$-closure has a nonempty set of minimal $k$-primes. -/
theorem nonempty_minimalKPrimes {I : Ideal R} (hI : kClosure I ≠ ⊤) :
    (minimalKPrimes I).Nonempty := by
  obtain ⟨M, hM, hIM⟩ := kClosure_ne_top_iff_exists_isKMaximal.mp hI
  obtain ⟨Q, hQ, -⟩ := exists_minimalKPrimes_le hM.isKPrime hIM
  exact ⟨Q, hQ⟩

/-- Over a nontrivial commutative semiring, `⊥` has at least one minimal $k$-prime ideal. -/
theorem nonempty_minimalKPrimes_of_nontrivial [Nontrivial R] :
    (minimalKPrimes (⊥ : Ideal R)).Nonempty := nonempty_minimalKPrimes (by simp)

/-- An ideal has no minimal $k$-primes if and only if its $k$-closure equals `⊤`. -/
theorem minimalKPrimes_eq_empty_iff (I : Ideal R) :
    minimalKPrimes I = ∅ ↔ kClosure I = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [← minimalKPrimes_kClosure, h,
    minimalKPrimes_top]⟩
  obtain ⟨Q, hQ⟩ := nonempty_minimalKPrimes hne
  exact Set.notMem_empty Q (h ▸ hQ)

/-- For a $k$-prime ideal `P`, the unique minimal $k$-prime over `P` is `P` itself. -/
theorem IsKPrime.minimalKPrimes_eq_singleton {P : Ideal R} (hP : IsKPrime P) :
    minimalKPrimes P = {P} := by
  ext Q
  exact ⟨fun hQ ↦ (hQ.eq_of_le hP le_rfl hQ.le).symm,
    fun hQ ↦ hQ.symm ▸ isMinimalKPrime_iff.mpr ⟨hP, le_rfl, fun _ _ hPQ hQP ↦ le_antisymm hQP hPQ⟩⟩

namespace KIdeal

/-- `I.IsMinimalKPrime P` holds when `P` is minimal among bundled $k$-primes containing `I`. -/
@[expose]
def IsMinimalKPrime (I P : KIdeal R) : Prop :=
  Minimal (fun Q ↦ Q.IsKPrime ∧ I ≤ Q) P

/-- Definitional unfolding of `KIdeal.IsMinimalKPrime`. -/
lemma isMinimalKPrime_def (I P : KIdeal R) :
    I.IsMinimalKPrime P ↔ Minimal (fun Q ↦ Q.IsKPrime ∧ I ≤ Q) P := Iff.rfl

/-- Equivalence characterization of `KIdeal.IsMinimalKPrime`. -/
@[grind =]
theorem isMinimalKPrime_iff {I P : KIdeal R} :
    I.IsMinimalKPrime P ↔
      P.IsKPrime ∧ I ≤ P ∧ ∀ ⦃Q : KIdeal R⦄, Q.IsKPrime → I ≤ Q → Q ≤ P → Q = P :=
  ⟨fun ⟨⟨hP, hIP⟩, hmin⟩ ↦ ⟨hP, hIP, fun _ hQ hIQ hQP ↦ le_antisymm hQP (hmin ⟨hQ, hIQ⟩ hQP)⟩,
   fun ⟨hP, hIP, hmin⟩ ↦ ⟨⟨hP, hIP⟩, fun _ ⟨hQ, hIQ⟩ hQP ↦ (hmin hQ hIQ hQP).symm.le⟩⟩

/-- The set of bundled minimal $k$-primes containing `I`. -/
abbrev minimalKPrimes (I : KIdeal R) : Set (KIdeal R) := {P : KIdeal R | I.IsMinimalKPrime P}

/-- A bundled $k$-ideal `P` is minimal $k$-prime over `I` iff `P.toIdeal` is minimal $k$-prime
over `I.toIdeal`. -/
theorem mem_minimalKPrimes_iff_toIdeal {I P : KIdeal R} :
    P ∈ I.minimalKPrimes ↔ P.toIdeal ∈ Ideal.minimalKPrimes I.toIdeal := by
  change I.IsMinimalKPrime P ↔ Ideal.IsMinimalKPrime I.toIdeal P.toIdeal
  rw [isMinimalKPrime_iff, Ideal.isMinimalKPrime_iff]
  simp only [isKPrime_iff_toIdeal]
  exact ⟨fun ⟨hP, hIP, hmin⟩ ↦ ⟨hP, hIP, fun Q hQ hIQ hQP ↦
      congrArg toIdeal (hmin hQ (Q := ⟨Q, hQ.isKIdeal⟩) hIQ hQP)⟩,
    fun ⟨hP, hIP, hmin⟩ ↦ ⟨hP, hIP, fun _ hQ hIQ hQP ↦ toIdeal_injective (hmin hQ hIQ hQP)⟩⟩

/-- Every bundled $k$-prime ideal containing `I` contains a bundled minimal $k$-prime over `I`. -/
theorem exists_minimalKPrimes_le {I P : KIdeal R} (hP : P.IsKPrime) (hIP : I ≤ P) :
    ∃ Q ∈ I.minimalKPrimes, Q ≤ P := by
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalKPrimes_le (isKPrime_iff_toIdeal.mp hP) hIP
  exact ⟨⟨Q, hQ.isKPrime.isKIdeal⟩, mem_minimalKPrimes_iff_toIdeal.mpr hQ, hQP⟩

/-- Every proper bundled $k$-ideal has a nonempty set of minimal $k$-primes. -/
theorem nonempty_minimalKPrimes {I : KIdeal R} (hI : I ≠ ⊤) : I.minimalKPrimes.Nonempty := by
  obtain ⟨M, hM, hIM⟩ := exists_le_isKMaximal hI
  obtain ⟨Q, hQ, -⟩ := exists_minimalKPrimes_le hM.isKPrime hIM
  exact ⟨Q, hQ⟩

/-- Over a nontrivial commutative semiring, `⊥ : KIdeal R` has a minimal $k$-prime. -/
theorem nonempty_minimalKPrimes_of_nontrivial [Nontrivial R] :
    (⊥ : KIdeal R).minimalKPrimes.Nonempty :=
  nonempty_minimalKPrimes fun h ↦ bot_ne_top (α := Ideal R) (congrArg toIdeal h)

end KIdeal

/-- **Prime avoidance for $k$-ideals (subsemigroup/subset form)**: if `S` is a nonempty subset of
`R` closed under addition and multiplication, and `P` is a finite family of $k$-ideals of which
at most two (`a` and `b`) fail to be $k$-prime, then `S` is contained in `⋃ i ∈ s, P i` if and
only if `S ⊆ P i` for some `i ∈ s`. -/
theorem subset_biUnion_kPrime_iff {ι : Type*} {s : Finset ι} (a b : ι)
    {P : ι → Ideal R} (hPk : ∀ i ∈ s, IsKIdeal (P i))
    (hPp : ∀ i ∈ s, i ≠ a → i ≠ b → IsKPrime (P i))
    {S : Set R} (hSne : S.Nonempty)
    (hSadd : ∀ ⦃x y : R⦄, x ∈ S → y ∈ S → x + y ∈ S)
    (hSmul : ∀ ⦃x y : R⦄, x ∈ S → y ∈ S → x * y ∈ S) :
    S ⊆ ⋃ i ∈ (s : Set ι), (P i : Set R) ↔ ∃ i ∈ s, S ⊆ P i := by
  refine ⟨?_, fun ⟨i, his, hi⟩ ↦
    hi.trans (Set.subset_biUnion_of_mem (u := fun j ↦ (P j : Set R)) his)⟩
  classical
  revert hPk hPp
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hPk hPp hsub
    rcases s.eq_empty_or_nonempty with rfl | _
    · obtain ⟨x, hx⟩ := hSne; exact absurd (hsub hx) (by simp)
    by_cases hred : ∃ i ∈ s, S ⊆ ⋃ j ∈ ((s.erase i : Finset ι) : Set ι), (P j : Set R)
    · obtain ⟨i, his, hsub'⟩ := hred
      obtain ⟨j, hj, hjS⟩ := ih (s.erase i) (Finset.erase_ssubset his)
        (fun k hk ↦ hPk k (Finset.erase_subset _ _ hk))
        (fun k hk ↦ hPp k (Finset.erase_subset _ _ hk)) hsub'
      exact ⟨j, Finset.erase_subset _ _ hj, hjS⟩
    push Not at hred
    have hx_ex : ∀ i ∈ s, ∃ r ∈ S, ∀ j ∈ s, j ≠ i → r ∉ P j := by
      intro i his
      obtain ⟨r, hrS, hrU⟩ := Set.not_subset.mp (hred i his)
      exact ⟨r, hrS, fun j hjs hji hrP ↦
        hrU (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, hjs⟩) hrP)⟩
    choose x hx_spec using hx_ex
    have hx_mem : ∀ i (hi : i ∈ s), x i hi ∈ P i := fun i hi ↦ by
      obtain ⟨j, hjs, hrP⟩ := Set.mem_iUnion₂.mp (hsub (hx_spec i hi).1)
      exact if hji : j = i then hji ▸ hrP else ((hx_spec i hi).2 j hjs hji hrP).elim
    by_cases hs1 : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs1
      exact ⟨i, Finset.mem_singleton_self i, fun r hr ↦ by simpa using hsub hr⟩
    by_cases hs2 : s.card = 2
    · obtain ⟨i₁, i₂, hne, rfl⟩ := Finset.card_eq_two.mp hs2
      have hi₁ : i₁ ∈ ({i₁, i₂} : Finset ι) := Finset.mem_insert_self i₁ {i₂}
      have hi₂ : i₂ ∈ ({i₁, i₂} : Finset ι) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      have hsum : x i₁ hi₁ + x i₂ hi₂ ∈ S := hSadd (hx_spec i₁ hi₁).1 (hx_spec i₂ hi₂).1
      rcases (by simpa using hsub hsum :
          x i₁ hi₁ + x i₂ hi₂ ∈ P i₁ ∨ x i₁ hi₁ + x i₂ hi₂ ∈ P i₂) with h1 | h2
      · exact ((hx_spec i₂ hi₂).2 i₁ hi₁ hne
          ((hPk i₁ hi₁).mem_of_add_mem_left (hx_mem i₁ hi₁) h1)).elim
      · exact ((hx_spec i₁ hi₁).2 i₂ hi₂ hne.symm
          ((hPk i₂ hi₂).mem_of_add_mem_right (hx_mem i₂ hi₂) h2)).elim
    have hs3 : 3 ≤ s.card := by
      have hpos : 0 < s.card := Finset.card_pos.mpr ‹s.Nonempty›
      omega
    have hcard_ab : 1 ≤ ((s.erase a).erase b).card := by
      have h1 : s.card ≤ (s.erase a).card + 1 := by
        by_cases ha : a ∈ s <;> [rw [Finset.card_erase_add_one ha];
          (rw [Finset.erase_eq_of_notMem ha]; omega)]
      have h2 : (s.erase a).card ≤ ((s.erase a).erase b).card + 1 := by
        by_cases hb : b ∈ s.erase a <;> [rw [Finset.card_erase_add_one hb];
          (rw [Finset.erase_eq_of_notMem hb]; omega)]
      omega
    obtain ⟨i₀, hi₀_ab⟩ := Finset.card_pos.mp hcard_ab
    have hi₀_b : i₀ ≠ b := (Finset.mem_erase.mp hi₀_ab).1
    have hi₀_a : i₀ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₀_ab).2).1
    have hi₀ : i₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₀_ab).2).2
    have hPi₀ : IsKPrime (P i₀) := hPp i₀ hi₀ hi₀_a hi₀_b
    let x' : ι → R := fun j ↦ if hj : j ∈ s then x j hj else 0
    have hx'_eq : ∀ j (hj : j ∈ s), x' j = x j hj := fun j hj ↦ by
      dsimp [x']; split_ifs; rfl
    have hne_erase : (s.erase i₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi₀]; omega
    have hpS : (s.erase i₀).prod x' ∈ S :=
      finset_nonempty_prod_mem hSmul hne_erase fun j hj ↦ by
        have hjs : j ∈ s := Finset.erase_subset _ _ hj
        rw [hx'_eq j hjs]
        exact (hx_spec j hjs).1
    obtain ⟨k, hks_coe, hyk⟩ := Set.mem_iUnion₂.mp (hsub (hSadd (hx_spec i₀ hi₀).1 hpS))
    have hks : k ∈ s := Finset.mem_coe.mp hks_coe
    by_cases hki₀ : k = i₀
    · subst hki₀
      obtain ⟨j, hj_erase, hjP⟩ := hPi₀.isPrime.prod_mem_iff.mp
        ((hPk k hks).mem_of_add_mem_left (hx_mem k hks) hyk)
      have hjs : j ∈ s := Finset.erase_subset _ _ hj_erase
      change x' j ∈ P k at hjP
      rw [hx'_eq j hjs] at hjP
      exact ((hx_spec j hjs).2 k hks (Finset.mem_erase.mp hj_erase).1.symm hjP).elim
    · have hk_erase : k ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hki₀, hks⟩
      have hp_mem : (s.erase i₀).prod x' ∈ P k := by
        rw [← Finset.mul_prod_erase (s.erase i₀) x' hk_erase, hx'_eq k hks]
        exact (P k).mul_mem_right _ (hx_mem k hks)
      exact ((hx_spec i₀ hi₀).2 k hks hki₀
        ((hPk k hks).mem_of_add_mem_right hp_mem hyk)).elim

/-- **Prime avoidance for $k$-ideals (ideal form)**: an ideal `I : Ideal R` lies in a finite
union `⋃ i ∈ s, P i` of $k$-ideals, at most two of which fail to be $k$-prime, if and only if
`I ≤ P i` for some `i ∈ s`. -/
theorem le_biUnion_kPrime_iff {ι : Type*} {s : Finset ι} (a b : ι)
    {P : ι → Ideal R} (hPk : ∀ i ∈ s, IsKIdeal (P i))
    (hPp : ∀ i ∈ s, i ≠ a → i ≠ b → IsKPrime (P i)) {I : Ideal R} :
    (I : Set R) ⊆ ⋃ i ∈ (s : Set ι), (P i : Set R) ↔ ∃ i ∈ s, I ≤ P i :=
  subset_biUnion_kPrime_iff a b hPk hPp ⟨0, I.zero_mem⟩
    (fun _ _ hx hy ↦ I.add_mem hx hy) (fun _ _ hx _ ↦ I.mul_mem_right _ hx)

/-- Bundled prime avoidance for $k$-ideals. -/
theorem KIdeal.le_biUnion_kPrime_iff {ι : Type*} {s : Finset ι} (a b : ι)
    {P : ι → KIdeal R} (hPp : ∀ i ∈ s, i ≠ a → i ≠ b → (P i).IsKPrime) {I : KIdeal R} :
    (I : Set R) ⊆ ⋃ i ∈ (s : Set ι), (P i : Set R) ↔ ∃ i ∈ s, I ≤ P i :=
  Ideal.le_biUnion_kPrime_iff a b (fun i _ ↦ (P i).isKIdeal')
    (fun i his hia hib ↦ KIdeal.isKPrime_iff_toIdeal.mp (hPp i his hia hib))

end KPrime

/-! ### 3. $k$-Semiprime Ideals, Krull Separation, $k$-Radical, and Contraction -/

section KSemiprimeAndKRadical

variable {R : Type*} [CommSemiring R]

/-- An ideal `Q : Ideal R` of a commutative semiring is *semiprime* if it is proper and
`A ^ 2 ≤ Q` implies `A ≤ Q` for every ideal `A : Ideal R`. -/
@[expose]
def IsSemiprime (Q : Ideal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, A ^ 2 ≤ Q → A ≤ Q

/-- Definitional unfolding of `PaperLib.Ideal.IsSemiprime`. -/
lemma isSemiprime_def (Q : Ideal R) :
    IsSemiprime Q ↔ Q ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, A ^ 2 ≤ Q → A ≤ Q := Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsSemiprime`. -/
@[grind =]
theorem isSemiprime_iff {Q : Ideal R} :
    IsSemiprime Q ↔ Q ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, A ^ 2 ≤ Q → A ≤ Q := Iff.rfl

/-- Every semiprime ideal is proper. -/
theorem IsSemiprime.ne_top {Q : Ideal R} (hQ : IsSemiprime Q) : Q ≠ ⊤ := hQ.1

/-- If `Q` is semiprime and `A ^ 2 ≤ Q`, then `A ≤ Q`. -/
theorem IsSemiprime.le_of_sq_le {Q A : Ideal R} (hQ : IsSemiprime Q) (hA : A ^ 2 ≤ Q) :
    A ≤ Q := hQ.2 hA

/-- Elementwise square cancellation in a semiprime ideal. -/
theorem IsSemiprime.mem_of_sq_mem {Q : Ideal R} (hQ : IsSemiprime Q) {a : R} (ha : a ^ 2 ∈ Q) :
    a ∈ Q :=
  hQ.le_of_sq_le
    (by rw [_root_.Ideal.span_singleton_pow, _root_.Ideal.span_singleton_le_iff_mem]; exact ha)
    (_root_.Ideal.subset_span rfl)

/-- Elementwise characterization of `PaperLib.Ideal.IsSemiprime`. -/
theorem IsSemiprime.iff_sq_mem {Q : Ideal R} :
    IsSemiprime Q ↔ Q ≠ ⊤ ∧ ∀ a : R, a ^ 2 ∈ Q → a ∈ Q :=
  ⟨fun hQ ↦ ⟨hQ.ne_top, fun _ ha ↦ hQ.mem_of_sq_mem ha⟩,
   fun ⟨hQne, hsq⟩ ↦ ⟨hQne, fun A hA a ha ↦
    hsq a ((pow_two A ▸ hA) (pow_two a ▸ _root_.Ideal.mul_mem_mul ha ha))⟩⟩

/-- A proper ideal is semiprime if and only if it is radical. -/
theorem IsSemiprime.iff_isRadical {Q : Ideal R} : IsSemiprime Q ↔ Q ≠ ⊤ ∧ Q.IsRadical := by
  rw [IsSemiprime.iff_sq_mem, _root_.Ideal.isRadical_iff_pow_one_lt 2 (by norm_num)]

/-- Every prime ideal is semiprime. -/
theorem IsPrime.isSemiprime {P : Ideal R} (hP : P.IsPrime) : IsSemiprime P :=
  IsSemiprime.iff_isRadical.mpr ⟨hP.ne_top, hP.isRadical⟩

/-- An ideal `Q : Ideal R` is *$k$-semiprime* if it is a proper $k$-ideal such that
`kClosure (A ^ 2) ≤ Q` implies `A ≤ Q` for every $k$-ideal `A`. -/
@[expose]
def IsKSemiprime (Q : Ideal R) : Prop :=
  IsKIdeal Q ∧ Q ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, IsKIdeal A → kClosure (A ^ 2) ≤ Q → A ≤ Q

/-- Definitional unfolding of `PaperLib.Ideal.IsKSemiprime`. -/
lemma isKSemiprime_def (Q : Ideal R) :
    IsKSemiprime Q ↔
      IsKIdeal Q ∧ Q ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, IsKIdeal A → kClosure (A ^ 2) ≤ Q → A ≤ Q := Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKSemiprime`. -/
@[grind =]
theorem isKSemiprime_iff {Q : Ideal R} :
    IsKSemiprime Q ↔
      IsKIdeal Q ∧ Q ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, IsKIdeal A → kClosure (A ^ 2) ≤ Q → A ≤ Q := Iff.rfl

/-- Every $k$-semiprime ideal is a $k$-ideal. -/
theorem IsKSemiprime.isKIdeal {Q : Ideal R} (hQ : IsKSemiprime Q) : IsKIdeal Q := hQ.1

/-- Every $k$-semiprime ideal is proper. -/
theorem IsKSemiprime.ne_top {Q : Ideal R} (hQ : IsKSemiprime Q) : Q ≠ ⊤ := hQ.2.1

/-- If `Q` is $k$-semiprime and `A` is a $k$-ideal with `kClosure (A ^ 2) ≤ Q`, then `A ≤ Q`. -/
theorem IsKSemiprime.le_of_kSq_le {Q A : Ideal R} (hQ : IsKSemiprime Q) (hA : IsKIdeal A)
    (hsq : kClosure (A ^ 2) ≤ Q) : A ≤ Q := hQ.2.2 hA hsq

/-- **Exchange theorem for $k$-semiprime ideals**: an ideal `Q : Ideal R` is $k$-semiprime if and
only if it is both semiprime and a $k$-ideal. -/
theorem isKSemiprime_iff_isSemiprime_and_isKIdeal {Q : Ideal R} :
    IsKSemiprime Q ↔ IsSemiprime Q ∧ IsKIdeal Q := by
  refine ⟨fun hQ ↦ ⟨IsSemiprime.iff_sq_mem.mpr ⟨hQ.ne_top, fun a ha ↦ ?_⟩, hQ.isKIdeal⟩,
    fun ⟨hQ, hQk⟩ ↦ ⟨hQk, hQ.ne_top, fun A _ hsq ↦ hQ.le_of_sq_le ((le_kClosure _).trans hsq)⟩⟩
  have hcl : kClosure (kClosure (_root_.Ideal.span {a}) ^ 2) ≤ Q := by
    rw [pow_two, kClosure_kClosure_mul_kClosure, ← pow_two, _root_.Ideal.span_singleton_pow,
      kClosure_le_iff hQ.isKIdeal, _root_.Ideal.span_singleton_le_iff_mem]
    exact ha
  exact hQ.le_of_kSq_le (kClosure_isKIdeal _) hcl (le_kClosure _ (_root_.Ideal.subset_span rfl))

/-- Every $k$-semiprime ideal is semiprime. -/
theorem IsKSemiprime.isSemiprime {Q : Ideal R} (hQ : IsKSemiprime Q) : IsSemiprime Q :=
  (isKSemiprime_iff_isSemiprime_and_isKIdeal.mp hQ).1

/-- Any semiprime ideal that is a $k$-ideal is $k$-semiprime. -/
theorem IsSemiprime.isKSemiprime_of_isKIdeal {Q : Ideal R} (hQ : IsSemiprime Q)
    (hQk : IsKIdeal Q) : IsKSemiprime Q :=
  isKSemiprime_iff_isSemiprime_and_isKIdeal.mpr ⟨hQ, hQk⟩

/-- Every $k$-prime ideal is $k$-semiprime. -/
theorem IsKPrime.isKSemiprime {P : Ideal R} (hP : IsKPrime P) : IsKSemiprime P :=
  (IsPrime.isSemiprime hP.isPrime).isKSemiprime_of_isKIdeal hP.isKIdeal

namespace KIdeal

/-- A bundled $k$-ideal `Q : KIdeal R` is *$k$-semiprime* if `Q ≠ ⊤` and `A ^ 2 ≤ Q` implies
`A ≤ Q` for all `A : KIdeal R`. -/
@[expose]
def IsKSemiprime (Q : KIdeal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ ⦃A : KIdeal R⦄, A ^ 2 ≤ Q → A ≤ Q

/-- Definitional unfolding of `KIdeal.IsKSemiprime`. -/
lemma isKSemiprime_def (Q : KIdeal R) :
    Q.IsKSemiprime ↔ Q ≠ ⊤ ∧ ∀ ⦃A : KIdeal R⦄, A ^ 2 ≤ Q → A ≤ Q := Iff.rfl

/-- Equivalence characterization of `KIdeal.IsKSemiprime`. -/
@[grind =]
theorem isKSemiprime_iff {Q : KIdeal R} :
    Q.IsKSemiprime ↔ Q ≠ ⊤ ∧ ∀ ⦃A : KIdeal R⦄, A ^ 2 ≤ Q → A ≤ Q := Iff.rfl

/-- A bundled $k$-ideal `Q : KIdeal R` is $k$-semiprime iff `Q.toIdeal` is $k$-semiprime. -/
theorem isKSemiprime_iff_toIdeal {Q : KIdeal R} : Q.IsKSemiprime ↔ Ideal.IsKSemiprime Q.toIdeal :=
  ⟨fun ⟨hne, hsq⟩ ↦ ⟨Q.isKIdeal', fun htop ↦ hne (toIdeal_inj.mp htop), fun A hAk hA ↦
    hsq (A := ⟨A, hAk⟩) (by simpa [KIdeal.le_iff_toIdeal_le, KIdeal.toIdeal_pow] using hA)⟩,
   fun hQ ↦ ⟨fun htop ↦ hQ.ne_top (congrArg toIdeal htop), fun A hA ↦
    hQ.le_of_kSq_le A.isKIdeal' (by simpa [KIdeal.le_iff_toIdeal_le, KIdeal.toIdeal_pow] using hA)⟩⟩

/-- Every bundled $k$-prime ideal is $k$-semiprime. -/
theorem IsKPrime.isKSemiprime {P : KIdeal R} (hP : P.IsKPrime) : P.IsKSemiprime :=
  isKSemiprime_iff_toIdeal.mpr (isKPrime_iff_toIdeal.mp hP).isKSemiprime

end KIdeal

/-- **Krull $k$-prime separation (submonoid form)**: every $k$-ideal `I` disjoint from a
multiplicative submonoid `M : Submonoid R` is contained in a $k$-prime ideal `P` disjoint from
`M`. -/
theorem exists_isKPrime_le_disjoint_submonoid {I : Ideal R} (hIk : IsKIdeal I) (M : Submonoid R)
    (hdisj : Disjoint (I : Set R) M) :
    ∃ P : Ideal R, I ≤ P ∧ IsKPrime P ∧ Disjoint (P : Set R) M := by
  let ℱ : Set (Ideal R) := {J : Ideal R | I ≤ J ∧ IsKIdeal J ∧ Disjoint (J : Set R) M}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ≤ ·) C → ∀ J ∈ C, ∃ ub ∈ ℱ, ∀ K ∈ C, K ≤ ub := by
    intro C hCF hC J₀ hJ₀
    refine ⟨sSup C, ⟨(hCF hJ₀).1.trans (le_sSup hJ₀),
      isKIdeal_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn fun J hJC ↦ (hCF hJC).2.1,
      Set.disjoint_left.mpr fun m hmU hmM ↦ ?_⟩, fun _ hK ↦ le_sSup hK⟩
    obtain ⟨J, hJC, hmJ⟩ := (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp hmU
    exact Set.disjoint_left.mp (hCF hJC).2.2 hmJ hmM
  obtain ⟨P, hIP, hPmax⟩ := zorn_le_nonempty₀ ℱ hchain I ⟨le_rfl, hIk, hdisj⟩
  have hP_prop : P ∈ ℱ := hPmax.prop
  have hP_ne_top : P ≠ ⊤ := fun htop ↦
    Set.disjoint_left.mp hP_prop.2.2 (htop ▸ Submodule.mem_top : (1 : R) ∈ P) M.one_mem
  refine ⟨P, hIP, isKPrime_iff_isPrime_and_isKIdeal.mpr ⟨⟨hP_ne_top, fun {a b} hab ↦ ?_⟩,
    hP_prop.2.1⟩, hP_prop.2.2⟩
  by_contra! hnot
  have hit : ∀ x : R, x ∉ P → ∃ m : R, m ∈ kClosure (P ⊔ _root_.Ideal.span {x}) ∧ m ∈ M :=
      fun x hxP ↦ by
    by_contra hdisj_x
    have hmem_F : kClosure (P ⊔ _root_.Ideal.span {x}) ∈ ℱ :=
      ⟨hIP.trans (le_sup_left.trans (le_kClosure _)), kClosure_isKIdeal _,
        Set.disjoint_left.mpr fun m hmK hmM ↦ hdisj_x ⟨m, hmK, hmM⟩⟩
    have hlt : P < kClosure (P ⊔ _root_.Ideal.span {x}) := lt_of_le_of_ne
      (le_sup_left.trans (le_kClosure _)) fun heq ↦
        hxP (heq ▸ le_kClosure _ (Submodule.mem_sup_right (_root_.Ideal.subset_span rfl)))
    exact absurd (hPmax.eq_of_le hmem_F hlt.le) hlt.ne
  obtain ⟨m₁, hm₁K, hm₁M⟩ := hit a hnot.1
  obtain ⟨m₂, hm₂K, hm₂M⟩ := hit b hnot.2
  have hprod_le : (P ⊔ _root_.Ideal.span {a}) * (P ⊔ _root_.Ideal.span {b}) ≤ P := by
    rw [_root_.Ideal.sup_mul, _root_.Ideal.mul_sup, _root_.Ideal.mul_sup]
    refine sup_le (sup_le _root_.Ideal.mul_le_right _root_.Ideal.mul_le_left)
      (sup_le _root_.Ideal.mul_le_right ?_)
    rw [_root_.Ideal.span_singleton_mul_span_singleton, _root_.Ideal.span_le]
    exact Set.singleton_subset_iff.mpr hab
  have hm_P : m₁ * m₂ ∈ P :=
    ((kClosure_le_iff hP_prop.2.1).mpr hprod_le)
      (kClosure_mul_kClosure_le (P ⊔ _root_.Ideal.span {a}) (P ⊔ _root_.Ideal.span {b})
        (_root_.Ideal.mul_mem_mul hm₁K hm₂K))
  exact Set.disjoint_left.mp hP_prop.2.2 hm_P (M.mul_mem hm₁M hm₂M)

/-- **Krull $k$-prime separation**: every $k$-ideal `I` disjoint from a nonempty
multiplicatively closed subset `S : Set R` is contained in a $k$-prime ideal `P` disjoint from
`S`. -/
theorem exists_isKPrime_le_disjoint {I : Ideal R} (hIk : IsKIdeal I) {S : Set R}
    (hSne : S.Nonempty) (hSmul : ∀ ⦃x y : R⦄, x ∈ S → y ∈ S → x * y ∈ S)
    (hdisj : Disjoint (I : Set R) S) :
    ∃ P : Ideal R, I ≤ P ∧ IsKPrime P ∧ Disjoint (P : Set R) S := by
  let M : Submonoid R :=
    { carrier := insert 1 S
      mul_mem' := by
        rintro a b (rfl | ha) (rfl | hb)
        · exact Or.inl (mul_one 1)
        · rw [one_mul]; exact Or.inr hb
        · rw [mul_one]; exact Or.inr ha
        · exact Or.inr (hSmul ha hb)
      one_mem' := Or.inl rfl }
  have hdisjM : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hx (rfl | hxS)
    · obtain ⟨s, hs⟩ := hSne
      exact Set.disjoint_left.mp hdisj
        ((_root_.Ideal.eq_top_iff_one I).mpr hx ▸ Submodule.mem_top) hs
    · exact Set.disjoint_left.mp hdisj hx hxS
  obtain ⟨P, hIP, hP, hPdisj⟩ := exists_isKPrime_le_disjoint_submonoid hIk M hdisjM
  exact ⟨P, hIP, hP, hPdisj.mono_right (Set.subset_insert 1 S)⟩

/-- The *$k$-radical* `kRadical I := sInf {P : Ideal R | IsKPrime P ∧ I ≤ P}` of an ideal `I`,
the intersection of all $k$-prime ideals containing `I`. -/
@[expose]
def kRadical (I : Ideal R) : Ideal R :=
  sInf {P : Ideal R | IsKPrime P ∧ I ≤ P}

/-- Definitional unfolding of `PaperLib.Ideal.kRadical`. -/
lemma kRadical_def (I : Ideal R) :
    kRadical I = sInf {P : Ideal R | IsKPrime P ∧ I ≤ P} := rfl

/-- Membership characterization for `PaperLib.Ideal.kRadical`. -/
@[grind =]
theorem mem_kRadical_iff {I : Ideal R} {x : R} :
    x ∈ kRadical I ↔ ∀ ⦃P : Ideal R⦄, IsKPrime P → I ≤ P → x ∈ P := by
  simp only [kRadical_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- The $k$-radical of any ideal is a $k$-ideal. -/
theorem kRadical_isKIdeal (I : Ideal R) : IsKIdeal (kRadical I) :=
  IsKIdeal.sInf fun _ hP ↦ hP.1.isKIdeal

/-- Every ideal is contained in its $k$-radical. -/
theorem le_kRadical (I : Ideal R) : I ≤ kRadical I := le_sInf fun _ hP ↦ hP.2

/-- The $k$-closure of any ideal is contained in its $k$-radical. -/
theorem kClosure_le_kRadical (I : Ideal R) : kClosure I ≤ kRadical I :=
  (kClosure_le_iff (kRadical_isKIdeal I)).mpr (le_kRadical I)

/-- The $k$-radical operator is monotone with respect to ideal inclusion. -/
@[gcongr, mono]
theorem kRadical_mono {I J : Ideal R} (h : I ≤ J) : kRadical I ≤ kRadical J :=
  le_sInf fun _ hP ↦ sInf_le ⟨hP.1, h.trans hP.2⟩

/-- Replacing an ideal by its $k$-closure leaves its $k$-radical unchanged. -/
@[simp]
theorem kRadical_kClosure (I : Ideal R) : kRadical (kClosure I) = kRadical I :=
  le_antisymm (le_sInf fun _ hP ↦ sInf_le ⟨hP.1, (kClosure_le_iff hP.1.isKIdeal).mpr hP.2⟩)
    (kRadical_mono (le_kClosure I))

/-- The $k$-radical of `⊤` is `⊤`. -/
@[simp]
theorem kRadical_top : kRadical (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_kRadical_iff.mpr fun _ hP htop ↦
    (hP.ne_top (top_unique htop)).elim

/-- An ideal has $k$-radical equal to `⊤` if and only if its $k$-closure equals `⊤`. -/
theorem kRadical_eq_top_iff {I : Ideal R} : kRadical I = ⊤ ↔ kClosure I = ⊤ := by
  refine ⟨fun htop ↦ by_contra fun hne ↦ ?_, fun htop ↦ by rw [← kRadical_kClosure, htop,
    kRadical_top]⟩
  obtain ⟨M, hM, hIM⟩ := kClosure_ne_top_iff_exists_isKMaximal.mp hne
  exact hM.ne_top (top_unique (htop ▸ sInf_le ⟨hM.isKPrime, hIM⟩))

/-- For a $k$-prime ideal `P`, `kRadical I ≤ P` holds if and only if `I ≤ P`. -/
theorem IsKPrime.kRadical_le_iff {I P : Ideal R} (hP : IsKPrime P) : kRadical I ≤ P ↔ I ≤ P :=
  ⟨(le_kRadical I).trans, fun hIP ↦ sInf_le ⟨hP, hIP⟩⟩

/-- Idempotence of `PaperLib.Ideal.kRadical`. -/
@[simp]
theorem kRadical_idem (I : Ideal R) : kRadical (kRadical I) = kRadical I :=
  le_antisymm (le_sInf fun _ ⟨hP, hIP⟩ ↦ sInf_le ⟨hP, hP.kRadical_le_iff.mpr hIP⟩)
    (le_kRadical (kRadical I))

/-- The $k$-radical of a product equals the intersection of the $k$-radicals. -/
theorem kRadical_mul (I J : Ideal R) : kRadical (I * J) = kRadical I ⊓ kRadical J := by
  refine le_antisymm
    (le_inf (kRadical_mono _root_.Ideal.mul_le_left) (kRadical_mono _root_.Ideal.mul_le_right)) ?_
  refine le_sInf fun P ⟨hP, hIJP⟩ ↦ ?_
  rcases hP.isPrime.mul_le.mp hIJP with hIP | hJP
  · exact inf_le_left.trans (sInf_le ⟨hP, hIP⟩)
  · exact inf_le_right.trans (sInf_le ⟨hP, hJP⟩)

/-- The $k$-radical of a binary intersection equals the intersection of the $k$-radicals. -/
theorem kRadical_inf (I J : Ideal R) : kRadical (I ⊓ J) = kRadical I ⊓ kRadical J := by
  refine le_antisymm (le_inf (kRadical_mono inf_le_left) (kRadical_mono inf_le_right)) ?_
  rw [← kRadical_mul]
  exact kRadical_mono _root_.Ideal.mul_le_inf

/-- The $k$-radical of a product equals the $k$-radical of the intersection. -/
theorem kRadical_mul_eq_inf (I J : Ideal R) : kRadical (I * J) = kRadical (I ⊓ J) := by
  rw [kRadical_mul, kRadical_inf]

/-- **Radical equality for $k$-ideals**: for every $k$-ideal `I : Ideal R`, the $k$-radical
`kRadical I` coincides with the ordinary radical `I.radical`. -/
theorem IsKIdeal.kRadical_eq_radical {I : Ideal R} (hI : IsKIdeal I) :
    kRadical I = I.radical := by
  refine le_antisymm (fun r hr ↦ by_contra fun hr_rad ↦ ?_)
    (fun r ⟨n, hrn⟩ ↦ mem_kRadical_iff.mpr fun P hP hIP ↦ hP.mem_of_pow_mem n (hIP hrn))
  have hdisj : Disjoint (I : Set R) (Submonoid.powers r : Set R) :=
    Set.disjoint_right.mpr (by rintro _ ⟨n, rfl⟩ hxI; exact hr_rad ⟨n, hxI⟩)
  obtain ⟨P, hIP, hP, hPdisj⟩ :=
    exists_isKPrime_le_disjoint_submonoid hI (Submonoid.powers r) hdisj
  exact Set.disjoint_right.mp hPdisj (Submonoid.mem_powers r) (mem_kRadical_iff.mp hr hP hIP)

/-- For every ideal `A : Ideal R`, `kRadical A` equals `(kClosure A).radical`. -/
theorem kRadical_eq_radical_kClosure (A : Ideal R) : kRadical A = (kClosure A).radical := by
  rw [← kRadical_kClosure, (kClosure_isKIdeal A).kRadical_eq_radical]

/-- The $k$-radical of an ideal `I` equals the intersection of all minimal $k$-primes over `I`. -/
theorem kRadical_eq_sInf_minimalKPrimes (I : Ideal R) : kRadical I = sInf (minimalKPrimes I) := by
  refine le_antisymm (le_sInf fun _ hQ ↦ sInf_le ⟨hQ.isKPrime, hQ.le⟩)
    (le_sInf fun _ ⟨hP, hIP⟩ ↦ ?_)
  obtain ⟨Q, hQ, hQP⟩ := exists_minimalKPrimes_le hP hIP
  exact (sInf_le hQ).trans hQP

/-- An ideal `I : Ideal R` is *$k$-radical* if `kRadical I = I`. -/
@[expose]
def IsKRadical (I : Ideal R) : Prop := kRadical I = I

/-- Definitional unfolding of `PaperLib.Ideal.IsKRadical`. -/
lemma isKRadical_def (I : Ideal R) : IsKRadical I ↔ kRadical I = I := Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKRadical`. -/
@[simp, grind =]
theorem isKRadical_iff {I : Ideal R} : IsKRadical I ↔ kRadical I = I := Iff.rfl

/-- Every $k$-radical ideal is a $k$-ideal. -/
theorem IsKRadical.isKIdeal {I : Ideal R} (hI : IsKRadical I) : IsKIdeal I :=
  hI ▸ kRadical_isKIdeal I

/-- Rewriting lemma for `IsKRadical I`. -/
theorem IsKRadical.kRadical_eq {I : Ideal R} (hI : IsKRadical I) : kRadical I = I := hI

/-- **Four-way characterization of proper $k$-semiprime ideals**: for a proper $k$-ideal `I`,
being $k$-semiprime, being a nonempty intersection of $k$-primes, being $k$-radical, and being
radical are all equivalent. -/
theorem isKSemiprime_tfae {I : Ideal R} (hIk : IsKIdeal I) (hIne : I ≠ ⊤) :
    List.TFAE
      [IsKSemiprime I,
       ∃ S : Set (Ideal R), S.Nonempty ∧ (∀ P ∈ S, IsKPrime P) ∧ I = sInf S,
       IsKRadical I,
       I.IsRadical] := by
  tfae_have 1 → 4 := fun h ↦ (IsSemiprime.iff_isRadical.mp h.isSemiprime).2
  tfae_have 4 → 3 := fun h ↦ by rw [isKRadical_iff, hIk.kRadical_eq_radical]; exact h.radical
  tfae_have 3 → 2 := fun h ↦ by
    obtain ⟨M, hM, hIM⟩ := exists_le_isKMaximal hIk hIne
    exact ⟨{P : Ideal R | IsKPrime P ∧ I ≤ P}, ⟨M, hM.isKPrime, hIM⟩, fun _ hP ↦ hP.1, h.symm⟩
  tfae_have 2 → 1 := by
    rintro ⟨S, ⟨P₀, hP₀⟩, hS, rfl⟩
    refine ⟨IsKIdeal.sInf fun P hP ↦ (hS P hP).isKIdeal,
      fun htop ↦ (hS P₀ hP₀).ne_top (top_unique (htop ▸ sInf_le hP₀)),
      fun A hAk hsq ↦ le_sInf fun P hP ↦
        (hS P hP).isKSemiprime.le_of_kSq_le hAk (hsq.trans (sInf_le hP))⟩
  tfae_finish

/-- `kRadical I` is $k$-semiprime if and only if `kClosure I ≠ ⊤`. -/
theorem isKSemiprime_kRadical_iff {I : Ideal R} : IsKSemiprime (kRadical I) ↔ kClosure I ≠ ⊤ := by
  refine ⟨fun h htop ↦ h.ne_top (kRadical_eq_top_iff.mpr htop), fun hne ↦ ?_⟩
  have hne' : kRadical I ≠ ⊤ := mt kRadical_eq_top_iff.mp hne
  exact ((isKSemiprime_tfae (kRadical_isKIdeal I) hne').out 3 1).mp (kRadical_idem I)

/-- Universal property of `PaperLib.Ideal.kRadical`: `kRadical I ≤ Q ↔ I ≤ Q` for any
$k$-semiprime `Q`. -/
theorem kRadical_le_iff_of_isKSemiprime {I Q : Ideal R} (hQ : IsKSemiprime Q) :
    kRadical I ≤ Q ↔ I ≤ Q := by
  refine ⟨(le_kRadical I).trans, fun hIQ ↦ ?_⟩
  have hrad : IsKRadical Q := ((isKSemiprime_tfae hQ.isKIdeal hQ.ne_top).out 1 3).mp hQ
  exact hrad.kRadical_eq ▸ kRadical_mono hIQ

namespace KIdeal

/-- The bundled $k$-radical `I.kRadical` of a $k$-ideal `I : KIdeal R`. -/
@[expose]
def kRadical (I : KIdeal R) : KIdeal R :=
  ⟨Ideal.kRadical I.toIdeal, Ideal.kRadical_isKIdeal I.toIdeal⟩

/-- Underlying ideal of `KIdeal.kRadical`. -/
@[simp]
theorem toIdeal_kRadical (I : KIdeal R) : I.kRadical.toIdeal = Ideal.kRadical I.toIdeal := rfl

/-- Membership characterization for `KIdeal.kRadical`. -/
@[grind =]
theorem mem_kRadical_iff {I : KIdeal R} {x : R} :
    x ∈ I.kRadical ↔ ∀ ⦃P : KIdeal R⦄, P.IsKPrime → I ≤ P → x ∈ P := by
  simp only [← mem_toIdeal, toIdeal_kRadical, Ideal.mem_kRadical_iff]
  exact ⟨fun h P hP hIP ↦ h (isKPrime_iff_toIdeal.mp hP) hIP,
    fun h P hP hIP ↦ h (P := ⟨P, hP.isKIdeal⟩) (isKPrime_iff_toIdeal.mpr hP) hIP⟩

/-- Every bundled $k$-ideal lies in its $k$-radical. -/
theorem le_kRadical (I : KIdeal R) : I ≤ I.kRadical := Ideal.le_kRadical I.toIdeal

/-- Monotonicity of `KIdeal.kRadical`. -/
@[gcongr, mono]
theorem kRadical_mono {I J : KIdeal R} (h : I ≤ J) : I.kRadical ≤ J.kRadical :=
  Ideal.kRadical_mono h

/-- Idempotence of `KIdeal.kRadical`. -/
@[simp]
theorem kRadical_idem (I : KIdeal R) : I.kRadical.kRadical = I.kRadical :=
  toIdeal_injective (Ideal.kRadical_idem I.toIdeal)

/-- The bundled $k$-radical of `⊤` is `⊤`. -/
@[simp]
theorem kRadical_top : (⊤ : KIdeal R).kRadical = ⊤ :=
  toIdeal_injective Ideal.kRadical_top

/-- A bundled $k$-ideal has $k$-radical `⊤` iff it is `⊤`. -/
theorem kRadical_eq_top_iff {I : KIdeal R} : I.kRadical = ⊤ ↔ I = ⊤ := by
  rw [← toIdeal_inj, toIdeal_kRadical, toIdeal_top, Ideal.kRadical_eq_top_iff,
    I.isKIdeal'.kClosure_eq, ← toIdeal_top, toIdeal_inj]

/-- Multiplication compatibility of `KIdeal.kRadical`. -/
theorem kRadical_mul (I J : KIdeal R) : (I * J).kRadical = I.kRadical ⊓ J.kRadical :=
  toIdeal_injective <| by
    simp only [toIdeal_kRadical, toIdeal_mul, Ideal.kRadical_kClosure, Ideal.kRadical_mul,
      toIdeal_inf]

/-- Intersection compatibility of `KIdeal.kRadical`. -/
theorem kRadical_inf (I J : KIdeal R) : (I ⊓ J).kRadical = I.kRadical ⊓ J.kRadical :=
  toIdeal_injective <| by simp only [toIdeal_kRadical, toIdeal_inf, Ideal.kRadical_inf]

/-- A bundled $k$-ideal `I : KIdeal R` is *$k$-radical* if `I.kRadical = I`. -/
@[expose]
def IsKRadical (I : KIdeal R) : Prop := I.kRadical = I

/-- Equivalence characterization of `KIdeal.IsKRadical`. -/
@[simp, grind =]
theorem isKRadical_iff {I : KIdeal R} : I.IsKRadical ↔ I.kRadical = I := Iff.rfl

/-- Four-way characterization of bundled proper $k$-semiprime ideals. -/
theorem isKSemiprime_tfae {I : KIdeal R} (hIne : I ≠ ⊤) :
    List.TFAE
      [I.IsKSemiprime,
       ∃ S : Set (KIdeal R), S.Nonempty ∧ (∀ P ∈ S, P.IsKPrime) ∧ I = sInf S,
       I.IsKRadical,
       I.toIdeal.IsRadical] := by
  tfae_have 1 → 4 := fun h ↦
    ((Ideal.isKSemiprime_tfae I.isKIdeal' (fun htop ↦ hIne (toIdeal_inj.mp htop))).out 1 4).mp
      (isKSemiprime_iff_toIdeal.mp h)
  tfae_have 4 → 3 := fun h ↦
    toIdeal_injective (by rw [toIdeal_kRadical, I.isKIdeal'.kRadical_eq_radical]; exact h.radical)
  tfae_have 3 → 2 := fun h ↦ by
    obtain ⟨M, hM, hIM⟩ := exists_le_isKMaximal hIne
    refine ⟨{P : KIdeal R | P.IsKPrime ∧ I ≤ P}, ⟨M, hM.isKPrime, hIM⟩, fun _ hP ↦ hP.1, ?_⟩
    exact le_antisymm (le_sInf fun _ hP ↦ hP.2)
      (fun x hx ↦ by rw [← h, mem_kRadical_iff]; exact fun P hP hIP ↦ mem_sInf.mp hx P ⟨hP, hIP⟩)
  tfae_have 2 → 1 := by
    rintro ⟨S, ⟨P₀, hP₀⟩, hS, rfl⟩
    refine ⟨fun htop ↦ (hS P₀ hP₀).ne_top (top_unique (htop ▸ sInf_le hP₀)),
      fun A hA ↦ le_sInf fun P hP ↦ ?_⟩
    exact ((isKSemiprime_iff_toIdeal.mp (hS P hP).isKSemiprime).le_of_kSq_le A.isKIdeal'
      (by simpa [KIdeal.le_iff_toIdeal_le, KIdeal.toIdeal_pow] using hA.trans (sInf_le hP)))
  tfae_finish

end KIdeal

section Contraction

variable {S : Type*} [CommSemiring S]

/-- Radical commutes with contraction along any semiring homomorphism. -/
theorem radical_comap (f : R →+* S) (J : Ideal S) : (J.comap f).radical = J.radical.comap f :=
  (_root_.Ideal.comap_radical f J).symm

/-- The $k$-radical of a contraction is contained in the contraction of the $k$-radical. -/
theorem kRadical_comap_le (f : R →+* S) (J : Ideal S) :
    kRadical (J.comap f) ≤ (kRadical J).comap f := by
  rw [kRadical_eq_radical_kClosure, kRadical_eq_radical_kClosure, ← radical_comap]
  exact _root_.Ideal.radical_mono (kClosure_comap_le f J)

/-- For every $k$-ideal `J : Ideal S`, contraction commutes with taking the $k$-radical:
`kRadical (J.comap f) = (kRadical J).comap f`. -/
theorem kRadical_comap (f : R →+* S) {J : Ideal S} (hJ : IsKIdeal J) :
    kRadical (J.comap f) = (kRadical J).comap f := by
  rw [(hJ.comap f).kRadical_eq_radical, radical_comap, hJ.kRadical_eq_radical]

/-- Bundled contraction commutes with taking the $k$-radical. -/
theorem KIdeal.kRadical_comap (f : R →+* S) (J : KIdeal S) :
    (J.comap f).kRadical = J.kRadical.comap f :=
  toIdeal_injective (Ideal.kRadical_comap f J.isKIdeal')

end Contraction

end KSemiprimeAndKRadical

end Ideal

/-! ### 4. Weakly Noetherian Semirings and Finiteness of Minimal $k$-Primes -/

namespace Ring

/-- A semiring `R` is *weakly Noetherian* if its lattice of $k$-ideals `Ideal.KIdeal R`
satisfies the ascending chain condition, i.e. strict reverse inclusion `(· > ·)` on
`Ideal.KIdeal R` is well-founded. -/
class IsWeaklyNoetherian (R : Type*) [Semiring R] : Prop where
  /-- Strict reverse inclusion on `Ideal.KIdeal R` is well-founded. -/
  wellFounded_gt : WellFounded (fun a b : Ideal.KIdeal R ↦ b < a)

section Semiring

variable {R : Type*} [Semiring R]

/-- Ascending chain condition (`WellFoundedGT`) on `Ideal.KIdeal R` for weakly Noetherian `R`. -/
instance instWellFoundedGT_kIdeal [IsWeaklyNoetherian R] : WellFoundedGT (Ideal.KIdeal R) :=
  IsWeaklyNoetherian.wellFounded_gt

/-- Definitional unfolding of `PaperLib.Ring.IsWeaklyNoetherian`. -/
lemma isWeaklyNoetherian_def :
    IsWeaklyNoetherian R ↔ WellFounded (fun a b : Ideal.KIdeal R ↦ b < a) :=
  ⟨fun h ↦ h.wellFounded_gt, fun h ↦ ⟨h⟩⟩

/-- Equivalence between `PaperLib.Ring.IsWeaklyNoetherian R` and
`WellFoundedGT (Ideal.KIdeal R)`. -/
theorem isWeaklyNoetherian_iff_wellFoundedGT :
    IsWeaklyNoetherian R ↔ WellFoundedGT (Ideal.KIdeal R) :=
  ⟨fun h ↦ h.wellFounded_gt, fun h ↦ ⟨h⟩⟩

/-- Accessibility characterization of `PaperLib.Ring.IsWeaklyNoetherian`. -/
theorem isWeaklyNoetherian_iff_acc :
    IsWeaklyNoetherian R ↔ ∀ I : Ideal.KIdeal R, Acc (fun a b : Ideal.KIdeal R ↦ b < a) I :=
  isWeaklyNoetherian_def.trans ⟨fun h I ↦ h.apply I, fun h ↦ ⟨h⟩⟩

/-- Ascending-chain stabilization characterization of `PaperLib.Ring.IsWeaklyNoetherian`. -/
theorem isWeaklyNoetherian_iff_monotone_stabilizes :
    IsWeaklyNoetherian R ↔ ∀ f : ℕ →o Ideal.KIdeal R, ∃ n, ∀ m, n ≤ m → f n = f m :=
  isWeaklyNoetherian_iff_wellFoundedGT.trans wellFoundedGT_iff_monotone_chain_condition

/-- Every Noetherian ring (or Noetherian semiring) is weakly Noetherian. -/
instance (priority := 100) IsWeaklyNoetherian.of_isNoetherianRing [IsNoetherianRing R] :
    IsWeaklyNoetherian R := by
  have hwf : WellFoundedGT (Ideal R) := isNoetherian_iff.mp ‹IsNoetherianRing R›
  exact ⟨Subrelation.wf (r := InvImage (fun a b : Ideal R ↦ b < a) Ideal.KIdeal.toIdeal)
    (fun h ↦ Ideal.KIdeal.toIdeal_strictMono h) (InvImage.wf Ideal.KIdeal.toIdeal hwf)⟩

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Weak Noetherian finiteness of minimal $k$-primes**: if `R` is a weakly Noetherian
commutative semiring, then `Ideal.minimalKPrimes I` is finite for every ideal `I : Ideal R`. -/
theorem IsWeaklyNoetherian.finite_minimalKPrimes [IsWeaklyNoetherian R] (I : Ideal R) :
    (Ideal.minimalKPrimes I).Finite := by
  rw [← Ideal.minimalKPrimes_kClosure]
  let K₀ : Ideal.KIdeal R := ⟨Ideal.kClosure I, Ideal.kClosure_isKIdeal I⟩
  change (Ideal.minimalKPrimes K₀.toIdeal).Finite
  refine WellFounded.induction
    (C := fun K : Ideal.KIdeal R ↦ (Ideal.minimalKPrimes K.toIdeal).Finite)
    IsWeaklyNoetherian.wellFounded_gt K₀ fun K ih ↦ ?_
  by_cases htop : K = ⊤
  · subst htop; simp
  by_cases hprime : K.IsKPrime
  · rw [Ideal.KIdeal.isKPrime_iff_toIdeal] at hprime
    rw [hprime.minimalKPrimes_eq_singleton]
    exact Set.finite_singleton _
  rw [Ideal.KIdeal.isKPrime_iff, not_and_or] at hprime
  have hnot : ¬ ∀ ⦃A B : Ideal.KIdeal R⦄, A * B ≤ K → A ≤ K ∨ B ≤ K :=
    hprime.resolve_left (not_not.mpr htop)
  push Not at hnot
  obtain ⟨A, B, hAB, hAK, hBK⟩ := hnot
  let A' : Ideal.KIdeal R := K ⊔ A
  let B' : Ideal.KIdeal R := K ⊔ B
  have hfinA' : (Ideal.minimalKPrimes A'.toIdeal).Finite :=
    ih A' (lt_of_le_of_ne le_sup_left fun heq ↦ hAK (heq ▸ le_sup_right))
  have hfinB' : (Ideal.minimalKPrimes B'.toIdeal).Finite :=
    ih B' (lt_of_le_of_ne le_sup_left fun heq ↦ hBK (heq ▸ le_sup_right))
  have hA'B' : A' * B' ≤ K := by
    rw [Ideal.KIdeal.sup_mul, Ideal.KIdeal.mul_sup, Ideal.KIdeal.mul_sup]
    exact sup_le (sup_le ((Ideal.KIdeal.mul_le_inf _ _).trans inf_le_left)
      ((Ideal.KIdeal.mul_le_inf _ _).trans inf_le_left))
      (sup_le ((Ideal.KIdeal.mul_le_inf _ _).trans inf_le_right) hAB)
  have hsub : Ideal.minimalKPrimes K.toIdeal ⊆
      Ideal.minimalKPrimes A'.toIdeal ∪ Ideal.minimalKPrimes B'.toIdeal := by
    intro P hP
    have hmul : A'.toIdeal * B'.toIdeal ≤ P :=
      ((Ideal.le_kClosure _).trans hA'B').trans hP.le
    rcases hP.isKPrime.isPrime.mul_le.mp hmul with hAP | hBP
    · exact Or.inl ⟨⟨hP.isKPrime, hAP⟩, fun Q ⟨hQk, hQA'⟩ hQP ↦
        (hP.eq_of_le hQk ((Ideal.KIdeal.toIdeal_mono le_sup_left).trans hQA') hQP).symm.le⟩
    · exact Or.inr ⟨⟨hP.isKPrime, hBP⟩, fun Q ⟨hQk, hQB'⟩ hQP ↦
        (hP.eq_of_le hQk ((Ideal.KIdeal.toIdeal_mono le_sup_left).trans hQB') hQP).symm.le⟩
  exact (hfinA'.union hfinB').subset hsub

end CommSemiring

end Ring

namespace Ideal

/-- Bundled weak Noetherian finiteness of minimal $k$-primes. -/
theorem KIdeal.finite_minimalKPrimes {R : Type*} [CommSemiring R] [Ring.IsWeaklyNoetherian R]
    (I : KIdeal R) : I.minimalKPrimes.Finite :=
  ((Ring.IsWeaklyNoetherian.finite_minimalKPrimes I.toIdeal).preimage
    KIdeal.toIdeal_injective.injOn).subset fun _ hP ↦ KIdeal.mem_minimalKPrimes_iff_toIdeal.mp hP

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses on `ℕ` -/

section Witnesses

private lemma nat_isKIdeal_span_singleton (d : ℕ) : IsKIdeal (_root_.Ideal.span {d}) := by
  intro x y hx hxy
  rw [_root_.Ideal.mem_span_singleton] at hx hxy ⊢
  exact (Nat.dvd_add_right hx).mp hxy

private lemma nat_exists_span_singleton_of_isKIdeal {J : Ideal ℕ} (hJk : IsKIdeal J) :
    ∃ d : ℕ, J = _root_.Ideal.span {d} := by
  classical
  by_cases hbot : J = ⊥
  · exact ⟨0, by rw [hbot, _root_.Ideal.span_singleton_zero]⟩
  have hne : ∃ n : ℕ, n ∈ J ∧ n ≠ 0 := by
    by_contra h; push Not at h
    exact hbot (eq_bot_iff.mpr fun n hn ↦ _root_.Ideal.mem_bot.mpr (h n hn))
  let d : ℕ := Nat.find hne
  have hd_mem : d ∈ J := (Nat.find_spec hne).1
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (Nat.find_spec hne).2
  refine ⟨d, le_antisymm (fun m hm ↦ ?_)
    (_root_.Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem))⟩
  have hr : m % d ∈ J := hJk.mem_of_add_mem_left (J.mul_mem_right (m / d) hd_mem)
    ((Nat.div_add_mod m d).symm ▸ hm)
  have hr0 : m % d = 0 := by_contra fun hr_ne ↦
    Nat.find_min hne (Nat.mod_lt m hd_pos) ⟨hr, hr_ne⟩
  exact _root_.Ideal.mem_span_singleton.mpr (Nat.dvd_of_mod_eq_zero hr0)

private def natZeroOrGeTwoIdeal : Ideal ℕ where
  carrier := {n : ℕ | n = 0 ∨ 2 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb) <;> [exact Or.inl rfl; exact Or.inr (by omega);
      exact Or.inr (by omega); exact Or.inr (by omega)]
  smul_mem' := by
    rintro c x (rfl | hx)
    · exact Or.inl (mul_zero c)
    · rcases c with _ | c
      · exact Or.inl (zero_mul x)
      · exact Or.inr (le_trans hx (Nat.le_mul_of_pos_left x (Nat.succ_pos c)))

/-- In `ℕ`, the ideal `Ideal.span {(2 : ℕ)}` is $k$-maximal. -/
theorem nat_isKMaximal_span_two : IsKMaximal (_root_.Ideal.span {(2 : ℕ)}) := by
  refine ⟨nat_isKIdeal_span_singleton 2, fun htop ↦ ?_, fun J hJk hJne hle ↦ ?_⟩
  · have h1 : (1 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ)} := htop ▸ Submodule.mem_top
    rw [_root_.Ideal.mem_span_singleton] at h1; omega
  · obtain ⟨d, rfl⟩ := nat_exists_span_singleton_of_isKIdeal hJk
    have hd2 : d ∣ 2 := _root_.Ideal.mem_span_singleton.mp (hle (_root_.Ideal.subset_span rfl))
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hJne (_root_.Ideal.span_singleton_eq_top.mpr isUnit_one)
    rw [(Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hd1]

/-- In `ℕ`, the ideal `Ideal.span {(2 : ℕ)}` is not maximal among all ideals, as it is strictly
contained in the proper ideal `Ideal.span {(2 : ℕ), 3}`. -/
theorem nat_not_isMaximal_span_two : ¬ (_root_.Ideal.span {(2 : ℕ)}).IsMaximal := by
  intro hmax
  have hle : _root_.Ideal.span {(2 : ℕ)} ≤ _root_.Ideal.span {(2 : ℕ), 3} := by
    rw [_root_.Ideal.span_le]; rintro _ rfl; exact _root_.Ideal.subset_span (by simp)
  have hne_top : _root_.Ideal.span {(2 : ℕ), 3} ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ), 3} := htop ▸ Submodule.mem_top
    have hsub : _root_.Ideal.span {(2 : ℕ), 3} ≤ natZeroOrGeTwoIdeal := by
      rw [_root_.Ideal.span_le]; rintro x (rfl | rfl) <;> exact Or.inr (by decide)
    rcases hsub h1 with h10 | h12 <;> omega
  have h3 : (3 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ)} :=
    hmax.eq_of_le hne_top hle ▸ _root_.Ideal.subset_span (by simp)
  rw [_root_.Ideal.mem_span_singleton] at h3; omega

/-- In `ℕ`, the ideal `Ideal.span {(2 : ℕ)}` is $k$-prime. -/
theorem nat_isKPrime_span_two : IsKPrime (_root_.Ideal.span {(2 : ℕ)}) :=
  nat_isKMaximal_span_two.isKPrime

/-- In `ℕ`, the ideal `Ideal.span {(6 : ℕ)}` is $k$-semiprime. -/
theorem nat_isKSemiprime_span_six : IsKSemiprime (_root_.Ideal.span {(6 : ℕ)}) := by
  refine isKSemiprime_iff_isSemiprime_and_isKIdeal.mpr
    ⟨IsSemiprime.iff_sq_mem.mpr ⟨fun htop ↦ ?_, fun a ha ↦ ?_⟩, nat_isKIdeal_span_singleton 6⟩
  · have h1 : (1 : ℕ) ∈ _root_.Ideal.span {(6 : ℕ)} := htop ▸ Submodule.mem_top
    rw [_root_.Ideal.mem_span_singleton] at h1; omega
  · rw [_root_.Ideal.mem_span_singleton] at ha ⊢
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide) ha))
      (Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide) ha))

/-- In `ℕ`, the ideal `Ideal.span {(6 : ℕ)}` is not $k$-prime. -/
theorem nat_not_isKPrime_span_six : ¬ IsKPrime (_root_.Ideal.span {(6 : ℕ)}) := by
  intro hP
  rcases hP.isPrime.mem_or_mem
      (_root_.Ideal.subset_span rfl : (2 : ℕ) * 3 ∈ _root_.Ideal.span {6}) with h | h <;>
    · rw [_root_.Ideal.mem_span_singleton] at h; omega

/-- In `ℕ`, the unique minimal $k$-prime over `⊥` is `⊥`. -/
theorem nat_minimalKPrimes_bot : minimalKPrimes (⊥ : Ideal ℕ) = {⊥} :=
  (IsPrime.isKPrime_of_isKIdeal _root_.Ideal.isPrime_bot isKIdeal_bot).minimalKPrimes_eq_singleton

/-- The commutative semiring `ℕ` is weakly Noetherian. -/
theorem nat_isWeaklyNoetherian : Ring.IsWeaklyNoetherian ℕ := by
  rw [Ring.isWeaklyNoetherian_iff_acc]
  have hpos : ∀ d : ℕ, 0 < d →
      ∀ K : KIdeal ℕ, K.toIdeal = _root_.Ideal.span {d} →
        Acc (fun a b : KIdeal ℕ ↦ b < a) K := fun d ↦ by
    refine Nat.strong_induction_on d fun d ih hd K hKd ↦ ⟨K, fun L hKL ↦ ?_⟩
    obtain ⟨e, hLe⟩ := nat_exists_span_singleton_of_isKIdeal L.isKIdeal'
    have hed : e ∣ d := by
      have hdL : d ∈ L.toIdeal :=
        hKL.le (by rw [← KIdeal.mem_toIdeal, hKd]; exact _root_.Ideal.subset_span rfl)
      rwa [hLe, _root_.Ideal.mem_span_singleton] at hdL
    have he_pos : 0 < e := Nat.pos_of_ne_zero fun he0 ↦ by
      subst he0; rw [zero_dvd_iff] at hed; omega
    have he_lt : e < d := lt_of_le_of_ne (Nat.le_of_dvd hd hed) fun hed_eq ↦
      hKL.ne (KIdeal.toIdeal_injective (by rw [hKd, hLe, hed_eq]))
    exact ih e he_lt he_pos L hLe
  intro K
  by_cases hbot : K = ⊥
  · subst hbot
    refine ⟨⊥, fun L hL ↦ ?_⟩
    obtain ⟨d, hLd⟩ := nat_exists_span_singleton_of_isKIdeal L.isKIdeal'
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
      subst hd0; exact hL.ne (KIdeal.toIdeal_injective (by simpa using hLd.symm))
    exact hpos d hd_pos L hLd
  · obtain ⟨d, hKd⟩ := nat_exists_span_singleton_of_isKIdeal K.isKIdeal'
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
      subst hd0; exact hbot (KIdeal.toIdeal_injective (by simpa using hKd))
    exact hpos d hd_pos K hKd

end Witnesses

end Ideal

end PaperLib
