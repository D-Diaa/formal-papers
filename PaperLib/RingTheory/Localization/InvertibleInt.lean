module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Invertible Integers in Endomorphism Rings and Reduced Scaling Multipliers

This module develops invertible integers in endomorphism rings of additive commutative groups
(`AddCommGroup.IsInvertibleInt`), the scalar-multiplication additive automorphism
(`AddCommGroup.IsInvertibleInt.zsmulAddEquiv`), the prime-factor characterization of invertibility
(`AddCommGroup.isInvertibleInt_natCast_iff_primeFactors`), invertibility criteria over
localizations of $\mathbb{Z}$, reduced scaling multipliers (`Int.scaleMultiplierLeft`,
`Int.scaleMultiplierRight`), and maximal-prime-power (`Nat.divMaxPow`) and $2$-adic factorizations
of scalar-multiplication automorphisms.

## Main declarations

- `AddCommGroup.IsInvertibleInt`, `AddCommGroup.IsInvertibleInt.zsmulAddEquiv`: unit condition for
  $(m : \mathrm{End}_{\mathbb{Z}}(A))$ and the induced automorphism $a \mapsto m \bullet a$.
- `AddCommGroup.isInvertibleInt_natCast_iff_primeFactors`: prime-factor criterion for invertibility.
- `Ideal.isPrime_span_natCast_of_prime`, `AddCommGroup.isInvertibleInt_ring_iff`,
  `AddCommGroup.isInvertibleInt_localizationAtPrime_iff`,
  `AddCommGroup.not_isInvertibleInt_of_isLocalizationAtPrime`: ring and $\mathbb{Z}_{(p)}$ criteria.
- `Int.scaleMultiplierLeft`, `Int.scaleMultiplierRight`: reduced scaling multipliers
  $a = |\chi'| / \gcd(|\chi|, |\chi'|)$ and $b = |\chi| / \gcd(|\chi|, |\chi'|)$ and their
  invertibility when $p$-adic valuations agree at non-invertible primes.
- `Nat.divMaxPow_pos`, `Nat.divMaxPow_dvd`, `Nat.odd_divMaxPow_two`,
  `Int.odd_natCast_divMaxPow_two`, `AddCommGroup.isInvertibleInt_divMaxPow`,
  `AddCommGroup.isInvertibleInt_pow_padicValNat`,
  `AddCommGroup.zsmulAddEquiv_pow_padicValNat_trans_divMaxPow`,
  `AddCommGroup.zsmulAddEquiv_two_pow_padicValNat_trans_divMaxPow`: maximal-prime-power and
  $2$-adic factorizations via `Nat.divMaxPow`.
-/

public section

section PrimeSpanInt

namespace Ideal

/-- If $p$ is a prime natural number, then the principal ideal $(p) \subset \mathbb{Z}$ is prime. -/
theorem isPrime_span_natCast_of_prime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

end Ideal

end PrimeSpanInt

section InvertibleInt

namespace AddCommGroup

variable (A : Type*) [AddCommGroup A]

/-- An integer $m \in \mathbb{Z}$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ if the integer
scalar multiplication endomorphism $(m : \mathrm{End}_{\mathbb{Z}}(A))$ is a unit. -/
@[expose]
def IsInvertibleInt (m : ℤ) : Prop :=
  IsUnit (m : AddMonoid.End A)

variable {A}

/-- Unfolding characterization of `AddCommGroup.IsInvertibleInt`: $m$ acts invertibly on $A$ if
and only if $(m : \mathrm{End}_{\mathbb{Z}}(A))$ is a unit. -/
theorem isInvertibleInt_iff {m : ℤ} :
    IsInvertibleInt A m ↔ IsUnit (m : AddMonoid.End A) :=
  Iff.rfl

/-- An integer $m$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ if and only if the endomorphism
$(m : \mathrm{End}_{\mathbb{Z}}(A))$ is bijective as a map $A \to A$. -/
theorem isInvertibleInt_iff_bijective_end {m : ℤ} :
    IsInvertibleInt A m ↔ Function.Bijective (m : AddMonoid.End A) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 (a : A) : u.inv ((m : AddMonoid.End A) a) = a := by
      simpa [hu] using DFunLike.congr_fun u.inv_val a
    have h2 (a : A) : (m : AddMonoid.End A) (u.inv a) = a := by
      simpa [hu] using DFunLike.congr_fun u.val_inv a
    exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
  · intro hbij
    let e : A ≃+ A := AddEquiv.ofBijective (m : AddMonoid.End A) hbij
    exact ⟨⟨e.toAddMonoidHom, e.symm.toAddMonoidHom,
      AddMonoidHom.ext e.apply_symm_apply, AddMonoidHom.ext e.symm_apply_apply⟩, rfl⟩

/-- An integer $m$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ if and only if the scalar
multiplication map $a \mapsto m \bullet a$ on $A$ is bijective. -/
theorem isInvertibleInt_iff_bijective_zsmul {m : ℤ} :
    IsInvertibleInt A m ↔ Function.Bijective (fun a : A ↦ m • a) := by
  rw [isInvertibleInt_iff_bijective_end]
  convert Iff.rfl using 2
  ext a
  exact AddMonoid.End.intCast_apply m a

/-- A natural number $n$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ if and only if the scalar
multiplication map $a \mapsto n \bullet a$ on $A$ is bijective. -/
theorem isInvertibleInt_natCast_iff_bijective_nsmul {n : ℕ} :
    IsInvertibleInt A (n : ℤ) ↔ Function.Bijective (fun a : A ↦ n • a) := by
  rw [isInvertibleInt_iff_bijective_zsmul]
  simp only [natCast_zsmul]

/-- The canonical additive automorphism $A \simeq_+ A$ given by scalar multiplication by $m$,
when $m$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
@[expose]
noncomputable def IsInvertibleInt.zsmulAddEquiv {m : ℤ} (h : IsInvertibleInt A m) : A ≃+ A :=
  AddEquiv.ofBijective (m : AddMonoid.End A) (isInvertibleInt_iff_bijective_end.mp h)

/-- Equational unfolding of `AddCommGroup.IsInvertibleInt.zsmulAddEquiv`. -/
theorem IsInvertibleInt.zsmulAddEquiv_def {m : ℤ} (h : IsInvertibleInt A m) :
    h.zsmulAddEquiv =
      AddEquiv.ofBijective (m : AddMonoid.End A) (isInvertibleInt_iff_bijective_end.mp h) :=
  rfl

/-- The forward map of `AddCommGroup.IsInvertibleInt.zsmulAddEquiv` acts by $a \mapsto m \bullet
a$. -/
@[simp, grind =]
theorem IsInvertibleInt.zsmulAddEquiv_apply {m : ℤ} (h : IsInvertibleInt A m) (a : A) :
    h.zsmulAddEquiv a = m • a := by
  rw [IsInvertibleInt.zsmulAddEquiv, AddEquiv.ofBijective_apply, AddMonoid.End.intCast_apply]

/-- Scalar multiplication by $m$ on the inverse of `AddCommGroup.IsInvertibleInt.zsmulAddEquiv`
recovers the original element. -/
@[simp, grind =]
theorem IsInvertibleInt.zsmul_zsmulAddEquiv_symm_apply {m : ℤ} (h : IsInvertibleInt A m) (a : A) :
    m • h.zsmulAddEquiv.symm a = a := by
  rw [← h.zsmulAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- Applying the inverse of `AddCommGroup.IsInvertibleInt.zsmulAddEquiv` to $m \bullet a$ recovers
$a$. -/
@[simp, grind =]
theorem IsInvertibleInt.zsmulAddEquiv_symm_zsmul {m : ℤ} (h : IsInvertibleInt A m) (a : A) :
    h.zsmulAddEquiv.symm (m • a) = a := by
  rw [← h.zsmulAddEquiv_apply, AddEquiv.symm_apply_apply]

/-- An additive equivalence $A \simeq_+ B$ preserves invertibility of integers in the endomorphism
ring. -/
theorem isInvertibleInt_congr {B : Type*} [AddCommGroup B] (e : A ≃+ B) {m : ℤ} :
    IsInvertibleInt A m ↔ IsInvertibleInt B m := by
  simp only [isInvertibleInt_iff_bijective_zsmul]
  have hcomm : (fun b : B ↦ m • b) = e ∘ (fun a : A ↦ m • a) ∘ e.symm := by
    ext b
    simp [map_zsmul]
  rw [hcomm, EquivLike.comp_bijective]
  exact (Function.Bijective.of_comp_iff _ (EquivLike.bijective e.symm)).symm

/-- The integer $1$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ for any abelian group $A$. -/
theorem IsInvertibleInt.one : IsInvertibleInt A 1 := by
  simp [IsInvertibleInt]

/-- The integer $-1$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ for any abelian group $A$. -/
theorem IsInvertibleInt.neg_one : IsInvertibleInt A (-1) := by
  simp [IsInvertibleInt]

/-- Negating an integer preserves invertibility in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem isInvertibleInt_neg_iff {m : ℤ} :
    IsInvertibleInt A (-m) ↔ IsInvertibleInt A m := by
  simp [isInvertibleInt_iff]

/-- If $m$ and $n$ are invertible in $\mathrm{End}_{\mathbb{Z}}(A)$, then so is their product
$m \cdot n$. -/
theorem IsInvertibleInt.mul {m n : ℤ} (hm : IsInvertibleInt A m) (hn : IsInvertibleInt A n) :
    IsInvertibleInt A (m * n) := by
  rw [isInvertibleInt_iff, Int.cast_mul]
  exact IsUnit.mul hm hn

/-- If a product $m \cdot n$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$, then the left factor
$m$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem IsInvertibleInt.of_mul_left {m n : ℤ} (h : IsInvertibleInt A (m * n)) :
    IsInvertibleInt A m := by
  rw [isInvertibleInt_iff_bijective_zsmul] at h ⊢
  have hcomp1 : (fun a : A ↦ (m * n) • a) = (fun a : A ↦ m • a) ∘ (fun a : A ↦ n • a) := by
    ext a
    exact mul_smul m n a
  have hcomp2 : (fun a : A ↦ (m * n) • a) = (fun a : A ↦ n • a) ∘ (fun a : A ↦ m • a) := by
    ext a
    rw [mul_comm, mul_smul]
    rfl
  refine ⟨?_, ?_⟩
  · have hinj := h.injective
    rw [hcomp2] at hinj
    exact hinj.of_comp
  · have hsurj := h.surjective
    rw [hcomp1] at hsurj
    exact hsurj.of_comp

/-- If a product $m \cdot n$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$, then the right factor
$n$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem IsInvertibleInt.of_mul_right {m n : ℤ} (h : IsInvertibleInt A (m * n)) :
    IsInvertibleInt A n := by
  rw [mul_comm] at h
  exact h.of_mul_left

/-- A product of two integers is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ if and only if both
factors are invertible in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem isInvertibleInt_mul_iff {m n : ℤ} :
    IsInvertibleInt A (m * n) ↔ IsInvertibleInt A m ∧ IsInvertibleInt A n :=
  ⟨fun h ↦ ⟨h.of_mul_left, h.of_mul_right⟩, fun ⟨hm, hn⟩ ↦ hm.mul hn⟩

/-- If $m$ acts invertibly on $A$, then so does $m^k$ for any $k \in \mathbb{N}$. -/
theorem IsInvertibleInt.pow {m : ℤ} (hm : IsInvertibleInt A m) (k : ℕ) :
    IsInvertibleInt A (m ^ k) := by
  rw [isInvertibleInt_iff, Int.cast_pow]
  exact IsUnit.pow k hm

/-- An integer $m$ acts invertibly on $A$ if and only if its natural absolute value
`Int.natAbs` acts invertibly on $A$. -/
theorem isInvertibleInt_natAbs_iff {m : ℤ} :
    IsInvertibleInt A (m.natAbs : ℤ) ↔ IsInvertibleInt A m := by
  rcases Int.natAbs_eq m with h | h
  · rw [← h]
  · rw [← neg_eq_iff_eq_neg.mpr h, isInvertibleInt_neg_iff]

/-- If a natural number $d$ divides $n$ and $n$ acts invertibly on $A$, then $d$ acts invertibly
on $A$. -/
theorem IsInvertibleInt.of_dvd_natCast {d n : ℕ} (hd : d ∣ n) (hn : IsInvertibleInt A (n : ℤ)) :
    IsInvertibleInt A (d : ℤ) := by
  rcases hd with ⟨k, rfl⟩
  rw [Nat.cast_mul] at hn
  exact hn.of_mul_left

/-- A nonzero natural number $n$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$ if and only if
every prime factor $p$ in `Nat.primeFactors` at $n$ is invertible in
$\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem isInvertibleInt_natCast_iff_primeFactors {n : ℕ} (hn : n ≠ 0) :
    IsInvertibleInt A (n : ℤ) ↔ ∀ p ∈ n.primeFactors, IsInvertibleInt A (p : ℤ) := by
  constructor
  · intro h p hp
    exact h.of_dvd_natCast (Nat.dvd_of_mem_primeFactors hp)
  · induction n using Nat.strongRecOn with
    | ind k ih =>
      intro hprimes
      rcases eq_or_ne k 1 with rfl | hk1
      · exact IsInvertibleInt.one
      · have hp : k.minFac.Prime := Nat.minFac_prime hk1
        rcases k.minFac_dvd with ⟨m, hm⟩
        have hm0 : m ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hm
          exact hn hm
        have hlt : m < k := by
          calc m < k.minFac * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
            _ = k := hm.symm
        have hmin : IsInvertibleInt A (k.minFac : ℤ) :=
          hprimes k.minFac (Nat.mem_primeFactors.mpr ⟨hp, k.minFac_dvd, hn⟩)
        have hm_inv : IsInvertibleInt A (m : ℤ) := by
          refine ih m hlt hm0 fun p hp_mem ↦ hprimes p ?_
          rw [Nat.mem_primeFactors] at hp_mem ⊢
          exact ⟨hp_mem.1, hp_mem.2.1.trans ⟨k.minFac, hm.trans (mul_comm _ _)⟩, hn⟩
        rw [hm, Nat.cast_mul]
        exact hmin.mul hm_inv

/-- If $A$ is a module over a ring $R$ in which $(m : R)$ is a unit, then $m$ is invertible in
$\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem IsInvertibleInt.of_isUnit (R : Type*) [Ring R] [Module R A] {m : ℤ}
    (hu : IsUnit (m : R)) : IsInvertibleInt A m := by
  rw [isInvertibleInt_iff]
  have h := hu.map (Module.toAddMonoidEnd R A)
  rwa [map_intCast] at h

/-- If $R$ is a localization of $\mathbb{Z}$ away from $q \in \mathbb{Z}$, then $q$ acts invertibly
on any $R$-module $A$. -/
theorem IsInvertibleInt.of_isLocalizationAway (R : Type*) [CommRing R] [Algebra ℤ R] (q : ℤ)
    [IsLocalization.Away q R] [Module R A] : IsInvertibleInt A q := by
  refine IsInvertibleInt.of_isUnit R ?_
  have h := IsLocalization.Away.algebraMap_isUnit (S := R) q
  rwa [eq_intCast] at h

/-- In any module over the localization $\mathbb{Z}[q^{-1}]$, the integer $q$ acts invertibly. -/
theorem IsInvertibleInt.of_module_localizationAway (q : ℤ)
    [Module (Localization.Away q) A] : IsInvertibleInt A q :=
  IsInvertibleInt.of_isLocalizationAway (Localization.Away q) q

/-- If $R$ is a localization of $\mathbb{Z}$ at the prime ideal $(p)$, then any prime $\ell \ne p$
acts invertibly on any $R$-module $A$. -/
theorem IsInvertibleInt.of_isLocalizationAtPrime (R : Type*) [CommRing R] [Algebra ℤ R] {p ℓ : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) [(Ideal.span {(p : ℤ)}).IsPrime]
    [IsLocalization.AtPrime R (Ideal.span {(p : ℤ)})] [Module R A] :
    IsInvertibleInt A (ℓ : ℤ) := by
  refine IsInvertibleInt.of_isUnit R ?_
  have hnotmem : (ℓ : ℤ) ∉ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast, Nat.Prime.dvd_iff_eq hℓ hp.ne_one]
    exact hne
  have h := (IsLocalization.AtPrime.isUnit_to_map_iff R (Ideal.span {(p : ℤ)}) (ℓ : ℤ)).mpr hnotmem
  rwa [eq_intCast] at h

/-- In any module over the localization $\mathbb{Z}_{(p)}$ at a prime ideal $(p)$, any prime
$\ell \ne p$ acts invertibly. -/
theorem IsInvertibleInt.of_module_localizationAtPrime {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hne : ℓ ≠ p) [(Ideal.span {(p : ℤ)}).IsPrime]
    [Module (Localization.AtPrime (Ideal.span {(p : ℤ)})) A] :
    IsInvertibleInt A (ℓ : ℤ) :=
  IsInvertibleInt.of_isLocalizationAtPrime
    (Localization.AtPrime (Ideal.span {(p : ℤ)})) hp hℓ hne

/-- Over an associative ring $R$, an integer $m$ acts invertibly on $R$ (viewed as an additive
group) if and only if $(m : R)$ is a unit in $R$. -/
theorem isInvertibleInt_ring_iff (R : Type*) [Ring R] {m : ℤ} :
    IsInvertibleInt R m ↔ IsUnit (m : R) := by
  constructor
  · intro h
    rw [isInvertibleInt_iff_bijective_zsmul] at h
    rcases h.surjective 1 with ⟨r, hr⟩
    dsimp only at hr
    rw [zsmul_eq_mul] at hr
    exact ⟨⟨(m : R), r, hr, (Int.cast_commute m r).symm.trans hr⟩, rfl⟩
  · exact IsInvertibleInt.of_isUnit R

/-- For primes $p$ and $\ell$, the prime $\ell$ acts invertibly on $\mathbb{Z}_{(p)}$ if and only if
$\ell \ne p$. -/
theorem isInvertibleInt_localizationAtPrime_iff {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    [(Ideal.span {(p : ℤ)}).IsPrime] :
    IsInvertibleInt (Localization.AtPrime (Ideal.span {(p : ℤ)})) (ℓ : ℤ) ↔ ℓ ≠ p := by
  rw [isInvertibleInt_ring_iff,
    ← eq_intCast (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))),
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (Ideal.span {(p : ℤ)}) (ℓ : ℤ),
    Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Int.natCast_dvd_natCast,
    Nat.Prime.dvd_iff_eq hℓ hp.ne_one]

/-- For any natural number $p$ such that $(p) \subset \mathbb{Z}$ is prime and any localization
$S$ of $\mathbb{Z}$ at $(p)$, multiplication by $p$ is not invertible in
$\mathrm{End}_{\mathbb{Z}}(S)$. -/
theorem not_isInvertibleInt_of_isLocalizationAtPrime
    (S : Type*) [CommRing S] [Algebra ℤ S] (p : ℕ) [(Ideal.span {(p : ℤ)}).IsPrime]
    [IsLocalization.AtPrime S (Ideal.span {(p : ℤ)})] :
    ¬ IsInvertibleInt S (p : ℤ) := by
  rw [isInvertibleInt_ring_iff, ← eq_intCast (algebraMap ℤ S),
    IsLocalization.AtPrime.isUnit_to_map_iff S (Ideal.span {(p : ℤ)}) (p : ℤ),
    Ideal.mem_primeCompl_iff]
  exact not_not.mpr (Ideal.mem_span_singleton_self (p : ℤ))

/-- For any natural number $p$ such that $(p) \subset \mathbb{Z}$ is prime, multiplication by $p$
is not invertible in $\mathrm{End}_{\mathbb{Z}}(\mathbb{Z}_{(p)})$. -/
theorem not_isInvertibleInt_localizationAtPrime_self (p : ℕ) [(Ideal.span {(p : ℤ)}).IsPrime] :
    ¬ IsInvertibleInt (Localization.AtPrime (Ideal.span {(p : ℤ)})) (p : ℤ) :=
  not_isInvertibleInt_of_isLocalizationAtPrime (Localization.AtPrime (Ideal.span {(p : ℤ)})) p

/-- The integer $2$ is invertible in $\mathrm{End}_{\mathbb{Z}}(\mathbb{Q})$. -/
theorem isInvertibleInt_rat_two : IsInvertibleInt ℚ 2 :=
  IsInvertibleInt.of_isUnit ℚ (by norm_num)

/-- The integer $2$ is not invertible in $\mathrm{End}_{\mathbb{Z}}(\mathbb{Z})$. -/
theorem not_isInvertibleInt_int_two : ¬ IsInvertibleInt ℤ 2 := by
  rw [isInvertibleInt_iff_bijective_zsmul]
  rintro ⟨_, hsurj⟩
  rcases hsurj 1 with ⟨k, hk⟩
  simp only [zsmul_eq_mul, Int.cast_ofNat] at hk
  omega

/-- A prime $p$ is not invertible in $\mathrm{End}_{\mathbb{Z}}(\mathbb{Z}/p\mathbb{Z})$. -/
theorem not_isInvertibleInt_zmod_prime (p : ℕ) [Fact p.Prime] :
    ¬ IsInvertibleInt (ZMod p) (p : ℤ) := by
  rw [isInvertibleInt_natCast_iff_bijective_nsmul]
  rintro ⟨_, hsurj⟩
  rcases hsurj 1 with ⟨x, hx⟩
  simp only [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul] at hx
  exact zero_ne_one hx

end AddCommGroup

end InvertibleInt

section ScaleMultipliers

namespace Int

/-- The left reduced scaling multiplier $a = |\chi'| / \gcd(|\chi|, |\chi'|)$ for two
integers $\chi, \chi' \in \mathbb{Z}$. -/
@[expose]
def scaleMultiplierLeft (χ χ' : ℤ) : ℕ :=
  χ'.natAbs / Nat.gcd χ.natAbs χ'.natAbs

/-- Equational unfolding of `Int.scaleMultiplierLeft`. -/
theorem scaleMultiplierLeft_def (χ χ' : ℤ) :
    scaleMultiplierLeft χ χ' = χ'.natAbs / Nat.gcd χ.natAbs χ'.natAbs :=
  rfl

/-- The left scaling multiplier at $(0, 0)$ is $0$. -/
@[simp, grind =]
theorem scaleMultiplierLeft_zero_zero : scaleMultiplierLeft 0 0 = 0 := by
  simp [scaleMultiplierLeft]

/-- The right reduced scaling multiplier $b = |\chi| / \gcd(|\chi|, |\chi'|)$ for two
integers $\chi, \chi' \in \mathbb{Z}$. -/
@[expose]
def scaleMultiplierRight (χ χ' : ℤ) : ℕ :=
  χ.natAbs / Nat.gcd χ.natAbs χ'.natAbs

/-- Equational unfolding of `Int.scaleMultiplierRight`. -/
theorem scaleMultiplierRight_def (χ χ' : ℤ) :
    scaleMultiplierRight χ χ' = χ.natAbs / Nat.gcd χ.natAbs χ'.natAbs :=
  rfl

/-- Symmetry between `Int.scaleMultiplierLeft` and `Int.scaleMultiplierRight` under swapping $\chi$
and $\chi'$. -/
@[simp, grind =]
theorem scaleMultiplierRight_eq_scaleMultiplierLeft_swap (χ χ' : ℤ) :
    scaleMultiplierRight χ χ' = scaleMultiplierLeft χ' χ := by
  simp [scaleMultiplierLeft, scaleMultiplierRight, Nat.gcd_comm]

/-- The right scaling multiplier at $(0, 0)$ is $0$. -/
theorem scaleMultiplierRight_zero_zero : scaleMultiplierRight 0 0 = 0 := by
  simp

/-- For nonzero $\chi'$, the left scaling multiplier `Int.scaleMultiplierLeft` at $(\chi, \chi')$ is
strictly positive. -/
theorem scaleMultiplierLeft_pos {χ χ' : ℤ} (hχ' : χ' ≠ 0) :
    0 < scaleMultiplierLeft χ χ' := by
  rw [scaleMultiplierLeft]
  exact Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hχ') (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hχ'))

/-- For nonzero $\chi$, the right scaling multiplier `Int.scaleMultiplierRight` at $(\chi, \chi')$
is strictly positive. -/
theorem scaleMultiplierRight_pos {χ χ' : ℤ} (hχ : χ ≠ 0) :
    0 < scaleMultiplierRight χ χ' := by
  rw [scaleMultiplierRight_eq_scaleMultiplierLeft_swap]
  exact scaleMultiplierLeft_pos hχ

/-- For nonzero $\chi'$, `Int.scaleMultiplierLeft` at $(\chi, \chi')$ is nonzero. -/
theorem scaleMultiplierLeft_ne_zero {χ χ' : ℤ} (hχ' : χ' ≠ 0) :
    scaleMultiplierLeft χ χ' ≠ 0 :=
  (scaleMultiplierLeft_pos hχ').ne'

/-- For nonzero $\chi$, `Int.scaleMultiplierRight` at $(\chi, \chi')$ is nonzero. -/
theorem scaleMultiplierRight_ne_zero {χ χ' : ℤ} (hχ : χ ≠ 0) :
    scaleMultiplierRight χ χ' ≠ 0 :=
  (scaleMultiplierRight_pos hχ).ne'

/-- The reduced scaling multipliers `Int.scaleMultiplierLeft` at $(\chi, \chi')$ and
`Int.scaleMultiplierRight` at $(\chi, \chi')$ are coprime whenever $\chi \ne 0$. -/
theorem coprime_scaleMultiplierLeft_scaleMultiplierRight {χ χ' : ℤ} (hχ : χ ≠ 0) :
    Nat.Coprime (scaleMultiplierLeft χ χ') (scaleMultiplierRight χ χ') := by
  rw [Nat.coprime_comm]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hχ))

/-- The reduced scaling multipliers `Int.scaleMultiplierLeft` at $(\chi, \chi')$ and
`Int.scaleMultiplierRight` at $(\chi, \chi')$ are coprime whenever $\chi' \ne 0$. -/
theorem coprime_scaleMultiplierLeft_scaleMultiplierRight_of_ne_zero_right {χ χ' : ℤ}
    (hχ' : χ' ≠ 0) :
    Nat.Coprime (scaleMultiplierLeft χ χ') (scaleMultiplierRight χ χ') := by
  rw [Nat.coprime_comm]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hχ'))

/-- The reduced scaling multipliers `Int.scaleMultiplierLeft` at $(\chi, \chi')$ and
`Int.scaleMultiplierRight` at $(\chi, \chi')$ are coprime whenever $\chi \ne 0$ or
$\chi' \ne 0$. -/
theorem coprime_scaleMultiplierLeft_scaleMultiplierRight_of_ne_zero {χ χ' : ℤ}
    (h : χ ≠ 0 ∨ χ' ≠ 0) :
    Nat.Coprime (scaleMultiplierLeft χ χ') (scaleMultiplierRight χ χ') :=
  h.elim coprime_scaleMultiplierLeft_scaleMultiplierRight
    coprime_scaleMultiplierLeft_scaleMultiplierRight_of_ne_zero_right

/-- Fundamental identity $a \cdot |\chi| = b \cdot |\chi'|$ on absolute values for the reduced
scaling multipliers. -/
theorem scaleMultiplierLeft_mul_natAbs_eq (χ χ' : ℤ) :
    scaleMultiplierLeft χ χ' * χ.natAbs = scaleMultiplierRight χ χ' * χ'.natAbs := by
  have hdvd1 : Nat.gcd χ.natAbs χ'.natAbs ∣ χ.natAbs := Nat.gcd_dvd_left _ _
  have hdvd2 : Nat.gcd χ.natAbs χ'.natAbs ∣ χ'.natAbs := Nat.gcd_dvd_right _ _
  dsimp only [scaleMultiplierLeft, scaleMultiplierRight]
  rw [Nat.div_mul_right_comm hdvd2, Nat.div_mul_right_comm hdvd1, mul_comm χ'.natAbs χ.natAbs]

/-- In $\mathbb{Z}$, the reduced scaling multipliers $a$ (`Int.scaleMultiplierLeft`) and $b$
(`Int.scaleMultiplierRight`) satisfy
$(a : \mathbb{Z}) \cdot |\chi| = (b : \mathbb{Z}) \cdot |\chi'|$ for all $\chi, \chi' \in
\mathbb{Z}$. -/
theorem scaleMultiplierLeft_mul_natAbs_eq_int (χ χ' : ℤ) :
    (scaleMultiplierLeft χ χ' : ℤ) * (χ.natAbs : ℤ) =
      (scaleMultiplierRight χ χ' : ℤ) * (χ'.natAbs : ℤ) := by
  exact_mod_cast scaleMultiplierLeft_mul_natAbs_eq χ χ'

/-- When $\chi$ and $\chi'$ have the same sign, the reduced scaling multipliers $a$ and $b$
satisfy $a \cdot \chi = b \cdot \chi'$. -/
theorem scaleMultiplierLeft_mul_eq_scaleMultiplierRight_mul {χ χ' : ℤ}
    (hsign : χ.sign = χ'.sign) :
    (scaleMultiplierLeft χ χ' : ℤ) * χ = (scaleMultiplierRight χ χ' : ℤ) * χ' := by
  have hnat := scaleMultiplierLeft_mul_natAbs_eq_int χ χ'
  calc
    (scaleMultiplierLeft χ χ' : ℤ) * χ =
        (scaleMultiplierLeft χ χ' : ℤ) * (χ.sign * χ.natAbs) := by rw [Int.sign_mul_natAbs]
    _ = χ.sign * ((scaleMultiplierLeft χ χ' : ℤ) * χ.natAbs) := by ring
    _ = χ'.sign * ((scaleMultiplierRight χ χ' : ℤ) * χ'.natAbs) := by rw [hsign, hnat]
    _ = (scaleMultiplierRight χ χ' : ℤ) * (χ'.sign * χ'.natAbs) := by ring
    _ = (scaleMultiplierRight χ χ' : ℤ) * χ' := by rw [Int.sign_mul_natAbs]

/-- When $(-1)^n \chi > 0$ and $(-1)^n \chi' > 0$, the reduced scaling multipliers $a$ and $b$
satisfy $a \cdot \chi = b \cdot \chi'$. -/
theorem scaleMultiplierLeft_mul_eq_of_signed_pos {n : ℕ} {χ χ' : ℤ}
    (hχ : 0 < (-1 : ℤ) ^ n * χ) (hχ' : 0 < (-1 : ℤ) ^ n * χ') :
    (scaleMultiplierLeft χ χ' : ℤ) * χ = (scaleMultiplierRight χ χ' : ℤ) * χ' := by
  have h1 := congrArg (fun x ↦ (-1 : ℤ) ^ n * x)
    (scaleMultiplierLeft_mul_eq_scaleMultiplierRight_mul (χ := (-1 : ℤ) ^ n * χ)
      (χ' := (-1 : ℤ) ^ n * χ') (by rw [Int.sign_eq_one_iff_pos.mpr hχ,
        Int.sign_eq_one_iff_pos.mpr hχ']))
  have habs (z : ℤ) : ((-1 : ℤ) ^ n * z).natAbs = z.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  have hL : scaleMultiplierLeft ((-1 : ℤ) ^ n * χ) ((-1 : ℤ) ^ n * χ') =
      scaleMultiplierLeft χ χ' := by simp [scaleMultiplierLeft, habs]
  have hR : scaleMultiplierRight ((-1 : ℤ) ^ n * χ) ((-1 : ℤ) ^ n * χ') =
      scaleMultiplierRight χ χ' := by simp [scaleMultiplierRight, habs]
  rw [hL, hR] at h1
  have hsq : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    simp
  calc
    (scaleMultiplierLeft χ χ' : ℤ) * χ =
        ((-1 : ℤ) ^ n) ^ 2 * ((scaleMultiplierLeft χ χ' : ℤ) * χ) := by rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ n * ((scaleMultiplierLeft χ χ' : ℤ) * ((-1 : ℤ) ^ n * χ)) := by ring
    _ = (-1 : ℤ) ^ n * ((scaleMultiplierRight χ χ' : ℤ) * ((-1 : ℤ) ^ n * χ')) := by rw [h1]
    _ = ((-1 : ℤ) ^ n) ^ 2 * ((scaleMultiplierRight χ χ' : ℤ) * χ') := by ring
    _ = (scaleMultiplierRight χ χ' : ℤ) * χ' := by rw [hsq, one_mul]

/-- For nonzero integers $\chi, \chi' \in \mathbb{Z}$, if a prime $p$ divides
`Int.scaleMultiplierLeft` at $(\chi, \chi')$, then $v_p(|\chi|) \ne v_p(|\chi'|)$. -/
theorem padicValNat_ne_of_dvd_scaleMultiplierLeft {χ χ' : ℤ} {p : ℕ} (hp : p.Prime)
    (hχ : χ ≠ 0) (hχ' : χ' ≠ 0) (hdvd : p ∣ scaleMultiplierLeft χ χ') :
    padicValNat p χ.natAbs ≠ padicValNat p χ'.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have ha0 : scaleMultiplierLeft χ χ' ≠ 0 := scaleMultiplierLeft_ne_zero hχ'
  have hb0 : scaleMultiplierRight χ χ' ≠ 0 := scaleMultiplierRight_ne_zero hχ
  have hmul := congrArg (multiplicity p) (scaleMultiplierLeft_mul_natAbs_eq χ χ')
  rw [Nat.multiplicity_mul ha0 (Int.natAbs_ne_zero.mpr hχ),
    Nat.multiplicity_mul hb0 (Int.natAbs_ne_zero.mpr hχ')] at hmul
  rw [Nat.padicValNat_def, Nat.padicValNat_def] at heq
  rw [heq, add_right_cancel_iff] at hmul
  have hcop : Nat.Coprime (scaleMultiplierLeft χ χ') (scaleMultiplierRight χ χ') :=
    coprime_scaleMultiplierLeft_scaleMultiplierRight hχ
  have hndvd : ¬ p ∣ scaleMultiplierRight χ χ' :=
    (Nat.Prime.coprime_iff_not_dvd hp).mp (hcop.coprime_dvd_left hdvd)
  have hval_b : multiplicity p (scaleMultiplierRight χ χ') = 0 :=
    multiplicity_eq_zero_of_not_dvd hndvd
  have hval_a : 1 ≤ multiplicity p (scaleMultiplierLeft χ χ') :=
    one_le_multiplicity_of_dvd ha0 hdvd
  omega

/-- For nonzero integers $\chi, \chi' \in \mathbb{Z}$, if a prime $p$ divides
`Int.scaleMultiplierRight` at $(\chi, \chi')$, then $v_p(|\chi|) \ne v_p(|\chi'|)$. -/
theorem padicValNat_ne_of_dvd_scaleMultiplierRight {χ χ' : ℤ} {p : ℕ} (hp : p.Prime)
    (hχ : χ ≠ 0) (hχ' : χ' ≠ 0) (hdvd : p ∣ scaleMultiplierRight χ χ') :
    padicValNat p χ.natAbs ≠ padicValNat p χ'.natAbs := by
  rw [scaleMultiplierRight_eq_scaleMultiplierLeft_swap] at hdvd
  exact (padicValNat_ne_of_dvd_scaleMultiplierLeft hp hχ' hχ hdvd).symm

/-- If $v_p(|\chi|) = v_p(|\chi'|)$ for all primes $p$ not invertible in
$\mathrm{End}_{\mathbb{Z}}(A)$, then the left scaling multiplier `Int.scaleMultiplierLeft` at
$(\chi, \chi')$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem isInvertibleInt_scaleMultiplierLeft {A : Type*} [AddCommGroup A] {χ χ' : ℤ}
    (hχ : χ ≠ 0) (hχ' : χ' ≠ 0)
    (hval : ∀ p : ℕ, p.Prime → ¬ AddCommGroup.IsInvertibleInt A (p : ℤ) →
      padicValNat p χ.natAbs = padicValNat p χ'.natAbs) :
    AddCommGroup.IsInvertibleInt A (scaleMultiplierLeft χ χ' : ℤ) := by
  rw [AddCommGroup.isInvertibleInt_natCast_iff_primeFactors (scaleMultiplierLeft_ne_zero hχ')]
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ scaleMultiplierLeft χ χ' := Nat.dvd_of_mem_primeFactors hp_mem
  by_contra hnotinv
  exact padicValNat_ne_of_dvd_scaleMultiplierLeft hp hχ hχ' hdvd (hval p hp hnotinv)

/-- If $v_p(|\chi|) = v_p(|\chi'|)$ for all primes $p$ not invertible in
$\mathrm{End}_{\mathbb{Z}}(A)$, then the right scaling multiplier `Int.scaleMultiplierRight` at
$(\chi, \chi')$ is invertible in $\mathrm{End}_{\mathbb{Z}}(A)$. -/
theorem isInvertibleInt_scaleMultiplierRight {A : Type*} [AddCommGroup A] {χ χ' : ℤ}
    (hχ : χ ≠ 0) (hχ' : χ' ≠ 0)
    (hval : ∀ p : ℕ, p.Prime → ¬ AddCommGroup.IsInvertibleInt A (p : ℤ) →
      padicValNat p χ.natAbs = padicValNat p χ'.natAbs) :
    AddCommGroup.IsInvertibleInt A (scaleMultiplierRight χ χ' : ℤ) := by
  rw [scaleMultiplierRight_eq_scaleMultiplierLeft_swap]
  exact isInvertibleInt_scaleMultiplierLeft hχ' hχ fun p hp hnot ↦ (hval p hp hnot).symm

/-- If $\chi$ and $\chi'$ have the same parity, and either `Int.scaleMultiplierLeft` at
$(\chi, \chi')$ or `Int.scaleMultiplierRight` at $(\chi, \chi')$ is even, then $\chi$ is even. -/
theorem even_left_of_even_scaleMultiplier {χ χ' : ℤ} (hparity : Even χ ↔ Even χ')
    (heven : Even (scaleMultiplierLeft χ χ') ∨ Even (scaleMultiplierRight χ χ')) :
    Even χ := by
  rcases heven with ha | hb
  · have hdvd : 2 ∣ χ'.natAbs :=
      (even_iff_two_dvd.mp ha).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hdvd_int : (2 : ℤ) ∣ χ' := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd)
    exact hparity.mpr (even_iff_two_dvd.mpr hdvd_int)
  · have hdvd : 2 ∣ χ.natAbs :=
      (even_iff_two_dvd.mp hb).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hdvd_int : (2 : ℤ) ∣ χ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd)
    exact even_iff_two_dvd.mpr hdvd_int

/-- If $\chi$ and $\chi'$ have the same parity, and either `Int.scaleMultiplierLeft` at
$(\chi, \chi')$ or `Int.scaleMultiplierRight` at $(\chi, \chi')$ is even, then $\chi'$ is even. -/
theorem even_right_of_even_scaleMultiplier {χ χ' : ℤ} (hparity : Even χ ↔ Even χ')
    (heven : Even (scaleMultiplierLeft χ χ') ∨ Even (scaleMultiplierRight χ χ')) :
    Even χ' :=
  hparity.mp (even_left_of_even_scaleMultiplier hparity heven)

end Int

end ScaleMultipliers

section DivMaxPowFactorization

namespace Nat

/-- For any positive natural number $x$ and any $p \in \mathbb{N}$, the maximal-power quotient
`Nat.divMaxPow` at $(x, p)$ is strictly positive. -/
theorem divMaxPow_pos {x : ℕ} (hx : 0 < x) (p : ℕ) : 0 < x.divMaxPow p := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hmul := Nat.pow_multiplicity_mul_divMaxPow p x
  rw [h0, mul_zero] at hmul
  exact hx.ne hmul

/-- For any natural numbers $x, p \in \mathbb{N}$, `Nat.divMaxPow` at $(x, p)$ divides $x$. -/
theorem divMaxPow_dvd (x p : ℕ) : x.divMaxPow p ∣ x :=
  ⟨p ^ padicValNat p x, (Nat.divMaxPow_mul_pow_padicValNat p x).symm⟩

/-- For any prime $p$ and nonzero natural number $x$, $p$ and `Nat.divMaxPow` at $(x, p)$ are
coprime. -/
theorem coprime_divMaxPow {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    Nat.Coprime p (x.divMaxPow p) :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hx)

/-- For any positive natural number $x$, its odd part `x.divMaxPow 2` ($x / 2^{v_2(x)}$) is odd. -/
theorem odd_divMaxPow_two {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_divMaxPow one_lt_two hx.ne'

end Nat

/-- For any positive natural number $x$, the integer cast of its odd part `x.divMaxPow 2` is odd.
-/
theorem Int.odd_natCast_divMaxPow_two {x : ℕ} (hx : 0 < x) :
    Odd ((x.divMaxPow 2 : ℕ) : ℤ) := by
  rcases Nat.odd_divMaxPow_two hx with ⟨k, hk⟩
  exact ⟨k, by exact_mod_cast hk⟩

namespace AddCommGroup

variable {A : Type*} [AddCommGroup A]

/-- If $x \in \mathbb{N}$ acts invertibly on an abelian group $A$, then for every $p \in \mathbb{N}$
its prime-free quotient `x.divMaxPow p` acts invertibly on $A$. -/
theorem isInvertibleInt_divMaxPow {x : ℕ} (p : ℕ) (hx : IsInvertibleInt A (x : ℤ)) :
    IsInvertibleInt A ((x.divMaxPow p : ℕ) : ℤ) :=
  hx.of_dvd_natCast (Nat.divMaxPow_dvd x p)

/-- If $x \in \mathbb{N}$ acts invertibly on an abelian group $A$, then its odd part
`x.divMaxPow 2` ($x / 2^{v_2(x)}$) acts invertibly on $A$. -/
theorem isInvertibleInt_divMaxPow_two {x : ℕ} (hx : IsInvertibleInt A (x : ℤ)) :
    IsInvertibleInt A ((x.divMaxPow 2 : ℕ) : ℤ) :=
  isInvertibleInt_divMaxPow 2 hx

/-- If $x \in \mathbb{N}$ acts invertibly on an abelian group $A$, then for every $p \in \mathbb{N}$
its maximal prime-power factor $p^{v_p(x)}$ acts invertibly on $A$. -/
theorem isInvertibleInt_pow_padicValNat {x : ℕ} (p : ℕ) (hx : IsInvertibleInt A (x : ℤ)) :
    IsInvertibleInt A ((p ^ padicValNat p x : ℕ) : ℤ) := by
  rw [Nat.padicValNat_def]
  exact hx.of_dvd_natCast (pow_multiplicity_dvd p x)

/-- If $x \in \mathbb{N}$ acts invertibly on an abelian group $A$, then its $2$-adic factor
$2^{v_2(x)}$ acts invertibly on $A$. -/
theorem isInvertibleInt_two_pow_padicValNat {x : ℕ} (hx : IsInvertibleInt A (x : ℤ)) :
    IsInvertibleInt A ((2 ^ padicValNat 2 x : ℕ) : ℤ) :=
  isInvertibleInt_pow_padicValNat 2 hx

/-- If a natural number $x$ divisible by $p$ acts invertibly on an abelian group $A$, then $p$ acts
invertibly on $A$. -/
theorem isInvertibleInt_of_prime_dvd {p x : ℕ} (hdvd : p ∣ x)
    (hx : IsInvertibleInt A (x : ℤ)) :
    IsInvertibleInt A (p : ℤ) :=
  hx.of_dvd_natCast hdvd

/-- If an even natural number $x$ acts invertibly on an abelian group $A$, then $2$ acts invertibly
on $A$. -/
theorem isInvertibleInt_two_of_even {x : ℕ} (heven : Even x)
    (hx : IsInvertibleInt A (x : ℤ)) :
    IsInvertibleInt A 2 :=
  hx.of_dvd_natCast (even_iff_two_dvd.mp heven)

/-- For any $p \in \mathbb{N}$, the scalar-multiplication automorphism by $x$ on an abelian group
$A$ factors as the composition of the scalar-multiplication automorphism by $p^{v_p(x)}$ followed by
the scalar-multiplication automorphism by `x.divMaxPow p`. -/
theorem zsmulAddEquiv_pow_padicValNat_trans_divMaxPow {x : ℕ} (p : ℕ)
    (hx : IsInvertibleInt A (x : ℤ)) :
    (isInvertibleInt_pow_padicValNat p hx).zsmulAddEquiv.trans
      (isInvertibleInt_divMaxPow p hx).zsmulAddEquiv =
      hx.zsmulAddEquiv := by
  ext a
  simp only [AddEquiv.trans_apply, IsInvertibleInt.zsmulAddEquiv_apply,
    ← mul_smul, ← Nat.cast_mul, Nat.divMaxPow_mul_pow_padicValNat]

/-- The scalar-multiplication automorphism by $x$ on an abelian group $A$ factors as the composition
of the scalar-multiplication automorphism by $2^{v_2(x)}$ followed by the scalar-multiplication
automorphism by the odd part `x.divMaxPow 2` ($x / 2^{v_2(x)}$). -/
theorem zsmulAddEquiv_two_pow_padicValNat_trans_divMaxPow {x : ℕ}
    (hx : IsInvertibleInt A (x : ℤ)) :
    (isInvertibleInt_two_pow_padicValNat hx).zsmulAddEquiv.trans
      (isInvertibleInt_divMaxPow_two hx).zsmulAddEquiv =
      hx.zsmulAddEquiv :=
  zsmulAddEquiv_pow_padicValNat_trans_divMaxPow 2 hx

end AddCommGroup

end DivMaxPowFactorization
