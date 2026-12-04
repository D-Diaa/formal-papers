module

public import PaperLib.RingTheory.DifferenceRing.Ideal

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Well-Mixed Difference Ideals, Prime Representations, and Annihilators

This module develops the ideal-theoretic theory of well-mixed difference ideals and rings over
canonical ring endomorphisms `σ : R →+* R`, building on
`PaperLib.RingTheory.DifferenceRing.Ideal`:

- **Well-mixed difference ideals and endomorphisms** (`Ideal.IsWellMixedDifference`,
  `RingHom.IsWellMixedDifference`): difference ideals $I \subseteq R$ satisfying
  $a b \in I \implies a \sigma(b) \in I$, shifted product stability, lattice and contraction
  closure, primality sufficiency (`Ideal.isWellMixedDifference_of_isPrime`), and quotient
  characterizations (`Ideal.Quotient.isWellMixedDifference_bot_differenceEndo_iff`,
  `Ideal.Quotient.isWellMixedDifference_comap_mk_iff`).
- **Perfectness decomposition**
  (`Ideal.isPerfectDifference_iff_isRadical_and_isWellMixed_and_isReflexive`): an ideal is a
  perfect $\sigma$-difference ideal if and only if it is radical, well-mixed $\sigma$-difference,
  and reflexive $\sigma$-difference.
- **Radical well-mixed closure and perfect closure** (`Ideal.wellMixedClosure`,
  `Ideal.perfectClosure`): closure APIs, span/difference-span/radical absorption, covariant image
  bounds, surjective contraction correspondence (`Ideal.comap_wellMixedClosure_of_surjective`,
  `Ideal.comap_perfectClosure_of_surjective`), directed union stability, and finitarity
  (`Ideal.wellMixedClosure_eq_biSup_finset`, `Ideal.perfectClosure_eq_biSup_finset`).
- **Hrushovski's prime difference ideal representation**
  (`Ideal.isDifference_of_mem_minimalPrimes`, `Ideal.IsWellMixedDifference.eq_sInf_isPrime`,
  `Ideal.wellMixedClosure_eq_sInf_isPrime`): minimal primes over a radical well-mixed difference
  ideal (and minimal primes of a reduced well-mixed difference ring) are difference ideals, so
  every radical well-mixed difference ideal is an intersection of prime difference ideals.
- **Reflexive-closure realization and product-intersection laws**
  (`Ideal.perfectClosure_ideal_eq_reflexiveClosure`,
  `Ideal.perfectClosure_eq_reflexiveClosure_wellMixedClosure`,
  `Ideal.wellMixedClosure_inf_eq_image2_mul`, `Ideal.perfectClosure_inf_eq_image2_mul`):
  `perfectClosure σ U` equals the reflexive closure $\bigsqcup_{m \in \mathbb{N}} \sigma^{-m}(W)$
  of `W = wellMixedClosure σ U`, and binary intersections of closures equal closures of products.
- **Annihilators and separation witnesses**
  (`RingHom.IsWellMixedDifference.isWellMixedDifference_annihilator`,
  `Ideal.isRadical_annihilator`,
  `RingHom.IsWellMixedDifference.eq_zero_of_mul_eq_zero_of_mem_wellMixedClosure`,
  `Ideal.not_isWellMixedDifference_bot_prodComm_rat`,
  `Ideal.perfectClosure_empty_polyRatEvalZeroEndo`): annihilator ideals in reduced well-mixed
  difference rings are radical and well-mixed, forcing $x = 0$ whenever $e x = 0$ and
  $x \in \mathrm{wellMixedClosure}\,\sigma\,\{e\}$, alongside separation witnesses on
  $\mathbb{Q} \times \mathbb{Q}$ and $\mathbb{Q}[X]$.

## Main declarations

- `Ideal.IsWellMixedDifference`, `RingHom.IsWellMixedDifference`,
  `Ideal.isWellMixedDifference_of_isPrime`,
  `Ideal.isPerfectDifference_iff_isRadical_and_isWellMixed_and_isReflexive`.
- `Ideal.wellMixedClosure`, `Ideal.perfectClosure`,
  `Ideal.comap_wellMixedClosure_of_surjective`, `Ideal.comap_perfectClosure_of_surjective`,
  `Ideal.wellMixedClosure_eq_biSup_finset`, `Ideal.perfectClosure_eq_biSup_finset`.
- `Ideal.isDifference_of_mem_minimalPrimes`, `Ideal.IsWellMixedDifference.eq_sInf_isPrime`,
  `Ideal.wellMixedClosure_eq_sInf_isPrime`,
  `Ideal.perfectClosure_eq_reflexiveClosure_wellMixedClosure`,
  `Ideal.wellMixedClosure_inf_eq_image2_mul`, `Ideal.perfectClosure_inf_eq_image2_mul`.
- `RingHom.IsWellMixedDifference.isWellMixedDifference_annihilator`,
  `RingHom.IsWellMixedDifference.eq_zero_of_mul_eq_zero_of_mem_wellMixedClosure`,
  `RingHom.polyRatEvalZeroEndo`.

## Formalization notes

None.
-/

@[expose] public section

/-! ### Well-mixed difference ideals and endomorphisms -/

namespace RingHom

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A ring endomorphism $\sigma : R \to R$ of a commutative semiring $R$ is well-mixed if
$a b = 0$ implies $a \sigma(b) = 0$ for all $a, b \in R$. -/
def IsWellMixedDifference (σ : R →+* R) : Prop :=
  ∀ ⦃a b : R⦄, a * b = 0 → a * σ b = 0

/-- Definitional equality for `RingHom.IsWellMixedDifference`. -/
theorem isWellMixedDifference_def (σ : R →+* R) :
    σ.IsWellMixedDifference = ∀ ⦃a b : R⦄, a * b = 0 → a * σ b = 0 :=
  rfl

@[simp, grind =]
theorem isWellMixedDifference_iff {σ : R →+* R} :
    σ.IsWellMixedDifference ↔ ∀ ⦃a b : R⦄, a * b = 0 → a * σ b = 0 :=
  Iff.rfl

/-- Applying $\sigma$ to the right factor preserves zero products under a well-mixed
endomorphism. -/
theorem IsWellMixedDifference.mul_apply_eq_zero {σ : R →+* R} (hσ : σ.IsWellMixedDifference)
    {a b : R} (hab : a * b = 0) : a * σ b = 0 :=
  hσ hab

/-- Under a well-mixed endomorphism $\sigma$, $a b = 0 \implies a \sigma^n(b) = 0$ for every
$n \in \mathbb{N}$. -/
theorem IsWellMixedDifference.mul_iterate_eq_zero {σ : R →+* R} (hσ : σ.IsWellMixedDifference)
    {a b : R} (hab : a * b = 0) (n : ℕ) : a * (σ^[n]) b = 0 := by
  induction n with
  | zero => exact hab
  | succ n ih => rw [Function.iterate_succ_apply']; exact hσ ih

/-- Under a well-mixed endomorphism $\sigma$ of a commutative semiring, $a b = 0$ implies
$\sigma^m(a)\sigma^n(b) = 0$ for all $m, n \in \mathbb{N}$. -/
theorem IsWellMixedDifference.iterate_mul_iterate_eq_zero {σ : R →+* R}
    (hσ : σ.IsWellMixedDifference) {a b : R} (hab : a * b = 0) (m n : ℕ) :
    (σ^[m]) a * (σ^[n]) b = 0 :=
  hσ.mul_iterate_eq_zero (mul_comm b _ ▸ hσ.mul_iterate_eq_zero (mul_comm a b ▸ hab) m) n

/-- Every ring endomorphism of a commutative semiring without zero divisors is well-mixed. -/
theorem isWellMixedDifference_of_noZeroDivisors [NoZeroDivisors R] (σ : R →+* R) :
    σ.IsWellMixedDifference := fun a b hab ↦ by
  rcases mul_eq_zero.mp hab with rfl | rfl <;> simp

/-- Every ring endomorphism of a commutative domain is well-mixed. -/
theorem isWellMixedDifference_of_isDomain [IsDomain R] (σ : R →+* R) :
    σ.IsWellMixedDifference :=
  isWellMixedDifference_of_noZeroDivisors σ

end CommSemiring

end RingHom

namespace Ideal

section WellMixedCommSemiring

variable {R : Type*} [CommSemiring R]

/-- An ideal $I$ of a commutative semiring $R$ is a well-mixed difference ideal with respect to
$\sigma : R \to R$ if $I$ is a $\sigma$-difference ideal and $a b \in I \implies a \sigma(b) \in I$
for all $a, b \in R$. -/
def IsWellMixedDifference (I : Ideal R) (σ : R →+* R) : Prop :=
  I.IsDifference σ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → a * σ b ∈ I

/-- Definitional equality for `Ideal.IsWellMixedDifference`. -/
theorem isWellMixedDifference_def (I : Ideal R) (σ : R →+* R) :
    I.IsWellMixedDifference σ = (I.IsDifference σ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → a * σ b ∈ I) :=
  rfl

@[simp, grind =]
theorem isWellMixedDifference_iff {I : Ideal R} {σ : R →+* R} :
    I.IsWellMixedDifference σ ↔ I.IsDifference σ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → a * σ b ∈ I :=
  Iff.rfl

/-- Every well-mixed difference ideal is a difference ideal. -/
theorem IsWellMixedDifference.isDifference {I : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) : I.IsDifference σ :=
  hI.1

/-- If $I$ is a well-mixed $\sigma$-difference ideal and $a b \in I$, then $a \sigma(b) \in I$. -/
theorem IsWellMixedDifference.mul_apply_mem {I : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) {a b : R} (hab : a * b ∈ I) : a * σ b ∈ I :=
  hI.2 hab

/-- If $I$ is a well-mixed $\sigma$-difference ideal and $a b \in I$, then $\sigma(a) b \in I$. -/
theorem IsWellMixedDifference.apply_mul_mem {I : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) {a b : R} (hab : a * b ∈ I) : σ a * b ∈ I :=
  mul_comm b (σ a) ▸ hI.mul_apply_mem (mul_comm a b ▸ hab)

/-- If $I$ is a well-mixed $\sigma$-difference ideal and $a b \in I$, then
$a \sigma^n(b) \in I$ for every $n \in \mathbb{N}$. -/
theorem IsWellMixedDifference.mul_iterate_mem {I : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) {a b : R} (hab : a * b ∈ I) (n : ℕ) :
    a * (σ^[n]) b ∈ I := by
  induction n with
  | zero => exact hab
  | succ n ih => rw [Function.iterate_succ_apply']; exact hI.mul_apply_mem ih

/-- If $I$ is a well-mixed $\sigma$-difference ideal and $a b \in I$, then
$\sigma^m(a)\sigma^n(b) \in I$ for all $m, n \in \mathbb{N}$. -/
theorem IsWellMixedDifference.iterate_mul_iterate_mem {I : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) {a b : R} (hab : a * b ∈ I) (m n : ℕ) :
    (σ^[m]) a * (σ^[n]) b ∈ I :=
  hI.mul_iterate_mem (mul_comm b _ ▸ hI.mul_iterate_mem (mul_comm a b ▸ hab) m) n

private lemma mul_prod_iterate_mem {I : Ideal R} {σ : R →+* R} (hI : I.IsWellMixedDifference σ)
    {ι : Type*} (s : Finset ι) (f : ι → R) (g : ι → ℕ) :
    ∀ c : R, c * (∏ i ∈ s, f i) ∈ I → c * (∏ i ∈ s, (σ^[g i]) (f i)) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => exact fun _ hc ↦ hc
  | insert j s hj ih =>
    intro c hc
    rw [Finset.prod_insert hj] at hc ⊢
    have hc' : (c * ∏ i ∈ s, f i) * f j ∈ I := by
      rwa [mul_assoc, mul_comm (∏ i ∈ s, f i) (f j)]
    have hstep : (c * (σ^[g j]) (f j)) * (∏ i ∈ s, f i) ∈ I := by
      have h := hI.mul_iterate_mem hc' (g j)
      rwa [mul_right_comm] at h
    have hrec := ih (c * (σ^[g j]) (f j)) hstep
    rwa [mul_assoc] at hrec

/-- In a well-mixed $\sigma$-difference ideal $I$, any finite product $\prod_{i \in s} f(i) \in I$
remains in $I$ after replacing each factor $f(i)$ by an arbitrary iterate $\sigma^{g(i)}(f(i))$. -/
theorem IsWellMixedDifference.prod_iterate_mem {I : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) {ι : Type*} (s : Finset ι) {f : ι → R}
    (hf : (∏ i ∈ s, f i) ∈ I) (g : ι → ℕ) :
    (∏ i ∈ s, (σ^[g i]) (f i)) ∈ I := by
  simpa only [one_mul] using mul_prod_iterate_mem hI s f g 1 (by simpa only [one_mul] using hf)

/-- The unit ideal $\top$ is a well-mixed difference ideal for every endomorphism $\sigma$. -/
theorem isWellMixedDifference_top (σ : R →+* R) : (⊤ : Ideal R).IsWellMixedDifference σ :=
  ⟨isDifference_top σ, fun _ _ _ ↦ trivial⟩

/-- Binary intersection of well-mixed difference ideals is a well-mixed difference ideal. -/
theorem IsWellMixedDifference.inf {I J : Ideal R} {σ : R →+* R}
    (hI : I.IsWellMixedDifference σ) (hJ : J.IsWellMixedDifference σ) :
    (I ⊓ J).IsWellMixedDifference σ :=
  ⟨hI.1.inf hJ.1, fun _ _ hab ↦ ⟨hI.2 hab.1, hJ.2 hab.2⟩⟩

/-- Arbitrary infimum of well-mixed difference ideals is a well-mixed difference ideal. -/
theorem IsWellMixedDifference.sInf {𝒜 : Set (Ideal R)} {σ : R →+* R}
    (h𝒜 : ∀ I ∈ 𝒜, I.IsWellMixedDifference σ) : (sInf 𝒜).IsWellMixedDifference σ := by
  refine ⟨IsDifference.sInf fun I hI ↦ (h𝒜 I hI).1, fun a b hab ↦ ?_⟩
  rw [Submodule.mem_sInf] at hab ⊢
  exact fun I hI ↦ (h𝒜 I hI).2 (hab I hI)

/-- Indexed infimum of well-mixed difference ideals is a well-mixed difference ideal. -/
theorem IsWellMixedDifference.iInf {ι : Sort*} {I : ι → Ideal R} {σ : R →+* R}
    (hI : ∀ i, (I i).IsWellMixedDifference σ) : (⨅ i, I i).IsWellMixedDifference σ := by
  refine ⟨IsDifference.iInf fun i ↦ (hI i).1, fun a b hab ↦ ?_⟩
  rw [Submodule.mem_iInf] at hab ⊢
  exact fun i ↦ (hI i).2 (hab i)

/-- Contraction of a well-mixed $\tau$-difference ideal along $\varphi : R \to S$ satisfying
$\varphi \circ \sigma = \tau \circ \varphi$ is a well-mixed $\sigma$-difference ideal. -/
theorem IsWellMixedDifference.comap {S : Type*} [CommSemiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} {J : Ideal S} (hJ : J.IsWellMixedDifference τ) (hφ : φ.comp σ = τ.comp φ) :
    (J.comap φ).IsWellMixedDifference σ := by
  refine ⟨hJ.1.comap hφ, fun a b hab ↦ ?_⟩
  rw [Ideal.mem_comap, map_mul] at hab ⊢
  have hcomp : φ (σ b) = τ (φ b) := RingHom.congr_fun hφ b
  rw [hcomp]
  exact hJ.2 hab

/-- Every prime $\sigma$-difference ideal is a well-mixed $\sigma$-difference ideal. -/
theorem isWellMixedDifference_of_isPrime {I : Ideal R} {σ : R →+* R} [hIp : I.IsPrime]
    (hI : I.IsDifference σ) : I.IsWellMixedDifference σ := by
  refine ⟨hI, fun a b hab ↦ ?_⟩
  rcases hIp.mem_or_mem hab with ha | hb
  · exact I.mul_mem_right (σ b) ha
  · exact I.mul_mem_left a (hI.apply_mem hb)

/-- The zero ideal $\bot \subseteq R$ is a well-mixed $\sigma$-difference ideal if and only if
$\sigma$ is a well-mixed difference endomorphism. -/
@[grind =]
theorem isWellMixedDifference_bot_iff {σ : R →+* R} :
    (⊥ : Ideal R).IsWellMixedDifference σ ↔ σ.IsWellMixedDifference := by
  simp only [isWellMixedDifference_iff, RingHom.isWellMixedDifference_iff, Ideal.mem_bot,
    and_iff_right (isDifference_bot σ)]

/-! ### Three-part characterization of perfect difference ideals -/

/-- Every perfect $\sigma$-difference ideal is a well-mixed $\sigma$-difference ideal. -/
theorem IsPerfectDifference.isWellMixedDifference {I : Ideal R} {σ : R →+* R}
    (hI : I.IsPerfectDifference σ) : I.IsWellMixedDifference σ := by
  refine ⟨hI.isDifference, fun a b hab ↦ hI.mem_of_mul_iterate_mem (n := 1) ?_⟩
  have heq : (a * σ b) * (σ^[1]) (a * σ b) = (a * σ (σ b)) * σ (a * b) := by
    simp only [Function.iterate_one, map_mul]; ring
  rw [heq]
  exact I.mul_mem_left _ (hI.isDifference.apply_mem hab)

/-- An ideal $I$ of a commutative semiring $R$ is a perfect $\sigma$-difference ideal if and only
if $I$ is radical, well-mixed $\sigma$-difference, and reflexive $\sigma$-difference. -/
theorem isPerfectDifference_iff_isRadical_and_isWellMixed_and_isReflexive
    {I : Ideal R} {σ : R →+* R} :
    I.IsPerfectDifference σ ↔
      I.IsRadical ∧ I.IsWellMixedDifference σ ∧ I.IsReflexiveDifference σ := by
  refine ⟨fun hI ↦ ⟨hI.isRadical, hI.isWellMixedDifference, hI.isReflexiveDifference⟩, ?_⟩
  rintro ⟨hrad, hwm, hrefl⟩
  rw [isPerfectDifference_iff]
  refine ⟨hwm.isDifference, fun a k e hp ↦ ?_⟩
  let m : ℕ := Finset.univ.sup e
  have hraise := hwm.prod_iterate_mem Finset.univ hp (fun i ↦ m - e i)
  have hpow : ((σ^[m]) a) ^ (k + 1) ∈ I := by
    have hfun : ∀ i : Fin (k + 1), (σ^[m - e i]) ((σ^[e i]) a) = (σ^[m]) a := fun i ↦ by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
    simpa only [hfun, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hraise
  exact (hrefl.iterate_mem_iff m).mp (hrad ⟨k + 1, hpow⟩)

end WellMixedCommSemiring

section WellMixedCommRing

variable {R : Type*} [CommRing R]

private lemma map_iterate_of_comp {S : Type*} [Semiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (n : ℕ) (a : R) :
    φ ((σ^[n]) a) = (τ^[n]) (φ a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact RingHom.congr_fun hφ ((σ^[n]) a)

private lemma comap_map_eq_self_of_surjective {S : Type*} [CommRing S] {φ : R →+* S}
    (hsurj : Function.Surjective φ) {I : Ideal R} (hker : RingHom.ker φ ≤ I) :
    (I.map φ).comap φ = I := by
  rw [Ideal.comap_map_of_surjective φ hsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

/-- Extension of a well-mixed $\sigma$-difference ideal $I \ge \ker(\varphi)$ along a surjective
intertwined homomorphism $\varphi : R \to S$ is a well-mixed $\tau$-difference ideal. -/
theorem IsWellMixedDifference.map_of_surjective {S : Type*} [CommRing S] {σ : R →+* R}
    {τ : S →+* S} {φ : R →+* S} {I : Ideal R} (hI : I.IsWellMixedDifference σ)
    (hsurj : Function.Surjective φ) (hφ : φ.comp σ = τ.comp φ) (hker : RingHom.ker φ ≤ I) :
    (I.map φ).IsWellMixedDifference τ := by
  have hcomap := comap_map_eq_self_of_surjective hsurj hker
  refine ⟨hI.isDifference.map_of_surjective hsurj hφ, fun x y hxy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  have hab : a * b ∈ I := by rwa [← hcomap, Ideal.mem_comap, map_mul]
  have hcomp : τ (φ b) = φ (σ b) := (RingHom.congr_fun hφ b).symm
  rw [hcomp, ← map_mul]
  exact Ideal.mem_map_of_mem φ (hI.mul_apply_mem hab)

/-- Extension of a perfect $\sigma$-difference ideal $I \ge \ker(\varphi)$ along a surjective
intertwined homomorphism $\varphi : R \to S$ is a perfect $\tau$-difference ideal. -/
theorem IsPerfectDifference.map_of_surjective {S : Type*} [CommRing S] {σ : R →+* R}
    {τ : S →+* S} {φ : R →+* S} {I : Ideal R} (hI : I.IsPerfectDifference σ)
    (hsurj : Function.Surjective φ) (hφ : φ.comp σ = τ.comp φ) (hker : RingHom.ker φ ≤ I) :
    (I.map φ).IsPerfectDifference τ := by
  have hcomap := comap_map_eq_self_of_surjective hsurj hker
  rw [isPerfectDifference_iff]
  refine ⟨hI.isDifference.map_of_surjective hsurj hφ, fun y k e hp ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj y
  have ha : (∏ i, (σ^[e i]) a) ∈ I := by
    rw [← hcomap, Ideal.mem_comap, map_prod]
    simpa only [map_iterate_of_comp hφ] using hp
  exact Ideal.mem_map_of_mem φ ((isPerfectDifference_iff.mp hI).2 k e ha)

namespace Quotient

/-- Quotient characterization of well-mixed difference ideals: for a $\sigma$-difference ideal $I$
of a commutative ring $R$, $\bot \subseteq R / I$ is well-mixed under `differenceEndo σ hI` if and
only if $I$ is a well-mixed $\sigma$-difference ideal. -/
theorem isWellMixedDifference_bot_differenceEndo_iff {σ : R →+* R} {I : Ideal R}
    (hI : I.IsDifference σ) :
    (⊥ : Ideal (R ⧸ I)).IsWellMixedDifference (differenceEndo σ hI) ↔
      I.IsWellMixedDifference σ := by
  refine ⟨fun hbot ↦ ?_, fun hwm ↦ ⟨isDifference_bot _, fun x y hxy ↦ ?_⟩⟩
  · have hcomap := hbot.comap (differenceEndo_comp_mk σ hI).symm
    rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hxy
    rw [Ideal.mem_bot, differenceEndo_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hwm.mul_apply_mem hxy

/-- For a $\sigma$-difference ideal $I$ of a commutative ring $R$, `differenceEndo σ hI` is
well-mixed if and only if $I$ is a well-mixed $\sigma$-difference ideal. -/
theorem isWellMixedDifference_differenceEndo_iff {σ : R →+* R} {I : Ideal R}
    (hI : I.IsDifference σ) :
    (differenceEndo σ hI).IsWellMixedDifference ↔ I.IsWellMixedDifference σ := by
  rw [← isWellMixedDifference_bot_iff, isWellMixedDifference_bot_differenceEndo_iff hI]

/-- Quotient correspondence for well-mixed difference ideals: for a $\sigma$-difference ideal $I$
and any ideal $J \subseteq R / I$, `J.comap (mk I)` is well-mixed $\sigma$-difference if and only
if $J$ is well-mixed under `differenceEndo σ hI`. -/
theorem isWellMixedDifference_comap_mk_iff {σ : R →+* R} {I : Ideal R} (hI : I.IsDifference σ)
    (J : Ideal (R ⧸ I)) :
    (J.comap (Ideal.Quotient.mk I)).IsWellMixedDifference σ ↔
      J.IsWellMixedDifference (differenceEndo σ hI) := by
  refine ⟨fun h ↦ ⟨(isDifference_comap_mk_iff hI J).mp h.isDifference, fun x y hxy ↦ ?_⟩,
    fun hJ ↦ hJ.comap (differenceEndo_comp_mk σ hI).symm⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul] at hxy
  rw [differenceEndo_mk, ← map_mul]
  exact h.mul_apply_mem hxy

end Quotient

end WellMixedCommRing

/-! ### Radical well-mixed closure and perfect closure -/

section ClosuresCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Arbitrary infimum of radical ideals in a commutative semiring is radical. -/
theorem IsRadical.sInf {𝒜 : Set (Ideal R)} (h𝒜 : ∀ I ∈ 𝒜, I.IsRadical) :
    (sInf 𝒜).IsRadical := by
  rintro a ⟨n, hn⟩
  rw [Submodule.mem_sInf] at hn ⊢
  exact fun I hI ↦ h𝒜 I hI ⟨n, hn I hI⟩

/-- The radical well-mixed difference ideal closure of $U \subseteq R$ under $\sigma : R \to R$. -/
def wellMixedClosure (σ : R →+* R) (U : Set R) : Ideal R :=
  sInf {I : Ideal R | U ⊆ I ∧ I.IsRadical ∧ I.IsWellMixedDifference σ}

/-- Definitional equality for `Ideal.wellMixedClosure`. -/
theorem wellMixedClosure_def (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ U =
      sInf {I : Ideal R | U ⊆ I ∧ I.IsRadical ∧ I.IsWellMixedDifference σ} :=
  rfl

/-- The perfect difference ideal closure $\{U\}_\sigma$ of $U \subseteq R$ under
$\sigma : R \to R$. -/
def perfectClosure (σ : R →+* R) (U : Set R) : Ideal R :=
  sInf {I : Ideal R | U ⊆ I ∧ I.IsPerfectDifference σ}

/-- Definitional equality for `Ideal.perfectClosure`. -/
theorem perfectClosure_def (σ : R →+* R) (U : Set R) :
    perfectClosure σ U = sInf {I : Ideal R | U ⊆ I ∧ I.IsPerfectDifference σ} :=
  rfl

/-- Every generator in $U$ belongs to `Ideal.wellMixedClosure σ U`. -/
theorem subset_wellMixedClosure (σ : R →+* R) (U : Set R) :
    U ⊆ wellMixedClosure σ U := fun _ hx ↦
  Submodule.mem_sInf.mpr fun _ hI ↦ hI.1 hx

/-- `Ideal.wellMixedClosure σ U` is a radical ideal. -/
theorem isRadical_wellMixedClosure (σ : R →+* R) (U : Set R) :
    (wellMixedClosure σ U).IsRadical :=
  IsRadical.sInf fun _ hI ↦ hI.2.1

/-- `Ideal.wellMixedClosure σ U` is a well-mixed $\sigma$-difference ideal. -/
theorem isWellMixedDifference_wellMixedClosure (σ : R →+* R) (U : Set R) :
    (wellMixedClosure σ U).IsWellMixedDifference σ :=
  IsWellMixedDifference.sInf fun _ hI ↦ hI.2.2

/-- `Ideal.wellMixedClosure σ U` is a $\sigma$-difference ideal. -/
theorem isDifference_wellMixedClosure (σ : R →+* R) (U : Set R) :
    (wellMixedClosure σ U).IsDifference σ :=
  (isWellMixedDifference_wellMixedClosure σ U).isDifference

/-- Universal property of `Ideal.wellMixedClosure`: for any radical well-mixed $\sigma$-difference
ideal $I$, `wellMixedClosure σ U ≤ I` if and only if $U \subseteq I$. -/
theorem wellMixedClosure_le_iff {σ : R →+* R} {U : Set R} {I : Ideal R}
    (hrad : I.IsRadical) (hwm : I.IsWellMixedDifference σ) :
    wellMixedClosure σ U ≤ I ↔ U ⊆ I :=
  ⟨fun h ↦ (subset_wellMixedClosure σ U).trans h, fun hU ↦ sInf_le ⟨hU, hrad, hwm⟩⟩

/-- `Ideal.wellMixedClosure σ` is monotone with respect to set inclusion. -/
theorem wellMixedClosure_mono (σ : R →+* R) {U V : Set R} (hUV : U ⊆ V) :
    wellMixedClosure σ U ≤ wellMixedClosure σ V :=
  (wellMixedClosure_le_iff (isRadical_wellMixedClosure σ V)
    (isWellMixedDifference_wellMixedClosure σ V)).mpr (hUV.trans (subset_wellMixedClosure σ V))

/-- An ideal $I$ equals `wellMixedClosure σ I` iff $I$ is radical and well-mixed
$\sigma$-difference. -/
theorem wellMixedClosure_eq_self_iff {σ : R →+* R} {I : Ideal R} :
    wellMixedClosure σ (I : Set R) = I ↔ I.IsRadical ∧ I.IsWellMixedDifference σ :=
  ⟨fun heq ↦ ⟨heq ▸ isRadical_wellMixedClosure σ I,
    heq ▸ isWellMixedDifference_wellMixedClosure σ I⟩,
    fun ⟨hrad, hwm⟩ ↦ le_antisymm ((wellMixedClosure_le_iff hrad hwm).mpr Set.Subset.rfl)
      (subset_wellMixedClosure σ I)⟩

/-- Idempotence of `Ideal.wellMixedClosure`. -/
@[simp]
theorem wellMixedClosure_idem (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ (wellMixedClosure σ U : Set R) = wellMixedClosure σ U :=
  wellMixedClosure_eq_self_iff.mpr
    ⟨isRadical_wellMixedClosure σ U, isWellMixedDifference_wellMixedClosure σ U⟩

/-- `Ideal.wellMixedClosure σ` absorbs ordinary ideal spans. -/
@[simp]
theorem wellMixedClosure_span_eq (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ (Ideal.span U : Set R) = wellMixedClosure σ U :=
  le_antisymm ((wellMixedClosure_le_iff (isRadical_wellMixedClosure σ U)
    (isWellMixedDifference_wellMixedClosure σ U)).mpr
      (Ideal.span_le.mpr (subset_wellMixedClosure σ U)))
    (wellMixedClosure_mono σ Ideal.subset_span)

/-- `Ideal.wellMixedClosure σ` absorbs generated difference ideals `Ideal.differenceSpan σ U`. -/
@[simp]
theorem wellMixedClosure_differenceSpan_eq (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ (differenceSpan σ U : Set R) = wellMixedClosure σ U :=
  le_antisymm ((wellMixedClosure_le_iff (isRadical_wellMixedClosure σ U)
    (isWellMixedDifference_wellMixedClosure σ U)).mpr
      ((differenceSpan_le_iff (isDifference_wellMixedClosure σ U)).mpr
        (subset_wellMixedClosure σ U)))
    (wellMixedClosure_mono σ (subset_differenceSpan σ U))

/-- `Ideal.wellMixedClosure σ` absorbs ideal radicals. -/
@[simp]
theorem wellMixedClosure_radical_eq (σ : R →+* R) (I : Ideal R) :
    wellMixedClosure σ (I.radical : Set R) = wellMixedClosure σ (I : Set R) :=
  le_antisymm ((wellMixedClosure_le_iff (isRadical_wellMixedClosure σ I)
    (isWellMixedDifference_wellMixedClosure σ I)).mpr
      ((isRadical_wellMixedClosure σ I).radical_le_iff.mpr (subset_wellMixedClosure σ I)))
    (wellMixedClosure_mono σ Ideal.le_radical)

/-- Every generator in $U$ belongs to `Ideal.perfectClosure σ U`. -/
theorem subset_perfectClosure (σ : R →+* R) (U : Set R) :
    U ⊆ perfectClosure σ U := fun _ hx ↦
  Submodule.mem_sInf.mpr fun _ hI ↦ hI.1 hx

/-- `Ideal.perfectClosure σ U` is a perfect $\sigma$-difference ideal. -/
theorem isPerfectDifference_perfectClosure (σ : R →+* R) (U : Set R) :
    (perfectClosure σ U).IsPerfectDifference σ :=
  IsPerfectDifference.sInf fun _ hI ↦ hI.2

/-- `Ideal.perfectClosure σ U` is a radical ideal. -/
theorem isRadical_perfectClosure (σ : R →+* R) (U : Set R) :
    (perfectClosure σ U).IsRadical :=
  (isPerfectDifference_perfectClosure σ U).isRadical

/-- `Ideal.perfectClosure σ U` is a well-mixed $\sigma$-difference ideal. -/
theorem isWellMixedDifference_perfectClosure (σ : R →+* R) (U : Set R) :
    (perfectClosure σ U).IsWellMixedDifference σ :=
  (isPerfectDifference_perfectClosure σ U).isWellMixedDifference

/-- `Ideal.perfectClosure σ U` is a reflexive $\sigma$-difference ideal. -/
theorem isReflexiveDifference_perfectClosure (σ : R →+* R) (U : Set R) :
    (perfectClosure σ U).IsReflexiveDifference σ :=
  (isPerfectDifference_perfectClosure σ U).isReflexiveDifference

/-- `Ideal.perfectClosure σ U` is a $\sigma$-difference ideal. -/
theorem isDifference_perfectClosure (σ : R →+* R) (U : Set R) :
    (perfectClosure σ U).IsDifference σ :=
  (isPerfectDifference_perfectClosure σ U).isDifference

/-- Universal property of `Ideal.perfectClosure`: for any perfect $\sigma$-difference ideal $I$,
`perfectClosure σ U ≤ I` if and only if $U \subseteq I$. -/
theorem perfectClosure_le_iff {σ : R →+* R} {U : Set R} {I : Ideal R}
    (hI : I.IsPerfectDifference σ) :
    perfectClosure σ U ≤ I ↔ U ⊆ I :=
  ⟨fun h ↦ (subset_perfectClosure σ U).trans h, fun hU ↦ sInf_le ⟨hU, hI⟩⟩

/-- `Ideal.perfectClosure σ` is monotone with respect to set inclusion. -/
theorem perfectClosure_mono (σ : R →+* R) {U V : Set R} (hUV : U ⊆ V) :
    perfectClosure σ U ≤ perfectClosure σ V :=
  (perfectClosure_le_iff (isPerfectDifference_perfectClosure σ V)).mpr
    (hUV.trans (subset_perfectClosure σ V))

/-- An ideal $I$ equals `perfectClosure σ I` iff $I$ is a perfect $\sigma$-difference ideal. -/
theorem perfectClosure_eq_self_iff {σ : R →+* R} {I : Ideal R} :
    perfectClosure σ (I : Set R) = I ↔ I.IsPerfectDifference σ :=
  ⟨fun heq ↦ heq ▸ isPerfectDifference_perfectClosure σ I,
    fun hI ↦ le_antisymm ((perfectClosure_le_iff hI).mpr Set.Subset.rfl)
      (subset_perfectClosure σ I)⟩

/-- Idempotence of `Ideal.perfectClosure`. -/
@[simp]
theorem perfectClosure_idem (σ : R →+* R) (U : Set R) :
    perfectClosure σ (perfectClosure σ U : Set R) = perfectClosure σ U :=
  perfectClosure_eq_self_iff.mpr (isPerfectDifference_perfectClosure σ U)

/-- `Ideal.perfectClosure σ` absorbs ordinary ideal spans. -/
@[simp]
theorem perfectClosure_span_eq (σ : R →+* R) (U : Set R) :
    perfectClosure σ (Ideal.span U : Set R) = perfectClosure σ U :=
  le_antisymm ((perfectClosure_le_iff (isPerfectDifference_perfectClosure σ U)).mpr
    (Ideal.span_le.mpr (subset_perfectClosure σ U)))
    (perfectClosure_mono σ Ideal.subset_span)

/-- `Ideal.perfectClosure σ` absorbs generated difference ideals `Ideal.differenceSpan σ U`. -/
@[simp]
theorem perfectClosure_differenceSpan_eq (σ : R →+* R) (U : Set R) :
    perfectClosure σ (differenceSpan σ U : Set R) = perfectClosure σ U :=
  le_antisymm ((perfectClosure_le_iff (isPerfectDifference_perfectClosure σ U)).mpr
    ((differenceSpan_le_iff (isDifference_perfectClosure σ U)).mpr (subset_perfectClosure σ U)))
    (perfectClosure_mono σ (subset_differenceSpan σ U))

/-- `Ideal.perfectClosure σ` absorbs ideal radicals. -/
@[simp]
theorem perfectClosure_radical_eq (σ : R →+* R) (I : Ideal R) :
    perfectClosure σ (I.radical : Set R) = perfectClosure σ (I : Set R) :=
  le_antisymm ((perfectClosure_le_iff (isPerfectDifference_perfectClosure σ I)).mpr
    ((isRadical_perfectClosure σ I).radical_le_iff.mpr (subset_perfectClosure σ I)))
    (perfectClosure_mono σ Ideal.le_radical)

/-- The radical well-mixed closure of $U$ is contained in the perfect closure of $U$. -/
theorem wellMixedClosure_le_perfectClosure (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ U ≤ perfectClosure σ U :=
  (wellMixedClosure_le_iff (isRadical_perfectClosure σ U)
    (isWellMixedDifference_perfectClosure σ U)).mpr (subset_perfectClosure σ U)

/-- `Ideal.perfectClosure σ` absorbs `Ideal.wellMixedClosure σ`. -/
@[simp]
theorem perfectClosure_wellMixedClosure_eq (σ : R →+* R) (U : Set R) :
    perfectClosure σ (wellMixedClosure σ U : Set R) = perfectClosure σ U :=
  le_antisymm ((perfectClosure_le_iff (isPerfectDifference_perfectClosure σ U)).mpr
    (wellMixedClosure_le_perfectClosure σ U))
    (perfectClosure_mono σ (subset_wellMixedClosure σ U))

/-! ### Functoriality, directed unions, and finitarity -/

/-- Extension of `wellMixedClosure σ U` along $\varphi : R \to S$ ($\varphi \circ \sigma =
\tau \circ \varphi$) lies in `wellMixedClosure τ (φ '' U)`. -/
theorem map_wellMixedClosure_le {S : Type*} [CommSemiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (U : Set R) :
    (wellMixedClosure σ U).map φ ≤ wellMixedClosure τ (φ '' U) := by
  rw [Ideal.map_le_iff_le_comap,
    wellMixedClosure_le_iff ((isRadical_wellMixedClosure τ (φ '' U)).comap φ)
      ((isWellMixedDifference_wellMixedClosure τ (φ '' U)).comap hφ)]
  exact (Set.subset_preimage_image φ U).trans
    (Set.preimage_mono (subset_wellMixedClosure τ (φ '' U)))

/-- Set-theoretic image bound for `Ideal.wellMixedClosure` along an intertwined homomorphism. -/
theorem image_wellMixedClosure_subset {S : Type*} [CommSemiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (U : Set R) :
    φ '' (wellMixedClosure σ U : Set R) ⊆ wellMixedClosure τ (φ '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  exact map_wellMixedClosure_le hφ U (Ideal.mem_map_of_mem φ hx)

/-- Extension of `perfectClosure σ U` along $\varphi : R \to S$ ($\varphi \circ \sigma =
\tau \circ \varphi$) lies in `perfectClosure τ (φ '' U)`. -/
theorem map_perfectClosure_le {S : Type*} [CommSemiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (U : Set R) :
    (perfectClosure σ U).map φ ≤ perfectClosure τ (φ '' U) := by
  rw [Ideal.map_le_iff_le_comap,
    perfectClosure_le_iff ((isPerfectDifference_perfectClosure τ (φ '' U)).comap hφ)]
  exact (Set.subset_preimage_image φ U).trans
    (Set.preimage_mono (subset_perfectClosure τ (φ '' U)))

/-- Set-theoretic image bound for `Ideal.perfectClosure` along an intertwined homomorphism. -/
theorem image_perfectClosure_subset {S : Type*} [CommSemiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (U : Set R) :
    φ '' (perfectClosure σ U : Set R) ⊆ perfectClosure τ (φ '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  exact map_perfectClosure_le hφ U (Ideal.mem_map_of_mem φ hx)

/-- A directed indexed supremum over a nonempty index type of radical ideals is radical. -/
theorem IsRadical.iSup_of_directed {ι : Sort*} [Nonempty ι] {I : ι → Ideal R}
    (hdir : Directed (· ≤ ·) I) (hI : ∀ i, (I i).IsRadical) :
    (⨆ i, I i).IsRadical := by
  rintro a ⟨n, hn⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed I hdir).mp hn
  exact Ideal.mem_iSup_of_mem i (hI i ⟨n, hi⟩)

/-- A nonempty directed supremum of radical ideals is radical. -/
theorem IsRadical.sSup_of_directedOn {𝒜 : Set (Ideal R)} (hne : 𝒜.Nonempty)
    (hdir : DirectedOn (· ≤ ·) 𝒜) (h𝒜 : ∀ I ∈ 𝒜, I.IsRadical) :
    (sSup 𝒜).IsRadical := by
  rintro a ⟨n, hn⟩
  obtain ⟨I, hI, hi⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hn
  exact Submodule.mem_sSup_of_mem hI (h𝒜 I hI ⟨n, hi⟩)

/-- A directed indexed supremum over a nonempty index type of well-mixed $\sigma$-difference
ideals is a well-mixed $\sigma$-difference ideal. -/
theorem IsWellMixedDifference.iSup_of_directed {ι : Sort*} [Nonempty ι] {I : ι → Ideal R}
    {σ : R →+* R} (hdir : Directed (· ≤ ·) I) (hI : ∀ i, (I i).IsWellMixedDifference σ) :
    (⨆ i, I i).IsWellMixedDifference σ := by
  refine ⟨IsDifference.iSup fun i ↦ (hI i).isDifference, fun a b hab ↦ ?_⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed I hdir).mp hab
  exact Ideal.mem_iSup_of_mem i ((hI i).mul_apply_mem hi)

/-- A nonempty directed supremum of well-mixed $\sigma$-difference ideals is a well-mixed
$\sigma$-difference ideal. -/
theorem IsWellMixedDifference.sSup_of_directedOn {𝒜 : Set (Ideal R)} {σ : R →+* R}
    (hne : 𝒜.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒜)
    (h𝒜 : ∀ I ∈ 𝒜, I.IsWellMixedDifference σ) :
    (sSup 𝒜).IsWellMixedDifference σ := by
  refine ⟨IsDifference.sSup fun I hI ↦ (h𝒜 I hI).isDifference, fun a b hab ↦ ?_⟩
  obtain ⟨I, hI, hi⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hab
  exact Submodule.mem_sSup_of_mem hI ((h𝒜 I hI).mul_apply_mem hi)

/-- A directed indexed supremum over a nonempty index type of perfect $\sigma$-difference ideals
is a perfect $\sigma$-difference ideal. -/
theorem IsPerfectDifference.iSup_of_directed {ι : Sort*} [Nonempty ι] {I : ι → Ideal R}
    {σ : R →+* R} (hdir : Directed (· ≤ ·) I) (hI : ∀ i, (I i).IsPerfectDifference σ) :
    (⨆ i, I i).IsPerfectDifference σ := by
  rw [isPerfectDifference_iff]
  refine ⟨IsDifference.iSup fun i ↦ (hI i).isDifference, fun a k e hp ↦ ?_⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed I hdir).mp hp
  exact Ideal.mem_iSup_of_mem i ((isPerfectDifference_iff.mp (hI i)).2 k e hi)

/-- A nonempty directed supremum of perfect $\sigma$-difference ideals is a perfect
$\sigma$-difference ideal. -/
theorem IsPerfectDifference.sSup_of_directedOn {𝒜 : Set (Ideal R)} {σ : R →+* R}
    (hne : 𝒜.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒜)
    (h𝒜 : ∀ I ∈ 𝒜, I.IsPerfectDifference σ) :
    (sSup 𝒜).IsPerfectDifference σ := by
  rw [isPerfectDifference_iff]
  refine ⟨IsDifference.sSup fun I hI ↦ (h𝒜 I hI).isDifference, fun a k e hp ↦ ?_⟩
  obtain ⟨I, hI, hi⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hp
  exact Submodule.mem_sSup_of_mem hI ((isPerfectDifference_iff.mp (h𝒜 I hI)).2 k e hi)

private lemma directed_finset_subset {U : Set R} {Φ : Set R → Ideal R}
    (hmono : ∀ ⦃A B : Set R⦄, A ⊆ B → Φ A ≤ Φ B) :
    Directed (· ≤ ·) (fun F : {F : Finset R // (F : Set R) ⊆ U} ↦ Φ (F.1 : Set R)) := by
  classical
  rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
  exact ⟨⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂⟩,
    hmono (by rw [Finset.coe_union]; exact Set.subset_union_left),
    hmono (by rw [Finset.coe_union]; exact Set.subset_union_right)⟩

private lemma biSup_finset_eq_iSup_subtype (U : Set R) (Φ : Set R → Ideal R) :
    (⨆ (F : Finset R) (_ : (F : Set R) ⊆ U), Φ (F : Set R)) =
      ⨆ F : {F : Finset R // (F : Set R) ⊆ U}, Φ (F.1 : Set R) :=
  (iSup_subtype (f := fun F : {F : Finset R // (F : Set R) ⊆ U} ↦ Φ (F.1 : Set R))).symm

private lemma mem_biSup_finset_iff {U : Set R} {Φ : Set R → Ideal R}
    (hmono : ∀ ⦃A B : Set R⦄, A ⊆ B → Φ A ≤ Φ B) {x : R} :
    x ∈ (⨆ (F : Finset R) (_ : (F : Set R) ⊆ U), Φ (F : Set R)) ↔
      ∃ F : Finset R, (F : Set R) ⊆ U ∧ x ∈ Φ (F : Set R) := by
  have hne : Nonempty {F : Finset R // (F : Set R) ⊆ U} := ⟨⟨∅, by simp⟩⟩
  rw [biSup_finset_eq_iSup_subtype U Φ,
    Submodule.mem_iSup_of_directed _ (directed_finset_subset hmono)]
  exact ⟨fun ⟨F, hx⟩ ↦ ⟨F.1, F.2, hx⟩, fun ⟨F, hF, hx⟩ ↦ ⟨⟨F, hF⟩, hx⟩⟩

private lemma eq_biSup_finset_of_le {U : Set R} {Φ : Set R → Ideal R}
    (hmono : ∀ ⦃A B : Set R⦄, A ⊆ B → Φ A ≤ Φ B)
    (hle : Φ U ≤ ⨆ F : {F : Finset R // (F : Set R) ⊆ U}, Φ (F.1 : Set R)) :
    Φ U = ⨆ (F : Finset R) (_ : (F : Set R) ⊆ U), Φ (F : Set R) := by
  rw [biSup_finset_eq_iSup_subtype U Φ]
  exact le_antisymm hle (iSup_le fun F ↦ hmono F.2)

/-- Finitarity of `Ideal.wellMixedClosure` over finite subsets $F \subseteq U$. -/
theorem wellMixedClosure_eq_biSup_finset (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ U =
      ⨆ (F : Finset R) (_ : (F : Set R) ⊆ U), wellMixedClosure σ (F : Set R) := by
  classical
  have hne : Nonempty {F : Finset R // (F : Set R) ⊆ U} := ⟨⟨∅, by simp⟩⟩
  have hdir := directed_finset_subset (U := U) fun _ _ h ↦ wellMixedClosure_mono σ h
  refine eq_biSup_finset_of_le (fun _ _ h ↦ wellMixedClosure_mono σ h) ?_
  rw [wellMixedClosure_le_iff
    (IsRadical.iSup_of_directed hdir fun F ↦ isRadical_wellMixedClosure σ F.1)
    (IsWellMixedDifference.iSup_of_directed hdir
      fun F ↦ isWellMixedDifference_wellMixedClosure σ F.1)]
  intro u hu
  let Fu : {F : Finset R // (F : Set R) ⊆ U} := ⟨{u}, by simpa using hu⟩
  exact Ideal.mem_iSup_of_mem Fu (subset_wellMixedClosure σ (Fu.1 : Set R) (by simp [Fu]))

/-- Elementwise finitarity of `Ideal.wellMixedClosure` over finite subsets $F \subseteq U$. -/
theorem mem_wellMixedClosure_iff_exists_finset {σ : R →+* R} {U : Set R} {x : R} :
    x ∈ wellMixedClosure σ U ↔
      ∃ F : Finset R, (F : Set R) ⊆ U ∧ x ∈ wellMixedClosure σ (F : Set R) := by
  rw [wellMixedClosure_eq_biSup_finset]
  exact mem_biSup_finset_iff fun _ _ h ↦ wellMixedClosure_mono σ h

/-- Finitarity of `Ideal.perfectClosure` over finite subsets $F \subseteq U$. -/
theorem perfectClosure_eq_biSup_finset (σ : R →+* R) (U : Set R) :
    perfectClosure σ U =
      ⨆ (F : Finset R) (_ : (F : Set R) ⊆ U), perfectClosure σ (F : Set R) := by
  classical
  have hne : Nonempty {F : Finset R // (F : Set R) ⊆ U} := ⟨⟨∅, by simp⟩⟩
  have hdir := directed_finset_subset (U := U) fun _ _ h ↦ perfectClosure_mono σ h
  refine eq_biSup_finset_of_le (fun _ _ h ↦ perfectClosure_mono σ h) ?_
  rw [perfectClosure_le_iff
    (IsPerfectDifference.iSup_of_directed hdir fun F ↦ isPerfectDifference_perfectClosure σ F.1)]
  intro u hu
  let Fu : {F : Finset R // (F : Set R) ⊆ U} := ⟨{u}, by simpa using hu⟩
  exact Ideal.mem_iSup_of_mem Fu (subset_perfectClosure σ (Fu.1 : Set R) (by simp [Fu]))

/-- Elementwise finitarity of `Ideal.perfectClosure` over finite subsets $F \subseteq U$. -/
theorem mem_perfectClosure_iff_exists_finset {σ : R →+* R} {U : Set R} {x : R} :
    x ∈ perfectClosure σ U ↔
      ∃ F : Finset R, (F : Set R) ⊆ U ∧ x ∈ perfectClosure σ (F : Set R) := by
  rw [perfectClosure_eq_biSup_finset]
  exact mem_biSup_finset_iff fun _ _ h ↦ perfectClosure_mono σ h

end ClosuresCommSemiring

section ClosuresCommRing

variable {R : Type*} [CommRing R]

/-- Surjective contraction formula for `Ideal.wellMixedClosure`: along a surjective ring
homomorphism $\varphi : R \to S$ satisfying $\varphi \circ \sigma = \tau \circ \varphi$,
contracting `wellMixedClosure τ (φ '' U)` recovers `wellMixedClosure σ (U ∪ ker φ)`. -/
theorem comap_wellMixedClosure_of_surjective {S : Type*} [CommRing S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hsurj : Function.Surjective φ) (hφ : φ.comp σ = τ.comp φ) (U : Set R) :
    (wellMixedClosure τ (φ '' U)).comap φ = wellMixedClosure σ (U ∪ RingHom.ker φ) := by
  let L := wellMixedClosure σ (U ∪ RingHom.ker φ)
  have hker : RingHom.ker φ ≤ L := fun _ hx ↦ subset_wellMixedClosure σ _ (Or.inr hx)
  have hcomapL := comap_map_eq_self_of_surjective hsurj hker
  have hmap_rad : (L.map φ).IsRadical := by
    rintro y ⟨n, hyn⟩
    obtain ⟨x, rfl⟩ := hsurj y
    have hxn : x ^ n ∈ L := by rwa [← hcomapL, Ideal.mem_comap, map_pow]
    exact Ideal.mem_map_of_mem φ (isRadical_wellMixedClosure σ _ ⟨n, hxn⟩)
  have hmap_wm := (isWellMixedDifference_wellMixedClosure σ _).map_of_surjective hsurj hφ hker
  refine le_antisymm ?_ ?_
  · have hle : wellMixedClosure τ (φ '' U) ≤ L.map φ := by
      rw [wellMixedClosure_le_iff hmap_rad hmap_wm]
      rintro _ ⟨u, hu, rfl⟩
      exact Ideal.mem_map_of_mem φ (subset_wellMixedClosure σ _ (Or.inl hu))
    exact (Ideal.comap_mono hle).trans_eq hcomapL
  · rw [wellMixedClosure_le_iff ((isRadical_wellMixedClosure τ (φ '' U)).comap φ)
      ((isWellMixedDifference_wellMixedClosure τ (φ '' U)).comap hφ)]
    rintro x (hx | hx)
    · exact subset_wellMixedClosure τ (φ '' U) ⟨x, hx, rfl⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker.mp hx]
      exact (wellMixedClosure τ (φ '' U)).zero_mem

/-- Surjective contraction formula for `Ideal.perfectClosure`: along a surjective ring
homomorphism $\varphi : R \to S$ satisfying $\varphi \circ \sigma = \tau \circ \varphi$,
contracting `perfectClosure τ (φ '' U)` recovers `perfectClosure σ (U ∪ ker φ)`. -/
theorem comap_perfectClosure_of_surjective {S : Type*} [CommRing S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hsurj : Function.Surjective φ) (hφ : φ.comp σ = τ.comp φ) (U : Set R) :
    (perfectClosure τ (φ '' U)).comap φ = perfectClosure σ (U ∪ RingHom.ker φ) := by
  let L := perfectClosure σ (U ∪ RingHom.ker φ)
  have hker : RingHom.ker φ ≤ L := fun _ hx ↦ subset_perfectClosure σ _ (Or.inr hx)
  have hcomapL := comap_map_eq_self_of_surjective hsurj hker
  have hmap_perf := (isPerfectDifference_perfectClosure σ _).map_of_surjective hsurj hφ hker
  refine le_antisymm ?_ ?_
  · have hle : perfectClosure τ (φ '' U) ≤ L.map φ := by
      rw [perfectClosure_le_iff hmap_perf]
      rintro _ ⟨u, hu, rfl⟩
      exact Ideal.mem_map_of_mem φ (subset_perfectClosure σ _ (Or.inl hu))
    exact (Ideal.comap_mono hle).trans_eq hcomapL
  · rw [perfectClosure_le_iff ((isPerfectDifference_perfectClosure τ (φ '' U)).comap hφ)]
    rintro x (hx | hx)
    · exact subset_perfectClosure τ (φ '' U) ⟨x, hx, rfl⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker.mp hx]
      exact (perfectClosure τ (φ '' U)).zero_mem

namespace Quotient

/-- Quotient correspondence for `Ideal.wellMixedClosure` modulo a $\sigma$-difference ideal $J$. -/
theorem comap_wellMixedClosure_mk {σ : R →+* R} {J : Ideal R} (hJ : J.IsDifference σ)
    (U : Set R) :
    (wellMixedClosure (differenceEndo σ hJ) (Ideal.Quotient.mk J '' U)).comap
      (Ideal.Quotient.mk J) = wellMixedClosure σ (U ∪ (J : Set R)) := by
  rw [comap_wellMixedClosure_of_surjective Ideal.Quotient.mk_surjective
    (differenceEndo_comp_mk σ hJ).symm U, Ideal.mk_ker]

/-- Contracting `wellMixedClosure _ ∅` from $R / J$ recovers `wellMixedClosure σ J`. -/
theorem comap_wellMixedClosure_empty_mk {σ : R →+* R} {J : Ideal R} (hJ : J.IsDifference σ) :
    (wellMixedClosure (differenceEndo σ hJ) ∅).comap (Ideal.Quotient.mk J) =
      wellMixedClosure σ (J : Set R) := by
  simpa only [Set.image_empty, Set.empty_union] using comap_wellMixedClosure_mk hJ ∅

/-- Quotient correspondence for `Ideal.perfectClosure` modulo a $\sigma$-difference ideal $J$. -/
theorem comap_perfectClosure_mk {σ : R →+* R} {J : Ideal R} (hJ : J.IsDifference σ)
    (U : Set R) :
    (perfectClosure (differenceEndo σ hJ) (Ideal.Quotient.mk J '' U)).comap
      (Ideal.Quotient.mk J) = perfectClosure σ (U ∪ (J : Set R)) := by
  rw [comap_perfectClosure_of_surjective Ideal.Quotient.mk_surjective
    (differenceEndo_comp_mk σ hJ).symm U, Ideal.mk_ker]

/-- Contracting `perfectClosure _ ∅` from $R / J$ recovers `perfectClosure σ J`. -/
theorem comap_perfectClosure_empty_mk {σ : R →+* R} {J : Ideal R} (hJ : J.IsDifference σ) :
    (perfectClosure (differenceEndo σ hJ) ∅).comap (Ideal.Quotient.mk J) =
      perfectClosure σ (J : Set R) := by
  simpa only [Set.image_empty, Set.empty_union] using comap_perfectClosure_mk hJ ∅

end Quotient

end ClosuresCommRing

/-! ### Hrushovski's prime difference ideal representation -/

section PrimeRepresentation

variable {R : Type*} [CommSemiring R]

/-- Localization annihilator witness at a minimal prime over a radical ideal: if $I \subseteq R$
is radical, $q \in I.\mathrm{minimalPrimes}$, and $x \in q$, then there exists $s \notin q$ such
that $s x \in I$. -/
theorem exists_notMem_mul_mem_of_mem_minimalPrimes {I q : Ideal R} (hrad : I.IsRadical)
    (hq : q ∈ I.minimalPrimes) {x : R} (hx : x ∈ q) :
    ∃ s ∉ q, s * x ∈ I := by
  have hqp : q.IsPrime := hq.isPrime
  have hrad_loc :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes q (A := Localization.AtPrime q) I hq
  have hx_rad : algebraMap R (Localization.AtPrime q) x ∈
      (I.map (algebraMap R (Localization.AtPrime q))).radical := by
    rw [hrad_loc]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := hx_rad
  rw [IsLocalization.mem_map_algebraMap_iff (M := q.primeCompl)] at hn
  rcases hn with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hn⟩
  dsimp only at hn
  rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists q.primeCompl] at hn
  obtain ⟨⟨t, ht_mem⟩, ht⟩ := hn
  dsimp only at ht
  refine ⟨t * b, q.primeCompl.mul_mem ht_mem hb, ?_⟩
  have hpow : ((t * b) * x) ^ (n + 1) ∈ I := by
    have heq : ((t * b) * x) ^ (n + 1) = (t ^ n * b ^ n * x * t) * a := by
      calc
        ((t * b) * x) ^ (n + 1) = (t ^ n * b ^ n * x) * (t * (x ^ n * b)) := by ring
        _ = (t ^ n * b ^ n * x) * (t * a) := by rw [ht]
        _ = (t ^ n * b ^ n * x * t) * a := by ring
    rw [heq]
    exact I.mul_mem_left _ ha
  exact hrad ⟨n + 1, hpow⟩

/-- Every minimal prime ideal $q \in I.\mathrm{minimalPrimes}$ over a radical well-mixed
$\sigma$-difference ideal $I$ is itself a $\sigma$-difference ideal. -/
theorem isDifference_of_mem_minimalPrimes {I q : Ideal R} {σ : R →+* R} (hrad : I.IsRadical)
    (hwm : I.IsWellMixedDifference σ) (hq : q ∈ I.minimalPrimes) :
    q.IsDifference σ := by
  have hqp : q.IsPrime := hq.isPrime
  intro x hx
  obtain ⟨s, hs, hsx⟩ := exists_notMem_mul_mem_of_mem_minimalPrimes hrad hq hx
  exact (hqp.mem_or_mem (hq.le (hwm.mul_apply_mem hsx))).resolve_left hs

/-- Hrushovski's prime difference ideal representation: every radical well-mixed
$\sigma$-difference ideal $I$ equals the intersection of all prime $\sigma$-difference ideals
containing $I$. -/
theorem IsWellMixedDifference.eq_sInf_isPrime {I : Ideal R} {σ : R →+* R} (hrad : I.IsRadical)
    (hwm : I.IsWellMixedDifference σ) :
    I = InfSet.sInf {Q : Ideal R | I ≤ Q ∧ Q.IsPrime ∧ Q.IsDifference σ} := by
  refine le_antisymm (le_sInf fun _ hQ ↦ hQ.1) ?_
  calc
    InfSet.sInf {Q : Ideal R | I ≤ Q ∧ Q.IsPrime ∧ Q.IsDifference σ}
        ≤ InfSet.sInf I.minimalPrimes :=
          sInf_le_sInf fun q hq ↦
            ⟨hq.le, hq.isPrime, isDifference_of_mem_minimalPrimes hrad hwm hq⟩
    _ = I.radical := Ideal.sInf_minimalPrimes
    _ = I := hrad.radical

/-- Prime difference ideal representation of `Ideal.wellMixedClosure`. -/
theorem wellMixedClosure_eq_sInf_isPrime (σ : R →+* R) (U : Set R) :
    wellMixedClosure σ U = sInf {Q : Ideal R | U ⊆ Q ∧ Q.IsPrime ∧ Q.IsDifference σ} := by
  rw [(isWellMixedDifference_wellMixedClosure σ U).eq_sInf_isPrime
    (isRadical_wellMixedClosure σ U)]
  refine congrArg InfSet.sInf (Set.ext fun Q ↦ ?_)
  exact ⟨fun ⟨hle, hQp, hQd⟩ ↦ ⟨(subset_wellMixedClosure σ U).trans hle, hQp, hQd⟩,
    fun ⟨hUQ, hQp, hQd⟩ ↦
      ⟨(wellMixedClosure_le_iff hQp.isRadical (isWellMixedDifference_of_isPrime hQd)).mpr hUQ,
        hQp, hQd⟩⟩

end PrimeRepresentation

end Ideal

namespace RingHom

/-- In a reduced commutative semiring $R$ with a well-mixed endomorphism $\sigma : R \to R$, every
minimal prime ideal $q \in \mathrm{minimalPrimes}\,R$ is a $\sigma$-difference ideal. -/
theorem IsWellMixedDifference.isDifference_of_mem_minimalPrimes {R : Type*} [CommSemiring R]
    [IsReduced R] {σ : R →+* R} (hσ : σ.IsWellMixedDifference) {q : Ideal R}
    (hq : q ∈ minimalPrimes R) : q.IsDifference σ :=
  Ideal.isDifference_of_mem_minimalPrimes Ideal.isRadical_bot
    (Ideal.isWellMixedDifference_bot_iff.mpr hσ) hq

end RingHom

/-! ### Reflexive-closure formula and product-intersection laws -/

namespace Ideal

section ReflexiveSemiring

variable {R : Type*} [Semiring R]

private lemma monotone_comap_pow (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) :
    Monotone (fun m : ℕ ↦ I.comap (σ ^ m)) := by
  intro m n hmn x hx
  rw [Ideal.mem_comap, RingHom.coe_pow] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact hI.iterate_mem hx k

/-- For any $\sigma$-difference ideal $I$ of a semiring $R$, its reflexive closure equals
$\bigsqcup_{m \in \mathbb{N}} I.\mathrm{comap}\,(\sigma^m)$. -/
theorem reflexiveClosure_eq_iSup_comap (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) :
    I.reflexiveClosure σ hI = ⨆ m : ℕ, I.comap (σ ^ m) := by
  ext x
  rw [mem_reflexiveClosure_iff,
    Submodule.mem_iSup_of_directed _ (monotone_comap_pow I σ hI).directed_le]
  simp only [Ideal.mem_comap, RingHom.coe_pow]

end ReflexiveSemiring

section ReflexiveAndInfCommSemiring

variable {R : Type*} [CommSemiring R]

/-- If $I$ is a radical well-mixed $\sigma$-difference ideal, then its reflexive closure
`I.reflexiveClosure σ hwm.isDifference` is a perfect $\sigma$-difference ideal. -/
theorem IsWellMixedDifference.isPerfectDifference_reflexiveClosure {I : Ideal R} {σ : R →+* R}
    (hrad : I.IsRadical) (hwm : I.IsWellMixedDifference σ) :
    (I.reflexiveClosure σ hwm.isDifference).IsPerfectDifference σ := by
  have hdir := (monotone_comap_pow I σ hwm.isDifference).directed_le
  have hcomm : ∀ m : ℕ, (σ ^ m).comp σ = σ.comp (σ ^ m) := fun m ↦ by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_pow, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply']
  rw [isPerfectDifference_iff_isRadical_and_isWellMixed_and_isReflexive]
  refine ⟨?_, ?_, I.isReflexiveDifference_reflexiveClosure σ hwm.isDifference⟩
  · rw [reflexiveClosure_eq_iSup_comap]
    exact IsRadical.iSup_of_directed hdir fun m ↦ hrad.comap (σ ^ m)
  · rw [reflexiveClosure_eq_iSup_comap]
    exact IsWellMixedDifference.iSup_of_directed hdir fun m ↦ hwm.comap (hcomm m)

/-- For a radical well-mixed $\sigma$-difference ideal $I$, `perfectClosure σ I` coincides with
`I.reflexiveClosure σ hwm.isDifference`. -/
theorem perfectClosure_ideal_eq_reflexiveClosure {I : Ideal R} {σ : R →+* R}
    (hrad : I.IsRadical) (hwm : I.IsWellMixedDifference σ) :
    perfectClosure σ (I : Set R) = I.reflexiveClosure σ hwm.isDifference :=
  le_antisymm
    ((perfectClosure_le_iff (hwm.isPerfectDifference_reflexiveClosure hrad)).mpr
      (I.le_reflexiveClosure σ hwm.isDifference))
    ((reflexiveClosure_le_iff hwm.isDifference (isReflexiveDifference_perfectClosure σ I)).mpr
      (subset_perfectClosure σ I))

/-- For a radical well-mixed $\sigma$-difference ideal $I$, `perfectClosure σ I` equals
$\bigsqcup_{m \in \mathbb{N}} I.\mathrm{comap}\,(\sigma^m)$. -/
theorem perfectClosure_ideal_eq_iSup_comap {I : Ideal R} {σ : R →+* R}
    (hrad : I.IsRadical) (hwm : I.IsWellMixedDifference σ) :
    perfectClosure σ (I : Set R) = ⨆ m : ℕ, I.comap (σ ^ m) := by
  rw [perfectClosure_ideal_eq_reflexiveClosure hrad hwm, reflexiveClosure_eq_iSup_comap]

/-- For every $U \subseteq R$, `perfectClosure σ U` equals the reflexive closure of
`wellMixedClosure σ U`. -/
theorem perfectClosure_eq_reflexiveClosure_wellMixedClosure (σ : R →+* R) (U : Set R) :
    perfectClosure σ U =
      (wellMixedClosure σ U).reflexiveClosure σ
        (isWellMixedDifference_wellMixedClosure σ U).isDifference := by
  rw [← perfectClosure_wellMixedClosure_eq,
    perfectClosure_ideal_eq_reflexiveClosure (isRadical_wellMixedClosure σ U)
      (isWellMixedDifference_wellMixedClosure σ U)]

/-- For every $U \subseteq R$, `perfectClosure σ U` equals
$\bigsqcup_{m \in \mathbb{N}} (\mathrm{wellMixedClosure}\,\sigma\,U).\mathrm{comap}\,(\sigma^m)$. -/
theorem perfectClosure_eq_iSup_comap_wellMixedClosure (σ : R →+* R) (U : Set R) :
    perfectClosure σ U = ⨆ m : ℕ, (wellMixedClosure σ U).comap (σ ^ m) := by
  rw [perfectClosure_eq_reflexiveClosure_wellMixedClosure, reflexiveClosure_eq_iSup_comap]

/-- Elementwise characterization of `perfectClosure σ U` via iterates landing in
`wellMixedClosure σ U`. -/
theorem mem_perfectClosure_iff_exists_iterate_mem_wellMixedClosure {σ : R →+* R} {U : Set R}
    {x : R} :
    x ∈ perfectClosure σ U ↔ ∃ m : ℕ, (σ^[m]) x ∈ wellMixedClosure σ U := by
  rw [perfectClosure_eq_reflexiveClosure_wellMixedClosure, mem_reflexiveClosure_iff]

/-- Product-intersection law for `Ideal.wellMixedClosure` on subsets $U, V \subseteq R$. -/
theorem wellMixedClosure_inf_eq_image2_mul (σ : R →+* R) (U V : Set R) :
    wellMixedClosure σ U ⊓ wellMixedClosure σ V =
      wellMixedClosure σ (Set.image2 (· * ·) U V) := by
  refine le_antisymm ?_ ?_
  · rw [wellMixedClosure_eq_sInf_isPrime σ (Set.image2 (· * ·) U V)]
    refine le_sInf fun Q ⟨hUVQ, hQp, hQd⟩ ↦ ?_
    have hQwm := isWellMixedDifference_of_isPrime hQd
    by_cases hUQ : U ⊆ Q
    · exact inf_le_left.trans ((wellMixedClosure_le_iff hQp.isRadical hQwm).mpr hUQ)
    · obtain ⟨u, huU, huQ⟩ := Set.not_subset.mp hUQ
      have hVQ : V ⊆ Q := fun v hvV ↦
        (hQp.mem_or_mem (hUVQ ⟨u, huU, v, hvV, rfl⟩)).resolve_left huQ
      exact inf_le_right.trans ((wellMixedClosure_le_iff hQp.isRadical hQwm).mpr hVQ)
  · rw [wellMixedClosure_le_iff
      ((isRadical_wellMixedClosure σ U).inf (isRadical_wellMixedClosure σ V))
      ((isWellMixedDifference_wellMixedClosure σ U).inf
        (isWellMixedDifference_wellMixedClosure σ V))]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨(wellMixedClosure σ U).mul_mem_right v (subset_wellMixedClosure σ U hu),
      (wellMixedClosure σ V).mul_mem_left u (subset_wellMixedClosure σ V hv)⟩

/-- Product-intersection law for `Ideal.perfectClosure` on subsets $U, V \subseteq R$. -/
theorem perfectClosure_inf_eq_image2_mul (σ : R →+* R) (U V : Set R) :
    perfectClosure σ U ⊓ perfectClosure σ V = perfectClosure σ (Set.image2 (· * ·) U V) := by
  refine le_antisymm ?_ ?_
  · intro x ⟨hxU, hxV⟩
    obtain ⟨m, hm⟩ := mem_perfectClosure_iff_exists_iterate_mem_wellMixedClosure.mp hxU
    obtain ⟨n, hn⟩ := mem_perfectClosure_iff_exists_iterate_mem_wellMixedClosure.mp hxV
    refine mem_perfectClosure_iff_exists_iterate_mem_wellMixedClosure.mpr ⟨m + n, ?_⟩
    rw [← wellMixedClosure_inf_eq_image2_mul]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm m n, Function.iterate_add_apply]
      exact (isDifference_wellMixedClosure σ U).iterate_mem hm n
    · rw [Function.iterate_add_apply]
      exact (isDifference_wellMixedClosure σ V).iterate_mem hn m
  · rw [perfectClosure_le_iff
      ((isPerfectDifference_perfectClosure σ U).inf (isPerfectDifference_perfectClosure σ V))]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨(perfectClosure σ U).mul_mem_right v (subset_perfectClosure σ U hu),
      (perfectClosure σ V).mul_mem_left u (subset_perfectClosure σ V hv)⟩

/-- Ideal product-intersection law for `Ideal.wellMixedClosure` with $I \cdot J$. -/
theorem wellMixedClosure_ideal_inf_eq_mul (σ : R →+* R) (I J : Ideal R) :
    wellMixedClosure σ (I : Set R) ⊓ wellMixedClosure σ (J : Set R) =
      wellMixedClosure σ ((I * J : Ideal R) : Set R) := by
  rw [wellMixedClosure_inf_eq_image2_mul]
  refine le_antisymm (wellMixedClosure_mono σ ?_) ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩; exact Ideal.mul_mem_mul ha hb
  · rw [wellMixedClosure_le_iff (isRadical_wellMixedClosure σ _)
      (isWellMixedDifference_wellMixedClosure σ _), SetLike.coe_subset_coe, Ideal.mul_le]
    exact fun a ha b hb ↦ subset_wellMixedClosure σ _ ⟨a, ha, b, hb, rfl⟩

/-- Ideal intersection law for `Ideal.wellMixedClosure` with $I \sqcap J$. -/
theorem wellMixedClosure_ideal_inf_eq_inf (σ : R →+* R) (I J : Ideal R) :
    wellMixedClosure σ (I : Set R) ⊓ wellMixedClosure σ (J : Set R) =
      wellMixedClosure σ ((I ⊓ J : Ideal R) : Set R) :=
  le_antisymm (wellMixedClosure_ideal_inf_eq_mul σ I J ▸ wellMixedClosure_mono σ Ideal.mul_le_inf)
    (le_inf (wellMixedClosure_mono σ (inf_le_left : I ⊓ J ≤ I))
      (wellMixedClosure_mono σ (inf_le_right : I ⊓ J ≤ J)))

/-- Ideal product-intersection law for `Ideal.perfectClosure` with $I \cdot J$. -/
theorem perfectClosure_ideal_inf_eq_mul (σ : R →+* R) (I J : Ideal R) :
    perfectClosure σ (I : Set R) ⊓ perfectClosure σ (J : Set R) =
      perfectClosure σ ((I * J : Ideal R) : Set R) := by
  rw [perfectClosure_inf_eq_image2_mul]
  refine le_antisymm (perfectClosure_mono σ ?_) ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩; exact Ideal.mul_mem_mul ha hb
  · rw [perfectClosure_le_iff (isPerfectDifference_perfectClosure σ _),
      SetLike.coe_subset_coe, Ideal.mul_le]
    exact fun a ha b hb ↦ subset_perfectClosure σ _ ⟨a, ha, b, hb, rfl⟩

/-- Ideal intersection law for `Ideal.perfectClosure` with $I \sqcap J$. -/
theorem perfectClosure_ideal_inf_eq_inf (σ : R →+* R) (I J : Ideal R) :
    perfectClosure σ (I : Set R) ⊓ perfectClosure σ (J : Set R) =
      perfectClosure σ ((I ⊓ J : Ideal R) : Set R) :=
  le_antisymm (perfectClosure_ideal_inf_eq_mul σ I J ▸ perfectClosure_mono σ Ideal.mul_le_inf)
    (le_inf (perfectClosure_mono σ (inf_le_left : I ⊓ J ≤ I))
      (perfectClosure_mono σ (inf_le_right : I ⊓ J ≤ J)))

/-! ### Annihilators in reduced well-mixed difference rings -/

/-- Membership in the annihilator of the principal ideal $(x)$ is equivalent to $r x = 0$. -/
theorem mem_annihilator_span_singleton_iff {x r : R} :
    r ∈ (Ideal.span ({x} : Set R)).annihilator ↔ r * x = 0 := by
  simpa only [smul_eq_mul] using Submodule.mem_annihilator_span_singleton x r

/-- In a reduced commutative semiring $R$, `I.annihilator` is radical for every ideal $I$. -/
theorem isRadical_annihilator [IsReduced R] (I : Ideal R) :
    I.annihilator.IsRadical := by
  rintro r ⟨n, hrn⟩
  rw [Submodule.mem_annihilator] at hrn ⊢
  intro y hy
  cases n with
  | zero =>
    have hy0 : y = 0 := by simpa only [pow_zero, one_smul] using hrn y hy
    rw [hy0, smul_zero]
  | succ k =>
    have h0 : r ^ (k + 1) * y = 0 := by simpa only [smul_eq_mul] using hrn y hy
    have hpow : (r * y) ^ (k + 1) = 0 := by
      calc
        (r * y) ^ (k + 1) = y ^ k * (r ^ (k + 1) * y) := by ring
        _ = 0 := by rw [h0, mul_zero]
    simpa only [smul_eq_mul] using eq_zero_of_pow_eq_zero hpow

/-- In a reduced commutative semiring $R$, `(Ideal.span {x}).annihilator` is radical. -/
theorem isRadical_annihilator_span_singleton [IsReduced R] (x : R) :
    (Ideal.span ({x} : Set R)).annihilator.IsRadical :=
  isRadical_annihilator (Ideal.span {x})

end ReflexiveAndInfCommSemiring

end Ideal

namespace RingHom

section Annihilators

variable {R : Type*} [CommSemiring R]

/-- Under a well-mixed endomorphism $\sigma : R \to R$, `I.annihilator` is a well-mixed
$\sigma$-difference ideal for every ideal $I \subseteq R$. -/
theorem IsWellMixedDifference.isWellMixedDifference_annihilator {σ : R →+* R}
    (hσ : σ.IsWellMixedDifference) (I : Ideal R) :
    I.annihilator.IsWellMixedDifference σ := by
  refine ⟨fun r hr ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [Submodule.mem_annihilator] at hr ⊢
    intro y hy
    have hyr : y * r = 0 := by rw [mul_comm]; simpa only [smul_eq_mul] using hr y hy
    rw [smul_eq_mul, mul_comm]
    exact hσ.mul_apply_eq_zero hyr
  · rw [Submodule.mem_annihilator] at hab ⊢
    intro y hy
    have hayb : (a * y) * b = 0 := by
      have haby : (a * b) * y = 0 := by simpa only [smul_eq_mul] using hab y hy
      calc
        (a * y) * b = (a * b) * y := by ring
        _ = 0 := haby
    rw [smul_eq_mul, show (a * σ b) * y = (a * y) * σ b by ring]
    exact hσ.mul_apply_eq_zero hayb

/-- Under a well-mixed endomorphism $\sigma : R \to R$, `(Ideal.span {x}).annihilator` is a
well-mixed $\sigma$-difference ideal. -/
theorem IsWellMixedDifference.isWellMixedDifference_annihilator_span_singleton {σ : R →+* R}
    (hσ : σ.IsWellMixedDifference) (x : R) :
    (Ideal.span ({x} : Set R)).annihilator.IsWellMixedDifference σ :=
  hσ.isWellMixedDifference_annihilator (Ideal.span {x})

/-- In a reduced commutative semiring $R$ with a well-mixed endomorphism $\sigma : R \to R$, if
$e x = 0$ and $x \in \mathrm{wellMixedClosure}\,\sigma\,\{e\}$, then $x = 0$. -/
theorem IsWellMixedDifference.eq_zero_of_mul_eq_zero_of_mem_wellMixedClosure [IsReduced R]
    {σ : R →+* R} (hσ : σ.IsWellMixedDifference) {e x : R} (hex : e * x = 0)
    (hx : x ∈ Ideal.wellMixedClosure σ {e}) : x = 0 := by
  have hle : Ideal.wellMixedClosure σ {e} ≤ (Ideal.span ({x} : Set R)).annihilator := by
    rw [Ideal.wellMixedClosure_le_iff (Ideal.isRadical_annihilator_span_singleton x)
      (hσ.isWellMixedDifference_annihilator_span_singleton x), Set.singleton_subset_iff,
      SetLike.mem_coe, Ideal.mem_annihilator_span_singleton_iff]
    exact hex
  have hxx : x * x = 0 := Ideal.mem_annihilator_span_singleton_iff.mp (hle hx)
  exact eq_zero_of_pow_eq_zero (n := 2) (by simpa only [sq] using hxx)

end Annihilators

end RingHom

namespace Ideal

/-- In a reduced commutative semiring $R$ with a well-mixed endomorphism $\sigma : R \to R$,
$e x = 0$ and $x \in \mathrm{wellMixedClosure}\,\sigma\,\{e\}$ imply $x = 0$. -/
theorem eq_zero_of_mul_eq_zero_of_mem_wellMixedClosure {R : Type*} [CommSemiring R] [IsReduced R]
    {σ : R →+* R} (hσ : σ.IsWellMixedDifference) {e x : R} (hex : e * x = 0)
    (hx : x ∈ wellMixedClosure σ {e}) : x = 0 :=
  hσ.eq_zero_of_mul_eq_zero_of_mem_wellMixedClosure hex hx

end Ideal

/-! ### Nontrivial separation witnesses -/

namespace RingHom

/-- The coordinate-swap automorphism $(a, b) \mapsto (b, a)$ on $\mathbb{Q} \times \mathbb{Q}$ is
not well-mixed because $(1, 0) \cdot (0, 1) = (0, 0)$ while
$(1, 0) \cdot \sigma(0, 1) = (1, 0) \ne (0, 0)$. -/
theorem not_isWellMixedDifference_prodComm_rat :
    ¬ ((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) : ℚ × ℚ →+* ℚ × ℚ).IsWellMixedDifference := by
  intro hwm
  have h0 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
  have hfst := congrArg Prod.fst (hwm h0)
  simp at hfst

/-- The constant-term projection endomorphism $P(X) \mapsto P(0)$ on $\mathbb{Q}[X]$. -/
noncomputable def polyRatEvalZeroEndo : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.C.comp (Polynomial.evalRingHom 0)

/-- Definitional equality for `RingHom.polyRatEvalZeroEndo`. -/
theorem polyRatEvalZeroEndo_def :
    polyRatEvalZeroEndo = Polynomial.C.comp (Polynomial.evalRingHom 0) :=
  rfl

@[simp, grind =]
theorem polyRatEvalZeroEndo_apply (p : Polynomial ℚ) :
    polyRatEvalZeroEndo p = Polynomial.C (p.eval 0) :=
  rfl

end RingHom

namespace Ideal

section SeparationWitnesses

open Polynomial

/-- Under the coordinate-swap automorphism on $\mathbb{Q} \times \mathbb{Q}$, the zero ideal
$\bot$ is not a well-mixed difference ideal. -/
theorem not_isWellMixedDifference_bot_prodComm_rat :
    ¬ (⊥ : Ideal (ℚ × ℚ)).IsWellMixedDifference
      (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom := by
  rw [RingEquiv.toRingHom_eq_coe, isWellMixedDifference_bot_iff]
  exact RingHom.not_isWellMixedDifference_prodComm_rat

/-- Under the coordinate-swap automorphism on $\mathbb{Q} \times \mathbb{Q}$, the radical
well-mixed closure of $\emptyset$ collapses to $\top$. -/
theorem wellMixedClosure_empty_prodComm_rat :
    wellMixedClosure (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom (∅ : Set (ℚ × ℚ)) = ⊤ := by
  let σ : ℚ × ℚ →+* ℚ × ℚ := (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom
  let W := wellMixedClosure σ ∅
  have hwm : W.IsWellMixedDifference σ := isWellMixedDifference_wellMixedClosure σ ∅
  have he12 : ((1, 0) : ℚ × ℚ) * (0, 1) ∈ W := by
    rw [show ((1, 0) : ℚ × ℚ) * (0, 1) = 0 by ext <;> simp]; exact W.zero_mem
  have he1 : ((1, 0) : ℚ × ℚ) ∈ W := by simpa [σ] using hwm.mul_apply_mem he12
  have he2 : ((0, 1) : ℚ × ℚ) ∈ W := by simpa [σ] using hwm.isDifference he1
  rw [Ideal.eq_top_iff_one, show (1 : ℚ × ℚ) = (1, 0) + (0, 1) by ext <;> simp]
  exact W.add_mem he1 he2

/-- Combined separation witness on $\mathbb{Q} \times \mathbb{Q}$: under coordinate swap, $\bot$
is radical and reflexive difference, yet is not well-mixed. -/
theorem bot_prodComm_rat_radical_reflexive_not_wellMixed :
    (⊥ : Ideal (ℚ × ℚ)).IsRadical ∧
      (⊥ : Ideal (ℚ × ℚ)).IsReflexiveDifference
        (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom ∧
      ¬ (⊥ : Ideal (ℚ × ℚ)).IsWellMixedDifference
        (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom :=
  ⟨Ideal.isRadical_bot, isReflexiveDifference_bot_prodComm_rat,
    not_isWellMixedDifference_bot_prodComm_rat⟩

/-- Under `RingHom.polyRatEvalZeroEndo` ($P \mapsto P(0)$) on $\mathbb{Q}[X]$, $\bot$ is a
well-mixed difference ideal. -/
theorem isWellMixedDifference_bot_polyRatEvalZeroEndo :
    (⊥ : Ideal (Polynomial ℚ)).IsWellMixedDifference RingHom.polyRatEvalZeroEndo :=
  isWellMixedDifference_of_isPrime (isDifference_bot _)

/-- Under `RingHom.polyRatEvalZeroEndo` ($P \mapsto P(0)$) on $\mathbb{Q}[X]$, $\bot$ is not
reflexive because $\sigma(X) = 0$ while $X \ne 0$. -/
theorem not_isReflexiveDifference_bot_polyRatEvalZeroEndo :
    ¬ (⊥ : Ideal (Polynomial ℚ)).IsReflexiveDifference RingHom.polyRatEvalZeroEndo := by
  intro hrefl
  have hX0 : RingHom.polyRatEvalZeroEndo (X : Polynomial ℚ) ∈ (⊥ : Ideal (Polynomial ℚ)) := by
    simp
  exact X_ne_zero (Ideal.mem_bot.mp ((@hrefl X).mpr hX0))

/-- Under `RingHom.polyRatEvalZeroEndo` ($P \mapsto P(0)$) on $\mathbb{Q}[X]$, $\bot$ is not a
perfect difference ideal. -/
theorem not_isPerfectDifference_bot_polyRatEvalZeroEndo :
    ¬ (⊥ : Ideal (Polynomial ℚ)).IsPerfectDifference RingHom.polyRatEvalZeroEndo :=
  fun hperf ↦ not_isReflexiveDifference_bot_polyRatEvalZeroEndo hperf.isReflexiveDifference

/-- Under `RingHom.polyRatEvalZeroEndo` on $\mathbb{Q}[X]$, `wellMixedClosure _ ∅ = ⊥`. -/
theorem wellMixedClosure_empty_polyRatEvalZeroEndo :
    wellMixedClosure RingHom.polyRatEvalZeroEndo (∅ : Set (Polynomial ℚ)) = ⊥ :=
  eq_bot_iff.mpr ((wellMixedClosure_le_iff Ideal.isRadical_bot
    isWellMixedDifference_bot_polyRatEvalZeroEndo).mpr (Set.empty_subset _))

private lemma iterate_polyRatEvalZeroEndo_succ (n : ℕ) (p : Polynomial ℚ) :
    (RingHom.polyRatEvalZeroEndo^[n + 1]) p = C (p.eval 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, RingHom.polyRatEvalZeroEndo_apply, eval_C]

/-- Under `RingHom.polyRatEvalZeroEndo` ($P \mapsto P(0)$) on $\mathbb{Q}[X]$, the perfect closure
of $\emptyset$ equals the maximal ideal $(X)$. -/
theorem perfectClosure_empty_polyRatEvalZeroEndo :
    perfectClosure RingHom.polyRatEvalZeroEndo (∅ : Set (Polynomial ℚ)) =
      Ideal.span {(X : Polynomial ℚ)} := by
  ext p
  rw [mem_perfectClosure_iff_exists_iterate_mem_wellMixedClosure,
    wellMixedClosure_empty_polyRatEvalZeroEndo, Ideal.mem_span_singleton, X_dvd_iff]
  simp only [Ideal.mem_bot, coeff_zero_eq_eval_zero]
  refine ⟨?_, fun hp0 ↦ ⟨1, by simp [hp0]⟩⟩
  rintro ⟨_ | k, hn⟩
  · have hp : p = 0 := hn
    simp [hp]
  · exact C_eq_zero.mp (iterate_polyRatEvalZeroEndo_succ k p ▸ hn)

/-- Under `RingHom.polyRatEvalZeroEndo` on $\mathbb{Q}[X]$, `perfectClosure _ ∅ ≠
wellMixedClosure _ ∅`. -/
theorem perfectClosure_empty_ne_wellMixedClosure_empty_polyRatEvalZeroEndo :
    perfectClosure RingHom.polyRatEvalZeroEndo (∅ : Set (Polynomial ℚ)) ≠
      wellMixedClosure RingHom.polyRatEvalZeroEndo (∅ : Set (Polynomial ℚ)) := by
  rw [perfectClosure_empty_polyRatEvalZeroEndo, wellMixedClosure_empty_polyRatEvalZeroEndo]
  intro heq
  exact X_ne_zero (Ideal.mem_bot.mp (heq ▸ Ideal.subset_span rfl))

/-- Combined separation witness on $\mathbb{Q}[X]$ under $P \mapsto P(0)$: $\bot$ is a prime,
radical, well-mixed difference ideal that is neither reflexive nor perfect. -/
theorem bot_polyRatEvalZeroEndo_prime_wellMixed_not_reflexive_not_perfect :
    (⊥ : Ideal (Polynomial ℚ)).IsPrime ∧
      (⊥ : Ideal (Polynomial ℚ)).IsRadical ∧
      (⊥ : Ideal (Polynomial ℚ)).IsWellMixedDifference RingHom.polyRatEvalZeroEndo ∧
      ¬ (⊥ : Ideal (Polynomial ℚ)).IsReflexiveDifference RingHom.polyRatEvalZeroEndo ∧
      ¬ (⊥ : Ideal (Polynomial ℚ)).IsPerfectDifference RingHom.polyRatEvalZeroEndo :=
  ⟨inferInstance, Ideal.isRadical_bot, isWellMixedDifference_bot_polyRatEvalZeroEndo,
    not_isReflexiveDifference_bot_polyRatEvalZeroEndo,
    not_isPerfectDifference_bot_polyRatEvalZeroEndo⟩

end SeparationWitnesses

end Ideal
