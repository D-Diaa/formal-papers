module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Squarefree

/-!
# Primal Elements, Pre-Schreier Monoids, Coprimality, and Square-Free Factorizations

This module develops square-free presentations, finite-product square-free projections, Zafrullah's
nonzero-element characterizations of primal elements and pre-Schreier (decomposition) monoids,
finite-product coprimality, full finite-product square-free characterizations, cross-product
association cancellation, and coprime power and square decompositions in cancellative decomposition
monoids with zero, together with concrete realizations over $\mathbb{Z}$ and $\mathbb{Z}[X]$.

## Main declarations

- `squarefree_iff_forall_sq_mul`, `squarefree_iff_not_exists_sq_mul`, `squarefree_tfae`,
  `not_squarefree_iff_exists_sq_mul`: non-unit square-factor characterizations of `Squarefree`.
- `Units.squarefree_mul_right`, `IsUnit.squarefree_mul_right`, `Units.squarefree_mul_left`,
  `IsUnit.squarefree_mul_left`, `squarefree_neg_iff`: unit and distributive-negation invariance of
  `Squarefree`.
- `Squarefree.of_finset_prod`, `IsRelPrime.of_squarefree_finset_prod`,
  `Squarefree.pairwise_isRelPrime_of_finset_prod`, `Squarefree.of_prod`,
  `IsRelPrime.of_squarefree_prod`, `Squarefree.pairwise_isRelPrime_of_prod`: factor and pairwise
  relative-primality projections of square-free finite products in a `CommMonoid`.
- `isPrimal_iff_forall_ne_zero`, `decompositionMonoid_iff_forall_ne_zero_isPrimal`,
  `DecompositionMonoid.of_forall_ne_zero_isPrimal`, `decompositionMonoid_iff_forall_ne_zero`,
  `decompositionMonoid_iff_forall_mul_ne_zero`: Zafrullah's nonzero-element characterizations of
  `IsPrimal` and `DecompositionMonoid`.
- `IsRelPrime.fintype_prod_left`, `IsRelPrime.fintype_prod_right`,
  `IsRelPrime.fintype_prod_left_iff`, `IsRelPrime.fintype_prod_right_iff`,
  `IsRelPrime.prod_prod_iff`, `IsRelPrime.fintype_prod_fintype_prod_iff`,
  `IsRelPrime.dvd_of_mul_eq_mul_left`, `IsRelPrime.dvd_of_mul_eq_mul_right`: finite-product
  relative primality equivalences and cross-divisibility.
- `squarefree_finset_prod_iff`, `squarefree_fintype_prod_iff`: complete finite-product
  characterizations of `Squarefree` under `CommMonoidWithZero`, `IsCancelMulZero`, and
  `DecompositionMonoid`.
- `IsRelPrime.associated_left_of_mul_eq_mul`, `IsRelPrime.associated_right_of_mul_eq_mul`:
  cross-product association cancellation from $a b = c d$.
- `IsRelPrime.exists_associated_pow_of_mul_eq_pow`,
  `IsRelPrime.exists_associated_sq_of_mul_eq_sq`,
  `IsRelPrime.exists_associated_pow_of_finset_prod_eq_pow`,
  `IsRelPrime.exists_associated_sq_of_finset_prod_eq_sq`: coprime $n$-th power and square
  decompositions for binary and nonempty finite products.
-/

public section

section SquarefreePresentation

/-- In a monoid $R$, an element $a \in R$ is square-free if and only if for all $b, c \in R$
satisfying $a = b^2 c$, the element $b$ is a unit. -/
theorem squarefree_iff_forall_sq_mul {R : Type*} [Monoid R] {a : R} :
    Squarefree a ↔ ∀ b c : R, a = b ^ 2 * c → IsUnit b := by
  refine ⟨fun ha b c hbc ↦ ha b ⟨c, by rwa [← sq]⟩, fun h b ⟨c, hbc⟩ ↦ h b c ?_⟩
  rwa [sq]

/-- In a monoid $R$, an element $a \in R$ is square-free if and only if there do not exist
$b, c \in R$ such that $b$ is not a unit and $a = b^2 c$. -/
theorem squarefree_iff_not_exists_sq_mul {R : Type*} [Monoid R] {a : R} :
    Squarefree a ↔ ¬ ∃ b c : R, ¬ IsUnit b ∧ a = b ^ 2 * c := by
  rw [squarefree_iff_forall_sq_mul]
  exact ⟨fun h ⟨b, c, hnu, heq⟩ ↦ hnu (h b c heq),
    fun h b c heq ↦ by_contra fun hnu ↦ h ⟨b, c, hnu, heq⟩⟩

/-- In a monoid $R$, the following three conditions on an element $a \in R$ are equivalent:
(1) $a$ is square-free; (2) for all $b, c \in R$, if $a = b^2 c$, then $b$ is a unit; and
(3) there do not exist $b, c \in R$ such that $b$ is not a unit and $a = b^2 c$. -/
theorem squarefree_tfae {R : Type*} [Monoid R] (a : R) :
    List.TFAE [Squarefree a,
      ∀ b c : R, a = b ^ 2 * c → IsUnit b,
      ¬ ∃ b c : R, ¬ IsUnit b ∧ a = b ^ 2 * c] := by
  refine List.tfae_of_forall (b := Squarefree a) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact squarefree_iff_forall_sq_mul.symm
  · exact squarefree_iff_not_exists_sq_mul.symm

/-- In a monoid $R$, an element $a \in R$ fails to be square-free if and only if there exist
$b, c \in R$ such that $b$ is not a unit and $a = b^2 c$. -/
theorem not_squarefree_iff_exists_sq_mul {R : Type*} [Monoid R] {a : R} :
    ¬ Squarefree a ↔ ∃ b c : R, ¬ IsUnit b ∧ a = b ^ 2 * c := by
  rw [squarefree_iff_not_exists_sq_mul, Classical.not_not]

/-- In a monoid $R$, for any $a \in R$ and any unit $u \in R^\times$, the product $a u$ is
square-free if and only if $a$ is square-free. -/
theorem Units.squarefree_mul_right {R : Type*} [Monoid R] (a : R) (u : Rˣ) :
    Squarefree (a * u) ↔ Squarefree a :=
  (Associated.symm ⟨u, rfl⟩).squarefree_iff

/-- In a monoid $R$, for any $a, u \in R$, if $u$ is a unit, then $a u$ is square-free if and only
if $a$ is square-free. -/
theorem IsUnit.squarefree_mul_right {R : Type*} [Monoid R] {a u : R} (hu : IsUnit u) :
    Squarefree (a * u) ↔ Squarefree a := by
  rcases hu with ⟨u, rfl⟩
  exact Units.squarefree_mul_right a u

/-- In a commutative monoid $R$, for any unit $u \in R^\times$ and any $a \in R$, the product
$u a$ is square-free if and only if $a$ is square-free. -/
theorem Units.squarefree_mul_left {R : Type*} [CommMonoid R] (u : Rˣ) (a : R) :
    Squarefree ((u : R) * a) ↔ Squarefree a := by
  rw [mul_comm, Units.squarefree_mul_right]

/-- In a commutative monoid $R$, for any $u, a \in R$, if $u$ is a unit, then $u a$ is square-free
if and only if $a$ is square-free. -/
theorem IsUnit.squarefree_mul_left {R : Type*} [CommMonoid R] {u a : R} (hu : IsUnit u) :
    Squarefree (u * a) ↔ Squarefree a := by
  rw [mul_comm, hu.squarefree_mul_right]

/-- In a monoid $R$ with distributive negation, the negation $-a$ of $a \in R$ is square-free if
and only if $a$ is square-free. -/
@[simp, grind =]
theorem squarefree_neg_iff {R : Type*} [Monoid R] [HasDistribNeg R] {a : R} :
    Squarefree (-a) ↔ Squarefree a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, Squarefree.neg⟩

end SquarefreePresentation

section SquarefreeFinsetProd

variable {R : Type*} [CommMonoid R]

/-- In a commutative monoid $R$, if a finite product $\prod_{k \in s} f(k)$ is square-free, then
every factor $f(i)$ ($i \in s$) is square-free. -/
theorem Squarefree.of_finset_prod {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : Squarefree (∏ i ∈ s, f i)) {i : ι} (hi : i ∈ s) : Squarefree (f i) :=
  h.squarefree_of_dvd (Finset.dvd_prod_of_mem f hi)

/-- In a commutative monoid $R$, if a finite product $\prod_{k \in s} f(k)$ is square-free, then
any two factors $f(i)$ and $f(j)$ at distinct indices $i, j \in s$ ($i \neq j$) are relatively
prime. -/
theorem IsRelPrime.of_squarefree_finset_prod {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : Squarefree (∏ i ∈ s, f i)) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    IsRelPrime (f i) (f j) := by
  classical
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hdvd : f i * f j ∣ ∏ k ∈ s, f k := by
    rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase (s.erase i) f hj', ← mul_assoc]
    exact dvd_mul_right (f i * f j) _
  exact IsRelPrime.of_squarefree_mul (h.squarefree_of_dvd hdvd)

/-- In a commutative monoid $R$, if $\prod_{i \in s} f(i)$ is square-free, then $f$ is pairwise
relatively prime on $s$. -/
theorem Squarefree.pairwise_isRelPrime_of_finset_prod {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : Squarefree (∏ i ∈ s, f i)) : (s : Set ι).Pairwise (Function.onFun IsRelPrime f) :=
  fun _ hi _ hj hij ↦ IsRelPrime.of_squarefree_finset_prod h hi hj hij

/-- In a commutative monoid $R$, if a product $\prod_{i} f(i)$ over a finite type $\iota$ is
square-free, then every factor $f(i)$ is square-free. -/
theorem Squarefree.of_prod {ι : Type*} [Fintype ι] {f : ι → R}
    (h : Squarefree (∏ i, f i)) (i : ι) : Squarefree (f i) :=
  h.of_finset_prod (Finset.mem_univ i)

/-- In a commutative monoid $R$, if a product $\prod_{i} f(i)$ over a finite type $\iota$ is
square-free, then $f(i)$ and $f(j)$ are relatively prime for all $i \neq j$. -/
theorem IsRelPrime.of_squarefree_prod {ι : Type*} [Fintype ι] {f : ι → R}
    (h : Squarefree (∏ i, f i)) {i j : ι} (hij : i ≠ j) : IsRelPrime (f i) (f j) :=
  IsRelPrime.of_squarefree_finset_prod h (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- In a commutative monoid $R$, if $\prod_{i} f(i)$ over a finite type $\iota$ is square-free,
then the factors $f(i)$ are pairwise relatively prime. -/
theorem Squarefree.pairwise_isRelPrime_of_prod {ι : Type*} [Fintype ι] {f : ι → R}
    (h : Squarefree (∏ i, f i)) : Pairwise (fun i j ↦ IsRelPrime (f i) (f j)) :=
  fun _ _ hij ↦ IsRelPrime.of_squarefree_prod h hij

end SquarefreeFinsetProd

section NonzeroPrimal

/-- In a monoid with zero $R$, an element $a \in R$ is primal if and only if for all nonzero
$b, c \in R$ satisfying $a \mid b c$, there exist $a_1, a_2 \in R$ with $a_1 \mid b$, $a_2 \mid c$,
and $a = a_1 a_2$. -/
theorem isPrimal_iff_forall_ne_zero {R : Type*} [MonoidWithZero R] {a : R} :
    IsPrimal a ↔ ∀ ⦃b c : R⦄, b ≠ 0 → c ≠ 0 → a ∣ b * c →
      ∃ a₁ a₂ : R, a₁ ∣ b ∧ a₂ ∣ c ∧ a = a₁ * a₂ := by
  refine ⟨fun h b c _ _ hdvd ↦ h hdvd, fun h b c hdvd ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨a, 1, dvd_zero a, one_dvd c, (mul_one a).symm⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨1, a, one_dvd b, dvd_zero a, (one_mul a).symm⟩
    · exact h hb hc hdvd

/-- A monoid with zero $R$ is a decomposition monoid if and only if every nonzero element
$a \in R \setminus \{0\}$ is primal. -/
theorem decompositionMonoid_iff_forall_ne_zero_isPrimal {R : Type*} [MonoidWithZero R] :
    DecompositionMonoid R ↔ ∀ a : R, a ≠ 0 → IsPrimal a :=
  ⟨fun _ a _ ↦ DecompositionMonoid.primal a, fun h ↦
    ⟨fun a ↦ by obtain rfl | ha := eq_or_ne a 0; exacts [isPrimal_zero, h a ha]⟩⟩

/-- If every nonzero element of a monoid with zero $R$ is primal, then $R$ is a decomposition
monoid. -/
theorem DecompositionMonoid.of_forall_ne_zero_isPrimal {R : Type*} [MonoidWithZero R]
    (h : ∀ a : R, a ≠ 0 → IsPrimal a) : DecompositionMonoid R :=
  decompositionMonoid_iff_forall_ne_zero_isPrimal.mpr h

/-- A monoid with zero $R$ is a decomposition monoid if and only if for all nonzero
$a, b, c \in R \setminus \{0\}$ satisfying $a \mid b c$, there exist $a_1, a_2 \in R$ with
$a_1 \mid b$, $a_2 \mid c$, and $a = a_1 a_2$. -/
theorem decompositionMonoid_iff_forall_ne_zero {R : Type*} [MonoidWithZero R] :
    DecompositionMonoid R ↔ ∀ ⦃a b c : R⦄, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ∣ b * c →
      ∃ a₁ a₂ : R, a₁ ∣ b ∧ a₂ ∣ c ∧ a = a₁ * a₂ := by
  rw [decompositionMonoid_iff_forall_ne_zero_isPrimal]
  exact ⟨fun h a b c ha hb hc hdvd ↦ (isPrimal_iff_forall_ne_zero.mp (h a ha)) hb hc hdvd,
    fun h a ha ↦ isPrimal_iff_forall_ne_zero.mpr fun b c hb hc hdvd ↦ h ha hb hc hdvd⟩

/-- A monoid with zero and no zero divisors $R$ is a decomposition monoid if and only if for all
$a, b, c \in R$ with $a \neq 0$, $b c \neq 0$, and $a \mid b c$, there exist nonzero
$a_1, a_2 \in R$ such that $a_1 \mid b$, $a_2 \mid c$, and $a = a_1 a_2$. -/
theorem decompositionMonoid_iff_forall_mul_ne_zero {R : Type*} [MonoidWithZero R]
    [NoZeroDivisors R] :
    DecompositionMonoid R ↔ ∀ ⦃a b c : R⦄, a ≠ 0 → b * c ≠ 0 → a ∣ b * c →
      ∃ a₁ a₂ : R, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ∣ b ∧ a₂ ∣ c ∧ a = a₁ * a₂ := by
  rw [decompositionMonoid_iff_forall_ne_zero]
  refine ⟨fun h a b c ha hbc hdvd ↦ ?_, fun h a b c ha hb hc hdvd ↦ ?_⟩
  · obtain ⟨a₁, a₂, h₁, h₂, heq⟩ := h ha (left_ne_zero_of_mul hbc) (right_ne_zero_of_mul hbc) hdvd
    exact ⟨a₁, a₂, left_ne_zero_of_mul (heq ▸ ha), right_ne_zero_of_mul (heq ▸ ha), h₁, h₂, heq⟩
  · obtain ⟨a₁, a₂, _, _, h₁, h₂, heq⟩ := h ha (mul_ne_zero hb hc) hdvd
    exact ⟨a₁, a₂, h₁, h₂, heq⟩

end NonzeroPrimal

section DecompositionMonoidCoprime

variable {R : Type*} [CommMonoid R] [DecompositionMonoid R]

namespace IsRelPrime

/-- In a commutative decomposition monoid $R$, if every $f(i)$ over a finite type $\iota$ is
relatively prime to $b$, then $\prod_{i} f(i)$ is relatively prime to $b$. -/
theorem fintype_prod_left {ι : Type*} [Fintype ι] {f : ι → R} {b : R}
    (h : ∀ i, IsRelPrime (f i) b) : IsRelPrime (∏ i, f i) b :=
  IsRelPrime.prod_left fun i _ ↦ h i

/-- In a commutative decomposition monoid $R$, if $a$ is relatively prime to every $f(i)$ over a
finite type $\iota$, then $a$ is relatively prime to $\prod_{i} f(i)$. -/
theorem fintype_prod_right {ι : Type*} [Fintype ι] {a : R} {f : ι → R}
    (h : ∀ i, IsRelPrime a (f i)) : IsRelPrime a (∏ i, f i) :=
  IsRelPrime.prod_right fun i _ ↦ h i

/-- In a commutative decomposition monoid $R$, a product $\prod_{i} f(i)$ over a finite type
$\iota$ is relatively prime to $b$ if and only if every $f(i)$ is relatively prime to $b$. -/
theorem fintype_prod_left_iff {ι : Type*} [Fintype ι] {f : ι → R} {b : R} :
    IsRelPrime (∏ i, f i) b ↔ ∀ i, IsRelPrime (f i) b := by
  simp [IsRelPrime.prod_left_iff]

/-- In a commutative decomposition monoid $R$, $a$ is relatively prime to $\prod_{i} f(i)$ over a
finite type $\iota$ if and only if $a$ is relatively prime to every $f(i)$. -/
theorem fintype_prod_right_iff {ι : Type*} [Fintype ι] {a : R} {f : ι → R} :
    IsRelPrime a (∏ i, f i) ↔ ∀ i, IsRelPrime a (f i) := by
  simp [IsRelPrime.prod_right_iff]

/-- In a commutative decomposition monoid $R$, two finite products $\prod_{i \in s} f(i)$ and
$\prod_{j \in t} g(j)$ are relatively prime if and only if $f(i)$ and $g(j)$ are relatively prime
for all $i \in s$ and $j \in t$. -/
theorem prod_prod_iff {ι κ : Type*} {s : Finset ι} {t : Finset κ} {f : ι → R} {g : κ → R} :
    IsRelPrime (∏ i ∈ s, f i) (∏ j ∈ t, g j) ↔
      ∀ i ∈ s, ∀ j ∈ t, IsRelPrime (f i) (g j) := by
  simp_rw [IsRelPrime.prod_left_iff, IsRelPrime.prod_right_iff]

/-- In a commutative decomposition monoid $R$, two products $\prod_{i} f(i)$ and $\prod_{j} g(j)$
over finite types $\iota, \kappa$ are relatively prime if and only if $f(i)$ and $g(j)$ are
relatively prime for all $i$ and $j$. -/
theorem fintype_prod_fintype_prod_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → R} {g : κ → R} :
    IsRelPrime (∏ i, f i) (∏ j, g j) ↔ ∀ i j, IsRelPrime (f i) (g j) := by
  simp_rw [fintype_prod_left_iff, fintype_prod_right_iff]

/-- In a commutative decomposition monoid $R$, if $a b = c d$ and $a, c$ are relatively prime, then
$a \mid d$. -/
theorem dvd_of_mul_eq_mul_left {a b c d : R} (heq : a * b = c * d) (hac : IsRelPrime a c) :
    a ∣ d :=
  hac.dvd_of_dvd_mul_left (heq ▸ dvd_mul_right a b)

/-- In a commutative decomposition monoid $R$, if $a b = c d$ and $b, d$ are relatively prime, then
$b \mid c$. -/
theorem dvd_of_mul_eq_mul_right {a b c d : R} (heq : a * b = c * d) (hbd : IsRelPrime b d) :
    b ∣ c :=
  hbd.dvd_of_mul_eq_mul_left (by rw [mul_comm b a, heq, mul_comm c d])

end IsRelPrime

end DecompositionMonoidCoprime

section CancelDecompositionMonoid

variable {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] [DecompositionMonoid R]

/-- In a cancellative commutative decomposition monoid with zero $R$, a finite product
$\prod_{i \in s} f(i)$ is square-free if and only if every factor $f(i)$ ($i \in s$) is square-free
and $f$ is pairwise relatively prime on $s$. -/
theorem squarefree_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → R} :
    Squarefree (∏ i ∈ s, f i) ↔
      (∀ i ∈ s, Squarefree (f i)) ∧ (s : Set ι).Pairwise (Function.onFun IsRelPrime f) :=
  ⟨fun h ↦ ⟨fun _ hi ↦ h.of_finset_prod hi, h.pairwise_isRelPrime_of_finset_prod⟩,
    fun ⟨hsq, hpw⟩ ↦ Finset.squarefree_prod_of_pairwise_isCoprime hpw hsq⟩

/-- In a cancellative commutative decomposition monoid with zero $R$, a product $\prod_{i} f(i)$
over a finite type $\iota$ is square-free if and only if every $f(i)$ is square-free and the
factors $f(i)$ are pairwise relatively prime. -/
theorem squarefree_fintype_prod_iff {ι : Type*} [Fintype ι] {f : ι → R} :
    Squarefree (∏ i : ι, f i) ↔
      (∀ i, Squarefree (f i)) ∧ Pairwise (fun i j ↦ IsRelPrime (f i) (f j)) := by
  rw [squarefree_finset_prod_iff, Finset.coe_univ, Set.pairwise_univ]
  simp only [Finset.mem_univ, true_implies]

namespace IsRelPrime

/-- In a cancellative commutative decomposition monoid with zero $R$, if $a b = c d$ with $a, c$
relatively prime and $b, d$ relatively prime, then $a$ and $d$ are associated. -/
theorem associated_left_of_mul_eq_mul {a b c d : R} (heq : a * b = c * d)
    (hac : IsRelPrime a c) (hbd : IsRelPrime b d) : Associated a d :=
  associated_of_dvd_dvd (hac.dvd_of_mul_eq_mul_left heq)
    (hbd.symm.dvd_of_mul_eq_mul_right heq.symm)

/-- In a cancellative commutative decomposition monoid with zero $R$, if $a b = c d$ with $a, c$
relatively prime and $b, d$ relatively prime, then $b$ and $c$ are associated. -/
theorem associated_right_of_mul_eq_mul {a b c d : R} (heq : a * b = c * d)
    (hac : IsRelPrime a c) (hbd : IsRelPrime b d) : Associated b c :=
  hbd.associated_left_of_mul_eq_mul (by rw [mul_comm b a, heq, mul_comm c d]) hac

/-- In a cancellative commutative decomposition monoid with zero $R$, if $a b = c^n$ for
$a, b, c \in R$ and $n \in \mathbb{N}$ with $a, b$ relatively prime, then there exist
$c_1, c_2 \in R$ such that $a$ is associated to $c_1^n$, $b$ is associated to $c_2^n$, and
$c = c_1 c_2$. -/
theorem exists_associated_pow_of_mul_eq_pow {a b c : R} {n : ℕ} (heq : a * b = c ^ n)
    (hab : IsRelPrime a b) :
    ∃ c₁ c₂ : R, Associated a (c₁ ^ n) ∧ Associated b (c₂ ^ n) ∧ c = c₁ * c₂ := by
  rcases n with _ | k
  · rw [pow_zero] at heq
    refine ⟨c, 1, ?_, ?_, (mul_one c).symm⟩
    · rw [pow_zero]
      exact associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr ⟨b, heq.symm⟩)
    · rw [pow_zero]
      exact associated_one_iff_isUnit.mpr
        (isUnit_iff_dvd_one.mpr ⟨a, (mul_comm b a).trans heq |>.symm⟩)
  · rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_pow (Nat.succ_ne_zero k)] at heq
      rcases mul_eq_zero.mp heq with rfl | rfl
      · have hb : IsUnit b := isRelPrime_zero_left.mp hab
        refine ⟨0, 1, ?_, ?_, (zero_mul 1).symm⟩
        · rw [zero_pow (Nat.succ_ne_zero k)]
        · rw [one_pow]
          exact associated_one_iff_isUnit.mpr hb
      · have ha : IsUnit a := isRelPrime_zero_right.mp hab
        refine ⟨1, 0, ?_, ?_, (mul_zero 1).symm⟩
        · rw [one_pow]
          exact associated_one_iff_isUnit.mpr ha
        · rw [zero_pow (Nat.succ_ne_zero k)]
    · induction k generalizing a b with
      | zero =>
        rw [pow_one] at heq
        exact ⟨a, b, by rw [pow_one], by rw [pow_one], heq.symm⟩
      | succ k ih =>
        have hc_dvd : c ∣ a * b := ⟨c ^ (k + 1), heq.trans (pow_succ' c (k + 1))⟩
        obtain ⟨c₁, c₂, ⟨a', rfl⟩, ⟨b', rfl⟩, hc_eq⟩ := exists_dvd_and_dvd_of_dvd_mul hc_dvd
        have heq' : a' * b' = c ^ (k + 1) := by
          apply mul_left_cancel₀ hc
          calc
            c * (a' * b') = (c₁ * c₂) * (a' * b') := by rw [hc_eq]
            _ = (c₁ * a') * (c₂ * b') := mul_mul_mul_comm c₁ c₂ a' b'
            _ = c ^ (k + 1 + 1) := heq
            _ = c * c ^ (k + 1) := pow_succ' c (k + 1)
        have hab' : IsRelPrime a' b' :=
          (hab.of_dvd_left (dvd_mul_left a' c₁)).of_dvd_right (dvd_mul_left b' c₂)
        obtain ⟨d₁, d₂, hd₁, hd₂, hd_eq⟩ := ih hab' heq'
        have hc₁d₂ : IsRelPrime c₁ d₂ :=
          (hab.of_dvd_left (dvd_mul_right c₁ a')).of_dvd_right
            (((dvd_pow_self d₂ (Nat.succ_ne_zero k)).trans hd₂.dvd').trans (dvd_mul_left b' c₂))
        have hc₂d₁ : IsRelPrime c₂ d₁ :=
          (hab.symm.of_dvd_left (dvd_mul_right c₂ b')).of_dvd_right
            (((dvd_pow_self d₁ (Nat.succ_ne_zero k)).trans hd₁.dvd').trans (dvd_mul_left a' c₁))
        have hcross : c₁ * c₂ = d₂ * d₁ := by rw [← hc_eq, hd_eq, mul_comm]
        have hac₁ : Associated c₁ d₁ := hc₁d₂.associated_left_of_mul_eq_mul hcross hc₂d₁
        have hac₂ : Associated c₂ d₂ := hc₁d₂.associated_right_of_mul_eq_mul hcross hc₂d₁
        exact ⟨d₁, d₂, pow_succ' d₁ (k + 1) ▸ Associated.mul_mul hac₁ hd₁,
          pow_succ' d₂ (k + 1) ▸ Associated.mul_mul hac₂ hd₂, hd_eq⟩

/-- In a cancellative commutative decomposition monoid with zero $R$, if $a b = c^2$ for
$a, b, c \in R$ with $a, b$ relatively prime, then there exist $c_1, c_2 \in R$ such that $a$ is
associated to $c_1^2$, $b$ is associated to $c_2^2$, and $c = c_1 c_2$. -/
theorem exists_associated_sq_of_mul_eq_sq {a b c : R} (heq : a * b = c ^ 2)
    (hab : IsRelPrime a b) :
    ∃ c₁ c₂ : R, Associated a (c₁ ^ 2) ∧ Associated b (c₂ ^ 2) ∧ c = c₁ * c₂ :=
  hab.exists_associated_pow_of_mul_eq_pow heq

/-- In a cancellative commutative decomposition monoid with zero $R$, if
$\prod_{i \in s} f(i) = c^n$ for a nonempty finite set $s \subseteq \iota$, a family
$f : \iota \to R$ that is pairwise relatively prime on $s$, an element $c \in R$, and
$n \in \mathbb{N}$, then there exists $g : \iota \to R$ such that $f(i)$ is associated to
$g(i)^n$ for every $i \in s$ and $c = \prod_{i \in s} g(i)$. -/
theorem exists_associated_pow_of_finset_prod_eq_pow {ι : Type*} {s : Finset ι} {f : ι → R}
    {c : R} {n : ℕ} (hs : s.Nonempty) (hpw : (s : Set ι).Pairwise (Function.onFun IsRelPrime f))
    (heq : ∏ i ∈ s, f i = c ^ n) :
    ∃ g : ι → R, (∀ i ∈ s, Associated (f i) (g i ^ n)) ∧ c = ∏ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing f c with
  | singleton a =>
    rw [Finset.prod_singleton] at heq
    refine ⟨fun _ ↦ c, fun i hi ↦ ?_, by simp⟩
    rw [Finset.mem_singleton.mp hi, heq]
  | cons a t hat ht ih =>
    rw [Finset.prod_cons] at heq
    rw [Finset.coe_cons, Set.pairwise_insert] at hpw
    have hrel : IsRelPrime (f a) (∏ j ∈ t, f j) :=
      IsRelPrime.prod_right fun j hj ↦ (hpw.2 j hj fun hja ↦ hat (hja ▸ hj)).1
    obtain ⟨c₁, c₂, hc₁, ⟨u, hu⟩, hc_eq⟩ := hrel.exists_associated_pow_of_mul_eq_pow heq
    obtain ⟨j₀, hj₀⟩ := ht
    let f' : ι → R := Function.update f j₀ (f j₀ * u)
    have hf'_assoc : ∀ j, Associated (f j) (f' j) := fun j ↦ by
      by_cases hjj : j = j₀
      · subst hjj
        exact ⟨u, by simp [f']⟩
      · simp [f', hjj]
    have hpw' : (t : Set ι).Pairwise (Function.onFun IsRelPrime f') := fun i hi j hj hij ↦
      (hf'_assoc i).isRelPrime_left ((hf'_assoc j).isRelPrime_right (hpw.1 hi hj hij))
    have hprod' : ∏ j ∈ t, f' j = c₂ ^ n := by
      rw [← Finset.mul_prod_erase t f' hj₀]
      have hf'0 : f' j₀ = f j₀ * u := Function.update_self j₀ (f j₀ * u) f
      have herase : ∏ j ∈ t.erase j₀, f' j = ∏ j ∈ t.erase j₀, f j :=
        Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ f
      rw [hf'0, herase, mul_right_comm, Finset.mul_prod_erase t f hj₀, hu]
    obtain ⟨g', hg'_assoc, hg'_prod⟩ := ih hpw' hprod'
    refine ⟨Function.update g' a c₁, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_cons.mp hi with rfl | hit
      · simpa only [Function.update_self] using hc₁
      · have hia : i ≠ a := fun h ↦ hat (h ▸ hit)
        rw [Function.update_of_ne hia]
        exact (hf'_assoc i).trans (hg'_assoc i hit)
    · rw [Finset.prod_cons, Function.update_self]
      have hcongr : ∏ j ∈ t, Function.update g' a c₁ j = ∏ j ∈ t, g' j :=
        Finset.prod_congr rfl fun j hj ↦
          Function.update_of_ne (fun h : j = a ↦ hat (h ▸ hj)) _ g'
      rw [hcongr, ← hg'_prod, hc_eq]

/-- In a cancellative commutative decomposition monoid with zero $R$, if
$\prod_{i \in s} f(i) = c^2$ for a nonempty finite set $s \subseteq \iota$, a family
$f : \iota \to R$ that is pairwise relatively prime on $s$, and $c \in R$, then there exists
$g : \iota \to R$ such that $f(i)$ is associated to $g(i)^2$ for every $i \in s$ and
$c = \prod_{i \in s} g(i)$. -/
theorem exists_associated_sq_of_finset_prod_eq_sq {ι : Type*} {s : Finset ι} {f : ι → R}
    {c : R} (hs : s.Nonempty) (hpw : (s : Set ι).Pairwise (Function.onFun IsRelPrime f))
    (heq : ∏ i ∈ s, f i = c ^ 2) :
    ∃ g : ι → R, (∀ i ∈ s, Associated (f i) (g i ^ 2)) ∧ c = ∏ i ∈ s, g i :=
  exists_associated_pow_of_finset_prod_eq_pow hs hpw heq

end IsRelPrime

end CancelDecompositionMonoid

section ConcreteWitnesses

/-- The integer $6 = 2 \cdot 3 \in \mathbb{Z}$ is square-free. -/
theorem Int.squarefree_six : Squarefree (6 : ℤ) := by
  have h2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have h3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hrel : IsRelPrime (2 : ℤ) 3 := h2.irreducible.isRelPrime_iff_not_dvd.mpr (by decide)
  have hmul : (6 : ℤ) = 2 * 3 := by norm_num
  rw [hmul, squarefree_mul_iff]
  exact ⟨hrel, h2.squarefree, h3.squarefree⟩

/-- The integer $12 = 2^2 \cdot 3 \in \mathbb{Z}$ is not square-free. -/
theorem Int.not_squarefree_twelve : ¬ Squarefree (12 : ℤ) := by
  rw [not_squarefree_iff_exists_sq_mul]
  refine ⟨2, 3, ?_, by norm_num⟩
  exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit

/-- In $\mathbb{Z}$, the integers $-4$ and $4$ are associated, as realized by cross-product
cancellation on $(-4)(-9) = 9 \cdot 4$ with $-4, 9$ relatively prime and $-9, 4$ relatively
prime. -/
theorem Int.associated_neg_four_four_of_mul_eq_mul : Associated (-4 : ℤ) 4 := by
  have hac : IsRelPrime (-4 : ℤ) 9 := IsCoprime.isRelPrime (by decide)
  have hbd : IsRelPrime (-9 : ℤ) 4 := IsCoprime.isRelPrime (by decide)
  exact hac.associated_left_of_mul_eq_mul (by norm_num : (-4 : ℤ) * (-9) = 9 * 4) hbd

/-- In $\mathbb{Z}$, the integers $-9$ and $9$ are associated, as realized by cross-product
cancellation on $(-4)(-9) = 9 \cdot 4$ with $-4, 9$ relatively prime and $-9, 4$ relatively
prime. -/
theorem Int.associated_neg_nine_nine_of_mul_eq_mul : Associated (-9 : ℤ) 9 := by
  have hac : IsRelPrime (-4 : ℤ) 9 := IsCoprime.isRelPrime (by decide)
  have hbd : IsRelPrime (-9 : ℤ) 4 := IsCoprime.isRelPrime (by decide)
  exact hac.associated_right_of_mul_eq_mul (by norm_num : (-4 : ℤ) * (-9) = 9 * 4) hbd

/-- In $\mathbb{Z}$, the associated integers $-4$ and $4$ are distinct: $-4 \neq 4$. -/
theorem Int.neg_four_ne_four : (-4 : ℤ) ≠ 4 := by decide

/-- In $\mathbb{Z}$, the associated integers $-9$ and $9$ are distinct: $-9 \neq 9$. -/
theorem Int.neg_nine_ne_nine : (-9 : ℤ) ≠ 9 := by decide

/-- In $\mathbb{Z}$, since $(-4)(-9) = 6^2$ with $-4$ and $-9$ relatively prime, there exist
$c_1, c_2 \in \mathbb{Z}$ such that $-4$ is associated to $c_1^2$, $-9$ is associated to $c_2^2$,
and $6 = c_1 c_2$. -/
theorem Int.exists_associated_sq_neg_four_neg_nine :
    ∃ c₁ c₂ : ℤ, Associated (-4 : ℤ) (c₁ ^ 2) ∧ Associated (-9 : ℤ) (c₂ ^ 2) ∧ 6 = c₁ * c₂ := by
  have hab : IsRelPrime (-4 : ℤ) (-9) := IsCoprime.isRelPrime (by decide)
  exact hab.exists_associated_sq_of_mul_eq_sq (by norm_num : (-4 : ℤ) * (-9) = 6 ^ 2)

/-- In the non-Bézout pre-Schreier polynomial domain $\mathbb{Z}[X]$, the constant polynomial $2$
and the indeterminate $X$ are relatively prime. -/
theorem Polynomial.isRelPrime_C_two_X_int :
    IsRelPrime (Polynomial.C (2 : ℤ)) (Polynomial.X : Polynomial ℤ) := by
  have hp2 : Prime (Polynomial.C (2 : ℤ)) :=
    Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  rw [hp2.irreducible.isRelPrime_iff_not_dvd]
  rintro ⟨q, hq⟩
  have hc1 := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 1) hq
  simp only [Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at hc1
  omega

/-- In $\mathbb{Z}[X]$, the relatively prime elements $2$ and $X$ do not satisfy a Bézout
identity $a \cdot 2 + b \cdot X = 1$. -/
theorem Polynomial.not_isCoprime_C_two_X_int :
    ¬ IsCoprime (Polynomial.C (2 : ℤ)) (Polynomial.X : Polynomial ℤ) := by
  rintro ⟨a, b, hab⟩
  have heval := congr_arg (Polynomial.eval (0 : ℤ)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, add_zero, Polynomial.eval_one] at heval
  omega

/-- In $\mathbb{Z}[X]$, the polynomial $2 X$ is square-free. -/
theorem Polynomial.squarefree_C_two_mul_X_int :
    Squarefree (Polynomial.C (2 : ℤ) * Polynomial.X) := by
  have hp2 : Prime (Polynomial.C (2 : ℤ)) :=
    Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  rw [squarefree_mul_iff]
  exact ⟨Polynomial.isRelPrime_C_two_X_int, hp2.squarefree, Polynomial.prime_X.squarefree⟩

/-- In $\mathbb{Z}[X]$, the polynomial $4 X = 2^2 X$ is not square-free. -/
theorem Polynomial.not_squarefree_C_four_mul_X_int :
    ¬ Squarefree (Polynomial.C (4 : ℤ) * Polynomial.X) := by
  have hp2 : Prime (Polynomial.C (2 : ℤ)) :=
    Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  rw [not_squarefree_iff_exists_sq_mul]
  refine ⟨Polynomial.C (2 : ℤ), Polynomial.X, hp2.not_isUnit, ?_⟩
  rw [← Polynomial.C_pow]
  norm_num

/-- In the non-Bézout pre-Schreier polynomial domain $\mathbb{Z}[X]$, since
$(-4)(-X^2) = (2 X)^2$ with $-4$ and $-X^2$ relatively prime, there exist
$c_1, c_2 \in \mathbb{Z}[X]$ such that $-4$ is associated to $c_1^2$, $-X^2$ is associated to
$c_2^2$, and $2 X = c_1 c_2$. -/
theorem Polynomial.exists_associated_sq_neg_C_four_neg_X_sq_int :
    ∃ c₁ c₂ : Polynomial ℤ,
      Associated (-Polynomial.C (4 : ℤ)) (c₁ ^ 2) ∧
        Associated (-(Polynomial.X : Polynomial ℤ) ^ 2) (c₂ ^ 2) ∧
        Polynomial.C (2 : ℤ) * Polynomial.X = c₁ * c₂ := by
  have hc4 : Polynomial.C (4 : ℤ) = Polynomial.C (2 : ℤ) ^ 2 := by
    rw [← Polynomial.C_pow]
    norm_num
  have hrel : IsRelPrime (-Polynomial.C (4 : ℤ)) (-(Polynomial.X : Polynomial ℤ) ^ 2) := by
    rw [hc4, IsRelPrime.neg_neg_iff]
    exact Polynomial.isRelPrime_C_two_X_int.pow
  have heq : (-Polynomial.C (4 : ℤ)) * (-(Polynomial.X : Polynomial ℤ) ^ 2) =
      (Polynomial.C (2 : ℤ) * Polynomial.X) ^ 2 := by
    rw [hc4]
    ring
  exact hrel.exists_associated_sq_of_mul_eq_sq heq

end ConcreteWitnesses

end
