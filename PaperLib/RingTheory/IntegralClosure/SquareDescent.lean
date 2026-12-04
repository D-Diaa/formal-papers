module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Power Descent, Localization Denominator Clearing, and Radical Non-Powers

This module develops $n$-th power and square descent in integrally closed domains, submonoid
localization denominator clearing across scalar towers of adjoined subalgebras, fraction-ring
tower power and square descent equivalences, non-$n$-th-power criteria for uniformizer-unit
products in proper radical principal ideals, and illustrative examples:

1. **Power and Square Descent in Integrally Closed Domains**:
   In an integrally closed domain $B$, if $b^n = d^n c$ with $n \neq 0$ and $d \neq 0$, then $c$
   is an $n$-th power in $B$ (`IsIntegrallyClosed.exists_pow_eq_of_pow_eq_mul_pow`), and in
   particular $b^2 = d^2 c$ with $d \neq 0$ implies `IsSquare c`
   (`IsIntegrallyClosed.isSquare_of_sq_eq_mul_sq`). Consequently, for any fraction field $F$ of
   $B$, $\iota_{B, F}(c)$ is an $n$-th power (for every $n \in \mathbb{N}$, including $n = 0$) or
   a square in $F$ if and only if $c$ is an $n$-th power or a square in $B$
   (`IsIntegrallyClosed.exists_pow_eq_algebraMap_iff`,
   `IsIntegrallyClosed.isSquare_algebraMap_iff`).
   Over $\mathbb{Z}$, $6^2 = 3^2 \cdot 4$ illustrates square descent
   (`Int.isSquare_four_of_sq_eq_mul_sq`), whereas in the non-integrally-closed quadratic order
   $\mathbb{Z}[2i] \subseteq \mathbb{Z}[i]$ (`GaussianInt.subringTwoI`, characterized by even
   imaginary part via `GaussianInt.mem_subringTwoI_iff`), $(2i)^2 = 2^2 \cdot (-1)$ fails to
   descend to a square (`GaussianInt.not_isSquare_neg_one_subringTwoI`,
   `GaussianInt.exists_sq_eq_mul_sq_not_isSquare_subringTwoI`,
   `GaussianInt.not_isIntegrallyClosed_subringTwoI`).
2. **Localization Denominator Clearing, Tower Power Descent, and Radical Non-Powers**:
   Over a scalar tower $A \to K \to L$ of commutative semirings where $K$ is a localization of $A$
   at a submonoid $M \subseteq A$, every element of $K[S] \subseteq L$ clears denominators into
   $A[S]$ via some $m \in M$ (`Algebra.exists_mem_algebraMap_mul_mem_adjoin_of_isLocalization`),
   specializing over integral domains with fraction ring $K$ to a nonzero denominator $d \in A$
   (`Algebra.exists_ne_zero_algebraMap_mul_mem_adjoin_of_isFractionRing`). When $A$ and $L$ are
   domains, $A$ acts faithfully on $L$, and $A[S]$ is integrally closed, an image of $c \in A$ in
   $K[S]$ is an $n$-th power (for every $n \in \mathbb{N}$) or a square in $K[S]$ if and only if
   its image in $A[S]$ is an $n$-th power or a square in $A[S]$
   (`Algebra.exists_pow_eq_algebraMap_adjoin_of_isFractionRing`,
   `Algebra.exists_pow_eq_algebraMap_adjoin_iff_of_isFractionRing`,
   `Algebra.isSquare_algebraMap_adjoin_of_isSquare_of_isFractionRing`,
   `Algebra.isSquare_algebraMap_adjoin_iff_of_isFractionRing`). Finally, in any integral domain
   $B$, if $\pi \neq 0$ generates a proper radical principal ideal $(\pi) \subsetneq B$ and
   $u \in B^\times$, then $\pi u$ is not an $n$-th power in $B$ for any $n \ge 2$
   (`Ideal.IsRadical.not_exists_pow_eq_mul_of_isUnit`) and in particular is not a square in $B$
   (`Ideal.IsRadical.not_isSquare_mul_of_isUnit`, illustrated over $\mathbb{Z}$ by
   `Int.not_isSquare_two_mul_neg_one`).

## Main declarations

- `IsIntegrallyClosed.exists_pow_eq_of_pow_eq_mul_pow`,
  `IsIntegrallyClosed.isSquare_of_sq_eq_mul_sq`: $n$-th power and square descent from
  $b^n = d^n c$ ($d \neq 0$) in an integrally closed domain.
- `IsIntegrallyClosed.exists_pow_eq_algebraMap_iff`,
  `IsIntegrallyClosed.isSquare_algebraMap_iff`: fraction-field $n$-th power and square reflection
  equivalences for integrally closed domains.
- `Int.isSquare_four_of_sq_eq_mul_sq`, `GaussianInt.subringTwoI`,
  `GaussianInt.subringTwoI_def`, `GaussianInt.mem_subringTwoI_iff`,
  `GaussianInt.not_isSquare_neg_one_subringTwoI`,
  `GaussianInt.exists_sq_eq_mul_sq_not_isSquare_subringTwoI`,
  `GaussianInt.not_isIntegrallyClosed_subringTwoI`: example over $\mathbb{Z}$ and counterexample
  in the quadratic order $\mathbb{Z}[2i] \subseteq \mathbb{Z}[i]$.
- `Algebra.exists_mem_algebraMap_mul_mem_adjoin_of_isLocalization`,
  `Algebra.exists_ne_zero_algebraMap_mul_mem_adjoin_of_isFractionRing`: submonoid localization
  and fraction-ring denominator clearing from $K[S]$ into $A[S]$.
- `Algebra.exists_pow_eq_algebraMap_adjoin_of_isFractionRing`,
  `Algebra.exists_pow_eq_algebraMap_adjoin_iff_of_isFractionRing`,
  `Algebra.isSquare_algebraMap_adjoin_of_isSquare_of_isFractionRing`,
  `Algebra.isSquare_algebraMap_adjoin_iff_of_isFractionRing`: scalar-tower $n$-th power and square
  descent equivalences from $K[S]$ to an integrally closed subalgebra $A[S]$.
- `Ideal.IsRadical.not_exists_pow_eq_mul_of_isUnit`,
  `Ideal.IsRadical.not_isSquare_mul_of_isUnit`, `Int.not_isSquare_two_mul_neg_one`:
  non-$n$-th-power ($n \ge 2$) and non-square criteria for uniformizer-unit products of proper
  radical principal ideals, together with an example over $\mathbb{Z}$.
-/

public section

open Polynomial nonZeroDivisors

/-! ### Power and Square Descent in Integrally Closed Domains -/

namespace IsIntegrallyClosed

section Domain

variable {B : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]

/-- Let $B$ be an integrally closed integral domain and let $n \in \mathbb{N}$ satisfy $n \neq 0$.
If $b, d, c \in B$ with $d \neq 0$ satisfy $b^n = d^n c$, then there exists $b_0 \in B$ such that
$b_0^n = c$. -/
theorem exists_pow_eq_of_pow_eq_mul_pow {n : ℕ} (hn : n ≠ 0) {b d c : B} (hd : d ≠ 0)
    (h : b ^ n = d ^ n * c) : ∃ b₀ : B, b₀ ^ n = c := by
  let d' : B⁰ := ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩
  let w : FractionRing B := IsLocalization.mk' (FractionRing B) b d'
  have hwd : w * algebraMap B (FractionRing B) d = algebraMap B (FractionRing B) b :=
    IsLocalization.mk'_spec (FractionRing B) b d'
  have hd_map : algebraMap B (FractionRing B) d ≠ 0 :=
    (map_ne_zero_iff (algebraMap B (FractionRing B))
      (IsFractionRing.injective B (FractionRing B))).mpr hd
  have hw_pow : w ^ n = algebraMap B (FractionRing B) c := by
    have hmul : (w ^ n - algebraMap B (FractionRing B) c) *
        (algebraMap B (FractionRing B) d) ^ n = 0 := by
      calc
        (w ^ n - algebraMap B (FractionRing B) c) * (algebraMap B (FractionRing B) d) ^ n
            = (w * algebraMap B (FractionRing B) d) ^ n -
                (algebraMap B (FractionRing B) d) ^ n * algebraMap B (FractionRing B) c := by
              rw [sub_mul, ← mul_pow, mul_comm (algebraMap B (FractionRing B) c)]
        _ = algebraMap B (FractionRing B) (b ^ n - d ^ n * c) := by
              rw [hwd, map_sub, map_pow, map_mul, map_pow]
        _ = 0 := by rw [h, sub_self, map_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero n hd_map))
  have hw_int : IsIntegral B w := by
    refine ⟨X ^ n - C c, monic_X_pow_sub_C c hn, ?_⟩
    simp [hw_pow]
  obtain ⟨b₀, hb₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hw_int
  refine ⟨b₀, IsFractionRing.injective B (FractionRing B) ?_⟩
  rw [map_pow, hb₀, hw_pow]

/-- Let $B$ be an integrally closed integral domain. If $b, d, c \in B$ with $d \neq 0$ satisfy
$b^2 = d^2 c$, then $c$ is a square in $B$. -/
theorem isSquare_of_sq_eq_mul_sq {b d c : B} (hd : d ≠ 0) (h : b ^ 2 = d ^ 2 * c) :
    IsSquare c := by
  obtain ⟨b₀, hb₀⟩ := exists_pow_eq_of_pow_eq_mul_pow two_ne_zero hd h
  exact ⟨b₀, by rw [← sq, hb₀]⟩

end Domain

section FractionField

variable (B F : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Field F] [Algebra B F] [IsFractionRing B F]

/-- Let $B$ be an integrally closed integral domain with fraction field $F$. For every
$n \in \mathbb{N}$ and $c \in B$, the image of $c$ in $F$ is an $n$-th power in $F$ if and only if
$c$ is an $n$-th power in $B$. -/
theorem exists_pow_eq_algebraMap_iff (n : ℕ) (c : B) :
    (∃ x : F, x ^ n = algebraMap B F c) ↔ ∃ b : B, b ^ n = c := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨algebraMap B F b, by rw [← map_pow, hb]⟩⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, ?_⟩
    apply IsFractionRing.injective B F
    rw [pow_zero, map_one]
    exact (pow_zero x).symm.trans hx
  · obtain ⟨⟨b, d⟩, hxd⟩ := IsLocalization.surj B⁰ x
    have hd : (d : B) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hpow : b ^ n = (d : B) ^ n * c := by
      apply IsFractionRing.injective B F
      calc
        algebraMap B F (b ^ n) = (algebraMap B F b) ^ n := map_pow _ b n
        _ = (x * algebraMap B F d) ^ n := by rw [← hxd]
        _ = (algebraMap B F d) ^ n * x ^ n := by rw [mul_comm, mul_pow]
        _ = algebraMap B F ((d : B) ^ n * c) := by rw [hx, map_mul, map_pow]
    exact exists_pow_eq_of_pow_eq_mul_pow hn hd hpow

/-- Let $B$ be an integrally closed integral domain with fraction field $F$. For every $c \in B$,
the image of $c$ in $F$ is a square in $F$ if and only if $c$ is a square in $B$. -/
@[simp]
theorem isSquare_algebraMap_iff (c : B) :
    IsSquare (algebraMap B F c) ↔ IsSquare c := by
  simp_rw [isSquare_iff_exists_sq, eq_comm (a := algebraMap B F c), eq_comm (a := c)]
  exact exists_pow_eq_algebraMap_iff B F 2 c

end FractionField

end IsIntegrallyClosed

/-! ### Example over `ℤ` and Counterexample in `ℤ[2i] ⊆ ℤ[i]` -/

namespace Int

/-- Example illustrating `IsIntegrallyClosed.isSquare_of_sq_eq_mul_sq` over the integrally closed
domain $\mathbb{Z}$: $6^2 = 3^2 \cdot 4$ with $3 \neq 0$, and $4$ is a square in $\mathbb{Z}$. -/
theorem isSquare_four_of_sq_eq_mul_sq : (6 : ℤ) ^ 2 = (3 : ℤ) ^ 2 * 4 ∧ IsSquare (4 : ℤ) :=
  ⟨by norm_num, IsIntegrallyClosed.isSquare_of_sq_eq_mul_sq (b := 6) (d := 3)
    (by norm_num) (by norm_num)⟩

end Int

namespace GaussianInt

/-- The quadratic order $\mathbb{Z}[2i]$ inside the Gaussian integers $\mathbb{Z}[i]$, defined as
the $\mathbb{Z}$-subalgebra generated by $2i = \langle 0, 2 \rangle$. -/
@[expose] def subringTwoI : Subalgebra ℤ GaussianInt :=
  Algebra.adjoin ℤ ({⟨0, 2⟩} : Set GaussianInt)

/-- Definitional unfolding of `GaussianInt.subringTwoI` as the $\mathbb{Z}$-subalgebra of
`GaussianInt` generated by $\langle 0, 2 \rangle$. -/
theorem subringTwoI_def :
    subringTwoI = Algebra.adjoin ℤ ({⟨0, 2⟩} : Set GaussianInt) :=
  rfl

/-- A Gaussian integer $z \in \mathbb{Z}[i]$ belongs to the subring $\mathbb{Z}[2i]$ if and only if
its imaginary part $z.\mathrm{im}$ is even. -/
@[simp, grind =]
lemma mem_subringTwoI_iff (z : GaussianInt) : z ∈ subringTwoI ↔ Even z.im := by
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨1, rfl⟩
    | algebraMap n =>
      rw [Algebra.algebraMap_eq_smul_one, zsmul_one, Zsqrtd.im_intCast]
      exact Even.zero
    | add x y _ _ ihx ihy =>
      rw [Zsqrtd.im_add]
      exact ihx.add ihy
    | mul x y _ _ ihx ihy =>
      rw [Zsqrtd.im_mul]
      exact (ihy.mul_left x.re).add (ihx.mul_right y.re)
  · have hz_eq : z = algebraMap ℤ GaussianInt z.re +
        algebraMap ℤ GaussianInt k * (⟨0, 2⟩ : GaussianInt) := by
      ext
      · simp
      · simp [hk]
        ring
    rw [hz_eq]
    exact add_mem (Subalgebra.algebraMap_mem _ z.re)
      (mul_mem (Subalgebra.algebraMap_mem _ k) (Algebra.subset_adjoin (Set.mem_singleton _)))

/-- The element $-1$ is not a square in the quadratic order
$\mathbb{Z}[2i] \subseteq \mathbb{Z}[i]$, because the square roots $\pm i \in \mathbb{Z}[i]$ have
odd imaginary part. -/
theorem not_isSquare_neg_one_subringTwoI : ¬ IsSquare (-1 : subringTwoI) := by
  rintro ⟨u, hu⟩
  have hu_val : (-1 : GaussianInt) = u.1 * u.1 := congrArg Subtype.val hu
  have hre : (-1 : ℤ) = u.1.re * u.1.re - u.1.im * u.1.im := by
    have hre_eq := congrArg Zsqrtd.re hu_val
    simpa [sub_eq_add_neg] using hre_eq
  have him : 2 * u.1.re * u.1.im = 0 := by
    have him_eq := congrArg Zsqrtd.im hu_val
    simp only [Zsqrtd.im_neg, Zsqrtd.im_one, neg_zero, Zsqrtd.im_mul] at him_eq
    linarith
  obtain ⟨k, hk⟩ := (mem_subringTwoI_iff u.1).mp u.2
  rcases mul_eq_zero.mp him with h2re | him0
  · have hre0 : u.1.re = 0 := by omega
    rw [hre0, hk] at hre
    have h4 : 4 * (k * k) = 1 := by linarith [show (k + k) * (k + k) = 4 * (k * k) by ring]
    omega
  · rw [him0] at hre
    nlinarith [sq_nonneg u.1.re]

/-- Counterexample showing that integral closure is necessary in
`IsIntegrallyClosed.isSquare_of_sq_eq_mul_sq`: in the domain $\mathbb{Z}[2i]$, the elements
$b = 2i$, $d = 2 \neq 0$, and $c = -1$ satisfy $b^2 = d^2 c$, yet $c = -1$ is not a square in
$\mathbb{Z}[2i]$. -/
theorem exists_sq_eq_mul_sq_not_isSquare_subringTwoI :
    ∃ b d c : subringTwoI, d ≠ 0 ∧ b ^ 2 = d ^ 2 * c ∧ ¬ IsSquare c := by
  let b : subringTwoI := ⟨⟨0, 2⟩, (mem_subringTwoI_iff _).mpr ⟨1, rfl⟩⟩
  let d : subringTwoI := 2
  let c : subringTwoI := -1
  refine ⟨b, d, c, ?_, ?_, not_isSquare_neg_one_subringTwoI⟩
  · intro hd0
    have hval : (2 : GaussianInt) = 0 := by
      simpa [d] using congrArg Subtype.val hd0
    have hre := congrArg Zsqrtd.re hval
    simp at hre
  · apply Subtype.ext
    change (⟨0, 2⟩ : GaussianInt) ^ 2 = (2 : GaussianInt) ^ 2 * (-1 : GaussianInt)
    ext <;> simp [sq]

/-- The quadratic order $\mathbb{Z}[2i] \subseteq \mathbb{Z}[i]$ is not integrally closed. -/
theorem not_isIntegrallyClosed_subringTwoI : ¬ IsIntegrallyClosed subringTwoI := by
  intro hIC
  obtain ⟨b, d, c, hd, hsq, hnot⟩ := exists_sq_eq_mul_sq_not_isSquare_subringTwoI
  exact hnot (IsIntegrallyClosed.isSquare_of_sq_eq_mul_sq hd hsq)

end GaussianInt

/-! ### Localization Denominator Clearing and Tower Power Descent -/

namespace Algebra

section CommSemiring

variable {A K L : Type*} [CommSemiring A] [CommSemiring K] [CommSemiring L]
  [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- Let $A \to K \to L$ be a scalar tower of commutative semirings where $K$ is a localization of
$A$ at a submonoid $M \subseteq A$, and let $S \subseteq L$ be any subset. For every
$z \in K[S] \subseteq L$ (`Algebra.adjoin`), there exists $m \in M$ such that
$\mathrm{algebraMap}\,A\,L(m) \cdot z \in A[S]$. -/
theorem exists_mem_algebraMap_mul_mem_adjoin_of_isLocalization (M : Submonoid A)
    [IsLocalization M K] {S : Set L} {z : L} (hz : z ∈ Algebra.adjoin K S) :
    ∃ m ∈ M, algebraMap A L m * z ∈ Algebra.adjoin A S := by
  induction hz using Algebra.adjoin_induction with
  | mem β hβ =>
    refine ⟨1, M.one_mem, ?_⟩
    rw [map_one, one_mul]
    exact Algebra.subset_adjoin hβ
  | algebraMap q =>
    obtain ⟨⟨a, m⟩, hq⟩ := IsLocalization.surj M q
    refine ⟨m, m.2, ?_⟩
    have hmul : algebraMap A L m * algebraMap K L q = algebraMap A L a := by
      rw [IsScalarTower.algebraMap_apply A K L m, ← map_mul, mul_comm, hq,
        ← IsScalarTower.algebraMap_apply A K L a]
    rw [hmul]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin A S) a
  | add x y _ _ ihx ihy =>
    obtain ⟨m₁, hm₁, hx₁⟩ := ihx
    obtain ⟨m₂, hm₂, hy₂⟩ := ihy
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, ?_⟩
    have heq : algebraMap A L (m₁ * m₂) * (x + y) =
        algebraMap A L m₂ * (algebraMap A L m₁ * x) +
          algebraMap A L m₁ * (algebraMap A L m₂ * y) := by
      rw [map_mul]
      ring
    rw [heq]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ m₂) hx₁)
      (mul_mem (Subalgebra.algebraMap_mem _ m₁) hy₂)
  | mul x y _ _ ihx ihy =>
    obtain ⟨m₁, hm₁, hx₁⟩ := ihx
    obtain ⟨m₂, hm₂, hy₂⟩ := ihy
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, ?_⟩
    have heq : algebraMap A L (m₁ * m₂) * (x * y) =
        (algebraMap A L m₁ * x) * (algebraMap A L m₂ * y) := by
      rw [map_mul]
      ring
    rw [heq]
    exact mul_mem hx₁ hy₂

end CommSemiring

section FractionRing

variable {A K L : Type*} [CommRing A] [IsDomain A] [CommRing K] [CommRing L]
  [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsFractionRing A K]

/-- Let $A \to K \to L$ be a scalar tower of commutative rings where $A$ is an integral domain and
$K$ is a fraction ring of $A$, and let $S \subseteq L$ be any subset. For every
$z \in K[S] \subseteq L$ (`Algebra.adjoin`), there exists $d \in A$ with $d \neq 0$ such that
$\mathrm{algebraMap}\,A\,L(d) \cdot z \in A[S]$. -/
theorem exists_ne_zero_algebraMap_mul_mem_adjoin_of_isFractionRing {S : Set L} {z : L}
    (hz : z ∈ Algebra.adjoin K S) :
    ∃ d : A, d ≠ 0 ∧ algebraMap A L d * z ∈ Algebra.adjoin A S := by
  obtain ⟨d, hd, hdz⟩ := exists_mem_algebraMap_mul_mem_adjoin_of_isLocalization A⁰ hz
  exact ⟨d, nonZeroDivisors.ne_zero hd, hdz⟩

end FractionRing

section TowerDescent

variable {A K L : Type*} [CommRing A] [IsDomain A] [CommRing K] [CommRing L] [IsDomain L]
  [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsFractionRing A K]
  [FaithfulSMul A L] {S : Set L} [IsIntegrallyClosed (Algebra.adjoin A S)]

/-- Let $A \to K \to L$ be a scalar tower of commutative rings where $A$ and $L$ are integral
domains, $K$ is a fraction ring of $A$, and $A$ acts faithfully on $L$. For any subset
$S \subseteq L$ such that $A[S]$ (`Algebra.adjoin`) is integrally closed, any $n \in \mathbb{N}$,
and any $c \in A$, if the image of $c$ in $K[S]$ is an $n$-th power in $K[S]$, then the image of
$c$ in $A[S]$ is an $n$-th power in $A[S]$. -/
theorem exists_pow_eq_algebraMap_adjoin_of_isFractionRing (n : ℕ) {c : A}
    (hpow : ∃ z : Algebra.adjoin K S, z ^ n = algebraMap A (Algebra.adjoin K S) c) :
    ∃ b : Algebra.adjoin A S, b ^ n = algebraMap A (Algebra.adjoin A S) c := by
  obtain ⟨z, hz⟩ := hpow
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, ?_⟩
    apply Subtype.ext
    have hzL : (1 : L) = algebraMap A L c := by
      simpa using congrArg Subtype.val hz
    simpa using hzL
  · obtain ⟨d, hd, hdz⟩ :=
      exists_ne_zero_algebraMap_mul_mem_adjoin_of_isFractionRing (A := A) (K := K) z.2
    let b : Algebra.adjoin A S := ⟨algebraMap A L d * z.1, hdz⟩
    let dB : Algebra.adjoin A S := algebraMap A (Algebra.adjoin A S) d
    have hdB : dB ≠ 0 := by
      intro h0
      have h0L : algebraMap A L d = 0 := congrArg Subtype.val h0
      exact hd ((FaithfulSMul.algebraMap_injective A L).eq_iff.mp (h0L.trans (map_zero _).symm))
    have hzL : z.1 ^ n = algebraMap A L c := congrArg Subtype.val hz
    have hb_pow : b ^ n = dB ^ n * algebraMap A (Algebra.adjoin A S) c := by
      apply Subtype.ext
      push_cast [b, dB]
      rw [mul_pow, hzL]
    exact IsIntegrallyClosed.exists_pow_eq_of_pow_eq_mul_pow hn hdB hb_pow

/-- Let $A \to K \to L$ be a scalar tower of commutative rings where $A$ and $L$ are integral
domains, $K$ is a fraction ring of $A$, and $A$ acts faithfully on $L$. For any subset
$S \subseteq L$ such that $A[S]$ (`Algebra.adjoin`) is integrally closed, any $n \in \mathbb{N}$,
and any $c \in A$, the image of $c$ in $K[S]$ is an $n$-th power in $K[S]$ if and only if the
image of $c$ in $A[S]$ is an $n$-th power in $A[S]$. -/
theorem exists_pow_eq_algebraMap_adjoin_iff_of_isFractionRing (n : ℕ) {c : A} :
    (∃ z : Algebra.adjoin K S, z ^ n = algebraMap A (Algebra.adjoin K S) c) ↔
      ∃ b : Algebra.adjoin A S, b ^ n = algebraMap A (Algebra.adjoin A S) c := by
  refine ⟨exists_pow_eq_algebraMap_adjoin_of_isFractionRing n, fun ⟨b, hb⟩ ↦ ?_⟩
  have hsub : (Algebra.adjoin A S : Set L) ⊆ Algebra.adjoin K S := by
    change (Algebra.adjoin A S).toSubsemiring ≤ (Algebra.adjoin K S).toSubsemiring
    rw [Algebra.adjoin_toSubsemiring, Algebra.adjoin_toSubsemiring]
    refine Subsemiring.closure_mono (Set.union_subset ?_ Set.subset_union_right)
    rintro _ ⟨a, rfl⟩
    exact Set.mem_union_left _ ⟨algebraMap A K a, (IsScalarTower.algebraMap_apply A K L a).symm⟩
  refine ⟨⟨b.1, hsub b.2⟩, ?_⟩
  apply Subtype.ext
  simpa using congrArg Subtype.val hb

/-- Let $A \to K \to L$ be a scalar tower of commutative rings where $A$ and $L$ are integral
domains, $K$ is a fraction ring of $A$, and $A$ acts faithfully on $L$. For any subset
$S \subseteq L$ such that $A[S]$ (`Algebra.adjoin`) is integrally closed and any $c \in A$, if the
image of $c$ in $K[S]$ is a square in $K[S]$, then the image of $c$ in $A[S]$ is a square in
$A[S]$. -/
theorem isSquare_algebraMap_adjoin_of_isSquare_of_isFractionRing {c : A}
    (hsq : IsSquare (algebraMap A (Algebra.adjoin K S) c)) :
    IsSquare (algebraMap A (Algebra.adjoin A S) c) := by
  rw [isSquare_iff_exists_sq] at hsq ⊢
  rcases hsq with ⟨z, hz⟩
  obtain ⟨b, hb⟩ := exists_pow_eq_algebraMap_adjoin_of_isFractionRing (A := A) (K := K) 2
    ⟨z, hz.symm⟩
  exact ⟨b, hb.symm⟩

/-- Let $A \to K \to L$ be a scalar tower of commutative rings where $A$ and $L$ are integral
domains, $K$ is a fraction ring of $A$, and $A$ acts faithfully on $L$. For any subset
$S \subseteq L$ such that $A[S]$ (`Algebra.adjoin`) is integrally closed and any $c \in A$, the
image of $c$ in $K[S]$ is a square in $K[S]$ if and only if the image of $c$ in $A[S]$ is a square
in $A[S]$. -/
theorem isSquare_algebraMap_adjoin_iff_of_isFractionRing {c : A} :
    IsSquare (algebraMap A (Algebra.adjoin K S) c) ↔
      IsSquare (algebraMap A (Algebra.adjoin A S) c) := by
  simp_rw [isSquare_iff_exists_sq,
    eq_comm (a := algebraMap A (Algebra.adjoin K S) c),
    eq_comm (a := algebraMap A (Algebra.adjoin A S) c)]
  exact exists_pow_eq_algebraMap_adjoin_iff_of_isFractionRing (A := A) (K := K) 2

end TowerDescent

end Algebra

/-! ### Radical Principal Ideal Non-Powers and Non-Squares -/

namespace Ideal.IsRadical

section Domain

variable {B : Type*} [CommRing B] [IsDomain B]

/-- Let $B$ be an integral domain and let $\pi, u \in B$ be elements such that $\pi \neq 0$, the
principal ideal $(\pi)$ (`Ideal.span`) is radical and proper ($(\pi) \neq \top$), and $u$ is a unit
in $B$. Then for every natural number $n \ge 2$, the product $\pi u$ is not an $n$-th power in
$B$. -/
theorem not_exists_pow_eq_mul_of_isUnit {π u : B} (hπ0 : π ≠ 0)
    (hrad : (Ideal.span {π}).IsRadical) (htop : Ideal.span {π} ≠ ⊤) (hu : IsUnit u)
    {n : ℕ} (hn : 2 ≤ n) : ¬ ∃ b : B, b ^ n = π * u := by
  rintro ⟨b, hb⟩
  have hbn_mem : b ^ n ∈ Ideal.span {π} := by
    rw [hb]
    exact Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
  have hb_mem : b ∈ Ideal.span {π} := hrad ⟨n, hbn_mem⟩
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hb_mem
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hu_eq : u = π * (π ^ k * w ^ (k + 2)) := by
    apply mul_left_cancel₀ hπ0
    calc
      π * u = (π * w) ^ (k + 2) := hb.symm
      _ = π ^ (k + 2) * w ^ (k + 2) := mul_pow π w (k + 2)
      _ = π * (π * (π ^ k * w ^ (k + 2))) := by ring
  have hu_mem : u ∈ Ideal.span {π} :=
    Ideal.mem_span_singleton.mpr ⟨π ^ k * w ^ (k + 2), hu_eq⟩
  exact htop (Ideal.eq_top_of_isUnit_mem (Ideal.span {π}) hu_mem hu)

/-- Let $B$ be an integral domain and let $\pi, u \in B$ be elements such that $\pi \neq 0$, the
principal ideal $(\pi)$ (`Ideal.span`) is radical and proper ($(\pi) \neq \top$), and $u$ is a unit
in $B$. Then $\pi u$ is not a square in $B$. -/
theorem not_isSquare_mul_of_isUnit {π u : B} (hπ0 : π ≠ 0)
    (hrad : (Ideal.span {π}).IsRadical) (htop : Ideal.span {π} ≠ ⊤) (hu : IsUnit u) :
    ¬ IsSquare (π * u) := by
  rintro ⟨b, hb⟩
  exact not_exists_pow_eq_mul_of_isUnit hπ0 hrad htop hu (le_refl 2) ⟨b, by rw [sq, ← hb]⟩

end Domain

end Ideal.IsRadical

namespace Int

/-- Example illustrating `Ideal.IsRadical.not_isSquare_mul_of_isUnit` over $\mathbb{Z}$: for the
proper prime (hence radical) principal ideal $(2) \subsetneq \mathbb{Z}$ and the unit
$u = -1 \in \mathbb{Z}^\times$, the product $2 \cdot (-1)$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_two_mul_neg_one : ¬ IsSquare ((2 : ℤ) * (-1 : ℤ)) := by
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  exact Ideal.IsRadical.not_isSquare_mul_of_isUnit (by norm_num) hprime.isRadical hprime.ne_top
    isUnit_one.neg

end Int
