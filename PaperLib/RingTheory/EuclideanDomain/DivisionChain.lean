module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.NumberTheory.NumberField.DedekindHasse
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Division Chains, Quasi-Euclidean Rings, and Continued-Fraction Remainder Identities

This module develops the general commutative-algebraic theory of finite multi-stage division
chains, $k$-stage Euclidean functions, quasi-Euclidean rings, and their exact correspondence with
Euler continuants of finite simple continued fractions:

1. **Multi-stage division chains**: `EuclideanDomain.divChainPair`,
   `EuclideanDomain.divChainPenult`, and `EuclideanDomain.divChainRem` execute a finite sequence of
   Euclidean division equations starting from $(a, b) \in R \times R$ along a quotient list
   $q = [q_1, \dots, q_k]$. We prove concatenation associativity (`divChainPair_append`), left and
   right scaling equivariance, invariance of the two-generator ideal `Ideal.span {a, b}`
   (`span_divChainPair`), and principality of `Ideal.span {a, b}` whenever a division chain
   terminates (`divChainRem = 0`).
2. **Quasi-Euclidean rings and $k$-stage Euclidean functions**: `EuclideanDomain.IsQuasiEuclidean`
   (every pair of nonzero elements admits a terminating division chain),
   `EuclideanDomain.IsQuasiEuclideanFunction` (pairwise ranking functions $\Phi : R \times R \to
   \mathbb{N}$), `EuclideanDomain.IsOmegaStageEuclideanFunction`, and
   `EuclideanDomain.IsKStageEuclideanFunction`. We prove the four-way characterization of
   quasi-Euclidean rings (`tfae_isQuasiEuclidean`), monotonicity across stage bounds, promotion of
   every $k$-stage Euclidean ring to a quasi-Euclidean ring, and Bezout principality of all
   two-generator (hence finitely generated) ideals in quasi-Euclidean rings.
3. **Exact continuant-remainder identity and rational approximation criterion**: for every nonempty
   quotient list $q_1 :: tl$ in a commutative ring $R$,
   `mul_continuant_sub_mul_continuant_cons_eq_divChainRem` establishes
   $a \cdot K(tl) - b \cdot K(q_1 :: tl) = (-1)^{|tl|} r_k$, yielding the fraction-field identity
   $\frac{a}{b} - \frac{K(q_1 :: tl)}{K(tl)} = (-1)^{k - 1} \frac{r_k}{b \cdot K(tl)}$,
   denominator divisibility for reduced continued-fraction representations, and automatic
   non-vanishing of the continuant denominator $K(tl)$ whenever a multiplicative Dedekind-Hasse-type
   norm strictly decreases at step $k$.

## Main declarations

- `EuclideanDomain.divChainPair`, `EuclideanDomain.divChainPenult`, `EuclideanDomain.divChainRem`:
  terminal pair $(r_{k-1}, r_k)$, penultimate term $r_{k-1}$, and remainder $r_k$ of a finite
  division chain from $(a, b)$ along a quotient list.
- `EuclideanDomain.divChainPair_append`, `EuclideanDomain.span_divChainPair`,
  `EuclideanDomain.span_pair_eq_span_divChainPenult_of_divChainRem_eq_zero`: concatenation,
  ideal invariance, and terminating-chain principality.
- `EuclideanDomain.IsQuasiEuclidean`, `EuclideanDomain.IsQuasiEuclideanFunction`,
  `EuclideanDomain.IsOmegaStageEuclideanFunction`, `EuclideanDomain.IsKStageEuclideanFunction`:
  quasi-Euclidean and $k$-stage Euclidean predicates on commutative rings.
- `EuclideanDomain.tfae_isQuasiEuclidean`,
  `EuclideanDomain.IsKStageEuclideanFunction.isQuasiEuclidean`,
  `EuclideanDomain.IsQuasiEuclidean.fg_ideal_isPrincipal`: four-way equivalence for quasi-Euclidean
  rings, $k$-stage implication, and principality of finitely generated ideals.
- `EuclideanDomain.mul_continuant_sub_mul_continuant_cons_eq_divChainRem`,
  `EuclideanDomain.div_sub_continuant_div_eq`: exact ring and fraction-field identities linking
  division-chain remainders to Euler continuants.
- `EuclideanDomain.dvd_of_mul_continuant_eq_mul_continuant_cons`,
  `EuclideanDomain.continuant_ne_zero_of_mul_norm_lt`: denominator divisibility and automatic
  non-vanishing of continuant denominators on norm-decreasing steps.
- `EuclideanDomain.isQuasiEuclidean_int`,
  `EuclideanDomain.not_exists_terminating_divChain_le_two_two_five`:
  concrete integer witnesses.
-/

@[expose] public section

namespace EuclideanDomain

/-! ### Finite Division Chains over Commutative Rings -/

section DivisionChain

variable {R : Type*} [CommRing R]

/-- Terminal pair $(r_{k-1}, r_k)$ obtained by executing the sequence of division equations
$r_{i-2} = q_i r_{i-1} + r_i$ starting from $(r_{-1}, r_0) = (a, b)$ along the quotient list
`qs = [q₁, …, qₖ]`. -/
def divChainPair (a b : R) : List R → R × R
  | [] => (a, b)
  | q :: qs => divChainPair b (a - q * b) qs

/-- Structural unfolding equation for `EuclideanDomain.divChainPair`. -/
lemma divChainPair_def (a b : R) (qs : List R) :
    divChainPair a b qs =
      match qs with
      | [] => (a, b)
      | q :: tl => divChainPair b (a - q * b) tl := by
  cases qs <;> rfl

/-- On the empty quotient list, `divChainPair a b [] = (a, b)`. -/
@[simp, grind =]
theorem divChainPair_nil (a b : R) : divChainPair a b [] = (a, b) :=
  rfl

/-- Single-step unfolding `divChainPair a b (q :: qs) = divChainPair b (a - q * b) qs`. -/
@[simp, grind =]
theorem divChainPair_cons (a b q : R) (qs : List R) :
    divChainPair a b (q :: qs) = divChainPair b (a - q * b) qs :=
  rfl

/-- Penultimate element $r_{k-1}$ of the division chain starting from $(a, b)$ along `qs`
(equal to $a$ when `qs = []`). -/
def divChainPenult (a b : R) (qs : List R) : R :=
  (divChainPair a b qs).1

/-- Definitional formula for `EuclideanDomain.divChainPenult`. -/
lemma divChainPenult_def (a b : R) (qs : List R) :
    divChainPenult a b qs = (divChainPair a b qs).1 :=
  rfl

/-- Terminal remainder $r_k$ of the division chain starting from $(a, b)$ along `qs`
(equal to $b$ when `qs = []`). -/
def divChainRem (a b : R) (qs : List R) : R :=
  (divChainPair a b qs).2

/-- Definitional formula for `EuclideanDomain.divChainRem`. -/
lemma divChainRem_def (a b : R) (qs : List R) :
    divChainRem a b qs = (divChainPair a b qs).2 :=
  rfl

/-- On the empty quotient list, `divChainPenult a b [] = a`. -/
@[simp, grind =]
theorem divChainPenult_nil (a b : R) : divChainPenult a b [] = a :=
  rfl

/-- On the empty quotient list, `divChainRem a b [] = b`. -/
@[simp, grind =]
theorem divChainRem_nil (a b : R) : divChainRem a b [] = b :=
  rfl

/-- Single-step unfolding of `divChainPenult`. -/
@[simp, grind =]
theorem divChainPenult_cons (a b q : R) (qs : List R) :
    divChainPenult a b (q :: qs) = divChainPenult b (a - q * b) qs :=
  rfl

/-- Single-step unfolding of `divChainRem`. -/
@[simp, grind =]
theorem divChainRem_cons (a b q : R) (qs : List R) :
    divChainRem a b (q :: qs) = divChainRem b (a - q * b) qs :=
  rfl

/-- One-step remainder formula `divChainRem a b [q] = a - q * b`. -/
theorem divChainRem_singleton (a b q : R) : divChainRem a b [q] = a - q * b :=
  rfl

/-- One-step penultimate formula `divChainPenult a b [q] = b`. -/
theorem divChainPenult_singleton (a b q : R) : divChainPenult a b [q] = b :=
  rfl

/-- Concatenation law for `divChainPair`: running `qs₁ ++ qs₂` from `(a, b)` equals running `qs₂`
from `(divChainPenult a b qs₁, divChainRem a b qs₁)`. -/
@[simp]
theorem divChainPair_append (a b : R) (qs₁ qs₂ : List R) :
    divChainPair a b (qs₁ ++ qs₂) =
      divChainPair (divChainPenult a b qs₁) (divChainRem a b qs₁) qs₂ := by
  induction qs₁ generalizing a b with
  | nil => rfl
  | cons q tl ih => exact ih b (a - q * b)

/-- Concatenation law for `divChainPenult`. -/
theorem divChainPenult_append (a b : R) (qs₁ qs₂ : List R) :
    divChainPenult a b (qs₁ ++ qs₂) =
      divChainPenult (divChainPenult a b qs₁) (divChainRem a b qs₁) qs₂ :=
  congrArg Prod.fst (divChainPair_append a b qs₁ qs₂)

/-- Concatenation law for `divChainRem`. -/
theorem divChainRem_append (a b : R) (qs₁ qs₂ : List R) :
    divChainRem a b (qs₁ ++ qs₂) =
      divChainRem (divChainPenult a b qs₁) (divChainRem a b qs₁) qs₂ :=
  congrArg Prod.snd (divChainPair_append a b qs₁ qs₂)

/-- Left multiplication of `(a, b)` by `d ∈ R` scales both components of `divChainPair` by `d`. -/
theorem divChainPair_mul_left (d a b : R) (qs : List R) :
    divChainPair (d * a) (d * b) qs = (d * divChainPenult a b qs, d * divChainRem a b qs) := by
  induction qs generalizing a b with
  | nil => rfl
  | cons q tl ih =>
    have hsub : d * a - q * (d * b) = d * (a - q * b) := by ring
    simp only [divChainPair_cons, hsub, ih, divChainPenult_cons, divChainRem_cons]

/-- Left scaling equivariance of `divChainPenult`. -/
theorem divChainPenult_mul_left (d a b : R) (qs : List R) :
    divChainPenult (d * a) (d * b) qs = d * divChainPenult a b qs :=
  congrArg Prod.fst (divChainPair_mul_left d a b qs)

/-- Left scaling equivariance of `divChainRem`. -/
theorem divChainRem_mul_left (d a b : R) (qs : List R) :
    divChainRem (d * a) (d * b) qs = d * divChainRem a b qs :=
  congrArg Prod.snd (divChainPair_mul_left d a b qs)

/-- Right scaling equivariance of `divChainRem`. -/
theorem divChainRem_mul_right (a b d : R) (qs : List R) :
    divChainRem (a * d) (b * d) qs = divChainRem a b qs * d := by
  rw [mul_comm a d, mul_comm b d, divChainRem_mul_left, mul_comm]

/-- Functoriality of `divChainPair` under ring homomorphisms. -/
theorem map_divChainPair {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (a b : R) (qs : List R) :
    divChainPair (φ a) (φ b) (qs.map φ) =
      (φ (divChainPenult a b qs), φ (divChainRem a b qs)) := by
  induction qs generalizing a b with
  | nil => rfl
  | cons q tl ih =>
    have hsub : φ a - φ q * φ b = φ (a - q * b) := by rw [map_sub, map_mul]
    simp only [List.map_cons, divChainPair_cons, hsub, ih, divChainPenult_cons, divChainRem_cons]

/-- Functoriality of `divChainRem` under ring homomorphisms. -/
theorem map_divChainRem {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (a b : R) (qs : List R) :
    divChainRem (φ a) (φ b) (qs.map φ) = φ (divChainRem a b qs) :=
  congrArg Prod.snd (map_divChainPair φ a b qs)

/-- **Ideal invariance along division chains**: the ideal generated by
`divChainPenult a b qs` and `divChainRem a b qs` equals `Ideal.span {a, b}`. -/
theorem span_divChainPair (a b : R) (qs : List R) :
    Ideal.span ({divChainPenult a b qs, divChainRem a b qs} : Set R) =
      Ideal.span ({a, b} : Set R) := by
  induction qs generalizing a b with
  | nil => rfl
  | cons q tl ih =>
    rw [divChainPenult_cons, divChainRem_cons, ih]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ q (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · have hz : z = q * b + (z - q * b) := by ring
        rw [hz]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ q (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)

/-- Coprimality invariance along division chains: `divChainPenult a b qs` and `divChainRem a b qs`
are coprime if and only if `a` and `b` are coprime. -/
theorem isCoprime_divChainPair_iff (a b : R) (qs : List R) :
    IsCoprime (divChainPenult a b qs) (divChainRem a b qs) ↔ IsCoprime a b := by
  have h1 : ∀ x y : R, IsCoprime x y ↔ (1 : R) ∈ Ideal.span ({x, y} : Set R) :=
    fun x y ↦ Ideal.mem_span_pair.symm
  rw [h1, h1, span_divChainPair]

/-- Every division-chain remainder `divChainRem a b qs` belongs to `Ideal.span {a, b}`. -/
theorem divChainRem_mem_span_pair (a b : R) (qs : List R) :
    divChainRem a b qs ∈ Ideal.span ({a, b} : Set R) := by
  rw [← span_divChainPair a b qs]
  exact Ideal.subset_span (by simp)

/-- Every division-chain penultimate element `divChainPenult a b qs` belongs to
`Ideal.span {a, b}`. -/
theorem divChainPenult_mem_span_pair (a b : R) (qs : List R) :
    divChainPenult a b qs ∈ Ideal.span ({a, b} : Set R) := by
  rw [← span_divChainPair a b qs]
  exact Ideal.subset_span (by simp)

/-- When a division chain starting from `(a, b)` terminates (`divChainRem a b qs = 0`), the
two-generator ideal `Ideal.span {a, b}` equals the principal ideal generated by
`divChainPenult a b qs`. -/
theorem span_pair_eq_span_divChainPenult_of_divChainRem_eq_zero {a b : R} {qs : List R}
    (h0 : divChainRem a b qs = 0) :
    Ideal.span ({a, b} : Set R) = Ideal.span ({divChainPenult a b qs} : Set R) := by
  rw [← span_divChainPair a b qs, h0, Ideal.span_pair_zero]

end DivisionChain

/-! ### $k$-Stage Euclidean Functions and Quasi-Euclidean Rings -/

section QuasiEuclidean

variable {R : Type*} [CommRing R]

/-- A function $f : R \to \mathbb{N}$ is a **$k$-stage Euclidean function** ($k \ge 1$) on a
commutative ring $R$ if $f(a) = 0 \iff a = 0$ for all $a \in R$ and, for all nonzero $a, b \in R$,
there exists a division chain starting from $(a, b)$ of length $l$ with $1 \le l \le k$ whose
remainder $r_l$ satisfies $f(r_l) < f(b)$. -/
def IsKStageEuclideanFunction (k : ℕ) (f : R → ℕ) : Prop :=
  (∀ a : R, f a = 0 ↔ a = 0) ∧
    ∀ a b : R, a ≠ 0 → b ≠ 0 →
      ∃ qs : List R, 1 ≤ qs.length ∧ qs.length ≤ k ∧ f (divChainRem a b qs) < f b

/-- Definitional equality for `EuclideanDomain.IsKStageEuclideanFunction`. -/
lemma isKStageEuclideanFunction_def (k : ℕ) (f : R → ℕ) :
    IsKStageEuclideanFunction k f =
      ((∀ a : R, f a = 0 ↔ a = 0) ∧
        ∀ a b : R, a ≠ 0 → b ≠ 0 →
          ∃ qs : List R, 1 ≤ qs.length ∧ qs.length ≤ k ∧ f (divChainRem a b qs) < f b) :=
  rfl

/-- Unfolding equivalence for `EuclideanDomain.IsKStageEuclideanFunction`. -/
@[simp, grind =]
theorem isKStageEuclideanFunction_iff {k : ℕ} {f : R → ℕ} :
    IsKStageEuclideanFunction k f ↔
      (∀ a : R, f a = 0 ↔ a = 0) ∧
        ∀ a b : R, a ≠ 0 → b ≠ 0 →
          ∃ qs : List R, 1 ≤ qs.length ∧ qs.length ≤ k ∧ f (divChainRem a b qs) < f b :=
  Iff.rfl

/-- Stage monotonicity of `IsKStageEuclideanFunction`: any $k$-stage Euclidean function is an
$m$-stage Euclidean function whenever $k \le m$. -/
theorem IsKStageEuclideanFunction.mono {k m : ℕ} {f : R → ℕ} (hf : IsKStageEuclideanFunction k f)
    (hkm : k ≤ m) : IsKStageEuclideanFunction m f :=
  ⟨hf.1, fun a b ha hb ↦ by
    obtain ⟨qs, h1, hle, hlt⟩ := hf.2 a b ha hb
    exact ⟨qs, h1, hle.trans hkm, hlt⟩⟩

/-- At stage $k = 1$, `IsKStageEuclideanFunction 1 f` is equivalent to `IsEuclideanFunction f`
together with the zero-vanishing condition `∀ a, f a = 0 ↔ a = 0`. -/
theorem isKStageEuclideanFunction_one_iff {f : R → ℕ} :
    IsKStageEuclideanFunction 1 f ↔ (∀ a : R, f a = 0 ↔ a = 0) ∧ IsEuclideanFunction f := by
  refine and_congr_right fun hf0 ↦ ⟨fun hf a b ha hb ↦ ?_, fun hf a b ha hb ↦ ?_⟩
  · obtain ⟨qs, h1, hle, hlt⟩ := hf a b ha hb
    have hlen : qs.length = 1 := le_antisymm hle h1
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨q, a - q * b, by ring, Or.inr hlt⟩
  · obtain ⟨q, r, hqr, rfl | hlt⟩ := hf a b ha hb
    · refine ⟨[q], le_rfl, le_rfl, ?_⟩
      have hsub : a - q * b = 0 := by linear_combination hqr
      rw [divChainRem_singleton, hsub, (hf0 0).mpr rfl]
      exact Nat.pos_of_ne_zero ((hf0 b).not.mpr hb)
    · refine ⟨[q], le_rfl, le_rfl, ?_⟩
      have hsub : a - q * b = r := by linear_combination hqr
      rwa [divChainRem_singleton, hsub]

/-- A function $f : R \to \mathbb{N}$ is an **$\omega$-stage Euclidean function** (Cooke, 1976) if
$f(a) = 0 \iff a = 0$ for all $a \in R$ and, for all nonzero $a, b \in R$, there exists a nonempty
division chain from $(a, b)$ whose remainder $r_k$ satisfies $f(r_k) < f(b)$. -/
def IsOmegaStageEuclideanFunction (f : R → ℕ) : Prop :=
  (∀ a : R, f a = 0 ↔ a = 0) ∧
    ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ qs : List R, 1 ≤ qs.length ∧ f (divChainRem a b qs) < f b

/-- Definitional equality for `EuclideanDomain.IsOmegaStageEuclideanFunction`. -/
lemma isOmegaStageEuclideanFunction_def (f : R → ℕ) :
    IsOmegaStageEuclideanFunction f =
      ((∀ a : R, f a = 0 ↔ a = 0) ∧
        ∀ a b : R, a ≠ 0 → b ≠ 0 →
          ∃ qs : List R, 1 ≤ qs.length ∧ f (divChainRem a b qs) < f b) :=
  rfl

/-- Every $k$-stage Euclidean function is an $\omega$-stage Euclidean function. -/
theorem IsKStageEuclideanFunction.isOmegaStageEuclideanFunction {k : ℕ} {f : R → ℕ}
    (hf : IsKStageEuclideanFunction k f) : IsOmegaStageEuclideanFunction f :=
  ⟨hf.1, fun a b ha hb ↦ by
    obtain ⟨qs, h1, _, hlt⟩ := hf.2 a b ha hb
    exact ⟨qs, h1, hlt⟩⟩

end QuasiEuclidean

section IsQuasiEuclideanDefs

/-- A commutative ring $R$ is **quasi-Euclidean** (or $\omega$-stage Euclidean) if every pair of
nonzero elements $a, b \in R$ admits a nonempty terminating division chain starting from $(a, b)$.
-/
def IsQuasiEuclidean (R : Type*) [CommRing R] : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ qs : List R, 1 ≤ qs.length ∧ divChainRem a b qs = 0

/-- Definitional equality for `EuclideanDomain.IsQuasiEuclidean`. -/
lemma isQuasiEuclidean_def (R : Type*) [CommRing R] :
    IsQuasiEuclidean R =
      (∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ qs : List R, 1 ≤ qs.length ∧ divChainRem a b qs = 0) :=
  rfl

/-- Unfolding equivalence characterizing `EuclideanDomain.IsQuasiEuclidean`. -/
@[simp, grind =]
theorem isQuasiEuclidean_iff (R : Type*) [CommRing R] :
    IsQuasiEuclidean R ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ qs : List R, 1 ≤ qs.length ∧ divChainRem a b qs = 0 :=
  Iff.rfl

end IsQuasiEuclideanDefs

section QuasiEuclideanFunctionDefs

variable {R : Type*} [CommRing R]

/-- A pairwise ranking map $\Phi : R \times R \to \mathbb{N}$ is a **quasi-Euclidean function** on
$R$ if for all nonzero $a, b \in R$ there exist $q, r \in R$ with $a = b q + r$ and
$\Phi(b, r) < \Phi(a, b)$. -/
def IsQuasiEuclideanFunction (Φ : R × R → ℕ) : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ q r : R, a = b * q + r ∧ Φ (b, r) < Φ (a, b)

/-- Definitional equality for `EuclideanDomain.IsQuasiEuclideanFunction`. -/
lemma isQuasiEuclideanFunction_def (Φ : R × R → ℕ) :
    IsQuasiEuclideanFunction Φ =
      (∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ q r : R, a = b * q + r ∧ Φ (b, r) < Φ (a, b)) :=
  rfl

/-- Unfolding equivalence characterizing `EuclideanDomain.IsQuasiEuclideanFunction`. -/
@[simp, grind =]
theorem isQuasiEuclideanFunction_iff {Φ : R × R → ℕ} :
    IsQuasiEuclideanFunction Φ ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ q r : R, a = b * q + r ∧ Φ (b, r) < Φ (a, b) :=
  Iff.rfl

end QuasiEuclideanFunctionDefs

/-- **Four-Way Characterization of Quasi-Euclidean Rings** (Cooke, Bougaut, Leutbecher): on any
commutative ring $R$, the following four conditions are equivalent:
1. $R$ is quasi-Euclidean (`IsQuasiEuclidean R`);
2. for all nonzero $a, b \in R$ there exists $k \ge 1$ and a terminating division chain of length
   $k$ starting from $(a, b)$;
3. $R$ admits an $\omega$-stage Euclidean function `f : R → ℕ`;
4. $R$ admits a quasi-Euclidean function `Φ : R × R → ℕ`. -/
theorem tfae_isQuasiEuclidean (R : Type*) [CommRing R] :
    [IsQuasiEuclidean R,
      ∀ a b : R, a ≠ 0 → b ≠ 0 →
        ∃ (k : ℕ) (qs : List R), 1 ≤ k ∧ qs.length = k ∧ divChainRem a b qs = 0,
      ∃ f : R → ℕ, IsOmegaStageEuclideanFunction f,
      ∃ Φ : R × R → ℕ, IsQuasiEuclideanFunction Φ].TFAE := by
  tfae_have 1 → 2 := fun hR a b ha hb ↦ by
    obtain ⟨qs, h1, h0⟩ := hR a b ha hb
    exact ⟨qs.length, qs, h1, rfl, h0⟩
  tfae_have 2 → 3 := fun hR ↦ by
    classical
    refine ⟨fun x ↦ if x = 0 then 0 else 1, ⟨fun a ↦ ?_, ?_⟩⟩
    · by_cases ha : a = 0 <;> simp [ha]
    intro a b ha hb
    obtain ⟨k, qs, hk, hlen, h0⟩ := hR a b ha hb
    refine ⟨qs, hlen ▸ hk, ?_⟩
    simp [h0, hb]
  tfae_have 3 → 1 := by
    rintro ⟨f, hf0, hf⟩
    suffices ∀ n : ℕ, ∀ a b : R, a ≠ 0 → b ≠ 0 → f b ≤ n →
        ∃ qs : List R, 1 ≤ qs.length ∧ divChainRem a b qs = 0 by
      exact fun a b ha hb ↦ this (f b) a b ha hb le_rfl
    intro n
    induction n with
    | zero =>
      intro a b _ hb hfb
      exact absurd ((hf0 b).mp (Nat.eq_zero_of_le_zero hfb)) hb
    | succ n ih =>
      intro a b ha hb hfb
      obtain ⟨qs₁, h1, hlt⟩ := hf a b ha hb
      rcases eq_or_ne (divChainRem a b qs₁) 0 with h0 | hr0
      · exact ⟨qs₁, h1, h0⟩
      · rcases eq_or_ne (divChainPenult a b qs₁) 0 with hp0 | hpne
        · refine ⟨qs₁ ++ [0], by simp, ?_⟩
          rw [divChainRem_append, hp0, divChainRem_singleton, zero_sub, zero_mul, neg_zero]
        · obtain ⟨qs₂, _, h0₂⟩ :=
            ih (divChainPenult a b qs₁) (divChainRem a b qs₁) hpne hr0
              (Nat.lt_succ_iff.mp (hlt.trans_le hfb))
          refine ⟨qs₁ ++ qs₂, ?_, ?_⟩
          · rw [List.length_append]; omega
          · rwa [divChainRem_append]
  tfae_have 1 → 4 := fun hR ↦ by
    classical
    let S : R → R → Set ℕ := fun x y ↦
      {k : ℕ | ∃ qs : List R, 1 ≤ k ∧ qs.length = k ∧ divChainRem x y qs = 0}
    let Φ : R × R → ℕ := fun p ↦ if p.1 = 0 ∨ p.2 = 0 then 0 else sInf (S p.1 p.2)
    refine ⟨Φ, fun a b ha hb ↦ ?_⟩
    obtain ⟨qs₀, h1₀, h0₀⟩ := hR a b ha hb
    have hne : (S a b).Nonempty := ⟨qs₀.length, qs₀, h1₀, rfl, h0₀⟩
    obtain ⟨qs, h1, hlen, h0⟩ := Nat.sInf_mem hne
    cases qs with
    | nil =>
      rw [List.length_nil] at hlen
      omega
    | cons q tl =>
      have hΦab : Φ (a, b) = (q :: tl).length := by
        simp [Φ, ha, hb, hlen]
      refine ⟨q, a - q * b, by ring, ?_⟩
      rcases eq_or_ne (a - q * b) 0 with hr0 | hrne
      · have hΦbr : Φ (b, a - q * b) = 0 := by simp [Φ, hr0]
        rw [hΦbr, hΦab]
        exact List.length_pos_of_ne_nil (List.cons_ne_nil q tl)
      · cases tl with
        | nil =>
          rw [divChainRem_singleton] at h0
          exact absurd h0 hrne
        | cons q₂ tl₂ =>
          have hrem : divChainRem b (a - q * b) (q₂ :: tl₂) = 0 := by
            simpa only [divChainRem_cons] using h0
          have hle : sInf (S b (a - q * b)) ≤ (q₂ :: tl₂).length :=
            Nat.sInf_le ⟨q₂ :: tl₂, by simp, rfl, hrem⟩
          have hΦbr : Φ (b, a - q * b) = sInf (S b (a - q * b)) := by simp [Φ, hb, hrne]
          rw [hΦbr, hΦab]
          exact lt_of_le_of_lt hle (by simp)
  tfae_have 4 → 1 := by
    rintro ⟨Φ, hΦ⟩
    suffices ∀ n : ℕ, ∀ a b : R, a ≠ 0 → b ≠ 0 → Φ (a, b) ≤ n →
        ∃ qs : List R, 1 ≤ qs.length ∧ divChainRem a b qs = 0 by
      exact fun a b ha hb ↦ this (Φ (a, b)) a b ha hb le_rfl
    intro n
    induction n with
    | zero =>
      intro a b ha hb hle
      obtain ⟨q, r, _, hlt⟩ := hΦ a b ha hb
      exact absurd (hlt.trans_le hle) (Nat.not_lt_zero _)
    | succ n ih =>
      intro a b ha hb hle
      obtain ⟨q, r, hqr, hlt⟩ := hΦ a b ha hb
      have hr_eq : a - q * b = r := by linear_combination hqr
      rcases eq_or_ne r 0 with rfl | hr0
      · exact ⟨[q], le_rfl, by rw [divChainRem_singleton, hr_eq]⟩
      · obtain ⟨qs, _, h0⟩ := ih b r hb hr0 (Nat.lt_succ_iff.mp (hlt.trans_le hle))
        exact ⟨q :: qs, by simp, by rw [divChainRem_cons, hr_eq, h0]⟩
  tfae_finish

section QuasiEuclideanCorollaries

variable {R : Type*} [CommRing R]

/-- A commutative ring $R$ is quasi-Euclidean if and only if it admits a quasi-Euclidean function
$\Phi : R \times R \to \mathbb{N}$. -/
theorem isQuasiEuclidean_iff_exists_isQuasiEuclideanFunction :
    IsQuasiEuclidean R ↔ ∃ Φ : R × R → ℕ, IsQuasiEuclideanFunction Φ :=
  (tfae_isQuasiEuclidean R).out 1 4

/-- Every commutative ring admitting a $k$-stage Euclidean function is quasi-Euclidean. -/
theorem IsKStageEuclideanFunction.isQuasiEuclidean {k : ℕ} {f : R → ℕ}
    (hf : IsKStageEuclideanFunction k f) : IsQuasiEuclidean R := by
  have h31 : (∃ g : R → ℕ, IsOmegaStageEuclideanFunction g) ↔ IsQuasiEuclidean R :=
    (tfae_isQuasiEuclidean R).out 3 1
  exact h31.mp ⟨f, hf.isOmegaStageEuclideanFunction⟩

/-- In any quasi-Euclidean commutative ring $R$, every two-generator ideal `Ideal.span {a, b}` is
principal. -/
theorem IsQuasiEuclidean.exists_principal_span_pair (hR : IsQuasiEuclidean R) (a b : R) :
    ∃ d : R, Ideal.span ({a, b} : Set R) = Ideal.span ({d} : Set R) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨b, by rw [Ideal.span_pair_comm, Ideal.span_pair_zero]⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨a, Ideal.span_pair_zero a⟩
  obtain ⟨qs, _, h0⟩ := hR a b ha hb
  exact ⟨divChainPenult a b qs, span_pair_eq_span_divChainPenult_of_divChainRem_eq_zero h0⟩

/-- In any quasi-Euclidean commutative ring $R$, every finitely generated ideal is principal
(so $R$ is a Bézout ring). -/
theorem IsQuasiEuclidean.fg_ideal_isPrincipal (hR : IsQuasiEuclidean R) {I : Ideal R}
    (hI : I.FG) : I.IsPrincipal := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨d, hd⟩ := ih
    rw [Finset.coe_insert, Ideal.span_insert, hd, Ideal.submodule_span_eq, ← Ideal.span_union,
      Set.singleton_union]
    obtain ⟨g, hg⟩ := hR.exists_principal_span_pair x d
    exact ⟨g, by rwa [Ideal.submodule_span_eq]⟩

end QuasiEuclideanCorollaries

/-! ### Exact Continuant-Remainder Identity and Rational Approximation -/

section ContinuantRemainder

open GenContFract

/-- **Exact Continuant-Remainder Identity**: for any elements $a, b$ of a commutative ring $R$ and
any nonempty quotient list $q_1 :: tl$ of length $k = |tl| + 1$,
\[
  a \cdot K(tl) - b \cdot K(q_1 :: tl) = (-1)^{k - 1} \cdot r_k,
\]
where $r_k = \mathrm{divChainRem}\, a\, b\, (q_1 :: tl)$. -/
theorem mul_continuant_sub_mul_continuant_cons_eq_divChainRem {R : Type*} [CommRing R]
    (a b q₁ : R) (tl : List R) :
    a * continuant tl - b * continuant (q₁ :: tl) =
      (-1) ^ tl.length * divChainRem a b (q₁ :: tl) := by
  induction tl generalizing a b q₁ with
  | nil =>
    simp only [continuant_nil, continuant_singleton, List.length_nil, pow_zero, one_mul,
      divChainRem_singleton]
    ring
  | cons q₂ rest ih =>
    have h := ih b (a - q₁ * b) q₂
    rw [divChainRem_cons, List.length_cons, pow_succ', continuant_cons_cons]
    linear_combination -h

/-- **Continued-Fraction Remainder Formula in the Fraction Field**: over an integral domain $R$
with fraction field $K$, for any $a \in R$, $b \in R \setminus \{0\}$, and quotient list
$q_1 :: tl$ with $K(tl) \ne 0$,
\[
  \frac{a}{b} - \frac{K(q_1 :: tl)}{K(tl)}
    = (-1)^{|tl|} \frac{\mathrm{divChainRem}\, a\, b\, (q_1 :: tl)}{b \cdot K(tl)}.
\] -/
theorem div_sub_continuant_div_eq {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (a : R) {b : R} (hb : b ≠ 0) (q₁ : R) {tl : List R}
    (htl : continuant tl ≠ 0) :
    algebraMap R K a / algebraMap R K b -
        algebraMap R K (continuant (q₁ :: tl)) / algebraMap R K (continuant tl) =
      (-1 : K) ^ tl.length *
        (algebraMap R K (divChainRem a b (q₁ :: tl)) /
          (algebraMap R K b * algebraMap R K (continuant tl))) := by
  have hbK : algebraMap R K b ≠ 0 :=
    ( map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K) ).mpr hb
  have htlK : algebraMap R K (continuant tl) ≠ 0 :=
    ( map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K) ).mpr htl
  have hid := congrArg (algebraMap R K)
    (mul_continuant_sub_mul_continuant_cons_eq_divChainRem a b q₁ tl)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one] at hid
  rw [div_sub_div _ _ hbK htlK]
  field_simp [hbK, htlK]
  linear_combination hid

/-- **Denominator Divisibility for Continued Fractions**: in any commutative ring $R$, if
$a \cdot K(tl) = b \cdot K(q_1 :: tl)$, then $K(tl) \mid b$. -/
theorem dvd_of_mul_continuant_eq_mul_continuant_cons {R : Type*} [CommRing R] {a b q₁ : R}
    {tl : List R} (heq : a * continuant tl = b * continuant (q₁ :: tl)) :
    continuant tl ∣ b := by
  obtain ⟨u, v, huv⟩ := isCoprime_continuant_cons q₁ tl
  refine ⟨u * a + v * b, ?_⟩
  calc b = b * (u * continuant (q₁ :: tl) + v * continuant tl) := by rw [huv, mul_one]
    _ = u * (b * continuant (q₁ :: tl)) + v * b * continuant tl := by ring
    _ = u * (a * continuant tl) + v * b * continuant tl := by rw [← heq]
    _ = continuant tl * (u * a + v * b) := by ring

/-- **Automatic Non-Vanishing of Continuant Denominators**: if $f : R \to \mathbb{N}$ satisfies
$f(1) = 1$, $f(-1) = 1$, and $f(x y) = f(x) f(y)$, then any division chain $q_1 :: tl$ from
$(a, b)$ satisfying $f(\mathrm{divChainRem}\, a\, b\, (q_1 :: tl)) < f(b)$ automatically has
$K(tl) \ne 0$. -/
theorem continuant_ne_zero_of_mul_norm_lt {R : Type*} [CommRing R] {f : R → ℕ}
    (hf1 : f 1 = 1) (hfmul : ∀ x y : R, f (x * y) = f x * f y) {a b q₁ : R} {tl : List R}
    (hlt : f (divChainRem a b (q₁ :: tl)) < f b) :
    continuant tl ≠ 0 := by
  intro h0
  have hcop : IsCoprime (continuant (q₁ :: tl)) (continuant tl) :=
    isCoprime_continuant_cons q₁ tl
  rw [h0, isCoprime_zero_right] at hcop
  have hfa : f (continuant (q₁ :: tl)) = 1 := Ring.apply_eq_one_of_isUnit hf1 hfmul hcop
  have hfneg : f ((-1 : R) ^ tl.length) = 1 :=
    Ring.apply_eq_one_of_isUnit hf1 hfmul (isUnit_one.neg.pow tl.length)
  have hid := mul_continuant_sub_mul_continuant_cons_eq_divChainRem a b q₁ tl
  rw [h0, mul_zero, zero_sub] at hid
  have hfnorm := congrArg f hid
  have hneg1 : f (-(b * continuant (q₁ :: tl))) = f b := by
    rw [← neg_one_mul, hfmul, hfmul,
      Ring.apply_eq_one_of_isUnit hf1 hfmul isUnit_one.neg, hfa, one_mul, mul_one]
  rw [hneg1, hfmul, hfneg, one_mul] at hfnorm
  exact hlt.ne hfnorm.symm

end ContinuantRemainder

/-! ### Concrete Integer Witnesses -/

section Witnesses

/-- Concrete positive witness: the ring of integers $\mathbb{Z}$ is quasi-Euclidean. -/
theorem isQuasiEuclidean_int : IsQuasiEuclidean ℤ :=
  (IsKStageEuclideanFunction.isQuasiEuclidean (k := 1) (f := Int.natAbs)
    (isKStageEuclideanFunction_one_iff.mpr ⟨fun _ ↦ Int.natAbs_eq_zero,
      isEuclideanFunction_int_natAbs⟩))

/-- Concrete stage-separation witness over $\mathbb{Z}$: the coprime pair $(2, 5)$ admits no
terminating division chain of length $\le 2$, whereas `[0, 2, 2]` terminates at length $3$. -/
theorem not_exists_terminating_divChain_le_two_two_five :
    (¬ ∃ qs : List ℤ, 1 ≤ qs.length ∧ qs.length ≤ 2 ∧ divChainRem 2 5 qs = 0) ∧
      divChainRem (2 : ℤ) 5 [0, 2, 2] = 0 := by
  refine ⟨?_, by decide⟩
  rintro ⟨qs, h1, h2, h0⟩
  rcases qs with _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩
  · simp at h1
  · rw [divChainRem_singleton] at h0
    omega
  · simp only [divChainRem_cons, divChainRem_nil] at h0
    have hdvd : (2 - q₁ * 5) ∣ 5 := ⟨q₂, by linarith⟩
    have hle1 : 2 - q₁ * 5 ≤ 5 := Int.le_of_dvd (by decide) hdvd
    have hle2 : -(2 - q₁ * 5) ≤ 5 := Int.le_of_dvd (by decide) (neg_dvd.mpr hdvd)
    have hq : q₁ = 0 ∨ q₁ = 1 := by omega
    rcases hq with rfl | rfl <;> omega
  · simp at h2

end Witnesses

end EuclideanDomain
