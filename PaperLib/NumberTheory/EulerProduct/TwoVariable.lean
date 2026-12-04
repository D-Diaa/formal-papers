module

public import Mathlib.NumberTheory.EulerProduct.Basic

import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Two-Variable Diagonal Divisor Sums and Euler Products

This module formalizes two-variable diagonal divisor sums $g_K(m) = \sum_{l f = m} K(l, f)$,
their algebraic and order properties, the canonical coprime antidiagonal multiplication
equivalence, prime-power evaluations, Dirichlet convolution and divisor-count specializations,
double-series regrouping via `HasSum.sum_divisorsAntidiagonal`, the two-variable Euler product
theorem, scaled two-variable Euler products over complete normed fields, and Chinese Remainder
Theorem factorizations for periodic congruence sums over $\{0, \dots, M_1 M_2 - 1\}$.

## Main declarations

- `EulerProduct.twoVarDiagonal`, `EulerProduct.twoVarDiagonal_def`,
  `EulerProduct.twoVarDiagonal_eq_sum_divisors`, `EulerProduct.divisorsAntidiagonalMulEquiv`,
  `EulerProduct.twoVarDiagonal_mul_of_coprime`, `EulerProduct.twoVarDiagonal_prime_pow`:
  two-variable diagonal divisor sum, coprime antidiagonal bijection, coprime multiplicativity,
  and prime-power evaluation.
- `EulerProduct.twoVarDiagonal_arithmeticFunction_mul`,
  `EulerProduct.twoVarDiagonal_mul_self_of_mul`,
  `EulerProduct.twoVarDiagonal_monoidHom_mul_self`: Dirichlet convolution bridge and
  multiplicative divisor-count specializations for separable product kernels.
- `EulerProduct.hasSum_pnat_twoVarDiagonal_of_hasSum`,
  `EulerProduct.hasSum_twoVarDiagonal_of_hasSum`,
  `EulerProduct.summable_prod_pnat_norm_of_iterated`,
  `EulerProduct.summable_norm_twoVarDiagonal`,
  `EulerProduct.tsum_twoVarDiagonal_eq_tsum_tsum`,
  `EulerProduct.tsum_twoVarDiagonal_prime_pow`: topological double-series regrouping, norm
  summability, Fubini identity, and prime-power series evaluation.
- `EulerProduct.twoVarEulerProduct_hasProd`, `EulerProduct.twoVarEulerProduct_tprod`: two-variable
  Euler product theorem (`HasProd` and topological infinite-product forms).
- `EulerProduct.twoVarEulerProduct_hasProd_of_scaled_prime`,
  `EulerProduct.twoVarEulerProduct_tprod_of_scaled_prime`,
  `EulerProduct.twoVarEulerProduct_hasProd_of_scaled`,
  `EulerProduct.twoVarEulerProduct_tprod_of_scaled`,
  `EulerProduct.sum_range_mul_mod_of_coprime`,
  `EulerProduct.sum_range_mul_of_coprime_of_periodic`: scaled two-variable Euler products over
  complete normed fields and Chinese Remainder Theorem factorization for periodic sums.
- `EulerProduct.twoVarDiagonal_int_add_six`, `EulerProduct.sum_range_mul_mod_int_six`: concrete
  evaluation witnesses over $\mathbb{Z}$.
-/

@[expose] public section

namespace EulerProduct

section DiagonalSum

open Finset Nat

/-- Given a two-variable kernel $K : \mathbb{N} \to \mathbb{N} \to E$ with values in an additive
commutative monoid $E$, the diagonal divisor sum $g_K(m)$ at $m \in \mathbb{N}$ is
$\sum_{(l, f) \in \mathrm{divisorsAntidiagonal}(m)} K(l, f)$. -/
def twoVarDiagonal {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) (m : ℕ) : E :=
  ∑ x ∈ m.divisorsAntidiagonal, K x.1 x.2

/-- Function-level definitional unfolding of `EulerProduct.twoVarDiagonal` as a sum over
`Nat.divisorsAntidiagonal`. -/
lemma twoVarDiagonal_def {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) :
    twoVarDiagonal K = fun m : ℕ ↦ ∑ x ∈ m.divisorsAntidiagonal, K x.1 x.2 :=
  rfl

/-- Explicit summation formula for `EulerProduct.twoVarDiagonal` at $(K, m)$ over the divisor
antidiagonal of $m$. -/
theorem twoVarDiagonal_apply {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal K m = ∑ x ∈ m.divisorsAntidiagonal, K x.1 x.2 :=
  rfl

/-- Expresses `EulerProduct.twoVarDiagonal` for $K$ at $m$ as $\sum_{d \mid m} K(d, m / d)$. -/
lemma twoVarDiagonal_eq_sum_divisors {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal K m = ∑ d ∈ m.divisors, K d (m / d) :=
  Nat.sum_divisorsAntidiagonal K

/-- Expresses `EulerProduct.twoVarDiagonal` for $K$ at $m$ as $\sum_{d \mid m} K(m / d, d)$. -/
lemma twoVarDiagonal_eq_sum_divisors' {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal K m = ∑ d ∈ m.divisors, K (m / d) d :=
  Nat.sum_divisorsAntidiagonal' K

/-- At $m = 0$, the diagonal divisor sum vanishes. -/
@[simp, grind =]
lemma twoVarDiagonal_zero {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) :
    twoVarDiagonal K 0 = 0 := by
  simp [twoVarDiagonal_apply]

/-- At $m = 1$, the diagonal divisor sum evaluates to $K(1, 1)$. -/
@[simp, grind =]
lemma twoVarDiagonal_one {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) :
    twoVarDiagonal K 1 = K 1 1 := by
  simp [twoVarDiagonal_apply]

/-- If $K(1, 1) = 1$, then $g_K(1) = 1$ for `EulerProduct.twoVarDiagonal`. -/
lemma twoVarDiagonal_one_of_eq_one {R : Type*} [AddCommMonoidWithOne R] {K : ℕ → ℕ → R}
    (hK₁ : K 1 1 = 1) : twoVarDiagonal K 1 = 1 := by
  rw [twoVarDiagonal_one, hK₁]

/-- For the identically zero kernel, `EulerProduct.twoVarDiagonal` vanishes at every $m$. -/
@[simp, grind =]
lemma twoVarDiagonal_zero_left {E : Type*} [AddCommMonoid E] (m : ℕ) :
    twoVarDiagonal (0 : ℕ → ℕ → E) m = 0 := by
  simp [twoVarDiagonal_apply]

/-- For a constant kernel $(l, f) \mapsto c$, `EulerProduct.twoVarDiagonal` at $m$ equals
$\#\mathrm{divisors}(m) \cdot c$. -/
lemma twoVarDiagonal_const {E : Type*} [AddCommMonoid E] (c : E) (m : ℕ) :
    twoVarDiagonal (fun _ _ ↦ c) m = #m.divisors • c := by
  rw [twoVarDiagonal_eq_sum_divisors, Finset.sum_const]

/-- `EulerProduct.twoVarDiagonal` commutes with pointwise addition of kernels. -/
@[simp, grind =]
lemma twoVarDiagonal_add {E : Type*} [AddCommMonoid E] (K₁ K₂ : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal (K₁ + K₂) m = twoVarDiagonal K₁ m + twoVarDiagonal K₂ m := by
  simp [twoVarDiagonal_apply, Finset.sum_add_distrib]

/-- `EulerProduct.twoVarDiagonal` commutes with distributive scalar multiplication on kernels. -/
@[simp, grind =]
lemma twoVarDiagonal_smul {M E : Type*} [AddCommMonoid E] [DistribSMul M E] (c : M)
    (K : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal (c • K) m = c • twoVarDiagonal K m := by
  simp [twoVarDiagonal_apply, Finset.smul_sum]

/-- `EulerProduct.twoVarDiagonal` commutes with pointwise negation of kernels in an additive
commutative group. -/
@[simp, grind =]
lemma twoVarDiagonal_neg {E : Type*} [AddCommGroup E] (K : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal (-K) m = -twoVarDiagonal K m := by
  simp [twoVarDiagonal_apply]

/-- `EulerProduct.twoVarDiagonal` commutes with pointwise subtraction of kernels in an additive
commutative group. -/
@[simp, grind =]
lemma twoVarDiagonal_sub {E : Type*} [AddCommGroup E] (K₁ K₂ : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal (K₁ - K₂) m = twoVarDiagonal K₁ m - twoVarDiagonal K₂ m := by
  simp [twoVarDiagonal_apply, Finset.sum_sub_distrib]

/-- Symmetry of `EulerProduct.twoVarDiagonal` under swapping the two arguments of $K$. -/
lemma twoVarDiagonal_swap {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E) (m : ℕ) :
    twoVarDiagonal (Function.swap K) m = twoVarDiagonal K m := by
  rw [twoVarDiagonal_eq_sum_divisors', twoVarDiagonal_eq_sum_divisors]

/-- Pointwise inequality on the divisor antidiagonal of $m$ implies inequality of
`EulerProduct.twoVarDiagonal` in a translation-covariant preordered additive commutative monoid. -/
lemma twoVarDiagonal_mono {E : Type*} [AddCommMonoid E] [Preorder E] [AddLeftMono E]
    {K₁ K₂ : ℕ → ℕ → E} {m : ℕ}
    (h : ∀ x ∈ m.divisorsAntidiagonal, K₁ x.1 x.2 ≤ K₂ x.1 x.2) :
    twoVarDiagonal K₁ m ≤ twoVarDiagonal K₂ m :=
  Finset.sum_le_sum h

/-- Nonnegativity of $K$ on the divisor antidiagonal of $m$ implies nonnegativity of
`EulerProduct.twoVarDiagonal` in a translation-covariant preordered additive commutative monoid. -/
lemma twoVarDiagonal_nonneg {E : Type*} [AddCommMonoid E] [Preorder E] [AddLeftMono E]
    {K : ℕ → ℕ → E} {m : ℕ} (h : ∀ x ∈ m.divisorsAntidiagonal, 0 ≤ K x.1 x.2) :
    0 ≤ twoVarDiagonal K m := by
  simpa using twoVarDiagonal_mono (K₁ := 0) (K₂ := K) h

private lemma left_eq_of_mul_eq_of_coprime {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (ha : a₁ * a₂ = c₁ * c₂) (hb : b₁ * b₂ = d₁ * d₂) (hab : a₁ * b₁ = c₁ * d₁)
    (hcop : Nat.Coprime (a₁ * a₂) (b₁ * b₂)) : a₁ = c₁ := by
  have hcop' : Nat.Coprime (c₁ * c₂) (d₁ * d₂) := ha ▸ hb ▸ hcop
  calc
    a₁ = Nat.gcd (a₁ * a₂) (a₁ * b₁) := by
      rw [Nat.gcd_mul_left, hcop.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, mul_one]
    _ = Nat.gcd (c₁ * c₂) (c₁ * d₁) := by rw [ha, hab]
    _ = c₁ := by
      rw [Nat.gcd_mul_left, hcop'.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, mul_one]

/-- For coprime natural numbers $m_1, m_2$, componentwise multiplication is injective on
$\mathrm{divisorsAntidiagonal}(m_1) \times \mathrm{divisorsAntidiagonal}(m_2)$. -/
lemma injOn_mul_divisorsAntidiagonal_of_coprime {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    Set.InjOn (fun ((i, j), k, l) ↦ (i * k, j * l))
      ((m₁.divisorsAntidiagonal ×ˢ m₂.divisorsAntidiagonal :
        Finset ((ℕ × ℕ) × ℕ × ℕ)) : Set ((ℕ × ℕ) × ℕ × ℕ)) := by
  simp only [Set.InjOn, mem_coe, mem_divisorsAntidiagonal, mem_product, Prod.mk.injEq]
  rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ ⟨⟨hc, _⟩, ⟨hd, _⟩⟩ h
  have hcop_ab : Nat.Coprime (a₁ * a₂) (b₁ * b₂) := ha.symm ▸ hb.symm ▸ hcop
  have ha' : a₁ * a₂ = c₁ * c₂ := ha.trans hc.symm
  have hb' : b₁ * b₂ = d₁ * d₂ := hb.trans hd.symm
  ext
  · exact left_eq_of_mul_eq_of_coprime ha' hb' h.1 hcop_ab
  · exact left_eq_of_mul_eq_of_coprime
      (by rw [mul_comm a₂ a₁, ha', mul_comm c₁ c₂])
      (by rw [mul_comm b₂ b₁, hb', mul_comm d₁ d₂]) h.2
      (by rwa [mul_comm a₂ a₁, mul_comm b₂ b₁])
  · exact left_eq_of_mul_eq_of_coprime hb' ha'
      (by rw [mul_comm b₁ a₁, h.1, mul_comm c₁ d₁]) hcop_ab.symm
  · exact left_eq_of_mul_eq_of_coprime
      (by rw [mul_comm b₂ b₁, hb', mul_comm d₁ d₂])
      (by rw [mul_comm a₂ a₁, ha', mul_comm c₁ c₂])
      ((mul_comm b₂ a₂).trans (h.2.trans (mul_comm c₂ d₂)))
      (by rw [mul_comm b₂ b₁, mul_comm a₂ a₁]; exact hcop_ab.symm)

/-- For coprime natural numbers $m_1, m_2$, componentwise multiplication is surjective from
$\mathrm{divisorsAntidiagonal}(m_1) \times \mathrm{divisorsAntidiagonal}(m_2)$ onto
$\mathrm{divisorsAntidiagonal}(m_1 m_2)$. -/
lemma surjOn_mul_divisorsAntidiagonal_of_coprime {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    Set.SurjOn (fun ((i, j), k, l) ↦ (i * k, j * l))
      ((m₁.divisorsAntidiagonal ×ˢ m₂.divisorsAntidiagonal :
        Finset ((ℕ × ℕ) × ℕ × ℕ)) : Set ((ℕ × ℕ) × ℕ × ℕ))
      ((m₁ * m₂).divisorsAntidiagonal : Set (ℕ × ℕ)) := by
  simp only [Set.SurjOn, Set.subset_def, mem_coe, mem_divisorsAntidiagonal, mem_product,
    Set.mem_image]
  rintro ⟨b₁, b₂⟩ h
  refine ⟨((b₁.gcd m₁, b₂.gcd m₁), (b₁.gcd m₂, b₂.gcd m₂)), ?_⟩
  rw [← hcop.gcd_mul _, ← hcop.gcd_mul _, ← h.1,
    Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop h.1,
    Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop.symm (by rw [mul_comm m₂ m₁, h.1])]
  rw [Ne, Nat.mul_eq_zero, not_or] at h
  simp [h.2.1, h.2.2]

/-- Componentwise product of elements of $\mathrm{divisorsAntidiagonal}(m_1)$ and
$\mathrm{divisorsAntidiagonal}(m_2)$ belongs to $\mathrm{divisorsAntidiagonal}(m_1 m_2)$. -/
lemma mul_mem_divisorsAntidiagonal {m₁ m₂ : ℕ}
    (x : m₁.divisorsAntidiagonal) (y : m₂.divisorsAntidiagonal) :
    (x.1.1 * y.1.1, x.1.2 * y.1.2) ∈ (m₁ * m₂).divisorsAntidiagonal := by
  rcases mem_divisorsAntidiagonal.mp x.2 with ⟨hx, hm₁⟩
  rcases mem_divisorsAntidiagonal.mp y.2 with ⟨hy, hm₂⟩
  refine mem_divisorsAntidiagonal.mpr ⟨?_, mul_ne_zero hm₁ hm₂⟩
  calc
    x.1.1 * y.1.1 * (x.1.2 * y.1.2) = (x.1.1 * x.1.2) * (y.1.1 * y.1.2) := by ring
    _ = m₁ * m₂ := by rw [hx, hy]

/-- For coprime $m_1, m_2 \in \mathbb{N}$ and $(b_1, b_2) \in
\mathrm{divisorsAntidiagonal}(m_1 m_2)$, the pair $(\gcd(b_1, m_1), \gcd(b_2, m_1))$ belongs to
$\mathrm{divisorsAntidiagonal}(m_1)$. -/
lemma gcd_mem_divisorsAntidiagonal_left {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (b : (m₁ * m₂).divisorsAntidiagonal) :
    (b.1.1.gcd m₁, b.1.2.gcd m₁) ∈ m₁.divisorsAntidiagonal := by
  rcases mem_divisorsAntidiagonal.mp b.2 with ⟨hb, hm⟩
  exact mem_divisorsAntidiagonal.mpr
    ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop hb, left_ne_zero_of_mul hm⟩

/-- For coprime $m_1, m_2 \in \mathbb{N}$ and $(b_1, b_2) \in
\mathrm{divisorsAntidiagonal}(m_1 m_2)$, the pair $(\gcd(b_1, m_2), \gcd(b_2, m_2))$ belongs to
$\mathrm{divisorsAntidiagonal}(m_2)$. -/
lemma gcd_mem_divisorsAntidiagonal_right {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (b : (m₁ * m₂).divisorsAntidiagonal) :
    (b.1.1.gcd m₂, b.1.2.gcd m₂) ∈ m₂.divisorsAntidiagonal :=
  gcd_mem_divisorsAntidiagonal_left hcop.symm
    ⟨b.1, mul_comm m₁ m₂ ▸ b.2⟩

/-- Canonical bijection between $\mathrm{divisorsAntidiagonal}(m_1) \times
\mathrm{divisorsAntidiagonal}(m_2)$ and $\mathrm{divisorsAntidiagonal}(m_1 m_2)$ for coprime
natural numbers $m_1, m_2 \in \mathbb{N}$, given forward by componentwise multiplication and
backward by componentwise greatest common divisors with $m_1$ and $m_2$. -/
def divisorsAntidiagonalMulEquiv {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    m₁.divisorsAntidiagonal × m₂.divisorsAntidiagonal ≃ (m₁ * m₂).divisorsAntidiagonal where
  toFun xy := ⟨(xy.1.1.1 * xy.2.1.1, xy.1.1.2 * xy.2.1.2), mul_mem_divisorsAntidiagonal xy.1 xy.2⟩
  invFun b :=
    (⟨(b.1.1.gcd m₁, b.1.2.gcd m₁), gcd_mem_divisorsAntidiagonal_left hcop b⟩,
     ⟨(b.1.1.gcd m₂, b.1.2.gcd m₂), gcd_mem_divisorsAntidiagonal_right hcop b⟩)
  left_inv := by
    rintro ⟨⟨⟨a₁, a₂⟩, ha⟩, ⟨⟨b₁, b₂⟩, hb⟩⟩
    rcases mem_divisorsAntidiagonal.mp ha with ⟨ha_eq, _⟩
    rcases mem_divisorsAntidiagonal.mp hb with ⟨hb_eq, _⟩
    dsimp only at ha_eq hb_eq
    subst ha_eq hb_eq
    ext <;> dsimp only
    · rw [Nat.gcd_mul_left, hcop.coprime_mul_left.coprime_mul_right_right.symm.gcd_eq_one, mul_one]
    · rw [mul_comm a₁ a₂, Nat.gcd_mul_left,
        hcop.coprime_mul_right.coprime_mul_left_right.symm.gcd_eq_one, mul_one]
    · rw [mul_comm a₁ b₁, Nat.gcd_mul_left,
        hcop.symm.coprime_mul_left.coprime_mul_right_right.symm.gcd_eq_one, mul_one]
    · rw [Nat.gcd_mul_right, hcop.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, one_mul]
  right_inv := by
    rintro ⟨⟨b₁, b₂⟩, hb⟩
    rcases mem_divisorsAntidiagonal.mp hb with ⟨hb_eq, _⟩
    dsimp only at hb_eq
    ext <;> dsimp only <;> rw [← hcop.gcd_mul _, ← hb_eq]
    · exact Nat.gcd_eq_left (dvd_mul_right _ _)
    · exact Nat.gcd_eq_left (dvd_mul_left _ _)

/-- Forward evaluation of `EulerProduct.divisorsAntidiagonalMulEquiv` as componentwise
multiplication. -/
@[simp, grind =]
lemma divisorsAntidiagonalMulEquiv_apply {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (xy : m₁.divisorsAntidiagonal × m₂.divisorsAntidiagonal) :
    (divisorsAntidiagonalMulEquiv hcop xy : ℕ × ℕ) = (xy.1.1.1 * xy.2.1.1, xy.1.1.2 * xy.2.1.2) :=
  rfl

/-- First component of the inverse of `EulerProduct.divisorsAntidiagonalMulEquiv` via greatest
common divisors with $m_1$. -/
@[simp, grind =]
lemma divisorsAntidiagonalMulEquiv_symm_apply_fst {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (b : (m₁ * m₂).divisorsAntidiagonal) :
    (((divisorsAntidiagonalMulEquiv hcop).symm b).1 : ℕ × ℕ) =
      (b.1.1.gcd m₁, b.1.2.gcd m₁) :=
  rfl

/-- Second component of the inverse of `EulerProduct.divisorsAntidiagonalMulEquiv` via greatest
common divisors with $m_2$. -/
@[simp, grind =]
lemma divisorsAntidiagonalMulEquiv_symm_apply_snd {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (b : (m₁ * m₂).divisorsAntidiagonal) :
    (((divisorsAntidiagonalMulEquiv hcop).symm b).2 : ℕ × ℕ) =
      (b.1.1.gcd m₂, b.1.2.gcd m₂) :=
  rfl

/-- Coprime multiplicativity of `EulerProduct.twoVarDiagonal`: if
$K(l_1 l_2, f_1 f_2) = K(l_1, f_1) K(l_2, f_2)$ whenever $l_1, f_1, l_2, f_2 \ge 1$ satisfy
$\gcd(l_1 f_1, l_2 f_2) = 1$, then for any coprime $m_1, m_2 \in \mathbb{N}$,
$g_K(m_1 m_2) = g_K(m_1) g_K(m_2)$. -/
theorem twoVarDiagonal_mul_of_coprime {R : Type*} [CommSemiring R] {K : ℕ → ℕ → R}
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → K (l₁ * l₂) (f₁ * f₂) = K l₁ f₁ * K l₂ f₂)
    {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    twoVarDiagonal K (m₁ * m₂) = twoVarDiagonal K m₁ * twoVarDiagonal K m₂ := by
  simp only [twoVarDiagonal_apply]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun ((i, j), k, l) ↦ (i * k, j * l)) ?_
    (injOn_mul_divisorsAntidiagonal_of_coprime hcop)
    (surjOn_mul_divisorsAntidiagonal_of_coprime hcop) ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h
    simp only [mem_divisorsAntidiagonal, Ne, mem_product] at h
    rcases h with ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩
    exact mem_divisorsAntidiagonal.mpr ⟨by ring, mul_ne_zero ha hb⟩
  · simp only [mem_divisorsAntidiagonal, mem_product]
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨ha_eq, ha0⟩, ⟨hb_eq, hb0⟩⟩
    have ha1 : a₁ ≠ 0 := left_ne_zero_of_mul (ha_eq.symm ▸ ha0)
    have ha2 : a₂ ≠ 0 := right_ne_zero_of_mul (ha_eq.symm ▸ ha0)
    have hb1 : b₁ ≠ 0 := left_ne_zero_of_mul (hb_eq.symm ▸ hb0)
    have hb2 : b₂ ≠ 0 := right_ne_zero_of_mul (hb_eq.symm ▸ hb0)
    have hcop' : Nat.Coprime (a₁ * a₂) (b₁ * b₂) := by rwa [ha_eq, hb_eq]
    exact (hmul ha1 ha2 hb1 hb2 hcop').symm

/-- For a prime $p$ and exponent $e \in \mathbb{N}$, `EulerProduct.twoVarDiagonal` at $p^e$ equals
$\sum_{v=0}^e K(p^v, p^{e - v})$. -/
lemma twoVarDiagonal_prime_pow_eq_sum_range {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    twoVarDiagonal K (p ^ e) = ∑ v ∈ Finset.range (e + 1), K (p ^ v) (p ^ (e - v)) := by
  rw [twoVarDiagonal_eq_sum_divisors, Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)) hp.pos]

/-- For a prime $p$ and exponent $e \in \mathbb{N}$, `EulerProduct.twoVarDiagonal` at $p^e$ equals
$\sum_{v + u = e} K(p^v, p^u)$ over the additive antidiagonal of $e$. -/
lemma twoVarDiagonal_prime_pow {E : Type*} [AddCommMonoid E] (K : ℕ → ℕ → E)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    twoVarDiagonal K (p ^ e) = ∑ vu ∈ Finset.antidiagonal e, K (p ^ vu.1) (p ^ vu.2) := by
  rw [twoVarDiagonal_prime_pow_eq_sum_range K hp e,
    ← Nat.sum_antidiagonal_eq_sum_range_succ (fun v u ↦ K (p ^ v) (p ^ u)) e]

/-- For a separable product kernel $(l, k) \mapsto f(l) g(k)$ of one-variable arithmetic functions
$f, g : \mathrm{ArithmeticFunction}\,R$ over a semiring $R$, the two-variable diagonal divisor sum
coincides with their Dirichlet convolution $(f * g)(m)$. -/
theorem twoVarDiagonal_arithmeticFunction_mul {R : Type*} [Semiring R]
    (f g : ArithmeticFunction R) (m : ℕ) :
    twoVarDiagonal (fun l k ↦ f l * g k) m = (f * g) m :=
  ArithmeticFunction.mul_apply.symm

/-- For any function $f : \mathbb{N} \to R$ into a semiring $R$ that is multiplicative on positive
integers ($f(a b) = f(a) f(b)$ for $a, b \ne 0$) and any $m \in \mathbb{N}$, the diagonal divisor
sum of $(l, k) \mapsto f(l) f(k)$ at $m$ equals $\#\mathrm{divisors}(m) \cdot f(m)$. -/
theorem twoVarDiagonal_mul_self_of_mul {R : Type*} [Semiring R] {f : ℕ → R}
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a * f b) (m : ℕ) :
    twoVarDiagonal (fun l k ↦ f l * f k) m = #m.divisors • f m := by
  rw [twoVarDiagonal_eq_sum_divisors, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rcases Nat.mem_divisors.mp hd with ⟨hdvd, hm0⟩
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hdvd
  have hq0 : m / d ≠ 0 := fun hq ↦ hm0 (by rw [← Nat.mul_div_cancel' hdvd, hq, mul_zero])
  rw [← hmul d (m / d) hd0 hq0, Nat.mul_div_cancel' hdvd]

/-- For any multiplicative homomorphism $f$ from $\mathbb{N}$ into a semiring $R$ and any
$m \in \mathbb{N}$, the diagonal divisor sum of $(l, k) \mapsto f(l) f(k)$ at $m$ equals
$\#\mathrm{divisors}(m) \cdot f(m)$. -/
theorem twoVarDiagonal_monoidHom_mul_self {F R : Type*} [Semiring R] [FunLike F ℕ R]
    [MulHomClass F ℕ R] (f : F) (m : ℕ) :
    twoVarDiagonal (fun l k ↦ f l * f k) m = #m.divisors • f m :=
  twoVarDiagonal_mul_self_of_mul (fun a b _ _ ↦ map_mul f a b) m

end DiagonalSum

section DoubleSeries

open Finset Nat

/-- Regroups a convergent double series over $\mathbb{N}_+ \times \mathbb{N}_+$ in a topological
additive commutative monoid into the series of `EulerProduct.twoVarDiagonal` over
$\mathbb{N}_+$. -/
theorem hasSum_pnat_twoVarDiagonal_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {K : ℕ → ℕ → E} {a : E} (hK : HasSum (fun p : ℕ+ × ℕ+ ↦ K p.1 p.2) a) :
    HasSum (fun m : ℕ+ ↦ twoVarDiagonal K m) a :=
  hK.sum_divisorsAntidiagonal

/-- Regroups a convergent double series over $\mathbb{N}_+ \times \mathbb{N}_+$ in a topological
additive commutative monoid into the series of `EulerProduct.twoVarDiagonal` over
$\mathbb{N}$. -/
theorem hasSum_twoVarDiagonal_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {K : ℕ → ℕ → E} {a : E} (hK : HasSum (fun p : ℕ+ × ℕ+ ↦ K p.1 p.2) a) :
    HasSum (fun m : ℕ ↦ twoVarDiagonal K m) a :=
  (PNat.coe_injective.hasSum_iff fun m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact twoVarDiagonal_zero K
    · exact (hm ⟨⟨m, hm_pos⟩, rfl⟩).elim).mp (hasSum_pnat_twoVarDiagonal_of_hasSum hK)

/-- If $K : \mathbb{N} \to \mathbb{N} \to E$ into a seminormed additive commutative group $E$ is
norm-summable in $l \ge 1$ for each $f \ge 1$ and the resulting outer $f$-series of norms is
summable, then $(l, f) \mapsto \|K(l, f)\|$ is summable on $\mathbb{N}_+ \times \mathbb{N}_+$. -/
lemma summable_prod_pnat_norm_of_iterated {E : Type*} [SeminormedAddCommGroup E]
    {K : ℕ → ℕ → E}
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : E) else K l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : E) else K l f‖)) :
    Summable (fun x : ℕ+ × ℕ+ ↦ ‖K (x.1 : ℕ) (x.2 : ℕ)‖) := by
  have h_swap : Summable (fun x : ℕ+ × ℕ+ ↦ ‖K (x.2 : ℕ) (x.1 : ℕ)‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have h1 : ∀ f : ℕ+, Summable (fun l : ℕ+ ↦ ‖K (l : ℕ) (f : ℕ)‖) := fun f ↦ by
      have hf := (summable_pnat_iff_summable_nat).mpr (h_inner (f : ℕ) f.ne_zero)
      exact hf.congr fun l ↦ by simp [l.ne_zero]
    refine ⟨h1, (summable_pnat_iff_summable_nat.mpr h_outer).congr fun f ↦ ?_⟩
    simp only [f.ne_zero, ↓reduceIte]
    rw [← tsum_pnat_eq_tsum_of_eq_zero
      (f := fun l : ℕ ↦ ‖if l = 0 then (0 : E) else K l (f : ℕ)‖) (by simp)]
    exact tsum_congr fun l ↦ by simp [l.ne_zero]
  exact h_swap.prod_symm

/-- If $(l, f) \mapsto \|K(l, f)\|$ is summable on $\mathbb{N}_+ \times \mathbb{N}_+$ in a
seminormed additive commutative group, then the diagonal divisor sum
`EulerProduct.twoVarDiagonal` for $K$ is norm-summable on $\mathbb{N}$. -/
theorem summable_norm_twoVarDiagonal_of_prod_pnat {E : Type*} [SeminormedAddCommGroup E]
    {K : ℕ → ℕ → E} (hK : Summable (fun x : ℕ+ × ℕ+ ↦ ‖K (x.1 : ℕ) (x.2 : ℕ)‖)) :
    Summable (fun m : ℕ ↦ ‖twoVarDiagonal K m‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
    (hasSum_twoVarDiagonal_of_hasSum (K := fun l f ↦ ‖K l f‖) hK.hasSum).summable

/-- Under iterated norm-summability of $K$ in a seminormed additive commutative group,
`EulerProduct.twoVarDiagonal` for $K$ is norm-summable on $\mathbb{N}$. -/
theorem summable_norm_twoVarDiagonal {E : Type*} [SeminormedAddCommGroup E] {K : ℕ → ℕ → E}
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : E) else K l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : E) else K l f‖)) :
    Summable (fun m : ℕ ↦ ‖twoVarDiagonal K m‖) :=
  summable_norm_twoVarDiagonal_of_prod_pnat (summable_prod_pnat_norm_of_iterated h_inner h_outer)

/-- If $(l, f) \mapsto \|K(l, f)\|$ is summable on $\mathbb{N}_+ \times \mathbb{N}_+$, then the sum
of `EulerProduct.twoVarDiagonal` for $K$ at $m$ over $m \in \mathbb{N}$ equals the iterated double
series $\sum_{f \ge 1} \sum_{l \ge 1} K(l, f)$ in a complete normed additive commutative group. -/
theorem tsum_twoVarDiagonal_eq_tsum_tsum_of_prod_pnat {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {K : ℕ → ℕ → E}
    (hK : Summable (fun x : ℕ+ × ℕ+ ↦ ‖K (x.1 : ℕ) (x.2 : ℕ)‖)) :
    (∑' m : ℕ, twoVarDiagonal K m) =
      ∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K l f := by
  have hK_sum : Summable (fun x : ℕ+ × ℕ+ ↦ K (x.1 : ℕ) (x.2 : ℕ)) := hK.of_norm
  have h_lhs : (∑' m : ℕ, twoVarDiagonal K m) = ∑' x : ℕ+ × ℕ+, K (x.1 : ℕ) (x.2 : ℕ) :=
    (hasSum_twoVarDiagonal_of_hasSum hK_sum.hasSum).tsum_eq
  have h_comm : (∑' x : ℕ+ × ℕ+, K (x.1 : ℕ) (x.2 : ℕ)) =
      ∑' f : ℕ+, ∑' l : ℕ+, K (l : ℕ) (f : ℕ) := by
    rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq (fun x : ℕ+ × ℕ+ ↦ K (x.1 : ℕ) (x.2 : ℕ))]
    exact hK_sum.prod_symm.tsum_prod
  rw [h_lhs, h_comm, ← tsum_pnat_eq_tsum_of_eq_zero
    (f := fun f : ℕ ↦ if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K l f) (by simp)]
  refine tsum_congr fun f ↦ ?_
  simp only [f.ne_zero, ↓reduceIte]
  rw [← tsum_pnat_eq_tsum_of_eq_zero (f := fun l : ℕ ↦ if l = 0 then (0 : E) else K l (f : ℕ))
    (by simp)]
  exact tsum_congr fun l ↦ by simp [l.ne_zero]

/-- Under iterated norm-summability of $K$, the sum of `EulerProduct.twoVarDiagonal` for $K$ at $m$
over $m \in \mathbb{N}$ equals the iterated double series
$\sum_{f \ge 1} \sum_{l \ge 1} K(l, f)$ in a complete normed additive commutative group. -/
theorem tsum_twoVarDiagonal_eq_tsum_tsum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {K : ℕ → ℕ → E}
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : E) else K l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : E) else K l f‖)) :
    (∑' m : ℕ, twoVarDiagonal K m) =
      ∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K l f :=
  tsum_twoVarDiagonal_eq_tsum_tsum_of_prod_pnat
    (summable_prod_pnat_norm_of_iterated h_inner h_outer)

/-- For $p \ge 2$, norm-summability of $K$ on $\mathbb{N}_+ \times \mathbb{N}_+$ in a seminormed
additive commutative group implies norm-summability of $(v, u) \mapsto K(p^v, p^u)$ on
$\mathbb{N} \times \mathbb{N}$. -/
lemma summable_prod_prime_pow_norm {E : Type*} [SeminormedAddCommGroup E] {K : ℕ → ℕ → E}
    (hK : Summable (fun x : ℕ+ × ℕ+ ↦ ‖K (x.1 : ℕ) (x.2 : ℕ)‖)) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun vu : ℕ × ℕ ↦ ‖K (p ^ vu.1) (p ^ vu.2)‖) := by
  have hp_pos : 0 < p := by omega
  let ι : ℕ × ℕ → ℕ+ × ℕ+ :=
    fun vu ↦ (⟨p ^ vu.1, pow_pos hp_pos vu.1⟩, ⟨p ^ vu.2, pow_pos hp_pos vu.2⟩)
  have hι : Function.Injective ι := by
    rintro ⟨v₁, u₁⟩ ⟨v₂, u₂⟩ h
    exact Prod.ext (Nat.pow_right_injective hp (congr_arg PNat.val (congr_arg Prod.fst h)))
      (Nat.pow_right_injective hp (congr_arg PNat.val (congr_arg Prod.snd h)))
  exact hK.comp_injective hι

/-- For any prime $p$ and any $K : \mathbb{N} \to \mathbb{N} \to E$ into a complete normed additive
commutative group $E$ such that $(v, u) \mapsto \|K(p^v, p^u)\|$ is summable on
$\mathbb{N} \times \mathbb{N}$, the prime-power series $\sum_{e=0}^\infty g_K(p^e)$ equals
$\sum_{u=0}^\infty \sum_{v=0}^\infty K(p^v, p^u)$. -/
theorem tsum_twoVarDiagonal_prime_pow {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {K : ℕ → ℕ → E} {p : ℕ} (hp : p.Prime)
    (hp_sum : Summable (fun vu : ℕ × ℕ ↦ ‖K (p ^ vu.1) (p ^ vu.2)‖)) :
    (∑' e : ℕ, twoVarDiagonal K (p ^ e)) = ∑' u : ℕ, ∑' v : ℕ, K (p ^ v) (p ^ u) := by
  have h_sum : Summable (fun vu : ℕ × ℕ ↦ K (p ^ vu.1) (p ^ vu.2)) := hp_sum.of_norm
  have h_sigma :
      Summable (fun c : Σ e : ℕ, Finset.antidiagonal e ↦ K (p ^ c.2.1.1) (p ^ c.2.1.2)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr h_sum
  simp_rw [twoVarDiagonal_prime_pow K hp]
  have h1 : (∑' e : ℕ, ∑ vu ∈ Finset.antidiagonal e, K (p ^ vu.1) (p ^ vu.2)) =
      ∑' vu : ℕ × ℕ, K (p ^ vu.1) (p ^ vu.2) := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
      (fun vu : ℕ × ℕ ↦ K (p ^ vu.1) (p ^ vu.2))]
    simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply,
      h_sigma.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun e ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact ((Finset.antidiagonal e).sum_attach (fun vu ↦ K (p ^ vu.1) (p ^ vu.2))).symm
  rw [h1, ← (Equiv.prodComm ℕ ℕ).tsum_eq (fun vu : ℕ × ℕ ↦ K (p ^ vu.1) (p ^ vu.2))]
  exact h_sum.prod_symm.tsum_prod

/-- Two-variable Euler product theorem (`HasProd` form): if $K : \mathbb{N} \to \mathbb{N} \to R$
in a complete normed commutative ring $R$ satisfies $K(1, 1) = 1$, coprime multiplicativity
$K(l_1 l_2, f_1 f_2) = K(l_1, f_1) K(l_2, f_2)$ whenever $\gcd(l_1 f_1, l_2 f_2) = 1$ for
$l_1, f_1, l_2, f_2 \ge 1$, and iterated norm-summability, then the infinite product over primes
$p \in \mathrm{Nat.Primes}$ of $\sum_{u=0}^\infty \sum_{v=0}^\infty K(p^v, p^u)$ converges to
$\sum_{f=1}^\infty \sum_{l=1}^\infty K(l, f)$. -/
theorem twoVarEulerProduct_hasProd {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {K : ℕ → ℕ → R} (hK₁ : K 1 1 = 1)
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → K (l₁ * l₂) (f₁ * f₂) = K l₁ f₁ * K l₂ f₂)
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : R) else K l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : R) else K l f‖)) :
    HasProd (fun p : Nat.Primes ↦ ∑' u : ℕ, ∑' v : ℕ, K ((p : ℕ) ^ v) ((p : ℕ) ^ u))
      (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K l f) := by
  have hK_prod := summable_prod_pnat_norm_of_iterated h_inner h_outer
  have hg_sum := summable_norm_twoVarDiagonal_of_prod_pnat hK_prod
  have h_ep := EulerProduct.eulerProduct_hasProd (twoVarDiagonal_one_of_eq_one hK₁)
    (twoVarDiagonal_mul_of_coprime hmul) hg_sum (twoVarDiagonal_zero K)
  rw [tsum_twoVarDiagonal_eq_tsum_tsum_of_prod_pnat hK_prod] at h_ep
  exact h_ep.congr_fun fun p ↦ (tsum_twoVarDiagonal_prime_pow p.2
    (summable_prod_prime_pow_norm hK_prod p.2.two_le)).symm

/-- Two-variable Euler product theorem (topological infinite-product equality form): if
$K : \mathbb{N} \to \mathbb{N} \to R$ in a complete normed commutative ring $R$ satisfies
$K(1, 1) = 1$, coprime multiplicativity $K(l_1 l_2, f_1 f_2) = K(l_1, f_1) K(l_2, f_2)$ whenever
$\gcd(l_1 f_1, l_2 f_2) = 1$ for $l_1, f_1, l_2, f_2 \ge 1$, and iterated norm-summability, then
$\sum_{f=1}^\infty \sum_{l=1}^\infty K(l, f) =
\prod_p \sum_{u=0}^\infty \sum_{v=0}^\infty K(p^v, p^u)$. -/
theorem twoVarEulerProduct_tprod {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {K : ℕ → ℕ → R} (hK₁ : K 1 1 = 1)
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → K (l₁ * l₂) (f₁ * f₂) = K l₁ f₁ * K l₂ f₂)
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : R) else K l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : R) else K l f‖)) :
    (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K l f) =
      ∏' p : Nat.Primes, ∑' u : ℕ, ∑' v : ℕ, K ((p : ℕ) ^ v) ((p : ℕ) ^ u) :=
  (twoVarEulerProduct_hasProd hK₁ hmul h_inner h_outer).tprod_eq.symm

end DoubleSeries

section ScaledProduct

open Nat

/-- For any prime $q$ and element $c$ of a topological commutative monoid $M$, the infinite product
over primes $p$ of the factor equal to $c$ at $p = q$ and $1$ otherwise converges to $c$. -/
lemma hasProd_primes_ite_scalar {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {q : ℕ} (hq : q.Prime) (c : M) :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ) = q then c else 1) c := by
  let p₀ : Nat.Primes := ⟨q, hq⟩
  have h_eq : (fun p : Nat.Primes ↦ if (p : ℕ) = q then c else 1) =
      fun p : Nat.Primes ↦ if p = p₀ then c else 1 := by
    ext p
    have hp : (p : ℕ) = q ↔ p = p₀ := ⟨fun h ↦ Subtype.ext h, fun h ↦ by subst h; rfl⟩
    simp [hp]
  rw [h_eq]
  simpa using hasProd_ite_eq p₀ c

/-- In a Hausdorff topological commutative monoid $M$, for any prime $q$,
$\prod_p (\text{if } p = q \text{ then } c \text{ else } 1) = c$. -/
lemma tprod_primes_ite_scalar {M : Type*} [CommMonoid M] [TopologicalSpace M] [T2Space M]
    {q : ℕ} (hq : q.Prime) (c : M) :
    (∏' p : Nat.Primes, if (p : ℕ) = q then c else 1) = c :=
  (hasProd_primes_ite_scalar hq c).tprod_eq

/-- For any $c$ in a topological commutative monoid $M$, the infinite product over primes $p$ of
the factor equal to $c$ at $p = 2$ and $1$ otherwise converges to $c$. -/
lemma hasProd_primes_ite_two_scalar {M : Type*} [CommMonoid M] [TopologicalSpace M] (c : M) :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ) = 2 then c else 1) c :=
  hasProd_primes_ite_scalar Nat.prime_two c

/-- In a Hausdorff topological commutative monoid $M$,
$\prod_p (\text{if } p = 2 \text{ then } c \text{ else } 1) = c$. -/
lemma tprod_primes_ite_two_scalar {M : Type*} [CommMonoid M] [TopologicalSpace M] [T2Space M]
    (c : M) :
    (∏' p : Nat.Primes, if (p : ℕ) = 2 then c else 1) = c :=
  tprod_primes_ite_scalar Nat.prime_two c

/-- Scaled two-variable Euler product theorem (`HasProd` form) at an arbitrary prime $q$: if
$K_0 : \mathbb{N} \to \mathbb{N} \to \mathbb{K}$ into a complete normed field $\mathbb{K}$ and
$c \in \mathbb{K} \setminus \{0\}$ satisfy $K_0(1, 1) = c$,
$c \cdot K_0(l_1 l_2, f_1 f_2) = K_0(l_1, f_1) K_0(l_2, f_2)$ for coprime $l_1 f_1$ and $l_2 f_2$
with $l_1, f_1, l_2, f_2 \ge 1$, and iterated norm-summability, then the product over primes $p$ of
$\sum_{u, v} K_0(q^v, q^u)$ (at $p = q$) and $\sum_{u, v} K_0(p^v, p^u) / c$ (at $p \ne q$)
converges to $\sum_{f \ge 1} \sum_{l \ge 1} K_0(l, f)$. -/
theorem twoVarEulerProduct_hasProd_of_scaled_prime {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : ℕ} (hq : q.Prime) {K₀ : ℕ → ℕ → 𝕜} {c : 𝕜} (hc : c ≠ 0) (hK₁ : K₀ 1 1 = c)
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → c * K₀ (l₁ * l₂) (f₁ * f₂) = K₀ l₁ f₁ * K₀ l₂ f₂)
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : 𝕜) else K₀ l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : 𝕜) else K₀ l f‖)) :
    HasProd (fun p : Nat.Primes ↦
      if (p : ℕ) = q then ∑' u : ℕ, ∑' v : ℕ, K₀ (q ^ v) (q ^ u)
      else ∑' u : ℕ, ∑' v : ℕ, K₀ ((p : ℕ) ^ v) ((p : ℕ) ^ u) / c)
      (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K₀ l f) := by
  let K : ℕ → ℕ → 𝕜 := fun l f ↦ K₀ l f / c
  have hK_one : K 1 1 = 1 := by simp [K, hK₁, div_self hc]
  have hK_mul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → K (l₁ * l₂) (f₁ * f₂) = K l₁ f₁ * K l₂ f₂ := by
    intro l₁ f₁ l₂ f₂ hl₁ hf₁ hl₂ hf₂ hcop
    dsimp only [K]
    rw [← mul_div_mul_left (K₀ (l₁ * l₂) (f₁ * f₂)) c hc, hmul hl₁ hf₁ hl₂ hf₂ hcop]
    ring
  have h_norm_div : ∀ (f l : ℕ),
      ‖if l = 0 then (0 : 𝕜) else K l f‖ = ‖if l = 0 then (0 : 𝕜) else K₀ l f‖ / ‖c‖ := by
    intro f l
    by_cases hl : l = 0 <;> simp [K, hl]
  have hK_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : 𝕜) else K l f‖) := by
    intro f hf
    simp_rw [h_norm_div f]
    exact (h_inner f hf).div_const ‖c‖
  have hK_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : 𝕜) else K l f‖) := by
    refine (h_outer.div_const ‖c‖).congr fun f ↦ ?_
    by_cases hf : f = 0 <;> simp [hf, h_norm_div, tsum_div_const]
  have h_prod := (hasProd_primes_ite_scalar hq c).mul
    (twoVarEulerProduct_hasProd hK_one hK_mul hK_inner hK_outer)
  have h_rhs : c * (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K l f) =
      ∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K₀ l f := by
    rw [← tsum_mul_left]
    refine tsum_congr fun f ↦ ?_
    by_cases hf : f = 0
    · simp [hf]
    · simp only [hf, ↓reduceIte, ← tsum_mul_left]
      exact tsum_congr fun l ↦ by by_cases hl : l = 0 <;> simp [hl, K, mul_div_cancel₀ _ hc]
  rw [h_rhs] at h_prod
  refine h_prod.congr_fun fun p ↦ ?_
  by_cases hp : (p : ℕ) = q
  · simp only [hp, ↓reduceIte, K, ← tsum_mul_left]
    exact tsum_congr fun _ ↦ tsum_congr fun _ ↦ (mul_div_cancel₀ _ hc).symm
  · simp [hp, K]

/-- Scaled two-variable Euler product theorem (topological infinite-product equality form) at an
arbitrary prime $q$ over a complete normed field $\mathbb{K}$: under $K_0(1, 1) = c \ne 0$,
$c$-scaled coprime multiplicativity, and iterated norm-summability, the double series equals the
infinite product over primes $p$ of $\sum_{u, v} K_0(q^v, q^u)$ at $p = q$ and
$\sum_{u, v} K_0(p^v, p^u) / c$ at $p \ne q$. -/
theorem twoVarEulerProduct_tprod_of_scaled_prime {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : ℕ} (hq : q.Prime) {K₀ : ℕ → ℕ → 𝕜} {c : 𝕜} (hc : c ≠ 0) (hK₁ : K₀ 1 1 = c)
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → c * K₀ (l₁ * l₂) (f₁ * f₂) = K₀ l₁ f₁ * K₀ l₂ f₂)
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : 𝕜) else K₀ l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : 𝕜) else K₀ l f‖)) :
    (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K₀ l f) =
      ∏' p : Nat.Primes,
        if (p : ℕ) = q then ∑' u : ℕ, ∑' v : ℕ, K₀ (q ^ v) (q ^ u)
        else ∑' u : ℕ, ∑' v : ℕ, K₀ ((p : ℕ) ^ v) ((p : ℕ) ^ u) / c :=
  (twoVarEulerProduct_hasProd_of_scaled_prime hq hc hK₁ hmul h_inner h_outer).tprod_eq.symm

/-- Scaled two-variable Euler product theorem (`HasProd` form) with unnormalized factor at $p = 2$:
if $K_0 : \mathbb{N} \to \mathbb{N} \to \mathbb{K}$ into a complete normed field $\mathbb{K}$ and
$c \in \mathbb{K} \setminus \{0\}$ satisfy $K_0(1, 1) = c$,
$c \cdot K_0(l_1 l_2, f_1 f_2) = K_0(l_1, f_1) K_0(l_2, f_2)$ for coprime $l_1 f_1$ and $l_2 f_2$
with $l_1, f_1, l_2, f_2 \ge 1$, and iterated norm-summability, then the product over primes $p$ of
$\sum_{u, v} K_0(2^v, 2^u)$ (at $p = 2$) and $\sum_{u, v} K_0(p^v, p^u) / c$ (at $p \ne 2$)
converges to $\sum_{f \ge 1} \sum_{l \ge 1} K_0(l, f)$. -/
theorem twoVarEulerProduct_hasProd_of_scaled {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {K₀ : ℕ → ℕ → 𝕜} {c : 𝕜} (hc : c ≠ 0) (hK₁ : K₀ 1 1 = c)
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → c * K₀ (l₁ * l₂) (f₁ * f₂) = K₀ l₁ f₁ * K₀ l₂ f₂)
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : 𝕜) else K₀ l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : 𝕜) else K₀ l f‖)) :
    HasProd (fun p : Nat.Primes ↦
      if (p : ℕ) = 2 then ∑' u : ℕ, ∑' v : ℕ, K₀ (2 ^ v) (2 ^ u)
      else ∑' u : ℕ, ∑' v : ℕ, K₀ ((p : ℕ) ^ v) ((p : ℕ) ^ u) / c)
      (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K₀ l f) :=
  twoVarEulerProduct_hasProd_of_scaled_prime Nat.prime_two hc hK₁ hmul h_inner h_outer

/-- Scaled two-variable Euler product theorem (topological infinite-product equality form) with
unnormalized factor at $p = 2$ over a complete normed field $\mathbb{K}$: under $K_0(1, 1) = c \ne
0$, $c$-scaled coprime multiplicativity, and iterated norm-summability, the double series equals
the infinite product over primes $p$ of $\sum_{u, v} K_0(2^v, 2^u)$ at $p = 2$ and
$\sum_{u, v} K_0(p^v, p^u) / c$ at $p \ne 2$. -/
theorem twoVarEulerProduct_tprod_of_scaled {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {K₀ : ℕ → ℕ → 𝕜} {c : 𝕜} (hc : c ≠ 0) (hK₁ : K₀ 1 1 = c)
    (hmul : ∀ {l₁ f₁ l₂ f₂ : ℕ}, l₁ ≠ 0 → f₁ ≠ 0 → l₂ ≠ 0 → f₂ ≠ 0 →
      Nat.Coprime (l₁ * f₁) (l₂ * f₂) → c * K₀ (l₁ * l₂) (f₁ * f₂) = K₀ l₁ f₁ * K₀ l₂ f₂)
    (h_inner : ∀ f : ℕ, f ≠ 0 → Summable (fun l : ℕ ↦ ‖if l = 0 then (0 : 𝕜) else K₀ l f‖))
    (h_outer : Summable (fun f : ℕ ↦
      if f = 0 then (0 : ℝ) else ∑' l : ℕ, ‖if l = 0 then (0 : 𝕜) else K₀ l f‖)) :
    (∑' f : ℕ, if f = 0 then 0 else ∑' l : ℕ, if l = 0 then 0 else K₀ l f) =
      ∏' p : Nat.Primes,
        if (p : ℕ) = 2 then ∑' u : ℕ, ∑' v : ℕ, K₀ (2 ^ v) (2 ^ u)
        else ∑' u : ℕ, ∑' v : ℕ, K₀ ((p : ℕ) ^ v) ((p : ℕ) ^ u) / c :=
  twoVarEulerProduct_tprod_of_scaled_prime Nat.prime_two hc hK₁ hmul h_inner h_outer

end ScaledProduct

section ChineseRemainderSum

open Finset Nat

/-- Chinese Remainder Theorem factorization on `Finset.range` at $M_1 M_2$: for any coprime
$M_1, M_2 \in \mathbb{N}$ and any functions $g_1, g_2 : \mathbb{N} \to R$ into a commutative
semiring $R$,
$\sum_{a < M_1 M_2} g_1(a \bmod M_1) g_2(a \bmod M_2) =
(\sum_{a_1 < M_1} g_1(a_1)) (\sum_{a_2 < M_2} g_2(a_2))$. -/
theorem sum_range_mul_mod_of_coprime {R : Type*} [CommSemiring R] {M₁ M₂ : ℕ}
    (hcop : Nat.Coprime M₁ M₂) (g₁ g₂ : ℕ → R) :
    (∑ a ∈ Finset.range (M₁ * M₂), g₁ (a % M₁) * g₂ (a % M₂)) =
      (∑ a₁ ∈ Finset.range M₁, g₁ a₁) * (∑ a₂ ∈ Finset.range M₂, g₂ a₂) := by
  by_cases hM₁ : M₁ = 0
  · subst hM₁; simp
  by_cases hM₂ : M₂ = 0
  · subst hM₂; simp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun a ↦ (a % M₁, a % M₂))
    (fun p ↦ (Nat.chineseRemainder hcop p.1 p.2).val) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt a (Nat.pos_of_ne_zero hM₁), Nat.mod_lt a (Nat.pos_of_ne_zero hM₂)⟩
  · intro p _
    simp only [Finset.mem_range]
    exact Nat.chineseRemainder_lt_mul hcop p.1 p.2 hM₁ hM₂
  · intro a ha
    have ha_lt : a < M₁ * M₂ := Finset.mem_range.mp ha
    have hcr_lt : (Nat.chineseRemainder hcop (a % M₁) (a % M₂)).val < M₁ * M₂ :=
      Nat.chineseRemainder_lt_mul hcop (a % M₁) (a % M₂) hM₁ hM₂
    have hmod : a ≡ (Nat.chineseRemainder hcop (a % M₁) (a % M₂)).val [MOD M₁ * M₂] :=
      Nat.chineseRemainder_modEq_unique hcop
        (Nat.mod_modEq a M₁).symm (Nat.mod_modEq a M₂).symm
    exact hmod.symm.eq_of_lt_of_lt hcr_lt ha_lt
  · rintro ⟨a₁, a₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have h1 := (Nat.chineseRemainder hcop a₁ a₂).prop.1
    have h2 := (Nat.chineseRemainder hcop a₁ a₂).prop.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.1] at h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.2] at h2
    exact Prod.ext h1 h2

/-- Chinese Remainder Theorem factorization for periodic functions on `Finset.range` at $M_1 M_2$:
if $\gcd(M_1, M_2) = 1$, $g_1(a \bmod M_1) = g_1(a)$, and $g_2(a \bmod M_2) = g_2(a)$ for all
$a \in \mathbb{N}$, then
$\sum_{a < M_1 M_2} g_1(a) g_2(a) = (\sum_{a_1 < M_1} g_1(a_1)) (\sum_{a_2 < M_2} g_2(a_2))$. -/
theorem sum_range_mul_of_coprime_of_periodic {R : Type*} [CommSemiring R] {M₁ M₂ : ℕ}
    (hcop : Nat.Coprime M₁ M₂) {g₁ g₂ : ℕ → R}
    (hg₁ : ∀ a : ℕ, g₁ (a % M₁) = g₁ a) (hg₂ : ∀ a : ℕ, g₂ (a % M₂) = g₂ a) :
    (∑ a ∈ Finset.range (M₁ * M₂), g₁ a * g₂ a) =
      (∑ a₁ ∈ Finset.range M₁, g₁ a₁) * (∑ a₂ ∈ Finset.range M₂, g₂ a₂) := by
  rw [← sum_range_mul_mod_of_coprime hcop g₁ g₂]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hg₁ a, hg₂ a]

end ChineseRemainderSum

section Examples

open Finset

/-- Concrete evaluation witness on $\mathbb{Z}$: at $m = 6$, the two-variable diagonal divisor sum
of $(l, f) \mapsto (l : \mathbb{Z}) + (f : \mathbb{Z})$ over the divisor pairs
$(1, 6), (2, 3), (3, 2), (6, 1)$ equals $24$. -/
theorem twoVarDiagonal_int_add_six :
    twoVarDiagonal (fun l f ↦ (l : ℤ) + (f : ℤ)) 6 = 24 := by
  decide

/-- Concrete evaluation witness on $\mathbb{Z}$ for `EulerProduct.sum_range_mul_mod_of_coprime` at
coprime moduli $M_1 = 2$ and $M_2 = 3$ ($M_1 M_2 = 6$). -/
theorem sum_range_mul_mod_int_six :
    (∑ a ∈ Finset.range 6, ((a % 2 : ℕ) + 1 : ℤ) * ((a % 3 : ℕ) - 2 : ℤ)) = -9 := by
  have hcop : Nat.Coprime 2 3 := by decide
  have h := sum_range_mul_mod_of_coprime hcop (fun a ↦ (a : ℤ) + 1) (fun a ↦ (a : ℤ) - 2)
  norm_num at h ⊢
  exact h

end Examples

end EulerProduct
