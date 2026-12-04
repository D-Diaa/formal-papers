module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Quotient and Dilation Möbius Inversion and Coprime Floor Triangles

This module develops Möbius inversion for integer-quotient transforms
$G(n) = \sum_{d=1}^n F(\lfloor n / d \rfloor)$ and real-dilation transforms
$G(x) = \sum_{m=1}^{\lfloor x \rfloor} F(x / m)$ with values in an arbitrary additive commutative
group, constructs the integer lattice floor triangle
$\mathcal{T}_N(x) = \{(a, q) \in \mathbb{N}^2 : 1 \le q \le N,\; 1 \le a \le \lfloor q x \rfloor\}$
and its coprime Farey subtriangle $\mathcal{T}_N^*(x)$ of reduced pairs $\gcd(a, q) = 1$, proves
greatest-common-divisor stratification and Möbius inversion for scale-invariant weights on
$\mathcal{T}_N(x)$, and establishes the exact fractional-part discrepancy formula and uniform
harmonic and logarithmic discrepancy bounds for $|\mathcal{T}_N^*(x)| - x |\mathcal{T}_N^*(1)|$.

## Main declarations

- `ArithmeticFunction.eq_sum_Icc_moebius_smul_div`,
  `ArithmeticFunction.eq_sum_Icc_div_of_moebius`,
  `ArithmeticFunction.sum_Icc_div_eq_iff_moebius`,
  `ArithmeticFunction.sum_Icc_div_eq_iff_moebius_of_zero`,
  `ArithmeticFunction.sum_Icc_div_eq_iff_moebius_mul`: Möbius inversion for integer-quotient sums
  over `{1, …, n}` in additive commutative groups and rings, together with the zero-anchored
  all-`ℕ` equivalence.
- `ArithmeticFunction.eq_sum_Icc_floor_moebius_smul_div`,
  `ArithmeticFunction.eq_sum_Icc_floor_div_of_moebius`,
  `ArithmeticFunction.sum_Icc_floor_div_eq_iff_moebius`,
  `ArithmeticFunction.sum_Icc_floor_div_eq_iff_moebius_mul`: Möbius inversion for real-dilation
  sums over `{1, …, ⌊x⌋₊}` for `1 ≤ x`.
- `ArithmeticFunction.sum_Icc_moebius_mul_div_eq_one`,
  `ArithmeticFunction.sum_Icc_floor_moebius_mul_floor_div_eq_one`: the Meissel–Möbius identities
  $\sum_{d=1}^N \mu(d) \lfloor N / d \rfloor = 1$ for $1 \le N$ and
  $\sum_{m=1}^{\lfloor x \rfloor} \mu(m) \lfloor x / m \rfloor = 1$ for $1 \le x$.
- `Nat.floorPairs`, `Nat.coprimeFloorPairs`: the lattice floor triangle $\mathcal{T}_N(x)$ and its
  coprime Farey subtriangle $\mathcal{T}_N^*(x)$, with membership, monotonicity, cardinality, and
  concrete separation APIs.
- `Nat.sum_floorPairs_eq_sum_Icc_coprimeFloorPairs`,
  `Nat.sum_coprimeFloorPairs_eq_sum_moebius_floorPairs`: greatest-common-divisor stratification and
  Möbius inversion for scale-invariant weights $w(d a, d q) = w(a, q)$.
- `Nat.sum_Icc_card_coprimeFloorPairs`, `Nat.intCast_card_coprimeFloorPairs`,
  `Nat.card_coprimeFloorPairs_one`: cardinality specializations and totient sum evaluation at
  $x = 1$.
- `Nat.card_coprimeFloorPairs_sub_mul_one`,
  `Nat.abs_card_coprimeFloorPairs_sub_mul_one_le_harmonic`,
  `Nat.abs_card_coprimeFloorPairs_sub_mul_one_le_log`: exact fractional-part discrepancy identity
  and uniform bounds $N H_N$ and $N (\log N + 1)$ for $x \ge 0$.
-/

public section

open scoped Finset

namespace ArithmeticFunction

open scoped Moebius zeta

/-! ### Quotient and real-dilation Möbius inversion -/

section Helpers

private lemma sum_Icc_sum_Icc_div {M : Type*} [AddCommMonoid M] (N : ℕ) (Φ : ℕ → ℕ → M) :
    ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), Φ d k =
      ∑ c ∈ Finset.Icc 1 N, ∑ d ∈ c.divisors, Φ d (c / d) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1 * p.2, p.1⟩)
    (fun q _ ↦ ⟨q.2, q.1 / q.2⟩)
    (fun ⟨d, k⟩ hp ↦ ?_)
    (fun ⟨c, d⟩ hq ↦ ?_)
    (fun ⟨d, k⟩ hp ↦ ?_)
    (fun ⟨c, d⟩ hq ↦ ?_)
    (fun ⟨d, k⟩ hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hd1, _⟩, ⟨hk1, hkd⟩⟩
    have hmul_le : d * k ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd1).mp hkd
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity), hmul_le⟩, ⟨⟨k, rfl⟩, by positivity⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hc1, hcN⟩, ⟨hdvd, _⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hc1
    have hd_le_c : d ≤ c := Nat.le_of_dvd hc1 hdvd
    exact ⟨⟨hd_pos, hd_le_c.trans hcN⟩, ⟨Nat.div_pos hd_le_c hd_pos, Nat.div_le_div_right hcN⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right k hp.1.1))
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) HEq.rfl
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rw [Nat.mul_div_right k hp.1.1]

private lemma sum_divisors_moebius (c : ℕ) :
    ∑ d ∈ c.divisors, μ d = if c = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma sum_divisors_moebius_div (c : ℕ) :
    ∑ d ∈ c.divisors, μ (c / d) = if c = 1 then 1 else 0 := by
  rw [← Nat.sum_divisorsAntidiagonal' (f := fun x _ ↦ μ x),
    Nat.sum_divisorsAntidiagonal (f := fun x _ ↦ μ x), sum_divisors_moebius]

private lemma sum_Icc_divisors_smul_eq {M : Type*} [AddCommGroup M] {N : ℕ} (hN : 1 ≤ N)
    (α : ℕ → ℕ → ℤ) (hα : ∀ c : ℕ, ∑ d ∈ c.divisors, α d (c / d) = if c = 1 then 1 else 0)
    (H : ℕ → M) :
    ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), α d k • H (d * k) = H 1 := by
  rw [sum_Icc_sum_Icc_div]
  calc
    ∑ c ∈ Finset.Icc 1 N, ∑ d ∈ c.divisors, α d (c / d) • H (d * (c / d))
      = ∑ c ∈ Finset.Icc 1 N, (∑ d ∈ c.divisors, α d (c / d)) • H c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun d hd ↦ by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = ∑ c ∈ Finset.Icc 1 N, (if c = 1 then (1 : ℤ) else 0) • H c := by simp_rw [hα]
    _ = H 1 := by
        have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
        rw [Finset.sum_eq_single 1 (fun c _ hc1 ↦ by simp [hc1]) (fun hnot ↦ absurd h1 hnot)]
        simp

end Helpers

section QuotientGroup

variable {M : Type*} [AddCommGroup M]

/-- Integer-quotient Möbius inversion (forward direction): if
$G(n) = \sum_{d=1}^n F(\lfloor n / d \rfloor)$ for every $n \ge 1$, then
$F(n) = \sum_{d=1}^n \mu(d) \cdot G(\lfloor n / d \rfloor)$ for every $n \ge 1$. -/
theorem eq_sum_Icc_moebius_smul_div {F G : ℕ → M}
    (hG : ∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ Finset.Icc 1 n, F (n / d)) {n : ℕ} (hn : 1 ≤ n) :
    F n = ∑ d ∈ Finset.Icc 1 n, μ d • G (n / d) := by
  symm
  calc
    ∑ d ∈ Finset.Icc 1 n, μ d • G (n / d)
      = ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / d), μ d • F (n / (d * k)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_Icc] at hd
        rw [hG (n / d) (Nat.div_pos hd.2 hd.1), Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.div_div_eq_div_mul]
    _ = F (n / 1) :=
        sum_Icc_divisors_smul_eq hn (fun d _ ↦ μ d) sum_divisors_moebius (fun c ↦ F (n / c))
    _ = F n := by rw [Nat.div_one]

/-- Integer-quotient Möbius inversion (converse direction): if
$F(n) = \sum_{d=1}^n \mu(d) \cdot G(\lfloor n / d \rfloor)$ for every $n \ge 1$, then
$G(n) = \sum_{d=1}^n F(\lfloor n / d \rfloor)$ for every $n \ge 1$. -/
theorem eq_sum_Icc_div_of_moebius {F G : ℕ → M}
    (hF : ∀ n : ℕ, 1 ≤ n → F n = ∑ d ∈ Finset.Icc 1 n, μ d • G (n / d)) {n : ℕ} (hn : 1 ≤ n) :
    G n = ∑ d ∈ Finset.Icc 1 n, F (n / d) := by
  symm
  calc
    ∑ d ∈ Finset.Icc 1 n, F (n / d)
      = ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / d), μ k • G (n / (d * k)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_Icc] at hd
        rw [hF (n / d) (Nat.div_pos hd.2 hd.1)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.div_div_eq_div_mul]
    _ = G (n / 1) :=
        sum_Icc_divisors_smul_eq hn (fun _ k ↦ μ k) sum_divisors_moebius_div (fun c ↦ G (n / c))
    _ = G n := by rw [Nat.div_one]

/-- Full Möbius inversion equivalence for integer-quotient transforms on $\{n \in \mathbb{N} :
1 \le n\}$ with values in an additive commutative group. -/
theorem sum_Icc_div_eq_iff_moebius {F G : ℕ → M} :
    (∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ Finset.Icc 1 n, F (n / d)) ↔
      (∀ n : ℕ, 1 ≤ n → F n = ∑ d ∈ Finset.Icc 1 n, μ d • G (n / d)) :=
  ⟨fun hG _ hn ↦ eq_sum_Icc_moebius_smul_div hG hn,
    fun hF _ hn ↦ eq_sum_Icc_div_of_moebius hF hn⟩

/-- Zero-anchored Möbius inversion equivalence on all of $\mathbb{N}$: when $F(0) = 0$ and
$G(0) = 0$, the quotient transform identity holds for every $n \in \mathbb{N}$ if and only if its
Möbius-inverted counterpart holds for every $n \in \mathbb{N}$. -/
theorem sum_Icc_div_eq_iff_moebius_of_zero {F G : ℕ → M} (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    (∀ n : ℕ, G n = ∑ d ∈ Finset.Icc 1 n, F (n / d)) ↔
      (∀ n : ℕ, F n = ∑ d ∈ Finset.Icc 1 n, μ d • G (n / d)) := by
  constructor
  · intro hG n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hF0]
    · exact eq_sum_Icc_moebius_smul_div (fun m _ ↦ hG m) (Nat.one_le_iff_ne_zero.mpr hn0)
  · intro hF n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hG0]
    · exact eq_sum_Icc_div_of_moebius (fun m _ ↦ hF m) (Nat.one_le_iff_ne_zero.mpr hn0)

/-- Real-dilation Möbius inversion (forward direction): if
$G(x) = \sum_{m=1}^{\lfloor x \rfloor} F(x / m)$ for every real $x \ge 1$, then
$F(x) = \sum_{m=1}^{\lfloor x \rfloor} \mu(m) \cdot G(x / m)$ for every real $x \ge 1$. -/
theorem eq_sum_Icc_floor_moebius_smul_div {F G : ℝ → M}
    (hG : ∀ x : ℝ, 1 ≤ x → G x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, F (x / (m : ℝ)))
    {x : ℝ} (hx : 1 ≤ x) :
    F x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, μ m • G (x / (m : ℝ)) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hfloor1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  symm
  calc
    ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, μ d • G (x / (d : ℝ))
      = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          ∑ k ∈ Finset.Icc 1 (⌊x⌋₊ / d), μ d • F (x / ((d * k : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_Icc] at hd
        have hxd : 1 ≤ x / (d : ℝ) := (one_le_div (Nat.cast_pos.mpr hd.1)).mpr
          ((Nat.cast_le.mpr hd.2).trans (Nat.floor_le hx0))
        rw [hG (x / (d : ℝ)) hxd, Nat.floor_div_natCast, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [div_div, ← Nat.cast_mul]
    _ = F (x / ((1 : ℕ) : ℝ)) :=
        sum_Icc_divisors_smul_eq hfloor1 (fun d _ ↦ μ d) sum_divisors_moebius
          (fun c ↦ F (x / (c : ℝ)))
    _ = F x := by simp

/-- Real-dilation Möbius inversion (converse direction): if
$F(x) = \sum_{m=1}^{\lfloor x \rfloor} \mu(m) \cdot G(x / m)$ for every real $x \ge 1$, then
$G(x) = \sum_{m=1}^{\lfloor x \rfloor} F(x / m)$ for every real $x \ge 1$. -/
theorem eq_sum_Icc_floor_div_of_moebius {F G : ℝ → M}
    (hF : ∀ x : ℝ, 1 ≤ x → F x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, μ m • G (x / (m : ℝ)))
    {x : ℝ} (hx : 1 ≤ x) :
    G x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, F (x / (m : ℝ)) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hfloor1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  symm
  calc
    ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, F (x / (d : ℝ))
      = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          ∑ k ∈ Finset.Icc 1 (⌊x⌋₊ / d), μ k • G (x / ((d * k : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_Icc] at hd
        have hxd : 1 ≤ x / (d : ℝ) := (one_le_div (Nat.cast_pos.mpr hd.1)).mpr
          ((Nat.cast_le.mpr hd.2).trans (Nat.floor_le hx0))
        rw [hF (x / (d : ℝ)) hxd, Nat.floor_div_natCast]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [div_div, ← Nat.cast_mul]
    _ = G (x / ((1 : ℕ) : ℝ)) :=
        sum_Icc_divisors_smul_eq hfloor1 (fun _ k ↦ μ k) sum_divisors_moebius_div
          (fun c ↦ G (x / (c : ℝ)))
    _ = G x := by simp

/-- Full Möbius inversion equivalence for real-dilation transforms on $[1, \infty)$ with values in
an additive commutative group. -/
theorem sum_Icc_floor_div_eq_iff_moebius {F G : ℝ → M} :
    (∀ x : ℝ, 1 ≤ x → G x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, F (x / (m : ℝ))) ↔
      (∀ x : ℝ, 1 ≤ x → F x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, μ m • G (x / (m : ℝ))) :=
  ⟨fun hG _ hx ↦ eq_sum_Icc_floor_moebius_smul_div hG hx,
    fun hF _ hx ↦ eq_sum_Icc_floor_div_of_moebius hF hx⟩

end QuotientGroup

section QuotientRing

variable {R : Type*} [NonAssocRing R]

/-- Ring-valued Möbius inversion equivalence for integer-quotient transforms on
$\{n \in \mathbb{N} : 1 \le n\}$. -/
theorem sum_Icc_div_eq_iff_moebius_mul {F G : ℕ → R} :
    (∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ Finset.Icc 1 n, F (n / d)) ↔
      (∀ n : ℕ, 1 ≤ n → F n = ∑ d ∈ Finset.Icc 1 n, (μ d : R) * G (n / d)) := by
  simp_rw [← zsmul_eq_mul]
  exact sum_Icc_div_eq_iff_moebius

/-- Ring-valued Möbius inversion equivalence for real-dilation transforms on $[1, \infty)$. -/
theorem sum_Icc_floor_div_eq_iff_moebius_mul {F G : ℝ → R} :
    (∀ x : ℝ, 1 ≤ x → G x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, F (x / (m : ℝ))) ↔
      (∀ x : ℝ, 1 ≤ x → F x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (μ m : R) * G (x / (m : ℝ))) := by
  simp_rw [← zsmul_eq_mul]
  exact sum_Icc_floor_div_eq_iff_moebius

end QuotientRing

section MeisselMoebius

/-- The Meissel–Möbius integer quotient identity: for every integer $N \ge 1$,
$\sum_{d=1}^N \mu(d) \lfloor N / d \rfloor = 1$. -/
theorem sum_Icc_moebius_mul_div_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, μ d * ((N / d : ℕ) : ℤ) = 1 := by
  have h := eq_sum_Icc_moebius_smul_div (F := fun _ ↦ (1 : ℤ)) (G := fun n ↦ (n : ℤ))
    (fun n _ ↦ by simp) hN
  simpa only [zsmul_eq_mul, Int.cast_id] using h.symm

/-- The real Meissel–Möbius floor identity: for every real number $x \ge 1$,
$\sum_{m=1}^{\lfloor x \rfloor} \mu(m) \lfloor x / m \rfloor = 1$. -/
theorem sum_Icc_floor_moebius_mul_floor_div_eq_one {x : ℝ} (hx : 1 ≤ x) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, μ m * (⌊x / (m : ℝ)⌋₊ : ℤ) = 1 := by
  simp_rw [Nat.floor_div_natCast]
  exact sum_Icc_moebius_mul_div_eq_one (Nat.le_floor (by exact_mod_cast hx))

end MeisselMoebius

end ArithmeticFunction

namespace Nat

/-! ### Lattice floor triangles and coprime Farey floor triangles -/

section FloorTriangleDefs

private lemma card_biUnion_map_prod_mk (s : Finset ℕ) (t : ℕ → Finset ℕ) :
    #(s.biUnion fun q ↦ (t q).map ⟨fun a ↦ (a, q), fun _ _ h ↦ (Prod.mk.inj h).1⟩) =
      ∑ q ∈ s, #(t q) := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun q _ ↦ Finset.card_map _
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨a₁, _, rfl⟩
    rcases hp₂ with ⟨a₂, _, h₂⟩
    exact hne (Prod.mk.inj h₂).2.symm

/-- The integer lattice floor triangle
$\mathcal{T}_N(x) = \{(a, q) \in \mathbb{N}^2 : 1 \le q \le N,\; 1 \le a \le \lfloor q x \rfloor\}$,
constructed by taking the disjoint union over denominators $q \in \{1, \dots, N\}$ of the
horizontal lattice fibers $\{1, \dots, \lfloor q x \rfloor\} \times \{q\}$. -/
noncomputable def floorPairs (N : ℕ) (x : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N).biUnion fun q ↦
    (Finset.Icc 1 ⌊(q : ℝ) * x⌋₊).map ⟨fun a ↦ (a, q), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Unfolded `Finset.biUnion` definition of `Nat.floorPairs`. -/
theorem floorPairs_def (N : ℕ) (x : ℝ) :
    floorPairs N x = (Finset.Icc 1 N).biUnion fun q ↦
      (Finset.Icc 1 ⌊(q : ℝ) * x⌋₊).map ⟨fun a ↦ (a, q), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

/-- Membership characterization for `Nat.floorPairs`: a pair $p = (a, q)$ belongs to
$\mathcal{T}_N(x)$ if and only if $1 \le q \le N$ and $1 \le a \le \lfloor q x \rfloor$. -/
@[simp, grind =]
theorem mem_floorPairs {N : ℕ} {x : ℝ} {p : ℕ × ℕ} :
    p ∈ floorPairs N x ↔ 1 ≤ p.2 ∧ p.2 ≤ N ∧ 1 ≤ p.1 ∧ p.1 ≤ ⌊(p.2 : ℝ) * x⌋₊ := by
  rcases p with ⟨a, q⟩
  simp only [floorPairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
  constructor
  · rintro ⟨q', hq', a', ha', hmk⟩
    rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
    exact ⟨hq'.1, hq'.2, ha'.1, ha'.2⟩
  · rintro ⟨hq1, hqN, ha1, haq⟩
    exact ⟨q, ⟨hq1, hqN⟩, a, ⟨ha1, haq⟩, rfl⟩

/-- At denominator bound $N = 0$, the floor triangle $\mathcal{T}_0(x)$ is empty. -/
@[simp, grind =]
theorem floorPairs_zero_left (x : ℝ) : floorPairs 0 x = ∅ := by
  simp [floorPairs]

/-- When $x \le 0$, every horizontal fiber $\{1, \dots, \lfloor q x \rfloor\}$ is empty, so
$\mathcal{T}_N(x) = \emptyset$. -/
theorem floorPairs_of_nonpos {x : ℝ} (hx : x ≤ 0) (N : ℕ) : floorPairs N x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_floorPairs] at hp
  have hqx : (p.2 : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p.2) hx
  rw [Nat.floor_of_nonpos hqx] at hp
  omega

/-- At slope $x = 0$, the floor triangle $\mathcal{T}_N(0)$ is empty. -/
@[simp, grind =]
theorem floorPairs_zero_right (N : ℕ) : floorPairs N 0 = ∅ :=
  floorPairs_of_nonpos le_rfl N

/-- Monotonicity of `Nat.floorPairs` in the denominator bound $N$. -/
theorem floorPairs_mono_left {M N : ℕ} (hMN : M ≤ N) (x : ℝ) :
    floorPairs M x ⊆ floorPairs N x := by
  intro p hp
  rw [mem_floorPairs] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hMN, hp.2.2.1, hp.2.2.2⟩

/-- Monotonicity of `Nat.floorPairs` in the real slope $x$. -/
theorem floorPairs_mono_right (N : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    floorPairs N x ⊆ floorPairs N y := by
  intro p hp
  rw [mem_floorPairs] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans ?_⟩
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg p.2))

/-- The cardinality of the floor triangle $\mathcal{T}_N(x)$ equals the floor sum
$\sum_{q=1}^N \lfloor q x \rfloor$. -/
theorem card_floorPairs (N : ℕ) (x : ℝ) :
    #(floorPairs N x) = ∑ q ∈ Finset.Icc 1 N, ⌊(q : ℝ) * x⌋₊ := by
  rw [floorPairs, card_biUnion_map_prod_mk]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Nat.card_Icc]; omega

/-- The coprime Farey floor triangle
$\mathcal{T}_N^*(x) = \{(a, q) \in \mathcal{T}_N(x) : \gcd(a, q) = 1\}$, consisting of reduced
positive integer pairs $(a, q)$ with $1 \le q \le N$, $1 \le a \le \lfloor q x \rfloor$, and
$\gcd(a, q) = 1$. -/
noncomputable def coprimeFloorPairs (N : ℕ) (x : ℝ) : Finset (ℕ × ℕ) :=
  (floorPairs N x).filter fun p ↦ Nat.Coprime p.1 p.2

/-- Unfolded `Finset.filter` definition of `Nat.coprimeFloorPairs`. -/
theorem coprimeFloorPairs_def (N : ℕ) (x : ℝ) :
    coprimeFloorPairs N x = (floorPairs N x).filter fun p ↦ Nat.Coprime p.1 p.2 := by
  rfl

/-- Membership characterization for `Nat.coprimeFloorPairs`: a pair $p = (a, q)$ belongs to
$\mathcal{T}_N^*(x)$ if and only if $1 \le q \le N$, $1 \le a \le \lfloor q x \rfloor$, and
$\gcd(a, q) = 1$. -/
@[simp, grind =]
theorem mem_coprimeFloorPairs {N : ℕ} {x : ℝ} {p : ℕ × ℕ} :
    p ∈ coprimeFloorPairs N x ↔
      (1 ≤ p.2 ∧ p.2 ≤ N ∧ 1 ≤ p.1 ∧ p.1 ≤ ⌊(p.2 : ℝ) * x⌋₊) ∧ Nat.Coprime p.1 p.2 := by
  simp [coprimeFloorPairs]

/-- At denominator bound $N = 0$, the coprime floor triangle $\mathcal{T}_0^*(x)$ is empty. -/
@[simp, grind =]
theorem coprimeFloorPairs_zero_left (x : ℝ) : coprimeFloorPairs 0 x = ∅ := by
  simp [coprimeFloorPairs]

/-- When $x \le 0$, the coprime floor triangle $\mathcal{T}_N^*(x)$ is empty. -/
theorem coprimeFloorPairs_of_nonpos {x : ℝ} (hx : x ≤ 0) (N : ℕ) :
    coprimeFloorPairs N x = ∅ := by
  simp [coprimeFloorPairs, floorPairs_of_nonpos hx N]

/-- At slope $x = 0$, the coprime floor triangle $\mathcal{T}_N^*(0)$ is empty. -/
@[simp, grind =]
theorem coprimeFloorPairs_zero_right (N : ℕ) : coprimeFloorPairs N 0 = ∅ :=
  coprimeFloorPairs_of_nonpos le_rfl N

/-- Every coprime floor pair belongs to the ambient floor triangle. -/
theorem coprimeFloorPairs_subset_floorPairs (N : ℕ) (x : ℝ) :
    coprimeFloorPairs N x ⊆ floorPairs N x :=
  Finset.filter_subset _ _

/-- Monotonicity of `Nat.coprimeFloorPairs` in the denominator bound $N$. -/
theorem coprimeFloorPairs_mono_left {M N : ℕ} (hMN : M ≤ N) (x : ℝ) :
    coprimeFloorPairs M x ⊆ coprimeFloorPairs N x :=
  Finset.filter_subset_filter _ (floorPairs_mono_left hMN x)

/-- Monotonicity of `Nat.coprimeFloorPairs` in the real slope $x$. -/
theorem coprimeFloorPairs_mono_right (N : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    coprimeFloorPairs N x ⊆ coprimeFloorPairs N y :=
  Finset.filter_subset_filter _ (floorPairs_mono_right N hxy)

/-- Concrete positive witness: the reduced pair $(1, 2)$ representing $1 / 2$ belongs to
`coprimeFloorPairs 3 (1 / 2)`. -/
theorem one_two_mem_coprimeFloorPairs : (1, 2) ∈ coprimeFloorPairs 3 (1 / 2) := by
  simp only [mem_coprimeFloorPairs]
  have hfloor : ⌊((2 : ℕ) : ℝ) * (1 / 2)⌋₊ = 1 := by norm_num
  rw [hfloor]
  decide

/-- Concrete witness: the unreduced pair $(2, 2)$ belongs to `floorPairs 3 1`. -/
theorem two_two_mem_floorPairs : (2, 2) ∈ floorPairs 3 1 := by
  simp only [mem_floorPairs]
  have hfloor : ⌊((2 : ℕ) : ℝ) * 1⌋₊ = 2 := by norm_num
  rw [hfloor]
  decide

/-- Concrete negative witness: the unreduced pair $(2, 2)$ does not belong to
`coprimeFloorPairs 3 1`. -/
theorem two_two_notMem_coprimeFloorPairs : (2, 2) ∉ coprimeFloorPairs 3 1 := by
  simp only [mem_coprimeFloorPairs]
  intro h
  exact absurd h.2 (by decide)

/-- Strict inclusion witness: at $N = 3$ and $x = 1$, the coprime floor triangle is a strict
subset of the ambient floor triangle. -/
theorem coprimeFloorPairs_ssubset_floorPairs_three_one :
    coprimeFloorPairs 3 1 ⊂ floorPairs 3 1 :=
  Finset.ssubset_iff_of_subset (coprimeFloorPairs_subset_floorPairs 3 1) |>.mpr
    ⟨(2, 2), two_two_mem_floorPairs, two_two_notMem_coprimeFloorPairs⟩

end FloorTriangleDefs

/-! ### Greatest-common-divisor stratification and cardinality formulas -/

section Stratification

/-- Greatest-common-divisor stratification of `Nat.floorPairs`: for every scale-invariant weight
$w : \mathbb{N} \times \mathbb{N} \to M$ satisfying $w(d a, d q) = w(a, q)$ for all $d \ge 1$,
summing $w$ over $\mathcal{T}_N(x)$ decomposes over $d = \gcd(a, q) \in \{1, \dots, N\}$ into sums
over the coprime floor triangles $\mathcal{T}_{\lfloor N / d \rfloor}^*(x)$. -/
theorem sum_floorPairs_eq_sum_Icc_coprimeFloorPairs {M : Type*} [AddCommMonoid M]
    (N : ℕ) (x : ℝ) (w : ℕ × ℕ → M)
    (hw : ∀ d : ℕ, 1 ≤ d → ∀ a q : ℕ, w (d * a, d * q) = w (a, q)) :
    ∑ p ∈ floorPairs N x, w p =
      ∑ d ∈ Finset.Icc 1 N, ∑ p ∈ coprimeFloorPairs (N / d) x, w p := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun s _ ↦ (s.1 * s.2.1, s.1 * s.2.2))
    (fun p _ ↦ ⟨Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)⟩)
    (fun ⟨d, ⟨a', q'⟩⟩ hs ↦ ?_)
    (fun ⟨a, q⟩ hp ↦ ?_)
    (fun ⟨d, ⟨a', q'⟩⟩ hs ↦ ?_)
    (fun ⟨a, q⟩ hp ↦ ?_)
    (fun ⟨d, ⟨a', q'⟩⟩ hs ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, mem_coprimeFloorPairs, mem_floorPairs] at hs ⊢
    rcases hs with ⟨⟨hd1, _⟩, ⟨⟨hq1, hqN, ha1, haq⟩, _⟩⟩
    have hqx_pos : 0 < (q' : ℝ) * x :=
      Nat.pos_of_floor_pos (lt_of_lt_of_le Nat.zero_lt_one (ha1.trans haq))
    have ha_le : (a' : ℝ) ≤ (q' : ℝ) * x := (Nat.cast_le.mpr haq).trans (Nat.floor_le hqx_pos.le)
    have hda_le : ((d * a' : ℕ) : ℝ) ≤ ((d * q' : ℕ) : ℝ) * x := by
      push_cast
      exact (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg d)).trans_eq (mul_assoc _ _ _).symm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_,
      Nat.one_le_iff_ne_zero.mpr (by positivity), Nat.le_floor hda_le⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd1).mp hqN
  · simp only [mem_floorPairs, Finset.mem_sigma, Finset.mem_Icc, mem_coprimeFloorPairs] at hp ⊢
    rcases hp with ⟨hq1, hqN, ha1, haq⟩
    set d := Nat.gcd a q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hq1
    have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a q
    have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right a q
    have hd_le_q : d ≤ q := Nat.le_of_dvd hq1 hd_dvd_q
    have hqx_pos : 0 < (q : ℝ) * x :=
      Nat.pos_of_floor_pos (lt_of_lt_of_le Nat.zero_lt_one (ha1.trans haq))
    have ha_le : (a : ℝ) ≤ (q : ℝ) * x := (Nat.cast_le.mpr haq).trans (Nat.floor_le hqx_pos.le)
    have ha'_le_real : ((a / d : ℕ) : ℝ) ≤ ((q / d : ℕ) : ℝ) * x := by
      refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hd_pos) (a := (d : ℝ))
      calc
        (d : ℝ) * ((a / d : ℕ) : ℝ) = ((d * (a / d) : ℕ) : ℝ) := by push_cast; rfl
        _ = (a : ℝ) := by rw [Nat.mul_div_cancel' hd_dvd_a]
        _ ≤ (q : ℝ) * x := ha_le
        _ = ((d * (q / d) : ℕ) : ℝ) * x := by rw [Nat.mul_div_cancel' hd_dvd_q]
        _ = (d : ℝ) * (((q / d : ℕ) : ℝ) * x) := by push_cast; ring
    exact ⟨⟨hd_pos, hd_le_q.trans hqN⟩,
      ⟨Nat.div_pos hd_le_q hd_pos, Nat.div_le_div_right hqN,
        Nat.div_pos (Nat.le_of_dvd ha1 hd_dvd_a) hd_pos, Nat.le_floor ha'_le_real⟩,
      Nat.coprime_div_gcd_div_gcd hd_pos⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, mem_coprimeFloorPairs] at hs
    rcases hs with ⟨⟨hd1, _⟩, _, hcop⟩
    have hgcd : Nat.gcd (d * a') (d * q') = d := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    refine Sigma.ext hgcd ?_
    simp only [hgcd, Nat.mul_div_right _ hd1]
    exact HEq.rfl
  · simp only [mem_floorPairs] at hp
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a q))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a q))
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hs
    exact (hw d hs.1.1 a' q').symm

/-- Möbius inversion for scale-invariant weights on `Nat.coprimeFloorPairs`: for any additive
commutative group $M$ and any weight $w : \mathbb{N} \times \mathbb{N} \to M$ satisfying
$w(d a, d q) = w(a, q)$ for all $d \ge 1$,
$\sum_{p \in \mathcal{T}_N^*(x)} w(p) =
\sum_{d=1}^N \mu(d) \cdot \sum_{p \in \mathcal{T}_{\lfloor N / d \rfloor}(x)} w(p)$. -/
theorem sum_coprimeFloorPairs_eq_sum_moebius_floorPairs {M : Type*} [AddCommGroup M]
    (N : ℕ) (x : ℝ) (w : ℕ × ℕ → M)
    (hw : ∀ d : ℕ, 1 ≤ d → ∀ a q : ℕ, w (d * a, d * q) = w (a, q)) :
    ∑ p ∈ coprimeFloorPairs N x, w p =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d • ∑ p ∈ floorPairs (N / d) x, w p := by
  have hiff := ArithmeticFunction.sum_Icc_div_eq_iff_moebius_of_zero
    (F := fun n ↦ ∑ p ∈ coprimeFloorPairs n x, w p)
    (G := fun n ↦ ∑ p ∈ floorPairs n x, w p)
    (by simp) (by simp)
  exact hiff.mp (fun n ↦ sum_floorPairs_eq_sum_Icc_coprimeFloorPairs n x w hw) N

/-- Cardinality stratification of coprime floor triangles:
$\sum_{d=1}^N |\mathcal{T}_{\lfloor N / d \rfloor}^*(x)| = \sum_{q=1}^N \lfloor q x \rfloor$. -/
theorem sum_Icc_card_coprimeFloorPairs (N : ℕ) (x : ℝ) :
    ∑ d ∈ Finset.Icc 1 N, #(coprimeFloorPairs (N / d) x) =
      ∑ q ∈ Finset.Icc 1 N, ⌊(q : ℝ) * x⌋₊ := by
  have h := sum_floorPairs_eq_sum_Icc_coprimeFloorPairs N x (fun _ ↦ (1 : ℕ)) (fun _ _ _ _ ↦ rfl)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, card_floorPairs] using h.symm

/-- Integer-cast Möbius formula for the cardinality of the coprime floor triangle:
$|\mathcal{T}_N^*(x)| = \sum_{d=1}^N \mu(d) \sum_{m=1}^{\lfloor N / d \rfloor} \lfloor m x \rfloor$.
-/
theorem intCast_card_coprimeFloorPairs (N : ℕ) (x : ℝ) :
    (#(coprimeFloorPairs N x) : ℤ) =
      ∑ d ∈ Finset.Icc 1 N,
        ArithmeticFunction.moebius d * ∑ m ∈ Finset.Icc 1 (N / d), (⌊(m : ℝ) * x⌋₊ : ℤ) := by
  have h := sum_coprimeFloorPairs_eq_sum_moebius_floorPairs N x (fun _ ↦ (1 : ℤ))
    (fun _ _ _ _ ↦ rfl)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_id, card_floorPairs,
    Nat.cast_sum] using h

/-- At $x = 1$, the cardinality of the coprime floor triangle $\mathcal{T}_N^*(1)$ equals the
totient summatory function $\sum_{q=1}^N \varphi(q)$. -/
theorem card_coprimeFloorPairs_one (N : ℕ) :
    #(coprimeFloorPairs N 1) = ∑ q ∈ Finset.Icc 1 N, Nat.totient q := by
  have hbij : coprimeFloorPairs N 1 =
      (Finset.Icc 1 N).biUnion fun q ↦
        ((Finset.Icc 1 q).filter fun a ↦ Nat.Coprime a q).map
          ⟨fun a ↦ (a, q), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨a, q⟩
    simp only [mem_coprimeFloorPairs, mul_one, Nat.floor_natCast, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq1, hqN, ha1, haq⟩, hcop⟩
      exact ⟨q, ⟨hq1, hqN⟩, a, ⟨⟨ha1, haq⟩, hcop⟩, rfl⟩
    · rintro ⟨q', hq', a', ⟨ha', hcop⟩, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      exact ⟨⟨hq'.1, hq'.2, ha'.1, ha'.2⟩, hcop⟩
  rw [hbij, card_biUnion_map_prod_mk]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Nat.filter_coprime_Ico_eq_totient q 1]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.coprime_comm]
  omega

end Stratification

/-! ### Fractional-part discrepancy identity and harmonic/logarithmic bounds -/

section Discrepancy

/-- Exact fractional-part discrepancy identity for coprime floor triangles: for every $N \in
\mathbb{N}$ and every real $x \ge 0$,
$|\mathcal{T}_N^*(x)| - x |\mathcal{T}_N^*(1)| =
- \sum_{d=1}^N \mu(d) \sum_{m=1}^{\lfloor N / d \rfloor} \{m x\}$. -/
theorem card_coprimeFloorPairs_sub_mul_one (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (#(coprimeFloorPairs N x) : ℝ) - x * (#(coprimeFloorPairs N 1) : ℝ) =
      - ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          ∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x) := by
  have hx_cast := congrArg (Int.cast (R := ℝ)) (intCast_card_coprimeFloorPairs N x)
  have h1_cast := congrArg (Int.cast (R := ℝ)) (intCast_card_coprimeFloorPairs N 1)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, mul_one, Nat.floor_natCast]
    at hx_cast h1_cast
  rw [hx_cast, h1_cast, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hinner :
      x * ((ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ Finset.Icc 1 (N / d), (m : ℝ)) =
        (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ Finset.Icc 1 (N / d), ((m : ℝ) * x) := by
    rw [← mul_assoc, mul_comm x, mul_assoc, Finset.mul_sum]
    exact congrArg (fun s ↦ (ArithmeticFunction.moebius d : ℝ) * s)
      (Finset.sum_congr rfl fun m _ ↦ mul_comm x (m : ℝ))
  rw [hinner, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmx : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx
  have hfloor : (⌊(m : ℝ) * x⌋₊ : ℝ) = (⌊(m : ℝ) * x⌋ : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor hmx
  rw [hfloor]
  linarith [Int.self_sub_floor ((m : ℝ) * x)]

/-- Uniform harmonic discrepancy bound for coprime floor triangles: for every $N \in \mathbb{N}$
and every real $x \ge 0$,
$\bigl||\mathcal{T}_N^*(x)| - x |\mathcal{T}_N^*(1)|\bigr| \le N H_N$. -/
theorem abs_card_coprimeFloorPairs_sub_mul_one_le_harmonic (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(#(coprimeFloorPairs N x) : ℝ) - x * (#(coprimeFloorPairs N 1) : ℝ)| ≤
      (N : ℝ) * (harmonic N : ℝ) := by
  rw [card_coprimeFloorPairs_sub_mul_one N hx, abs_neg]
  have hharm : (harmonic N : ℝ) = ∑ d ∈ Finset.Icc 1 N, ((d : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  simp only [Finset.mem_Icc] at hd
  rw [abs_mul]
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x) :=
    Finset.sum_nonneg fun m _ ↦ Int.fract_nonneg _
  have hsum_le :
      |∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x)| ≤ ((N / d : ℕ) : ℝ) := by
    rw [abs_of_nonneg hsum_nonneg]
    calc
      ∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x)
        ≤ ∑ _m ∈ Finset.Icc 1 (N / d), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ (Int.fract_lt_one _).le
      _ = ((N / d : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          congr 1
  have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * ((d : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hd.1)]
    exact_mod_cast Nat.div_mul_le_self N d
  calc
    |(ArithmeticFunction.moebius d : ℝ)| *
        |∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x)|
      ≤ 1 * ((N / d : ℕ) : ℝ) :=
        mul_le_mul hmu hsum_le (abs_nonneg _) zero_le_one
    _ = ((N / d : ℕ) : ℝ) := one_mul _
    _ ≤ (N : ℝ) * ((d : ℝ))⁻¹ := hdiv_le

/-- Uniform logarithmic discrepancy bound for coprime floor triangles: for every integer $N \ge 1$
and every real $x \ge 0$,
$\bigl||\mathcal{T}_N^*(x)| - x |\mathcal{T}_N^*(1)|\bigr| \le N (\log N + 1)$. -/
theorem abs_card_coprimeFloorPairs_sub_mul_one_le_log {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    |(#(coprimeFloorPairs N x) : ℝ) - x * (#(coprimeFloorPairs N 1) : ℝ)| ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  refine (abs_card_coprimeFloorPairs_sub_mul_one_le_harmonic N hx).trans ?_
  rw [mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN), add_comm]
  exact harmonic_le_one_add_log N

end Discrepancy

end Nat
