module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content

/-!
# Löschian Numbers and Binary Quadratic Representations of Discriminant $-3$

This module develops the elementary arithmetic and asymptotic gap theory of **Löschian numbers**
$\mathscr{L} = \{p^2 + p q + q^2 \mid p, q \in \mathbb{N}\}$. These are the norms of Eisenstein
integers $\mathbb{Z}[\omega]$ and equivalently the non-negative integers represented by the
principal positive-definite binary quadratic form $x^2 + x y + y^2$ of discriminant $-3$.

## Main declarations

- `Nat.IsLoeschian`, `Nat.loeschianSet`: predicate and set of natural numbers of the form
  $p^2 + p q + q^2$ with $p, q \in \mathbb{N}$.
- `Nat.isLoeschian_iff_exists_int`, `Nat.isLoeschian_iff_exists_eval_one_one_one`,
  `Nat.isLoeschian_iff_exists_eval_principalForm_neg_three`: equivalence between non-negative
  representations $p^2 + p q + q^2 = n$ ($p, q \in \mathbb{N}$), integral representations
  $x^2 + x y + y^2 = n$ ($x, y \in \mathbb{Z}$), and representations by
  `TauCeti.BinaryQuadraticForm.principalForm (-3)`.
- `Nat.isLoeschian_iff_sq_add_three_mul_sq`: equivalence with representations of the form
  $p^2 + 3 q^2 = n$ with $p, q \in \mathbb{N}$.
- `Nat.IsLoeschian.mul`, `Nat.mul_mem_loeschianSet`: closure of Löschian numbers under
  multiplication via the Brahmagupta–Eisenstein norm identity.
- `Nat.not_isLoeschian_of_mod_three_eq_two`: congruence obstruction $n \equiv 2 \pmod{3}
  \Rightarrow n \notin \mathscr{L}$.
- `Nat.exists_loeschian_in_Ioo`: Bambah–Chowla–Shiu short-interval theorem showing that for every
  real $t \ge 1$, the open interval $(t, t + 2 \sqrt{6} \, t^{1/4} + 3)$ contains a Löschian
  number.
- `Nat.LoeschianLogGapConjecture`: open conjecture asserting that consecutive gaps between
  Löschian numbers below $n$ are bounded by $O(\log n)$.
-/

public section

namespace Nat

/-! ### Definition and basic API -/

/-- A natural number $n$ is **Löschian** if $n = p^2 + p q + q^2$ for some $p, q \in \mathbb{N}$. -/
def IsLoeschian (n : ℕ) : Prop :=
  ∃ p q : ℕ, p ^ 2 + p * q + q ^ 2 = n

theorem isLoeschian_def :
    IsLoeschian = fun n : ℕ ↦ ∃ p q : ℕ, p ^ 2 + p * q + q ^ 2 = n := by
  rfl

theorem isLoeschian_iff (n : ℕ) :
    IsLoeschian n ↔ ∃ p q : ℕ, p ^ 2 + p * q + q ^ 2 = n := by
  rfl

/-- The set $\mathscr{L} = \{n \in \mathbb{N} \mid \mathrm{IsLoeschian}(n)\}$ of Löschian
numbers. -/
def loeschianSet : Set ℕ :=
  {n : ℕ | IsLoeschian n}

theorem loeschianSet_def : loeschianSet = {n : ℕ | IsLoeschian n} := by
  rfl

@[simp, grind =]
theorem mem_loeschianSet_iff {n : ℕ} : n ∈ loeschianSet ↔ IsLoeschian n := by
  rfl

/-! ### Integral and binary quadratic form representations -/

private lemma isLoeschian_of_nonneg_neg {n a b : ℕ}
    (h : (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = (n : ℤ)) :
    IsLoeschian n := by
  rw [isLoeschian_iff]
  rcases le_total b a with hba | hab
  · refine ⟨a - b, b, ?_⟩
    have ha : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := Int.ofNat_sub hba
    have hid : ((a - b : ℕ) : ℤ) ^ 2 + ((a - b : ℕ) : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = (n : ℤ) := by
      rw [ha]
      linarith [sq_nonneg ((a : ℤ) - (b : ℤ)),
        show ((a : ℤ) - (b : ℤ)) ^ 2 + ((a : ℤ) - (b : ℤ)) * (b : ℤ) + (b : ℤ) ^ 2 =
          (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 by ring]
    exact_mod_cast hid
  · refine ⟨b - a, a, ?_⟩
    have hb : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Int.ofNat_sub hab
    have hid : ((b - a : ℕ) : ℤ) ^ 2 + ((b - a : ℕ) : ℤ) * (a : ℤ) + (a : ℤ) ^ 2 = (n : ℤ) := by
      rw [hb]
      linarith [
        show ((b : ℤ) - (a : ℤ)) ^ 2 + ((b : ℤ) - (a : ℤ)) * (a : ℤ) + (a : ℤ) ^ 2 =
          (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 by ring]
    exact_mod_cast hid

/-- A natural number $n$ is Löschian if and only if $n = x^2 + x y + y^2$ for some integers
$x, y \in \mathbb{Z}$. -/
theorem isLoeschian_iff_exists_int (n : ℕ) :
    IsLoeschian n ↔ ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = (n : ℤ) := by
  constructor
  · rintro ⟨p, q, hpq⟩
    exact ⟨p, q, by exact_mod_cast hpq⟩
  · rintro ⟨x, y, hxy⟩
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · lift x to ℕ using hx
      lift y to ℕ using hy
      exact ⟨x, y, by exact_mod_cast hxy⟩
    · have hy' : 0 ≤ -y := by omega
      obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -y := ⟨(-y).toNat, Int.toNat_of_nonneg hy'⟩
      lift x to ℕ using hx
      apply isLoeschian_of_nonneg_neg (a := x) (b := b)
      have hy_eq : y = -(b : ℤ) := by omega
      rw [hy_eq] at hxy
      linarith [show (x : ℤ) ^ 2 + (x : ℤ) * -(b : ℤ) + (-(b : ℤ)) ^ 2 =
        (x : ℤ) ^ 2 - (x : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 by ring]
    · have hx' : 0 ≤ -x := by omega
      obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -x := ⟨(-x).toNat, Int.toNat_of_nonneg hx'⟩
      lift y to ℕ using hy
      apply isLoeschian_of_nonneg_neg (a := y) (b := b)
      have hx_eq : x = -(b : ℤ) := by omega
      rw [hx_eq] at hxy
      linarith [show (-(b : ℤ)) ^ 2 + -(b : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 =
        (y : ℤ) ^ 2 - (y : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 by ring]
    · have hx' : 0 ≤ -x := by omega
      have hy' : 0 ≤ -y := by omega
      obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = -x := ⟨(-x).toNat, Int.toNat_of_nonneg hx'⟩
      obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -y := ⟨(-y).toNat, Int.toNat_of_nonneg hy'⟩
      rw [isLoeschian_iff]
      refine ⟨a, b, ?_⟩
      have hx_eq : x = -(a : ℤ) := by omega
      have hy_eq : y = -(b : ℤ) := by omega
      rw [hx_eq, hy_eq] at hxy
      have hab : (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = (n : ℤ) := by
        linarith [show (-(a : ℤ)) ^ 2 + -(a : ℤ) * -(b : ℤ) + (-(b : ℤ)) ^ 2 =
          (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 by ring]
      exact_mod_cast hab

/-- A natural number $n$ is Löschian if and only if $(n : \mathbb{Z})$ is represented over
$\mathbb{Z}$ by the binary quadratic form $\langle 1, 1, 1 \rangle$. -/
theorem isLoeschian_iff_exists_eval_one_one_one (n : ℕ) :
    IsLoeschian n ↔
      ∃ x y : ℤ, (⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).eval x y = (n : ℤ) := by
  simp [isLoeschian_iff_exists_int]

/-- A natural number $n$ is Löschian if and only if $(n : \mathbb{Z})$ is represented over
$\mathbb{Z}$ by the principal binary quadratic form of discriminant $-3$. -/
theorem isLoeschian_iff_exists_eval_principalForm_neg_three (n : ℕ) :
    IsLoeschian n ↔
      ∃ x y : ℤ, (TauCeti.BinaryQuadraticForm.principalForm (-3)).eval x y = (n : ℤ) := by
  have hform : TauCeti.BinaryQuadraticForm.principalForm (-3) = ⟨1, 1, 1⟩ := by
    ext <;> simp
  rw [hform]
  exact isLoeschian_iff_exists_eval_one_one_one n

/-! ### Equivalence with $p^2 + 3 q^2$ (Watson's characterization) -/

/-- A natural number $n$ is Löschian if and only if $n = p^2 + 3 q^2$ for some
$p, q \in \mathbb{N}$. -/
theorem isLoeschian_iff_sq_add_three_mul_sq (n : ℕ) :
    IsLoeschian n ↔ ∃ p q : ℕ, p ^ 2 + 3 * q ^ 2 = n := by
  constructor
  · rw [isLoeschian_iff]
    rintro ⟨a, b, hab⟩
    rcases Nat.even_or_odd b with ⟨q, rfl⟩ | ⟨v, rfl⟩
    · refine ⟨a + q, q, ?_⟩
      linarith [show (a + q) ^ 2 + 3 * q ^ 2 = a ^ 2 + a * (q + q) + (q + q) ^ 2 by ring]
    · rcases Nat.even_or_odd a with ⟨q, rfl⟩ | ⟨u, rfl⟩
      · refine ⟨2 * v + 1 + q, q, ?_⟩
        linarith [show (2 * v + 1 + q) ^ 2 + 3 * q ^ 2 =
          (q + q) ^ 2 + (q + q) * (2 * v + 1) + (2 * v + 1) ^ 2 by ring]
      · rcases le_total v u with hvu | huv
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvu
          refine ⟨d, 2 * v + d + 1, ?_⟩
          linarith [show d ^ 2 + 3 * (2 * v + d + 1) ^ 2 =
            (2 * (v + d) + 1) ^ 2 + (2 * (v + d) + 1) * (2 * v + 1) + (2 * v + 1) ^ 2 by ring]
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
          refine ⟨d, 2 * u + d + 1, ?_⟩
          linarith [show d ^ 2 + 3 * (2 * u + d + 1) ^ 2 =
            (2 * u + 1) ^ 2 + (2 * u + 1) * (2 * (u + d) + 1) + (2 * (u + d) + 1) ^ 2 by ring]
  · rintro ⟨p, q, hpq⟩
    rw [isLoeschian_iff_exists_int]
    refine ⟨(p : ℤ) - (q : ℤ), 2 * (q : ℤ), ?_⟩
    have hcast : (p : ℤ) ^ 2 + 3 * (q : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hpq
    linarith [show ((p : ℤ) - (q : ℤ)) ^ 2 + ((p : ℤ) - (q : ℤ)) * (2 * (q : ℤ)) +
      (2 * (q : ℤ)) ^ 2 = (p : ℤ) ^ 2 + 3 * (q : ℤ) ^ 2 by ring]

/-! ### Special families, infinitude, multiplicativity, and mod-3 obstruction -/

/-- Zero is a Löschian number ($0 = 0^2 + 0 \cdot 0 + 0^2$). -/
@[simp]
theorem isLoeschian_zero : IsLoeschian 0 :=
  ⟨0, 0, by norm_num⟩

/-- Zero belongs to `Nat.loeschianSet`. -/
theorem zero_mem_loeschianSet : 0 ∈ loeschianSet :=
  isLoeschian_zero

/-- One is a Löschian number ($1 = 1^2 + 1 \cdot 0 + 0^2$). -/
@[simp]
theorem isLoeschian_one : IsLoeschian 1 :=
  ⟨1, 0, by norm_num⟩

/-- One belongs to `Nat.loeschianSet`. -/
theorem one_mem_loeschianSet : 1 ∈ loeschianSet :=
  isLoeschian_one

/-- Three is a Löschian number ($3 = 1^2 + 1 \cdot 1 + 1^2$). -/
theorem isLoeschian_three : IsLoeschian 3 :=
  ⟨1, 1, by norm_num⟩

/-- Three belongs to `Nat.loeschianSet`. -/
theorem three_mem_loeschianSet : 3 ∈ loeschianSet :=
  isLoeschian_three

/-- Four is a Löschian number ($4 = 2^2 + 2 \cdot 0 + 0^2$). -/
theorem isLoeschian_four : IsLoeschian 4 :=
  ⟨2, 0, by norm_num⟩

/-- Four belongs to `Nat.loeschianSet`. -/
theorem four_mem_loeschianSet : 4 ∈ loeschianSet :=
  isLoeschian_four

/-- Seven is a Löschian number ($7 = 2^2 + 2 \cdot 1 + 1^2$). -/
theorem isLoeschian_seven : IsLoeschian 7 :=
  ⟨2, 1, by norm_num⟩

/-- Seven belongs to `Nat.loeschianSet`. -/
theorem seven_mem_loeschianSet : 7 ∈ loeschianSet :=
  isLoeschian_seven

/-- Every square $p^2$ is a Löschian number ($q = 0$). -/
theorem isLoeschian_sq (p : ℕ) : IsLoeschian (p ^ 2) :=
  ⟨p, 0, by ring⟩

/-- Every square $p^2$ belongs to `Nat.loeschianSet`. -/
theorem sq_mem_loeschianSet (p : ℕ) : p ^ 2 ∈ loeschianSet :=
  isLoeschian_sq p

/-- Every integer of the form $3 p^2$ is Löschian ($3 p^2 = p^2 + p \cdot p + p^2$). -/
theorem isLoeschian_three_mul_sq (p : ℕ) : IsLoeschian (3 * p ^ 2) :=
  ⟨p, p, by ring⟩

/-- Every integer of the form $3 p^2$ belongs to `Nat.loeschianSet`. -/
theorem three_mul_sq_mem_loeschianSet (p : ℕ) : 3 * p ^ 2 ∈ loeschianSet :=
  isLoeschian_three_mul_sq p

/-- Every integer of the form $3 p^2 + 1$ is Löschian ($1^2 + 3 p^2 = 3 p^2 + 1$, and for
$p \ge 1$ explicitly $(p - 1)^2 + (p - 1)(p + 1) + (p + 1)^2 = 3 p^2 + 1$). -/
theorem isLoeschian_three_mul_sq_add_one (p : ℕ) : IsLoeschian (3 * p ^ 2 + 1) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    refine ⟨k, k + 2, ?_⟩
    rw [Nat.succ_eq_add_one]
    ring

/-- Every integer of the form $3 p^2 + 1$ belongs to `Nat.loeschianSet`. -/
theorem three_mul_sq_add_one_mem_loeschianSet (p : ℕ) : 3 * p ^ 2 + 1 ∈ loeschianSet :=
  isLoeschian_three_mul_sq_add_one p

/-- The set of Löschian numbers is not bounded above. -/
theorem not_bddAbove_loeschianSet : ¬ BddAbove loeschianSet := by
  rintro ⟨M, hM⟩
  have hmem : (M + 1) ^ 2 ∈ loeschianSet := sq_mem_loeschianSet (M + 1)
  have hle : (M + 1) ^ 2 ≤ M := hM hmem
  nlinarith

/-- The set of Löschian numbers is infinite. -/
theorem infinite_loeschianSet : loeschianSet.Infinite :=
  Set.infinite_of_not_bddAbove not_bddAbove_loeschianSet

/-- Löschian numbers are closed under multiplication via the Brahmagupta–Eisenstein identity
$(a^2 + 3 b^2)(c^2 + 3 d^2) = (a c - 3 b d)^2 + 3 (a d + b c)^2$. -/
theorem IsLoeschian.mul {m k : ℕ} (hm : IsLoeschian m) (hk : IsLoeschian k) :
    IsLoeschian (m * k) := by
  rw [isLoeschian_iff_sq_add_three_mul_sq] at hm hk ⊢
  rcases hm with ⟨a, b, rfl⟩
  rcases hk with ⟨c, d, rfl⟩
  refine ⟨Int.natAbs ((a : ℤ) * c - 3 * b * d), a * d + b * c, ?_⟩
  have hsq : ((Int.natAbs ((a : ℤ) * c - 3 * b * d) : ℕ) : ℤ) ^ 2 =
      ((a : ℤ) * c - 3 * b * d) ^ 2 :=
    Int.natAbs_sq ((a : ℤ) * c - 3 * b * d)
  have hid : ((Int.natAbs ((a : ℤ) * c - 3 * b * d) : ℕ) : ℤ) ^ 2 +
      3 * ((a * d + b * c : ℕ) : ℤ) ^ 2 =
      (((a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) : ℕ) : ℤ) := by
    rw [hsq]
    push_cast
    ring
  exact_mod_cast hid

/-- The set `Nat.loeschianSet` is closed under multiplication. -/
theorem mul_mem_loeschianSet {m k : ℕ} (hm : m ∈ loeschianSet) (hk : k ∈ loeschianSet) :
    m * k ∈ loeschianSet :=
  IsLoeschian.mul hm hk

/-- No natural number congruent to $2$ modulo $3$ is Löschian. -/
theorem not_isLoeschian_of_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) : ¬ IsLoeschian n := by
  rw [isLoeschian_iff_sq_add_three_mul_sq]
  rintro ⟨p, q, hpq⟩
  have hmod : (p ^ 2 + 3 * q ^ 2) % 3 = 2 := by rw [hpq, hn]
  have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hsq : (p ^ 2 + 3 * q ^ 2) % 3 = (p % 3) * (p % 3) % 3 := by
    rw [Nat.add_mul_mod_self_left, sq, Nat.mul_mod]
  rcases hp3 with h | h | h <;> rw [h] at hsq <;> omega

/-- No natural number congruent to $2$ modulo $3$ belongs to `Nat.loeschianSet`. -/
theorem notMem_loeschianSet_of_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) :
    n ∉ loeschianSet :=
  not_isLoeschian_of_mod_three_eq_two hn

/-- Two is not a Löschian number. -/
theorem two_notMem_loeschianSet : 2 ∉ loeschianSet :=
  notMem_loeschianSet_of_mod_three_eq_two rfl

/-! ### Bambah–Chowla–Shiu short-interval theorem -/

/-- **Bambah–Chowla–Shiu interval bound for Löschian numbers**: for every real $t \ge 1$, there
exists a Löschian number $n \in \mathscr{L}$ such that
$t < n < t + 2 \sqrt{6} \, t^{1/4} + 3$. -/
theorem exists_loeschian_in_Ioo {t : ℝ} (ht : 1 ≤ t) :
    ∃ n ∈ loeschianSet,
      t < (n : ℝ) ∧ (n : ℝ) < t + 2 * Real.sqrt 6 * t ^ ((1 : ℝ) / 4) + 3 := by
  have ht0 : 0 ≤ t := by linarith
  have hsqrt_ge_one : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht
  let p : ℕ := ⌊Real.sqrt t⌋₊
  have hp_le : (p : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
  have hp_gt : Real.sqrt t - 1 < (p : ℝ) := by
    have hlt : Real.sqrt t < (p : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt t)
    linarith
  have hp_sq_le : (p : ℝ) ^ 2 ≤ t := by
    have h1 : (p : ℝ) ^ 2 ≤ Real.sqrt t ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
    rwa [Real.sq_sqrt ht0] at h1
  have hp_sq_gt : (Real.sqrt t - 1) ^ 2 < (p : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hp_gt (by linarith) two_ne_zero
  have hrem_lt : t - (p : ℝ) ^ 2 < 2 * Real.sqrt t := by
    have hexp : (Real.sqrt t - 1) ^ 2 = t - 2 * Real.sqrt t + 1 := by
      calc
        (Real.sqrt t - 1) ^ 2 = Real.sqrt t ^ 2 - 2 * Real.sqrt t + 1 := by ring
        _ = t - 2 * Real.sqrt t + 1 := by rw [Real.sq_sqrt ht0]
    linarith
  let s : ℝ := Real.sqrt ((t - (p : ℝ) ^ 2) / 3)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : 3 * s ^ 2 = t - (p : ℝ) ^ 2 := by
    have hdiv_nonneg : 0 ≤ (t - (p : ℝ) ^ 2) / 3 := by linarith
    have h1 : s ^ 2 = (t - (p : ℝ) ^ 2) / 3 := Real.sq_sqrt hdiv_nonneg
    linarith
  have h6s_lt : 6 * s < 2 * Real.sqrt 6 * t ^ ((1 : ℝ) / 4) := by
    have hrhs_nonneg : 0 ≤ 2 * Real.sqrt 6 * t ^ ((1 : ℝ) / 4) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 6)) (Real.rpow_nonneg ht0 _)
    have hrpow_sq : (t ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
      norm_num
    have hsq_lt : (6 * s) ^ 2 < (2 * Real.sqrt 6 * t ^ ((1 : ℝ) / 4)) ^ 2 := by
      have hlhs : (6 * s) ^ 2 = 12 * (3 * s ^ 2) := by ring
      have hrhs : (2 * Real.sqrt 6 * t ^ ((1 : ℝ) / 4)) ^ 2 = 24 * Real.sqrt t := by
        calc
          (2 * Real.sqrt 6 * t ^ ((1 : ℝ) / 4)) ^ 2 =
              4 * Real.sqrt 6 ^ 2 * (t ^ ((1 : ℝ) / 4)) ^ 2 := by ring
          _ = 4 * 6 * Real.sqrt t := by
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), hrpow_sq]
          _ = 24 * Real.sqrt t := by ring
      rw [hlhs, hrhs, hs_sq]
      linarith
    nlinarith
  let q : ℕ := ⌊s⌋₊ + 1
  have hs_lt_q : s < (q : ℝ) := by
    dsimp [q]
    push_cast
    exact Nat.lt_floor_add_one s
  have hq_le : (q : ℝ) ≤ s + 1 := by
    dsimp [q]
    push_cast
    linarith [Nat.floor_le hs_nonneg]
  refine ⟨p ^ 2 + 3 * q ^ 2, ?_, ?_, ?_⟩
  · rw [mem_loeschianSet_iff, isLoeschian_iff_sq_add_three_mul_sq]
    exact ⟨p, q, rfl⟩
  · push_cast
    have hsq : s ^ 2 < (q : ℝ) ^ 2 := pow_lt_pow_left₀ hs_lt_q hs_nonneg two_ne_zero
    linarith
  · push_cast
    have hsq : (q : ℝ) ^ 2 ≤ (s + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2
    linarith [show (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 by ring]

/-! ### Open conjecture on logarithmic gaps between Löschian numbers -/

/-- **Logarithmic gap conjecture for Löschian numbers**: there exists a constant $C > 0$ such that
for all sufficiently large $n \in \mathbb{N}$, if $s, m \in \mathscr{L}$ are consecutive Löschian
numbers satisfying $s \le n < m$, then $m - s \le C \log n$. -/
def LoeschianLogGapConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ s ∈ loeschianSet, ∀ m ∈ loeschianSet,
      s ≤ n → n < m → (∀ k ∈ loeschianSet, s < k → m ≤ k) →
        (m : ℝ) - (s : ℝ) ≤ C * Real.log (n : ℝ)

theorem loeschianLogGapConjecture_def :
    LoeschianLogGapConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ∀ s ∈ loeschianSet, ∀ m ∈ loeschianSet,
          s ≤ n → n < m → (∀ k ∈ loeschianSet, s < k → m ≤ k) →
            (m : ℝ) - (s : ℝ) ≤ C * Real.log (n : ℝ)) := by
  rfl

theorem loeschianLogGapConjecture_iff :
    LoeschianLogGapConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ∀ s ∈ loeschianSet, ∀ m ∈ loeschianSet,
          s ≤ n → n < m → (∀ k ∈ loeschianSet, s < k → m ≤ k) →
            (m : ℝ) - (s : ℝ) ≤ C * Real.log (n : ℝ) := by
  rfl

end Nat
