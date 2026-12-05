module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Sym.Sym2
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Data.Int.NatPrime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Euler Bricks, Perfect Cuboids, and Real Parallelepiped Classification

Foundational arithmetic and geometric theory of integer Euler bricks, perfect cuboids, the
Saunderson–Euler parametric families, and seven-element real rectangular parallelepipeds directly
on canonical edge triples `(a, b, c) : ℤ × ℤ × ℤ` and `(a, b, c) : ℝ × ℝ × ℝ`.

Note on open conjectures: the existence of a perfect cuboid is an open problem, so
`EulerBrick.IsPerfectCuboid` and `EulerBrick.IsRealPerfectCuboid` use only standard Lean axioms
`Prop` predicates
with unconditional negative witnesses and structural theorems.

## Main declarations

- `EulerBrick.IsEulerBrick`, `EulerBrick.IsPrimitiveEulerBrick`, `EulerBrick.IsPerfectCuboid`,
  `EulerBrick.IsPrimitivePerfectCuboid`: canonical predicates on integer edge triples.
- `EulerBrick.IsEulerBrick.exists_primitive`, `EulerBrick.IsPerfectCuboid.exists_primitive`,
  `EulerBrick.IsEulerBrick.ne₁₂`, `EulerBrick.IsPrimitiveEulerBrick.exactly_one_odd`,
  `EulerBrick.IsPrimitiveEulerBrick.parity_and_four_dvd`, `EulerBrick.IsEulerBrick.reciprocal`:
  primitive reduction, edge distinctness, parity/mod-4 structure, and reciprocal brick duality.
- `EulerBrick.saundersonX`, `EulerBrick.saundersonY`, `EulerBrick.saundersonZ`,
  `EulerBrick.saunderson_isEulerBrick`, `EulerBrick.eulerPolyX`, `EulerBrick.eulerPolyY`,
  `EulerBrick.eulerPolyZ`, `EulerBrick.eulerPoly_isEulerBrick`: Saunderson–Euler parametric
  families.
- `EulerBrick.faceDiag`, `EulerBrick.spaceDiag`, `EulerBrick.cuboidElements`,
  `EulerBrick.IsIntReal`, `EulerBrick.intElementCount`, `EulerBrick.nonIntElementCount`:
  seven-element real parallelepiped lengths and integrality counts with $S_3$ symmetry.
- `EulerBrick.IsRealEulerBrick`, `EulerBrick.IsRealPerfectCuboid`, `EulerBrick.IsBodyCuboid`,
  `EulerBrick.IsFaceCuboid`, `EulerBrick.IsEdgeCuboid`, `EulerBrick.six_int_cuboid_trichotomy`:
  orientation-free classification and pairwise-disjoint trichotomy of six-integer cuboids.
- `EulerBrick.IsPerfectCuboid.exists_three_distinct_pythagoreanTriples`: three distinct unordered
  positive integer Pythagorean triangles sharing the space diagonal of any perfect cuboid.
-/

public section

namespace EulerBrick

/-! ### Auxiliary arithmetic lemmas -/

private lemma not_isSquare_of_sq_lt_lt_sq {n k : ℤ} (hk : 0 ≤ k) (h₁ : k ^ 2 < n)
    (h₂ : n < (k + 1) ^ 2) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hsq : r * r = |r| ^ 2 := by rw [sq_abs, sq]
  have : k < |r| := by nlinarith [abs_nonneg r]
  have : |r| < k + 1 := by nlinarith [abs_nonneg r]
  omega

private lemma exists_pos_sq_of_isSquare_pos {n : ℤ} (hn : 0 < n) (h : IsSquare n) :
    ∃ r : ℤ, 0 < r ∧ n = r ^ 2 := by
  rcases h with ⟨r, rfl⟩
  refine ⟨|r|, abs_pos.mpr fun hr ↦ ?_, by rw [sq_abs, sq]⟩
  rw [hr, mul_zero] at hn; exact hn.false

private lemma isSquare_mul_sq_iff {k n : ℤ} (hk : k ≠ 0) :
    IsSquare (k ^ 2 * n) ↔ IsSquare n := by
  refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨k * r, by linear_combination k ^ 2 * hr⟩⟩
  rintro ⟨r, hr⟩
  have hsq : k ^ 2 ∣ r ^ 2 := ⟨n, by linear_combination -hr⟩
  rcases (Int.pow_dvd_pow_iff two_ne_zero).mp hsq with ⟨m, rfl⟩
  exact ⟨m, mul_left_cancel₀ (pow_ne_zero 2 hk) (by linear_combination hr)⟩

private lemma not_sq_eq_prime_mul_sq {p : ℕ} (hp : Nat.Prime p) {a b : ℤ} (hb : b ≠ 0) :
    a ^ 2 ≠ (p : ℤ) * b ^ 2 := by
  suffices ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → y ≠ 0 → x ^ 2 ≠ (p : ℤ) * y ^ 2 from
    this b.natAbs a b rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hyn hy hxy
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow (n := 2) ⟨y ^ 2, hxy⟩
    rcases hpx with ⟨x', rfl⟩
    have hpy : (p : ℤ) ∣ y := hpZ.dvd_of_dvd_pow (n := 2)
      ⟨x' ^ 2, mul_left_cancel₀ hp0 (by linear_combination -hxy)⟩
    rcases hpy with ⟨y', rfl⟩
    have hy' : y' ≠ 0 := right_ne_zero_of_mul hy
    have hlt : y'.natAbs < n := by
      rw [← hyn, Int.natAbs_mul, Int.natAbs_natCast]
      have := hp.one_lt; have := Int.natAbs_pos.mpr hy'; nlinarith
    exact ih y'.natAbs hlt x' y' rfl hy'
      (mul_left_cancel₀ (pow_ne_zero 2 hp0) (by linear_combination hxy))

private lemma sq_mod_eight_of_odd {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  have hq : z = 4 * (z / 4) + 1 ∨ z = 4 * (z / 4) + 3 := by omega
  rcases hq with h | h
  · rw [h]; have : (4 * (z / 4) + 1) ^ 2 = 8 * (2 * (z / 4) ^ 2 + (z / 4)) + 1 := by ring
    omega
  · rw [h]; have : (4 * (z / 4) + 3) ^ 2 = 8 * (2 * (z / 4) ^ 2 + 3 * (z / 4) + 1) + 1 := by ring
    omega

private lemma not_odd_and_odd_of_isSquare_sq_add_sq {x y : ℤ} (h : IsSquare (x ^ 2 + y ^ 2)) :
    x % 2 = 0 ∨ y % 2 = 0 := by
  rcases h with ⟨r, hr⟩
  by_contra hodd; push Not at hodd
  have hx : x ^ 2 % 4 = 1 := by have := sq_mod_eight_of_odd (by omega : x % 2 = 1); omega
  have hy : y ^ 2 % 4 = 1 := by have := sq_mod_eight_of_odd (by omega : y % 2 = 1); omega
  exact Int.sq_ne_two_mod_four r (by rw [← hr, Int.add_emod, hx, hy]; norm_num)

private lemma four_dvd_of_odd_and_even_isSquare_sq_add_sq {a b : ℤ} (ha : a % 2 = 1)
    (hb : b % 2 = 0) (h : IsSquare (a ^ 2 + b ^ 2)) : 4 ∣ b := by
  rcases h with ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb
  have ha8 : a ^ 2 % 8 = 1 := sq_mod_eight_of_odd ha
  have hr_odd : r % 2 = 1 := by
    by_contra hre
    obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero (by omega : r % 2 = 0)
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    have : 2 * t * (2 * t) = 4 * t ^ 2 := by ring
    omega
  have hr8 : (r * r) % 8 = 1 := by rw [← sq]; exact sq_mod_eight_of_odd hr_odd
  have hk2 : 2 ∣ k := by
    by_contra hko
    have hk8 : k ^ 2 % 8 = 1 := sq_mod_eight_of_odd (by omega : k % 2 = 1)
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  rcases hk2 with ⟨m, rfl⟩; exact ⟨m, by ring⟩

/-! ### Integer Euler bricks and perfect cuboids -/

/-- An integer triple $(a, b, c) \in \mathbb{Z}^3$ is an **Euler brick** if $a, b, c > 0$ and
$a^2 + b^2$, $a^2 + c^2$, and $b^2 + c^2$ are integer squares. -/
def IsEulerBrick (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a ^ 2 + c ^ 2) ∧ IsSquare (b ^ 2 + c ^ 2)

@[simp, grind =]
theorem isEulerBrick_iff {a b c : ℤ} :
    IsEulerBrick a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a ^ 2 + c ^ 2) ∧ IsSquare (b ^ 2 + c ^ 2) := (Iff.rfl)

/-- Characterization of `EulerBrick.IsEulerBrick` via explicit integer face diagonals. -/
theorem isEulerBrick_iff_exists_sq {a b c : ℤ} :
    IsEulerBrick a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ (∃ p : ℤ, a ^ 2 + b ^ 2 = p ^ 2) ∧
        (∃ q : ℤ, a ^ 2 + c ^ 2 = q ^ 2) ∧ (∃ r : ℤ, b ^ 2 + c ^ 2 = r ^ 2) := by
  simp only [isEulerBrick_iff, IsSquare, sq]

/-- Characterization of `EulerBrick.IsEulerBrick` via strictly positive integer face diagonals. -/
theorem isEulerBrick_iff_exists_pos_sq {a b c : ℤ} :
    IsEulerBrick a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ (∃ p : ℤ, 0 < p ∧ a ^ 2 + b ^ 2 = p ^ 2) ∧
        (∃ q : ℤ, 0 < q ∧ a ^ 2 + c ^ 2 = q ^ 2) ∧ (∃ r : ℤ, 0 < r ∧ b ^ 2 + c ^ 2 = r ^ 2) := by
  refine ⟨fun ⟨ha, hb, hc, h₁₂, h₁₃, h₂₃⟩ ↦ ⟨ha, hb, hc,
      exists_pos_sq_of_isSquare_pos (by positivity) h₁₂,
      exists_pos_sq_of_isSquare_pos (by positivity) h₁₃,
      exists_pos_sq_of_isSquare_pos (by positivity) h₂₃⟩,
    fun ⟨ha, hb, hc, ⟨p, _, hp⟩, ⟨q, _, hq⟩, ⟨r, _, hr⟩⟩ ↦ ⟨ha, hb, hc,
      ⟨p, by linear_combination hp⟩, ⟨q, by linear_combination hq⟩, ⟨r, by linear_combination hr⟩⟩⟩

/-- An integer Euler brick $(a, b, c)$ is **primitive** if $\gcd(a, b, c) = 1$. -/
def IsPrimitiveEulerBrick (a b c : ℤ) : Prop :=
  IsEulerBrick a b c ∧ Int.gcd (Int.gcd a b) c = 1

@[simp, grind =]
theorem isPrimitiveEulerBrick_iff {a b c : ℤ} :
    IsPrimitiveEulerBrick a b c ↔ IsEulerBrick a b c ∧ Int.gcd (Int.gcd a b) c = 1 := (Iff.rfl)

/-- Characterization of `EulerBrick.IsPrimitiveEulerBrick` by common-divisor triviality. -/
theorem isPrimitiveEulerBrick_iff_dvd_isUnit {a b c : ℤ} :
    IsPrimitiveEulerBrick a b c ↔
      IsEulerBrick a b c ∧ ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d := by
  rw [isPrimitiveEulerBrick_iff]
  refine and_congr_right fun _ ↦ ⟨fun hgcd d hda hdb hdc ↦ ?_, fun hdvd ↦ ?_⟩
  · have hdabc : d ∣ (Int.gcd (Int.gcd a b) c : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd hda hdb) hdc
    rw [hgcd] at hdabc; exact isUnit_of_dvd_one hdabc
  · set g : ℕ := Int.gcd (Int.gcd a b) c
    have hgab : (g : ℤ) ∣ (Int.gcd a b : ℤ) := Int.gcd_dvd_left (Int.gcd a b) c
    have hu := hdvd g (dvd_trans hgab (Int.gcd_dvd_left a b))
      (dvd_trans hgab (Int.gcd_dvd_right a b)) (Int.gcd_dvd_right (Int.gcd a b) c)
    have : (g : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg g) hu.dvd
    omega

/-- An integer triple $(a, b, c) \in \mathbb{Z}^3$ is a **perfect cuboid** if it is an Euler brick
whose space diagonal squared $a^2 + b^2 + c^2$ is an integer square. -/
def IsPerfectCuboid (a b c : ℤ) : Prop :=
  IsEulerBrick a b c ∧ IsSquare (a ^ 2 + b ^ 2 + c ^ 2)

@[simp, grind =]
theorem isPerfectCuboid_iff {a b c : ℤ} :
    IsPerfectCuboid a b c ↔ IsEulerBrick a b c ∧ IsSquare (a ^ 2 + b ^ 2 + c ^ 2) := (Iff.rfl)

/-- An integer triple $(a, b, c) \in \mathbb{Z}^3$ is a **primitive perfect cuboid** if it is both a
primitive Euler brick and a perfect cuboid. -/
def IsPrimitivePerfectCuboid (a b c : ℤ) : Prop :=
  IsPrimitiveEulerBrick a b c ∧ IsSquare (a ^ 2 + b ^ 2 + c ^ 2)

@[simp, grind =]
theorem isPrimitivePerfectCuboid_iff {a b c : ℤ} :
    IsPrimitivePerfectCuboid a b c ↔
      IsPrimitiveEulerBrick a b c ∧ IsSquare (a ^ 2 + b ^ 2 + c ^ 2) := (Iff.rfl)

lemma IsEulerBrick.pos₁ {a b c : ℤ} (h : IsEulerBrick a b c) : 0 < a := h.1

lemma IsEulerBrick.pos₂ {a b c : ℤ} (h : IsEulerBrick a b c) : 0 < b := h.2.1

lemma IsEulerBrick.pos₃ {a b c : ℤ} (h : IsEulerBrick a b c) : 0 < c := h.2.2.1

lemma IsEulerBrick.isSquare₁₂ {a b c : ℤ} (h : IsEulerBrick a b c) :
    IsSquare (a ^ 2 + b ^ 2) := h.2.2.2.1

lemma IsEulerBrick.isSquare₁₃ {a b c : ℤ} (h : IsEulerBrick a b c) :
    IsSquare (a ^ 2 + c ^ 2) := h.2.2.2.2.1

lemma IsEulerBrick.isSquare₂₃ {a b c : ℤ} (h : IsEulerBrick a b c) :
    IsSquare (b ^ 2 + c ^ 2) := h.2.2.2.2.2

lemma IsPrimitiveEulerBrick.isEulerBrick {a b c : ℤ} (h : IsPrimitiveEulerBrick a b c) :
    IsEulerBrick a b c := h.1

lemma IsPerfectCuboid.isEulerBrick {a b c : ℤ} (h : IsPerfectCuboid a b c) :
    IsEulerBrick a b c := h.1

lemma IsPerfectCuboid.isSquare_space {a b c : ℤ} (h : IsPerfectCuboid a b c) :
    IsSquare (a ^ 2 + b ^ 2 + c ^ 2) := h.2

lemma IsPrimitivePerfectCuboid.isPrimitiveEulerBrick {a b c : ℤ}
    (h : IsPrimitivePerfectCuboid a b c) : IsPrimitiveEulerBrick a b c := h.1

lemma IsPrimitivePerfectCuboid.isPerfectCuboid {a b c : ℤ}
    (h : IsPrimitivePerfectCuboid a b c) : IsPerfectCuboid a b c := ⟨h.1.1, h.2⟩

/-! ### Symmetry, scaling, and primitive reduction -/

/-- Swapping the first two edges preserves `EulerBrick.IsEulerBrick`. -/
theorem IsEulerBrick.swap₁₂ {a b c : ℤ} (h : IsEulerBrick a b c) : IsEulerBrick b a c :=
  ⟨h.pos₂, h.pos₁, h.pos₃, by simpa [add_comm] using h.isSquare₁₂, h.isSquare₂₃, h.isSquare₁₃⟩

/-- Swapping the last two edges preserves `EulerBrick.IsEulerBrick`. -/
theorem IsEulerBrick.swap₂₃ {a b c : ℤ} (h : IsEulerBrick a b c) : IsEulerBrick a c b :=
  ⟨h.pos₁, h.pos₃, h.pos₂, h.isSquare₁₃, h.isSquare₁₂, by simpa [add_comm] using h.isSquare₂₃⟩

/-- Cyclically permuting the edges preserves `EulerBrick.IsEulerBrick`. -/
theorem IsEulerBrick.cycle {a b c : ℤ} (h : IsEulerBrick a b c) : IsEulerBrick b c a :=
  h.swap₁₂.swap₂₃

theorem isEulerBrick_swap₁₂_iff {a b c : ℤ} : IsEulerBrick b a c ↔ IsEulerBrick a b c :=
  ⟨IsEulerBrick.swap₁₂, IsEulerBrick.swap₁₂⟩

theorem isEulerBrick_swap₂₃_iff {a b c : ℤ} : IsEulerBrick a c b ↔ IsEulerBrick a b c :=
  ⟨IsEulerBrick.swap₂₃, IsEulerBrick.swap₂₃⟩

theorem IsPrimitiveEulerBrick.swap₁₂ {a b c : ℤ} (h : IsPrimitiveEulerBrick a b c) :
    IsPrimitiveEulerBrick b a c := by
  rw [isPrimitiveEulerBrick_iff_dvd_isUnit] at h ⊢
  exact ⟨h.1.swap₁₂, fun d hdb hda hdc ↦ h.2 d hda hdb hdc⟩

theorem IsPrimitiveEulerBrick.swap₂₃ {a b c : ℤ} (h : IsPrimitiveEulerBrick a b c) :
    IsPrimitiveEulerBrick a c b := by
  rw [isPrimitiveEulerBrick_iff_dvd_isUnit] at h ⊢
  exact ⟨h.1.swap₂₃, fun d hda hdc hdb ↦ h.2 d hda hdb hdc⟩

theorem IsPrimitiveEulerBrick.cycle {a b c : ℤ} (h : IsPrimitiveEulerBrick a b c) :
    IsPrimitiveEulerBrick b c a := h.swap₁₂.swap₂₃

theorem IsPerfectCuboid.swap₁₂ {a b c : ℤ} (h : IsPerfectCuboid a b c) :
    IsPerfectCuboid b a c := ⟨h.1.swap₁₂, by convert h.2 using 1; ring⟩

theorem IsPerfectCuboid.swap₂₃ {a b c : ℤ} (h : IsPerfectCuboid a b c) :
    IsPerfectCuboid a c b := ⟨h.1.swap₂₃, by convert h.2 using 1; ring⟩

theorem IsPerfectCuboid.cycle {a b c : ℤ} (h : IsPerfectCuboid a b c) :
    IsPerfectCuboid b c a := h.swap₁₂.swap₂₃

theorem IsPrimitivePerfectCuboid.swap₁₂ {a b c : ℤ} (h : IsPrimitivePerfectCuboid a b c) :
    IsPrimitivePerfectCuboid b a c := ⟨h.1.swap₁₂, by convert h.2 using 1; ring⟩

theorem IsPrimitivePerfectCuboid.swap₂₃ {a b c : ℤ} (h : IsPrimitivePerfectCuboid a b c) :
    IsPrimitivePerfectCuboid a c b := ⟨h.1.swap₂₃, by convert h.2 using 1; ring⟩

theorem IsPrimitivePerfectCuboid.cycle {a b c : ℤ} (h : IsPrimitivePerfectCuboid a b c) :
    IsPrimitivePerfectCuboid b c a := h.swap₁₂.swap₂₃

/-- Positive scaling invariance for `EulerBrick.IsEulerBrick`. -/
theorem isEulerBrick_mul_left_iff {k a b c : ℤ} (hk : 0 < k) :
    IsEulerBrick (k * a) (k * b) (k * c) ↔ IsEulerBrick a b c := by
  simp only [isEulerBrick_iff, mul_pos_iff_of_pos_left hk]
  have h12 : (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) := by ring
  have h13 : (k * a) ^ 2 + (k * c) ^ 2 = k ^ 2 * (a ^ 2 + c ^ 2) := by ring
  have h23 : (k * b) ^ 2 + (k * c) ^ 2 = k ^ 2 * (b ^ 2 + c ^ 2) := by ring
  rw [h12, h13, h23, isSquare_mul_sq_iff hk.ne', isSquare_mul_sq_iff hk.ne',
    isSquare_mul_sq_iff hk.ne']

theorem IsEulerBrick.mul_left {a b c k : ℤ} (h : IsEulerBrick a b c) (hk : 0 < k) :
    IsEulerBrick (k * a) (k * b) (k * c) := (isEulerBrick_mul_left_iff hk).mpr h

/-- Positive scaling invariance for `EulerBrick.IsPerfectCuboid`. -/
theorem isPerfectCuboid_mul_left_iff {k a b c : ℤ} (hk : 0 < k) :
    IsPerfectCuboid (k * a) (k * b) (k * c) ↔ IsPerfectCuboid a b c := by
  simp only [isPerfectCuboid_iff, isEulerBrick_mul_left_iff hk]
  have hsp : (k * a) ^ 2 + (k * b) ^ 2 + (k * c) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [hsp, isSquare_mul_sq_iff hk.ne']

theorem IsPerfectCuboid.mul_left {a b c k : ℤ} (h : IsPerfectCuboid a b c) (hk : 0 < k) :
    IsPerfectCuboid (k * a) (k * b) (k * c) := (isPerfectCuboid_mul_left_iff hk).mpr h

/-- **Primitive reduction for Euler bricks**: every Euler brick $(a, b, c)$ is a positive integer
multiple of a primitive Euler brick $(a_0, b_0, c_0)$. -/
theorem IsEulerBrick.exists_primitive {a b c : ℤ} (h : IsEulerBrick a b c) :
    ∃ k a₀ b₀ c₀ : ℤ,
      0 < k ∧ a = k * a₀ ∧ b = k * b₀ ∧ c = k * c₀ ∧ IsPrimitiveEulerBrick a₀ b₀ c₀ := by
  set k : ℤ := (Int.gcd (Int.gcd a b) c : ℤ)
  have hk_pos : 0 < k := Int.natCast_pos.mpr <| Nat.pos_of_ne_zero fun hg0 ↦
    h.pos₁.ne' (Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp (Int.gcd_eq_zero_iff.mp hg0).1)).1
  have hkab : k ∣ (Int.gcd a b : ℤ) := Int.gcd_dvd_left (Int.gcd a b) c
  rcases dvd_trans hkab (Int.gcd_dvd_left a b) with ⟨a₀, ha₀⟩
  rcases dvd_trans hkab (Int.gcd_dvd_right a b) with ⟨b₀, hb₀⟩
  rcases Int.gcd_dvd_right (Int.gcd a b) c with ⟨c₀, hc₀⟩
  refine ⟨k, a₀, b₀, c₀, hk_pos, ha₀, hb₀, hc₀, isPrimitiveEulerBrick_iff_dvd_isUnit.mpr
    ⟨(isEulerBrick_mul_left_iff hk_pos).mp (by rwa [← ha₀, ← hb₀, ← hc₀]),
      fun d hda hdb hdc ↦ ?_⟩⟩
  rcases Int.dvd_coe_gcd
    (Int.dvd_coe_gcd (ha₀ ▸ mul_dvd_mul_left k hda) (hb₀ ▸ mul_dvd_mul_left k hdb))
    (hc₀ ▸ mul_dvd_mul_left k hdc) with ⟨t, ht⟩
  exact isUnit_of_dvd_one ⟨t, mul_left_cancel₀ hk_pos.ne' (by linear_combination ht)⟩

/-- **Primitive reduction for perfect cuboids**: every perfect cuboid $(a, b, c)$ is a positive
integer multiple of a primitive perfect cuboid $(a_0, b_0, c_0)$. -/
theorem IsPerfectCuboid.exists_primitive {a b c : ℤ} (h : IsPerfectCuboid a b c) :
    ∃ k a₀ b₀ c₀ : ℤ,
      0 < k ∧ a = k * a₀ ∧ b = k * b₀ ∧ c = k * c₀ ∧ IsPrimitivePerfectCuboid a₀ b₀ c₀ := by
  obtain ⟨k, a₀, b₀, c₀, hk, ha, hb, hc, hprim⟩ := h.isEulerBrick.exists_primitive
  exact ⟨k, a₀, b₀, c₀, hk, ha, hb, hc, hprim,
    ((isPerfectCuboid_mul_left_iff hk).mp (by rwa [← ha, ← hb, ← hc])).isSquare_space⟩

/-! ### Distinctness of edges, parity, divisibility by 4, and reciprocal bricks -/

/-- The first two edges of any Euler brick are distinct ($a \ne b$). -/
theorem IsEulerBrick.ne₁₂ {a b c : ℤ} (h : IsEulerBrick a b c) : a ≠ b := by
  rintro rfl
  rcases h.isSquare₁₂ with ⟨r, hr⟩
  exact not_sq_eq_prime_mul_sq Nat.prime_two (a := r) h.pos₁.ne'
    (by push_cast; linear_combination -hr)

theorem IsEulerBrick.ne₁₃ {a b c : ℤ} (h : IsEulerBrick a b c) : a ≠ c := h.swap₂₃.ne₁₂

theorem IsEulerBrick.ne₂₃ {a b c : ℤ} (h : IsEulerBrick a b c) : b ≠ c := h.cycle.ne₁₂

/-- **Parity theorem for primitive Euler bricks**: among the three edges of any primitive Euler
brick, exactly one edge is odd and the other two edges are even. -/
theorem IsPrimitiveEulerBrick.exactly_one_odd {a b c : ℤ} (h : IsPrimitiveEulerBrick a b c) :
    (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0) ∨
      (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0) ∨
      (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1) := by
  have hab := not_odd_and_odd_of_isSquare_sq_add_sq h.isEulerBrick.isSquare₁₂
  have hac := not_odd_and_odd_of_isSquare_sq_add_sq h.isEulerBrick.isSquare₁₃
  have hbc := not_odd_and_odd_of_isSquare_sq_add_sq h.isEulerBrick.isSquare₂₃
  have hnot_all_even : ¬ (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0) := by
    rintro ⟨ha, hb, hc⟩
    rcases Int.isUnit_iff.mp ((isPrimitiveEulerBrick_iff_dvd_isUnit.mp h).2 2
      (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
      (Int.dvd_of_emod_eq_zero hc)) with h2 | h2 <;> omega
  omega

/-- **Parity and mod-4 divisibility for primitive Euler bricks**: in every primitive Euler brick,
one edge is odd and both even edges are divisible by $4$. -/
theorem IsPrimitiveEulerBrick.parity_and_four_dvd {a b c : ℤ} (h : IsPrimitiveEulerBrick a b c) :
    (a % 2 = 1 ∧ 4 ∣ b ∧ 4 ∣ c) ∨
      (b % 2 = 1 ∧ 4 ∣ a ∧ 4 ∣ c) ∨
      (c % 2 = 1 ∧ 4 ∣ a ∧ 4 ∣ b) := by
  rcases h.exactly_one_odd with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact Or.inl ⟨ha,
      four_dvd_of_odd_and_even_isSquare_sq_add_sq ha hb h.isEulerBrick.isSquare₁₂,
      four_dvd_of_odd_and_even_isSquare_sq_add_sq ha hc h.isEulerBrick.isSquare₁₃⟩
  · exact Or.inr (Or.inl ⟨hb,
      four_dvd_of_odd_and_even_isSquare_sq_add_sq hb ha h.isEulerBrick.swap₁₂.isSquare₁₂,
      four_dvd_of_odd_and_even_isSquare_sq_add_sq hb hc h.isEulerBrick.isSquare₂₃⟩)
  · exact Or.inr (Or.inr ⟨hc,
      four_dvd_of_odd_and_even_isSquare_sq_add_sq hc ha h.isEulerBrick.swap₂₃.swap₁₂.isSquare₁₂,
      four_dvd_of_odd_and_even_isSquare_sq_add_sq hc hb h.isEulerBrick.swap₂₃.isSquare₂₃⟩)

/-- **Reciprocal Euler brick duality**: if $(a, b, c)$ is an Euler brick, then $(bc, ac, ab)$ is
also an Euler brick. -/
theorem IsEulerBrick.reciprocal {a b c : ℤ} (h : IsEulerBrick a b c) :
    IsEulerBrick (b * c) (a * c) (a * b) := by
  rcases h with ⟨ha, hb, hc, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩
  exact ⟨mul_pos hb hc, mul_pos ha hc, mul_pos ha hb,
    ⟨c * p, by linear_combination c ^ 2 * hp⟩,
    ⟨b * q, by linear_combination b ^ 2 * hq⟩,
    ⟨a * r, by linear_combination a ^ 2 * hr⟩⟩

/-- **Halcke's primitive Euler brick** $(44, 117, 240)$. -/
theorem isPrimitiveEulerBrick_44_117_240 : IsPrimitiveEulerBrick 44 117 240 :=
  ⟨⟨by norm_num, by norm_num, by norm_num, ⟨125, by norm_num⟩,
    ⟨244, by norm_num⟩, ⟨267, by norm_num⟩⟩, by decide⟩

/-- Halcke's brick $(44, 117, 240)$ is not a perfect cuboid ($270^2 < 73225 < 271^2$). -/
theorem not_isPerfectCuboid_44_117_240 : ¬ IsPerfectCuboid 44 117 240 := fun h ↦
  not_isSquare_of_sq_lt_lt_sq (k := 270) (by norm_num) (by norm_num) (by norm_num) h.isSquare_space

/-- Concrete negative witness: $(3, 4, 5)$ is not an Euler brick ($5^2 < 34 < 6^2$). -/
theorem not_isEulerBrick_3_4_5 : ¬ IsEulerBrick 3 4 5 := fun h ↦
  not_isSquare_of_sq_lt_lt_sq (k := 5) (by norm_num) (by norm_num) (by norm_num) h.isSquare₁₃

/-! ### Saunderson–Euler parametric families -/

/-- First Saunderson edge polynomial $u (4 v^2 - w^2)$ over a commutative ring. -/
def saundersonX {R : Type*} [CommRing R] (u v w : R) : R := u * (4 * v ^ 2 - w ^ 2)

/-- Second Saunderson edge polynomial $v (4 u^2 - w^2)$ over a commutative ring. -/
def saundersonY {R : Type*} [CommRing R] (u v w : R) : R := v * (4 * u ^ 2 - w ^ 2)

/-- Third Saunderson edge polynomial $4 u v w$ over a commutative ring. -/
def saundersonZ {R : Type*} [CommRing R] (u v w : R) : R := 4 * u * v * w

theorem saundersonX_def {R : Type*} [CommRing R] (u v w : R) :
    saundersonX u v w = u * (4 * v ^ 2 - w ^ 2) := (rfl)

theorem saundersonY_def {R : Type*} [CommRing R] (u v w : R) :
    saundersonY u v w = v * (4 * u ^ 2 - w ^ 2) := (rfl)

theorem saundersonZ_def {R : Type*} [CommRing R] (u v w : R) :
    saundersonZ u v w = 4 * u * v * w := (rfl)

/-- First algebraic Saunderson face-diagonal identity: $X^2 + Z^2 = (u (4 v^2 + w^2))^2$. -/
theorem saundersonX_sq_add_saundersonZ_sq {R : Type*} [CommRing R] (u v w : R) :
    saundersonX u v w ^ 2 + saundersonZ u v w ^ 2 = (u * (4 * v ^ 2 + w ^ 2)) ^ 2 := by
  rw [saundersonX_def, saundersonZ_def]; ring

/-- Second algebraic Saunderson face-diagonal identity: $Y^2 + Z^2 = (v (4 u^2 + w^2))^2$. -/
theorem saundersonY_sq_add_saundersonZ_sq {R : Type*} [CommRing R] (u v w : R) :
    saundersonY u v w ^ 2 + saundersonZ u v w ^ 2 = (v * (4 * u ^ 2 + w ^ 2)) ^ 2 := by
  rw [saundersonY_def, saundersonZ_def]; ring

/-- Third algebraic Saunderson face-diagonal identity: if $u^2 + v^2 = w^2$ then
$X^2 + Y^2 = (w^3)^2$. -/
theorem saundersonX_sq_add_saundersonY_sq {R : Type*} [CommRing R] {u v w : R}
    (h : u ^ 2 + v ^ 2 = w ^ 2) :
    saundersonX u v w ^ 2 + saundersonY u v w ^ 2 = (w ^ 3) ^ 2 := by
  rw [saundersonX_def, saundersonY_def]
  have hw2 : w ^ 2 = u ^ 2 + v ^ 2 := h.symm
  have hw6 : (w ^ 3) ^ 2 = (w ^ 2) ^ 3 := by ring
  rw [hw6, hw2]; ring

/-- **Saunderson's parametric family of Euler bricks (1740)**: every positive integer Pythagorean
triple $(u, v, w)$ generates an Euler brick $(|u(4v^2 - w^2)|, |v(4u^2 - w^2)|, 4uvw)$.
Non-vanishing of the first two edges holds automatically because $\sqrt{3}$ is irrational. -/
theorem saunderson_isEulerBrick {u v w : ℤ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : PythagoreanTriple u v w) :
    IsEulerBrick |saundersonX u v w| |saundersonY u v w| (saundersonZ u v w) := by
  have hsq : u ^ 2 + v ^ 2 = w ^ 2 := by linear_combination h.eq
  have hx_ne : saundersonX u v w ≠ 0 := by
    rw [saundersonX_def]
    exact mul_ne_zero hu.ne' (sub_ne_zero.mpr fun h4v ↦
      not_sq_eq_prime_mul_sq Nat.prime_three (a := u) hv.ne' (by push_cast; linarith))
  have hy_ne : saundersonY u v w ≠ 0 := by
    rw [saundersonY_def]
    exact mul_ne_zero hv.ne' (sub_ne_zero.mpr fun h4u ↦
      not_sq_eq_prime_mul_sq Nat.prime_three (a := v) hu.ne' (by push_cast; linarith))
  refine ⟨abs_pos.mpr hx_ne, abs_pos.mpr hy_ne, by rw [saundersonZ_def]; positivity,
    ⟨w ^ 3, by rw [sq_abs, sq_abs, saundersonX_sq_add_saundersonY_sq hsq, sq]⟩,
    ⟨u * (4 * v ^ 2 + w ^ 2), by rw [sq_abs, saundersonX_sq_add_saundersonZ_sq, sq]⟩,
    ⟨v * (4 * u ^ 2 + w ^ 2), by rw [sq_abs, saundersonY_sq_add_saundersonZ_sq, sq]⟩⟩

/-- First Euler one-parameter brick polynomial $n^6 - 15 n^4 + 15 n^2 - 1$. -/
def eulerPolyX {R : Type*} [CommRing R] (n : R) : R := n ^ 6 - 15 * n ^ 4 + 15 * n ^ 2 - 1

/-- Second Euler one-parameter brick polynomial $6 n^5 - 20 n^3 + 6 n$. -/
def eulerPolyY {R : Type*} [CommRing R] (n : R) : R := 6 * n ^ 5 - 20 * n ^ 3 + 6 * n

/-- Third Euler one-parameter brick polynomial $8 n^5 - 8 n$. -/
def eulerPolyZ {R : Type*} [CommRing R] (n : R) : R := 8 * n ^ 5 - 8 * n

theorem eulerPolyX_def {R : Type*} [CommRing R] (n : R) :
    eulerPolyX n = n ^ 6 - 15 * n ^ 4 + 15 * n ^ 2 - 1 := (rfl)

theorem eulerPolyY_def {R : Type*} [CommRing R] (n : R) :
    eulerPolyY n = 6 * n ^ 5 - 20 * n ^ 3 + 6 * n := (rfl)

theorem eulerPolyZ_def {R : Type*} [CommRing R] (n : R) :
    eulerPolyZ n = 8 * n ^ 5 - 8 * n := (rfl)

theorem eulerPolyX_eq_neg_saundersonX {R : Type*} [CommRing R] (n : R) :
    eulerPolyX n = -saundersonX (n ^ 2 - 1) (2 * n) (n ^ 2 + 1) := by
  rw [eulerPolyX_def, saundersonX_def]; ring

theorem eulerPolyY_eq_saundersonY {R : Type*} [CommRing R] (n : R) :
    eulerPolyY n = saundersonY (n ^ 2 - 1) (2 * n) (n ^ 2 + 1) := by
  rw [eulerPolyY_def, saundersonY_def]; ring

theorem eulerPolyZ_eq_saundersonZ {R : Type*} [CommRing R] (n : R) :
    eulerPolyZ n = saundersonZ (n ^ 2 - 1) (2 * n) (n ^ 2 + 1) := by
  rw [eulerPolyZ_def, saundersonZ_def]; ring

/-- **Euler's one-parameter family of Euler bricks**: for every integer $n > 1$, the triple
$(|n^6 - 15 n^4 + 15 n^2 - 1|, |6 n^5 - 20 n^3 + 6 n|, 8 n^5 - 8 n)$ is an Euler brick. -/
theorem eulerPoly_isEulerBrick {n : ℤ} (hn : 1 < n) :
    IsEulerBrick |eulerPolyX n| |eulerPolyY n| (eulerPolyZ n) := by
  rw [eulerPolyX_eq_neg_saundersonX, abs_neg, eulerPolyY_eq_saundersonY, eulerPolyZ_eq_saundersonZ]
  refine saunderson_isEulerBrick (by nlinarith) (by linarith) (by positivity) ?_
  change (n ^ 2 - 1) * (n ^ 2 - 1) + (2 * n) * (2 * n) = (n ^ 2 + 1) * (n ^ 2 + 1); ring

/-! ### Real rectangular parallelepipeds and integrality counts -/

/-- The Euclidean face diagonal $\sqrt{a^2 + b^2}$. -/
noncomputable def faceDiag (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2)

/-- The Euclidean space diagonal $\sqrt{a^2 + b^2 + c^2}$. -/
noncomputable def spaceDiag (a b c : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)

theorem faceDiag_def (a b : ℝ) : faceDiag a b = Real.sqrt (a ^ 2 + b ^ 2) := (rfl)

theorem spaceDiag_def (a b c : ℝ) : spaceDiag a b c = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := (rfl)

@[simp, grind =]
theorem faceDiag_sq (a b : ℝ) : faceDiag a b ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

theorem faceDiag_nonneg (a b : ℝ) : 0 ≤ faceDiag a b := Real.sqrt_nonneg _

theorem faceDiag_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < faceDiag a b :=
  Real.sqrt_pos.mpr (by positivity)

theorem faceDiag_comm (a b : ℝ) : faceDiag a b = faceDiag b a := by
  rw [faceDiag_def, faceDiag_def, add_comm]

@[simp, grind =]
theorem spaceDiag_sq (a b c : ℝ) : spaceDiag a b c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem spaceDiag_nonneg (a b c : ℝ) : 0 ≤ spaceDiag a b c := Real.sqrt_nonneg _

theorem spaceDiag_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < spaceDiag a b c := Real.sqrt_pos.mpr (by positivity)

theorem spaceDiag_swap₁₂ (a b c : ℝ) : spaceDiag b a c = spaceDiag a b c := by
  rw [spaceDiag_def, spaceDiag_def]; congr 1; ring

theorem spaceDiag_swap₂₃ (a b c : ℝ) : spaceDiag a c b = spaceDiag a b c := by
  rw [spaceDiag_def, spaceDiag_def]; congr 1; ring

theorem spaceDiag_cycle (a b c : ℝ) : spaceDiag b c a = spaceDiag a b c := by
  rw [spaceDiag_def, spaceDiag_def]; congr 1; ring

/-- First space-diagonal right-triangle identity: $a^2 + d_{bc}^2 = g^2$. -/
theorem sq_add_faceDiag_sq_eq_spaceDiag_sq₁ (a b c : ℝ) :
    a ^ 2 + faceDiag b c ^ 2 = spaceDiag a b c ^ 2 := by rw [faceDiag_sq, spaceDiag_sq]; ring

/-- Second space-diagonal right-triangle identity: $b^2 + d_{ac}^2 = g^2$. -/
theorem sq_add_faceDiag_sq_eq_spaceDiag_sq₂ (a b c : ℝ) :
    b ^ 2 + faceDiag a c ^ 2 = spaceDiag a b c ^ 2 := by rw [faceDiag_sq, spaceDiag_sq]; ring

/-- Third space-diagonal right-triangle identity: $c^2 + d_{ab}^2 = g^2$. -/
theorem sq_add_faceDiag_sq_eq_spaceDiag_sq₃ (a b c : ℝ) :
    c ^ 2 + faceDiag a b ^ 2 = spaceDiag a b c ^ 2 := by rw [faceDiag_sq, spaceDiag_sq]; ring

/-- The seven geometric lengths $(a, b, c, d_{ab}, d_{ac}, d_{bc}, g)$ of a rectangular
parallelepiped with edges $(a, b, c) \in \mathbb{R}^3$. -/
noncomputable def cuboidElements (a b c : ℝ) : Fin 7 → ℝ :=
  ![a, b, c, faceDiag a b, faceDiag a c, faceDiag b c, spaceDiag a b c]

theorem cuboidElements_def (a b c : ℝ) :
    cuboidElements a b c =
      ![a, b, c, faceDiag a b, faceDiag a c, faceDiag b c, spaceDiag a b c] := (rfl)

@[simp, grind =] theorem cuboidElements_zero (a b c : ℝ) : cuboidElements a b c 0 = a := (rfl)

@[simp, grind =] theorem cuboidElements_one (a b c : ℝ) : cuboidElements a b c 1 = b := (rfl)

@[simp, grind =] theorem cuboidElements_two (a b c : ℝ) : cuboidElements a b c 2 = c := (rfl)

@[simp, grind =] theorem cuboidElements_three (a b c : ℝ) :
    cuboidElements a b c 3 = faceDiag a b := (rfl)

@[simp, grind =] theorem cuboidElements_four (a b c : ℝ) :
    cuboidElements a b c 4 = faceDiag a c := (rfl)

@[simp, grind =] theorem cuboidElements_five (a b c : ℝ) :
    cuboidElements a b c 5 = faceDiag b c := (rfl)

@[simp, grind =] theorem cuboidElements_six (a b c : ℝ) :
    cuboidElements a b c 6 = spaceDiag a b c := (rfl)

/-- A real number $x \in \mathbb{R}$ is an integer if $x \in \mathbb{Z} \subset \mathbb{R}$. -/
def IsIntReal (x : ℝ) : Prop := ∃ n : ℤ, (n : ℝ) = x

theorem isIntReal_iff {x : ℝ} : IsIntReal x ↔ ∃ n : ℤ, (n : ℝ) = x := (Iff.rfl)

@[simp] theorem isIntReal_intCast (n : ℤ) : IsIntReal (n : ℝ) := ⟨n, rfl⟩

@[simp] theorem isIntReal_natCast (n : ℕ) : IsIntReal (n : ℝ) := ⟨n, by simp⟩

@[simp] theorem isIntReal_zero : IsIntReal 0 := ⟨0, by simp⟩

@[simp] theorem isIntReal_one : IsIntReal 1 := ⟨1, by simp⟩

@[simp] theorem isIntReal_ofNat (n : ℕ) [n.AtLeastTwo] : IsIntReal (ofNat(n) : ℝ) :=
  ⟨ofNat(n), by simp⟩

@[simp] theorem isIntReal_neg_iff {x : ℝ} : IsIntReal (-x) ↔ IsIntReal x :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩

theorem IsIntReal.add {x y : ℝ} (hx : IsIntReal x) (hy : IsIntReal y) : IsIntReal (x + y) := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩; exact ⟨m + n, by push_cast; rfl⟩

theorem IsIntReal.mul {x y : ℝ} (hx : IsIntReal x) (hy : IsIntReal y) : IsIntReal (x * y) := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩; exact ⟨m * n, by push_cast; rfl⟩

/-- For $n \ge 0$ in $\mathbb{Z}$, $\sqrt{n}$ is an integer real number iff $n$ is a square. -/
theorem isIntReal_sqrt_intCast_iff {n : ℤ} (hn : 0 ≤ n) :
    IsIntReal (Real.sqrt (n : ℝ)) ↔ IsSquare n := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hsq : (m : ℝ) ^ 2 = (n : ℝ) := by rw [hm, Real.sq_sqrt (by exact_mod_cast hn)]
    exact ⟨m, (Int.cast_injective (α := ℝ) (by push_cast; linarith)).symm⟩
  · refine ⟨|m|, ?_⟩
    have hcast : (n : ℝ) = (|m| : ℝ) ^ 2 := by rw [hm]; push_cast; rw [sq_abs, sq]
    rw [hcast, Real.sqrt_sq (by positivity)]; simp

theorem isIntReal_faceDiag_intCast_iff (a b : ℤ) :
    IsIntReal (faceDiag (a : ℝ) (b : ℝ)) ↔ IsSquare (a ^ 2 + b ^ 2) := by
  have hcast : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [faceDiag_def, hcast, isIntReal_sqrt_intCast_iff (by positivity)]

theorem isIntReal_spaceDiag_intCast_iff (a b c : ℤ) :
    IsIntReal (spaceDiag (a : ℝ) (b : ℝ) (c : ℝ)) ↔ IsSquare (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hcast : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 = ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) := by
    push_cast; rfl
  rw [spaceDiag_def, hcast, isIntReal_sqrt_intCast_iff (by positivity)]

/-- Number of integer elements among the seven lengths of $(a, b, c) \in \mathbb{R}^3$. -/
noncomputable def intElementCount (a b c : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin 7 ↦ IsIntReal (cuboidElements a b c i)).card

/-- Number of noninteger elements among the seven lengths of $(a, b, c) \in \mathbb{R}^3$. -/
noncomputable def nonIntElementCount (a b c : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin 7 ↦ ¬ IsIntReal (cuboidElements a b c i)).card

/-- The integer and noninteger element counts of any rectangular parallelepiped sum to $7$. -/
theorem intElementCount_add_nonIntElementCount (a b c : ℝ) :
    intElementCount a b c + nonIntElementCount a b c = 7 := by
  classical
  simpa [intElementCount, nonIntElementCount] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
      (p := fun i ↦ IsIntReal (cuboidElements a b c i))

theorem intElementCount_le_seven (a b c : ℝ) : intElementCount a b c ≤ 7 := by
  linarith [intElementCount_add_nonIntElementCount a b c]

theorem nonIntElementCount_le_seven (a b c : ℝ) : nonIntElementCount a b c ≤ 7 := by
  linarith [intElementCount_add_nonIntElementCount a b c]

/-- All seven elements are integers if and only if `intElementCount a b c = 7`. -/
theorem intElementCount_eq_seven_iff (a b c : ℝ) :
    intElementCount a b c = 7 ↔ ∀ i : Fin 7, IsIntReal (cuboidElements a b c i) := by
  classical
  have hsum := intElementCount_add_nonIntElementCount a b c
  have h1 : intElementCount a b c = 7 ↔ nonIntElementCount a b c = 0 := by omega
  rw [h1, nonIntElementCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- Exactly six of the seven elements are integers if and only if there is a unique index
$j \in \mathrm{Fin}\,7$ whose length is not an integer. -/
theorem intElementCount_eq_six_iff (a b c : ℝ) :
    intElementCount a b c = 6 ↔ ∃! j : Fin 7, ¬ IsIntReal (cuboidElements a b c j) := by
  classical
  have hsum := intElementCount_add_nonIntElementCount a b c
  have h1 : intElementCount a b c = 6 ↔ nonIntElementCount a b c = 1 := by omega
  rw [h1, nonIntElementCount, Finset.card_eq_one]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj, huniq⟩ ↦ ⟨j, Finset.ext fun k ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq k, fun hk ↦ hk ▸ hj⟩⟩⟩
  have hmem : j ∈ Finset.univ.filter (fun i : Fin 7 ↦ ¬ IsIntReal (cuboidElements a b c i)) := by
    rw [hj]; exact Finset.mem_singleton_self j
  refine ⟨j, (Finset.mem_filter.mp hmem).2, fun k hk ↦ Finset.mem_singleton.mp ?_⟩
  rw [← hj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩

/-- Lower bound on `EulerBrick.intElementCount` from an explicit subset of integer elements. -/
theorem card_le_intElementCount_of_forall {a b c : ℝ} (s : Finset (Fin 7))
    (hs : ∀ i ∈ s, IsIntReal (cuboidElements a b c i)) :
    s.card ≤ intElementCount a b c := by
  classical
  exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i hi⟩

/-- Lower bound on `EulerBrick.nonIntElementCount` from a subset of noninteger elements. -/
theorem card_le_nonIntElementCount_of_forall {a b c : ℝ} (s : Finset (Fin 7))
    (hs : ∀ i ∈ s, ¬ IsIntReal (cuboidElements a b c i)) :
    s.card ≤ nonIntElementCount a b c := by
  classical
  exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i hi⟩

/-- Upper bound on `EulerBrick.nonIntElementCount` when every noninteger element lies in `s`. -/
theorem nonIntElementCount_le_card_of_forall {a b c : ℝ} (s : Finset (Fin 7))
    (hs : ∀ i : Fin 7, ¬ IsIntReal (cuboidElements a b c i) → i ∈ s) :
    nonIntElementCount a b c ≤ s.card := by
  classical
  exact Finset.card_le_card fun i hi ↦ hs i (Finset.mem_filter.mp hi).2

/-- Exact value of `EulerBrick.intElementCount` from a membership characterization. -/
theorem intElementCount_eq_card_of_iff {a b c : ℝ} (s : Finset (Fin 7))
    (hs : ∀ i : Fin 7, IsIntReal (cuboidElements a b c i) ↔ i ∈ s) :
    intElementCount a b c = s.card := by
  classical
  simp only [intElementCount]; congr 1; ext i; simp [hs]

/-- Exact value of `EulerBrick.nonIntElementCount` from a membership characterization. -/
theorem nonIntElementCount_eq_card_of_iff {a b c : ℝ} (s : Finset (Fin 7))
    (hs : ∀ i : Fin 7, ¬ IsIntReal (cuboidElements a b c i) ↔ i ∈ s) :
    nonIntElementCount a b c = s.card := by
  classical
  simp only [nonIntElementCount]; congr 1; ext i; simp [hs]

private lemma intElementCount_eq_of_perm {a b c a' b' c' : ℝ} (σ : Equiv.Perm (Fin 7))
    (hσ : ∀ i : Fin 7, cuboidElements a' b' c' (σ i) = cuboidElements a b c i) :
    intElementCount a' b' c' = intElementCount a b c := by
  classical
  simp only [intElementCount]; symm
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [hσ i]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [← hσ (σ.symm j), σ.apply_symm_apply]

/-- Swapping the first two edges preserves `EulerBrick.intElementCount`. -/
theorem intElementCount_swap₁₂ (a b c : ℝ) : intElementCount b a c = intElementCount a b c := by
  let f : Fin 7 → Fin 7 := ![1, 0, 2, 3, 5, 4, 6]
  refine intElementCount_eq_of_perm ⟨f, f, by decide, by decide⟩ fun i ↦ ?_
  fin_cases i <;> simp [f, faceDiag_comm, spaceDiag_swap₁₂]

/-- Swapping the last two edges preserves `EulerBrick.intElementCount`. -/
theorem intElementCount_swap₂₃ (a b c : ℝ) : intElementCount a c b = intElementCount a b c := by
  let f : Fin 7 → Fin 7 := ![0, 2, 1, 4, 3, 5, 6]
  refine intElementCount_eq_of_perm ⟨f, f, by decide, by decide⟩ fun i ↦ ?_
  fin_cases i <;> simp [f, faceDiag_comm, spaceDiag_swap₂₃]

theorem intElementCount_cycle (a b c : ℝ) : intElementCount b c a = intElementCount a b c := by
  rw [intElementCount_swap₂₃, intElementCount_swap₁₂]

theorem nonIntElementCount_swap₁₂ (a b c : ℝ) :
    nonIntElementCount b a c = nonIntElementCount a b c := by
  have h1 := intElementCount_add_nonIntElementCount b a c
  have h2 := intElementCount_add_nonIntElementCount a b c
  rw [intElementCount_swap₁₂] at h1; omega

theorem nonIntElementCount_swap₂₃ (a b c : ℝ) :
    nonIntElementCount a c b = nonIntElementCount a b c := by
  have h1 := intElementCount_add_nonIntElementCount a c b
  have h2 := intElementCount_add_nonIntElementCount a b c
  rw [intElementCount_swap₂₃] at h1; omega

theorem nonIntElementCount_cycle (a b c : ℝ) :
    nonIntElementCount b c a = nonIntElementCount a b c := by
  rw [nonIntElementCount_swap₂₃, nonIntElementCount_swap₁₂]

/-! ### Real cuboid classification and six-integer trichotomy -/

/-- A positive real triple $(a, b, c)$ is a **real Euler brick** if its three edges and three face
diagonals are all integers. -/
def IsRealEulerBrick (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ IsIntReal a ∧ IsIntReal b ∧ IsIntReal c ∧
    IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧ IsIntReal (faceDiag b c)

@[simp, grind =]
theorem isRealEulerBrick_iff {a b c : ℝ} :
    IsRealEulerBrick a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ IsIntReal a ∧ IsIntReal b ∧ IsIntReal c ∧
        IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧ IsIntReal (faceDiag b c) := (Iff.rfl)

/-- A positive real triple $(a, b, c)$ is a **real perfect cuboid** if all seven elements are
integers. -/
def IsRealPerfectCuboid (a b c : ℝ) : Prop :=
  IsRealEulerBrick a b c ∧ IsIntReal (spaceDiag a b c)

@[simp, grind =]
theorem isRealPerfectCuboid_iff {a b c : ℝ} :
    IsRealPerfectCuboid a b c ↔ IsRealEulerBrick a b c ∧ IsIntReal (spaceDiag a b c) := (Iff.rfl)

/-- A positive real triple $(a, b, c)$ is a **body cuboid** (classical Euler brick with noninteger
space diagonal) if all three edges and three face diagonals are integers while the space diagonal is
not an integer. -/
def IsBodyCuboid (a b c : ℝ) : Prop :=
  IsRealEulerBrick a b c ∧ ¬ IsIntReal (spaceDiag a b c)

@[simp, grind =]
theorem isBodyCuboid_iff {a b c : ℝ} :
    IsBodyCuboid a b c ↔ IsRealEulerBrick a b c ∧ ¬ IsIntReal (spaceDiag a b c) := (Iff.rfl)

/-- A positive real triple $(a, b, c)$ is a **face cuboid** if its three edges, its space diagonal,
and exactly two of its three face diagonals are integers. -/
def IsFaceCuboid (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ IsIntReal a ∧ IsIntReal b ∧ IsIntReal c ∧
    IsIntReal (spaceDiag a b c) ∧ intElementCount a b c = 6

@[simp, grind =]
theorem isFaceCuboid_iff {a b c : ℝ} :
    IsFaceCuboid a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ IsIntReal a ∧ IsIntReal b ∧ IsIntReal c ∧
        IsIntReal (spaceDiag a b c) ∧ intElementCount a b c = 6 := (Iff.rfl)

/-- A positive real triple $(a, b, c)$ is an **edge cuboid** if its three face diagonals, its space
diagonal, and exactly two of its three edges are integers. -/
def IsEdgeCuboid (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧
    IsIntReal (faceDiag b c) ∧ IsIntReal (spaceDiag a b c) ∧ intElementCount a b c = 6

@[simp, grind =]
theorem isEdgeCuboid_iff {a b c : ℝ} :
    IsEdgeCuboid a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧
        IsIntReal (faceDiag b c) ∧ IsIntReal (spaceDiag a b c) ∧ intElementCount a b c = 6 :=
  (Iff.rfl)

private lemma isIntReal_of_ne_unique {a b c : ℝ} {j : Fin 7}
    (huniq : ∀ k, ¬ IsIntReal (cuboidElements a b c k) → k = j)
    (i : Fin 7) (hi : i ≠ j) : IsIntReal (cuboidElements a b c i) := by
  by_contra hni; exact hi (huniq i hni)

/-- Bridge from integer triples to `EulerBrick.IsRealEulerBrick`. -/
theorem isRealEulerBrick_intCast_iff {a b c : ℤ} :
    IsRealEulerBrick (a : ℝ) (b : ℝ) (c : ℝ) ↔ IsEulerBrick a b c := by
  simp only [isRealEulerBrick_iff, isEulerBrick_iff, Int.cast_pos, isIntReal_intCast, true_and,
    isIntReal_faceDiag_intCast_iff]

/-- Every real Euler brick is the real coercion of an integer `EulerBrick.IsEulerBrick`. -/
theorem isRealEulerBrick_iff_exists_isEulerBrick {a b c : ℝ} :
    IsRealEulerBrick a b c ↔
      ∃ a₀ b₀ c₀ : ℤ, a = a₀ ∧ b = b₀ ∧ c = c₀ ∧ IsEulerBrick a₀ b₀ c₀ := by
  refine ⟨fun ⟨ha, hb, hc, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩, h₁₂, h₁₃, h₂₃⟩ ↦ ?_,
    fun ⟨a₀, b₀, c₀, ha, hb, hc, h⟩ ↦ ha ▸ hb ▸ hc ▸ isRealEulerBrick_intCast_iff.mpr h⟩
  subst ha₀ hb₀ hc₀
  exact ⟨a₀, b₀, c₀, rfl, rfl, rfl, isRealEulerBrick_intCast_iff.mp
    ⟨ha, hb, hc, isIntReal_intCast a₀, isIntReal_intCast b₀, isIntReal_intCast c₀, h₁₂, h₁₃, h₂₃⟩⟩

/-- A real triple is a real perfect cuboid iff its edges are positive and all $7$ elements are
integers. -/
theorem isRealPerfectCuboid_iff_intElementCount_eq_seven {a b c : ℝ} :
    IsRealPerfectCuboid a b c ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ intElementCount a b c = 7 := by
  rw [isRealPerfectCuboid_iff, isRealEulerBrick_iff, intElementCount_eq_seven_iff]
  refine ⟨fun ⟨⟨ha, hb, hc, h0, h1, h2, h3, h4, h5⟩, h6⟩ ↦
      ⟨ha, hb, hc, fun i ↦ by fin_cases i <;> assumption⟩,
    fun ⟨ha, hb, hc, hall⟩ ↦ ⟨⟨ha, hb, hc, hall 0, hall 1, hall 2, hall 3, hall 4, hall 5⟩, hall 6⟩⟩

theorem isRealPerfectCuboid_intCast_iff {a b c : ℤ} :
    IsRealPerfectCuboid (a : ℝ) (b : ℝ) (c : ℝ) ↔ IsPerfectCuboid a b c := by
  rw [isRealPerfectCuboid_iff, isPerfectCuboid_iff, isRealEulerBrick_intCast_iff,
    isIntReal_spaceDiag_intCast_iff]

/-- Every real perfect cuboid is the real coercion of an integer `EulerBrick.IsPerfectCuboid`. -/
theorem isRealPerfectCuboid_iff_exists_isPerfectCuboid {a b c : ℝ} :
    IsRealPerfectCuboid a b c ↔
      ∃ a₀ b₀ c₀ : ℤ, a = a₀ ∧ b = b₀ ∧ c = c₀ ∧ IsPerfectCuboid a₀ b₀ c₀ := by
  refine ⟨fun ⟨heb, hsp⟩ ↦ ?_,
    fun ⟨a₀, b₀, c₀, ha, hb, hc, h⟩ ↦ ha ▸ hb ▸ hc ▸ isRealPerfectCuboid_intCast_iff.mpr h⟩
  obtain ⟨a₀, b₀, c₀, rfl, rfl, rfl, h⟩ := isRealEulerBrick_iff_exists_isEulerBrick.mp heb
  exact ⟨a₀, b₀, c₀, rfl, rfl, rfl, h, (isIntReal_spaceDiag_intCast_iff a₀ b₀ c₀).mp hsp⟩

/-- Characterization of `EulerBrick.IsBodyCuboid` by `intElementCount = 6` with noninteger space
diagonal. -/
theorem isBodyCuboid_iff_intElementCount_eq_six {a b c : ℝ} :
    IsBodyCuboid a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ intElementCount a b c = 6 ∧ ¬ IsIntReal (spaceDiag a b c) := by
  rw [isBodyCuboid_iff, isRealEulerBrick_iff, intElementCount_eq_six_iff]
  refine ⟨fun ⟨⟨ha, hb, hc, h0, h1, h2, h3, h4, h5⟩, h6⟩ ↦
      ⟨ha, hb, hc, ⟨6, h6, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩, h6⟩,
    fun ⟨ha, hb, hc, ⟨j, _, huniq⟩, h6⟩ ↦ ?_⟩
  have hj6 : j = 6 := (huniq 6 h6).symm; subst hj6
  have hall := isIntReal_of_ne_unique huniq
  exact ⟨⟨ha, hb, hc, hall 0 (by decide), hall 1 (by decide), hall 2 (by decide),
    hall 3 (by decide), hall 4 (by decide), hall 5 (by decide)⟩, h6⟩

/-- Explicit noninteger-face-diagonal characterization of `EulerBrick.IsFaceCuboid`. -/
theorem isFaceCuboid_iff_unique_nonInt {a b c : ℝ} :
    IsFaceCuboid a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        IsIntReal a ∧ IsIntReal b ∧ IsIntReal c ∧ IsIntReal (spaceDiag a b c) ∧
        ((¬ IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧ IsIntReal (faceDiag b c)) ∨
          (IsIntReal (faceDiag a b) ∧ ¬ IsIntReal (faceDiag a c) ∧ IsIntReal (faceDiag b c)) ∨
          (IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧ ¬ IsIntReal (faceDiag b c))) := by
  rw [isFaceCuboid_iff, intElementCount_eq_six_iff]
  refine ⟨fun ⟨ha, hb, hc, h0, h1, h2, h6, ⟨j, hj, huniq⟩⟩ ↦ ⟨ha, hb, hc, h0, h1, h2, h6, ?_⟩,
    fun ⟨ha, hb, hc, h0, h1, h2, h6, hdisj⟩ ↦ ⟨ha, hb, hc, h0, h1, h2, h6, ?_⟩⟩
  · have hall := isIntReal_of_ne_unique huniq
    fin_cases j <;> try exact absurd ‹_› hj
    · exact Or.inl ⟨hj, hall 4 (by decide), hall 5 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hall 3 (by decide), hj, hall 5 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hall 3 (by decide), hall 4 (by decide), hj⟩)
  · rcases hdisj with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · exact ⟨3, h3, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩
    · exact ⟨4, h4, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩
    · exact ⟨5, h5, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩

/-- Explicit noninteger-edge characterization of `EulerBrick.IsEdgeCuboid`. -/
theorem isEdgeCuboid_iff_unique_nonInt {a b c : ℝ} :
    IsEdgeCuboid a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        IsIntReal (faceDiag a b) ∧ IsIntReal (faceDiag a c) ∧ IsIntReal (faceDiag b c) ∧
        IsIntReal (spaceDiag a b c) ∧
        ((¬ IsIntReal a ∧ IsIntReal b ∧ IsIntReal c) ∨
          (IsIntReal a ∧ ¬ IsIntReal b ∧ IsIntReal c) ∨
          (IsIntReal a ∧ IsIntReal b ∧ ¬ IsIntReal c)) := by
  rw [isEdgeCuboid_iff, intElementCount_eq_six_iff]
  refine ⟨fun ⟨ha, hb, hc, h3, h4, h5, h6, ⟨j, hj, huniq⟩⟩ ↦ ⟨ha, hb, hc, h3, h4, h5, h6, ?_⟩,
    fun ⟨ha, hb, hc, h3, h4, h5, h6, hdisj⟩ ↦ ⟨ha, hb, hc, h3, h4, h5, h6, ?_⟩⟩
  · have hall := isIntReal_of_ne_unique huniq
    fin_cases j <;> try exact absurd ‹_› hj
    · exact Or.inl ⟨hj, hall 1 (by decide), hall 2 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hall 0 (by decide), hj, hall 2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hall 0 (by decide), hall 1 (by decide), hj⟩)
  · rcases hdisj with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨0, h0, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩
    · exact ⟨1, h1, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩
    · exact ⟨2, h2, fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd ‹_› hk⟩

theorem IsRealEulerBrick.swap₁₂ {a b c : ℝ} (h : IsRealEulerBrick a b c) :
    IsRealEulerBrick b a c :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
    by rw [faceDiag_comm]; exact h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.1⟩

theorem IsRealEulerBrick.swap₂₃ {a b c : ℝ} (h : IsRealEulerBrick a b c) :
    IsRealEulerBrick a c b :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1, by rw [faceDiag_comm]; exact h.2.2.2.2.2.2.2.2⟩

theorem IsRealEulerBrick.cycle {a b c : ℝ} (h : IsRealEulerBrick a b c) :
    IsRealEulerBrick b c a := h.swap₁₂.swap₂₃

theorem IsRealPerfectCuboid.swap₁₂ {a b c : ℝ} (h : IsRealPerfectCuboid a b c) :
    IsRealPerfectCuboid b a c := ⟨h.1.swap₁₂, by rw [spaceDiag_swap₁₂]; exact h.2⟩

theorem IsRealPerfectCuboid.swap₂₃ {a b c : ℝ} (h : IsRealPerfectCuboid a b c) :
    IsRealPerfectCuboid a c b := ⟨h.1.swap₂₃, by rw [spaceDiag_swap₂₃]; exact h.2⟩

theorem IsRealPerfectCuboid.cycle {a b c : ℝ} (h : IsRealPerfectCuboid a b c) :
    IsRealPerfectCuboid b c a := h.swap₁₂.swap₂₃

theorem IsBodyCuboid.swap₁₂ {a b c : ℝ} (h : IsBodyCuboid a b c) :
    IsBodyCuboid b a c := ⟨h.1.swap₁₂, by rw [spaceDiag_swap₁₂]; exact h.2⟩

theorem IsBodyCuboid.swap₂₃ {a b c : ℝ} (h : IsBodyCuboid a b c) :
    IsBodyCuboid a c b := ⟨h.1.swap₂₃, by rw [spaceDiag_swap₂₃]; exact h.2⟩

theorem IsBodyCuboid.cycle {a b c : ℝ} (h : IsBodyCuboid a b c) :
    IsBodyCuboid b c a := h.swap₁₂.swap₂₃

theorem IsFaceCuboid.swap₁₂ {a b c : ℝ} (h : IsFaceCuboid a b c) : IsFaceCuboid b a c :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
    by rw [spaceDiag_swap₁₂]; exact h.2.2.2.2.2.2.1,
    by rw [intElementCount_swap₁₂]; exact h.2.2.2.2.2.2.2⟩

theorem IsFaceCuboid.swap₂₃ {a b c : ℝ} (h : IsFaceCuboid a b c) : IsFaceCuboid a c b :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1,
    by rw [spaceDiag_swap₂₃]; exact h.2.2.2.2.2.2.1,
    by rw [intElementCount_swap₂₃]; exact h.2.2.2.2.2.2.2⟩

theorem IsFaceCuboid.cycle {a b c : ℝ} (h : IsFaceCuboid a b c) :
    IsFaceCuboid b c a := h.swap₁₂.swap₂₃

theorem IsEdgeCuboid.swap₁₂ {a b c : ℝ} (h : IsEdgeCuboid a b c) : IsEdgeCuboid b a c :=
  ⟨h.2.1, h.1, h.2.2.1, by rw [faceDiag_comm]; exact h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1,
    by rw [spaceDiag_swap₁₂]; exact h.2.2.2.2.2.2.1,
    by rw [intElementCount_swap₁₂]; exact h.2.2.2.2.2.2.2⟩

theorem IsEdgeCuboid.swap₂₃ {a b c : ℝ} (h : IsEdgeCuboid a b c) : IsEdgeCuboid a c b :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, by rw [faceDiag_comm]; exact h.2.2.2.2.2.1,
    by rw [spaceDiag_swap₂₃]; exact h.2.2.2.2.2.2.1,
    by rw [intElementCount_swap₂₃]; exact h.2.2.2.2.2.2.2⟩

theorem IsEdgeCuboid.cycle {a b c : ℝ} (h : IsEdgeCuboid a b c) :
    IsEdgeCuboid b c a := h.swap₁₂.swap₂₃

/-- **Trichotomy for six-integer cuboids**: a positive rectangular parallelepiped $(a, b, c)$ has
exact integer element count $6$ if and only if it is a body cuboid, a face cuboid, or an edge
cuboid. -/
theorem six_int_cuboid_trichotomy {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    intElementCount a b c = 6 ↔
      IsBodyCuboid a b c ∨ IsFaceCuboid a b c ∨ IsEdgeCuboid a b c := by
  refine ⟨fun h6 ↦ ?_, ?_⟩
  · obtain ⟨j, hj, huniq⟩ := (intElementCount_eq_six_iff a b c).mp h6
    have hall := isIntReal_of_ne_unique huniq
    fin_cases j <;> first
      | exact Or.inr (Or.inr ⟨ha, hb, hc, hall 3 (by decide), hall 4 (by decide),
          hall 5 (by decide), hall 6 (by decide), h6⟩)
      | exact Or.inr (Or.inl ⟨ha, hb, hc, hall 0 (by decide), hall 1 (by decide),
          hall 2 (by decide), hall 6 (by decide), h6⟩)
      | exact Or.inl (isBodyCuboid_iff_intElementCount_eq_six.mpr ⟨ha, hb, hc, h6, hj⟩)
  · rintro (h | h | h)
    · exact (isBodyCuboid_iff_intElementCount_eq_six.mp h).2.2.2.1
    · exact h.2.2.2.2.2.2.2
    · exact h.2.2.2.2.2.2.2

/-- Body cuboids and face cuboids are disjoint. -/
theorem not_isBodyCuboid_and_isFaceCuboid {a b c : ℝ} :
    ¬ (IsBodyCuboid a b c ∧ IsFaceCuboid a b c) := fun ⟨hB, hF⟩ ↦ hB.2 hF.2.2.2.2.2.2.1

/-- Body cuboids and edge cuboids are disjoint. -/
theorem not_isBodyCuboid_and_isEdgeCuboid {a b c : ℝ} :
    ¬ (IsBodyCuboid a b c ∧ IsEdgeCuboid a b c) := fun ⟨hB, hE⟩ ↦ hB.2 hE.2.2.2.2.2.2.1

/-- Face cuboids and edge cuboids are disjoint. -/
theorem not_isFaceCuboid_and_isEdgeCuboid {a b c : ℝ} :
    ¬ (IsFaceCuboid a b c ∧ IsEdgeCuboid a b c) := by
  rintro ⟨hF, hE⟩
  have hpc : IsRealPerfectCuboid a b c :=
    ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
      hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1⟩, hF.2.2.2.2.2.2.1⟩
  have h7 := (isRealPerfectCuboid_iff_intElementCount_eq_seven.mp hpc).2.2.2
  have h6 := hF.2.2.2.2.2.2.2; omega

private lemma isIntReal_sqrt_of_eq_nat_sq {x : ℝ} (m : ℕ) (hx : x = (m : ℝ) ^ 2) :
    IsIntReal (Real.sqrt x) := ⟨m, by rw [hx, Real.sqrt_sq (Nat.cast_nonneg m)]; simp⟩

/-- Positive witness for `EulerBrick.IsBodyCuboid`: Halcke's brick $(44, 117, 240)$. -/
theorem isBodyCuboid_44_117_240 : IsBodyCuboid 44 117 240 := by
  have heb : IsRealEulerBrick (44 : ℤ) (117 : ℤ) (240 : ℤ) :=
    isRealEulerBrick_intCast_iff.mpr isPrimitiveEulerBrick_44_117_240.isEulerBrick
  have hnot : ¬ IsIntReal (spaceDiag (44 : ℤ) (117 : ℤ) (240 : ℤ)) := by
    rw [isIntReal_spaceDiag_intCast_iff]
    exact fun hsq ↦ not_isPerfectCuboid_44_117_240
      ⟨isPrimitiveEulerBrick_44_117_240.isEulerBrick, hsq⟩
  simpa using And.intro heb hnot

/-- Positive witness for `EulerBrick.IsFaceCuboid`: $(104, 153, 672)$ with space diagonal $697$. -/
theorem isFaceCuboid_104_153_672 : IsFaceCuboid 104 153 672 := by
  rw [isFaceCuboid_iff_unique_nonInt]
  have h23 : ¬ IsIntReal (faceDiag (153 : ℤ) (672 : ℤ)) := by
    rw [isIntReal_faceDiag_intCast_iff]
    exact not_isSquare_of_sq_lt_lt_sq (k := 689) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, isIntReal_ofNat 104, isIntReal_ofNat 153,
    isIntReal_ofNat 672, isIntReal_sqrt_of_eq_nat_sq 697 (by norm_num),
    Or.inr (Or.inr ⟨isIntReal_sqrt_of_eq_nat_sq 185 (by norm_num),
      isIntReal_sqrt_of_eq_nat_sq 680 (by norm_num), by simpa using h23⟩)⟩

/-- Positive witness for `EulerBrick.IsEdgeCuboid`: $(520, 576, \sqrt{618849})$ with space
diagonal $1105$ and integer face diagonals $776$, $943$, and $975$. -/
theorem isEdgeCuboid_520_576_sqrt618849 : IsEdgeCuboid 520 576 (Real.sqrt 618849) := by
  rw [isEdgeCuboid_iff_unique_nonInt]
  have hsq : Real.sqrt 618849 ^ 2 = 618849 := Real.sq_sqrt (by norm_num)
  have hnotc : ¬ IsIntReal (Real.sqrt 618849) := by
    have hcast : (618849 : ℝ) = ((618849 : ℤ) : ℝ) := by norm_num
    rw [hcast, isIntReal_sqrt_intCast_iff (by norm_num)]
    exact not_isSquare_of_sq_lt_lt_sq (k := 786) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, Real.sqrt_pos.mpr (by norm_num),
    isIntReal_sqrt_of_eq_nat_sq 776 (by norm_num),
    isIntReal_sqrt_of_eq_nat_sq 943 (by rw [hsq]; norm_num),
    isIntReal_sqrt_of_eq_nat_sq 975 (by rw [hsq]; norm_num),
    isIntReal_sqrt_of_eq_nat_sq 1105 (by rw [hsq]; norm_num),
    Or.inr (Or.inr ⟨isIntReal_ofNat 520, isIntReal_ofNat 576, hnotc⟩)⟩

/-! ### Three-triangle space-diagonal theorem for perfect cuboids -/

/-- **Three-triangle space-diagonal theorem**: if $(a, b, c)$ is a perfect cuboid with integer space
diagonal $g$ ($a^2 + b^2 + c^2 = g^2$), then its positive integer face diagonals $p, q, r$ produce
three integer `PythagoreanTriple`s $(a, r, g)$, $(b, q, g)$, and $(c, p, g)$ sharing hypotenuse
$g$, each with distinct positive legs, whose three unordered leg pairs
$\{a, r\}, \{b, q\}, \{c, p\} \in \mathrm{Sym}^2(\mathbb{Z})$ are pairwise distinct (forming a
finset of cardinality $3$). -/
theorem IsPerfectCuboid.exists_three_distinct_pythagoreanTriples {a b c g : ℤ}
    (h : IsPerfectCuboid a b c) (hg_sq : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2) :
    ∃ p q r : ℤ,
      0 < p ∧ 0 < q ∧ 0 < r ∧
      a ^ 2 + b ^ 2 = p ^ 2 ∧ a ^ 2 + c ^ 2 = q ^ 2 ∧ b ^ 2 + c ^ 2 = r ^ 2 ∧
      PythagoreanTriple a r g ∧ PythagoreanTriple b q g ∧ PythagoreanTriple c p g ∧
      a ≠ r ∧ b ≠ q ∧ c ≠ p ∧
      ({s(a, r), s(b, q), s(c, p)} : Finset (Sym2 ℤ)).card = 3 := by
  obtain ⟨ha, hb, hc, ⟨p, hp, hpsq⟩, ⟨q, hq, hqsq⟩, ⟨r, hr, hrsq⟩⟩ :=
    isEulerBrick_iff_exists_pos_sq.mp h.isEulerBrick
  have harg : PythagoreanTriple a r g := by
    change a * a + r * r = g * g; linear_combination hg_sq - hrsq
  have hbqg : PythagoreanTriple b q g := by
    change b * b + q * q = g * g; linear_combination hg_sq - hqsq
  have hcpg : PythagoreanTriple c p g := by
    change c * c + p * p = g * g; linear_combination hg_sq - hpsq
  have hleg_ne : ∀ {x y : ℤ}, 0 < x → PythagoreanTriple x y g → x ≠ y := fun hx hpt heq ↦
    not_sq_eq_prime_mul_sq Nat.prime_two (a := g) hx.ne'
      (by subst heq; push_cast; linear_combination -hpt.eq)
  have hsym : ∀ {x y z w : ℤ}, x ≠ z → x ^ 2 < w ^ 2 → s(x, y) ≠ s(z, w) := fun hxz hlt ↦ by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hxz h1
    · subst h1; exact lt_irrefl _ hlt
  have hs₁₂ : s(a, r) ≠ s(b, q) := hsym h.isEulerBrick.ne₁₂ (by nlinarith)
  have hs₁₃ : s(a, r) ≠ s(c, p) := hsym h.isEulerBrick.ne₁₃ (by nlinarith)
  have hs₂₃ : s(b, q) ≠ s(c, p) := hsym h.isEulerBrick.ne₂₃ (by nlinarith)
  exact ⟨p, q, r, hp, hq, hr, hpsq, hqsq, hrsq, harg, hbqg, hcpg,
    hleg_ne ha harg, hleg_ne hb hbqg, hleg_ne hc hcpg, by
      rw [Finset.card_insert_of_notMem (by simp [hs₁₂, hs₁₃]),
        Finset.card_insert_of_notMem (by simp [hs₂₃]), Finset.card_singleton]⟩

end EulerBrick

end
