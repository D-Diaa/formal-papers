module

public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs

/-!
# Diagonal Ternary Quadratic Forms: Definitions, Identities, and Binary Refinements

This module defines representation predicates and exceptional sets for positive-definite diagonal
ternary quadratic forms $a x^2 + b y^2 + c z^2$, establishes the equivalence with
`QuadraticMap.weightedSumSquares` over $\mathbb{Z}$, proves algebraic binary and Jacobi ternary
identities over arbitrary commutative rings, and derives binary parity/coprimality refinements and
Jacobi's odd-triple ternary refinement over $\mathbb{Z}$.

## Main declarations

- `Nat.IsDiagTernaryRepr`, `Nat.isDiagTernaryRepr_def`, `Nat.isDiagTernaryRepr_iff`,
  `Nat.isDiagTernaryRepr_iff_nat`, `Nat.isDiagTernaryRepr_iff_weightedSumSquares`,
  `Nat.isDiagTernaryRepr_zero`, `Nat.IsDiagTernaryRepr.sq_mul`,
  `Nat.isDiagTernaryRepr_one_one_one_iff`, `Nat.diagTernaryExceptionalSet`,
  `Nat.diagTernaryExceptionalSet_def`, `Nat.mem_diagTernaryExceptionalSet_iff`:
  diagonal ternary representability and exceptional sets $E(a x^2 + b y^2 + c z^2)$.
- `four_mul_sq_add_three_mul_sq_eq_add`, `four_mul_sq_add_three_mul_sq_eq_sub`,
  `three_mul_sq_add_two_mul_sq`, `nine_mul_sq_add_two_mul_sq_sub`,
  `nine_mul_sq_add_two_mul_sq_add`, `twelve_mul_sq_add_sq_add_sq`:
  algebraic binary identities and Jacobi's ternary identity over commutative rings.
- `Int.exists_odd_sq_add_three_mul_sq_of_emod_eight_eq_four`,
  `Int.exists_gcd_six_eq_one_sq_add_three_mul_sq_of_odd`,
  `Int.exists_isCoprime_six_sq_add_three_mul_sq_of_odd`,
  `Int.exists_gcd_three_eq_one_sq_add_two_mul_sq`,
  `Int.exists_gcd_six_eq_one_sq_add_two_mul_sq_of_emod_eight_eq_three`,
  `Int.exists_odd_sq_add_two_mul_sq_add_six_mul_sq_of_odd`:
  binary parity/coprimality refinements and Jacobi's odd-triple ternary refinement.
-/

@[expose] public section

section DefinitionsAndIdentities

namespace Int

private lemma sq_emod_eight_mem_int (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  rcases Nat.sq_emod_eight_mem x.natAbs with h8 | h8 | h8 <;> omega

private lemma sq_emod_three_and_zero_iff (x : ℤ) :
    (x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1) ∧ (x ^ 2 % 3 = 0 → x % 3 = 0) := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  interval_cases x % 3 <;> decide

private lemma sq_emod_three_eq_zero_or_one_int (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 :=
  (sq_emod_three_and_zero_iff x).1

private lemma emod_three_eq_zero_of_sq_emod_three_eq_zero {x : ℤ} (hx : x ^ 2 % 3 = 0) :
    x % 3 = 0 := (sq_emod_three_and_zero_iff x).2 hx

private lemma gcd_three_eq_one_iff {x : ℤ} : Int.gcd x 3 = 1 ↔ ¬ (3 : ℤ) ∣ x := by
  refine ⟨fun hx hd ↦ ?_, fun h3 ↦ ?_⟩
  · have h1 : (3 : ℤ) ∣ (Int.gcd x 3 : ℤ) := Int.dvd_coe_gcd hd dvd_rfl
    rw [hx, Nat.cast_one] at h1; omega
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    have hx3 : x % 3 ≠ 0 := fun h0 ↦ h3 (Int.dvd_of_emod_eq_zero h0)
    rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h | h
    · exact ⟨1, -(x / 3), by omega⟩
    · exact ⟨-1, x / 3 + 1, by omega⟩

private lemma gcd_six_eq_one_of_odd_of_not_three_dvd {x : ℤ} (hodd : Odd x) (h3 : ¬ (3 : ℤ) ∣ x) :
    Int.gcd x 6 = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one, show (6 : ℤ) = 2 * 3 by rfl]
  have h2 : IsCoprime x 2 := ⟨1, -(x / 2), by have := Int.odd_iff.mp hodd; omega⟩
  exact h2.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_three_eq_one_iff.mpr h3))

private lemma exists_sign_emod_four {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) (r : ℤ)
    (hr : r = 0 ∨ r = 2) :
    ∃ y' : ℤ, (y' = y ∨ y' = -y) ∧ y' ^ 2 = y ^ 2 ∧ y' % 2 = 1 ∧
      (x - y') % 4 = r ∧ (x + 3 * y') % 4 = r ∧ (x + y') % 4 = (2 - r) % 4 := by
  by_cases h : (x - y) % 4 = r
  · exact ⟨y, Or.inl rfl, rfl, hy, h, by omega, by omega⟩
  · refine ⟨-y, Or.inr rfl, by ring, by omega, ?_, ?_, ?_⟩ <;> rcases hr with rfl | rfl <;> omega

end Int

namespace Nat

/-- A natural number $n$ is represented by the diagonal ternary quadratic form
$a x^2 + b y^2 + c z^2$ ($a, b, c \in \mathbb{N}$) if there exist $x, y, z \in \mathbb{Z}$ such that
$a x^2 + b y^2 + c z^2 = n$. -/
def IsDiagTernaryRepr (a b c n : ℕ) : Prop :=
  ∃ x y z : ℤ, (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2 = (n : ℤ)

/-- Defining formula for `Nat.IsDiagTernaryRepr`. -/
theorem isDiagTernaryRepr_def (a b c n : ℕ) :
    IsDiagTernaryRepr a b c n =
      (∃ x y z : ℤ, (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2 = (n : ℤ)) := rfl

/-- Unfolding characterization of `Nat.IsDiagTernaryRepr` over $\mathbb{Z}$. -/
@[simp, grind =]
theorem isDiagTernaryRepr_iff (a b c n : ℕ) :
    IsDiagTernaryRepr a b c n ↔
      ∃ x y z : ℤ, (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2 = (n : ℤ) := Iff.rfl

/-- Representation by $a x^2 + b y^2 + c z^2$ over $\mathbb{Z}$ is equivalent to representation by
$a u^2 + b v^2 + c w^2$ over $\mathbb{N}$. -/
theorem isDiagTernaryRepr_iff_nat (a b c n : ℕ) :
    IsDiagTernaryRepr a b c n ↔ ∃ u v w : ℕ, a * u ^ 2 + b * v ^ 2 + c * w ^ 2 = n := by
  rw [isDiagTernaryRepr_iff]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨x.natAbs, y.natAbs, z.natAbs, (Nat.cast_inj (R := ℤ)).mp ?_⟩,
    fun ⟨u, v, w, h⟩ ↦ ⟨u, v, w, by exact_mod_cast h⟩⟩
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using h

/-- Representation by $a x^2 + b y^2 + c z^2$ is equivalent to membership of $(n : \mathbb{Z})$ in
the range of `QuadraticMap.weightedSumSquares ℤ ![(a : ℤ), (b : ℤ), (c : ℤ)]`. -/
theorem isDiagTernaryRepr_iff_weightedSumSquares (a b c n : ℕ) :
    IsDiagTernaryRepr a b c n ↔
      ∃ v : Fin 3 → ℤ,
        QuadraticMap.weightedSumSquares ℤ ![(a : ℤ), (b : ℤ), (c : ℤ)] v = (n : ℤ) := by
  rw [isDiagTernaryRepr_iff]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨![x, y, z], ?_⟩, fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, ?_⟩⟩
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, ← sq, h]
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at h
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, ← sq]
      using h

/-- Every diagonal ternary form $a x^2 + b y^2 + c z^2$ represents $0$. -/
theorem isDiagTernaryRepr_zero (a b c : ℕ) : IsDiagTernaryRepr a b c 0 :=
  ⟨0, 0, 0, by simp⟩

/-- If $a x^2 + b y^2 + c z^2$ represents $n$, then it represents $d^2 n$ for all
$d \in \mathbb{N}$. -/
theorem IsDiagTernaryRepr.sq_mul {a b c n : ℕ} (hn : IsDiagTernaryRepr a b c n) (d : ℕ) :
    IsDiagTernaryRepr a b c (d ^ 2 * n) := by
  rw [isDiagTernaryRepr_iff_nat] at hn ⊢
  rcases hn with ⟨u, v, w, rfl⟩
  exact ⟨d * u, d * v, d * w, by ring⟩

/-- A natural number $n$ is represented by $x^2 + y^2 + z^2$ iff `n.IsSumThreeSquares`. -/
theorem isDiagTernaryRepr_one_one_one_iff (n : ℕ) :
    IsDiagTernaryRepr 1 1 1 n ↔ n.IsSumThreeSquares := by
  rw [isDiagTernaryRepr_iff, isSumThreeSquares_iff_int]
  simp only [Nat.cast_one, one_mul]

/-- The diagonal ternary form $x^2 + y^2 + 2z^2$ represents $4 = 1^2 + 1^2 + 2 \cdot 1^2$. -/
theorem isDiagTernaryRepr_one_one_two_four : IsDiagTernaryRepr 1 1 2 4 :=
  ⟨1, 1, 1, by norm_num⟩

/-- The diagonal ternary form $x^2 + y^2 + 2z^2$ does not represent $14$. -/
theorem not_isDiagTernaryRepr_one_one_two_fourteen : ¬ IsDiagTernaryRepr 1 1 2 14 := by
  rw [isDiagTernaryRepr_iff]
  rintro ⟨x, y, z, h⟩
  have h28 : IsSumThreeSquares 28 := (isSumThreeSquares_iff_int 28).mpr ⟨x + y, x - y, 2 * z, by
    push_cast at h ⊢
    linarith [h, show (x + y) ^ 2 + (x - y) ^ 2 + (2 * z) ^ 2 =
      2 * (x ^ 2 + y ^ 2 + 2 * z ^ 2) by ring]⟩
  exact (isThreeSquareExceptional_iff 28 |>.mpr ⟨1, 0, rfl⟩).not_isSumThreeSquares h28

/-- Non-vacuity witness: there exists $n \in \mathbb{N}$ represented by $x^2 + y^2 + 2z^2$. -/
theorem exists_isDiagTernaryRepr_one_one_two : ∃ n : ℕ, IsDiagTernaryRepr 1 1 2 n :=
  ⟨4, isDiagTernaryRepr_one_one_two_four⟩

/-- Non-tautology witness: there exists $n \in \mathbb{N}$ not represented by $x^2 + y^2 + 2z^2$. -/
theorem exists_not_isDiagTernaryRepr_one_one_two : ∃ n : ℕ, ¬ IsDiagTernaryRepr 1 1 2 n :=
  ⟨14, not_isDiagTernaryRepr_one_one_two_fourteen⟩

/-- The exceptional set $E(a x^2 + b y^2 + c z^2)$ of natural numbers not represented over
$\mathbb{Z}$ by $a x^2 + b y^2 + c z^2$. -/
def diagTernaryExceptionalSet (a b c : ℕ) : Set ℕ :=
  {n : ℕ | ¬ IsDiagTernaryRepr a b c n}

/-- Defining set-builder formula for `Nat.diagTernaryExceptionalSet`. -/
theorem diagTernaryExceptionalSet_def (a b c : ℕ) :
    diagTernaryExceptionalSet a b c = {n : ℕ | ¬ IsDiagTernaryRepr a b c n} := rfl

/-- Membership in `Nat.diagTernaryExceptionalSet a b c` is non-representability by
$a x^2 + b y^2 + c z^2$. -/
@[simp, grind =]
theorem mem_diagTernaryExceptionalSet_iff {a b c n : ℕ} :
    n ∈ diagTernaryExceptionalSet a b c ↔ ¬ IsDiagTernaryRepr a b c n := Iff.rfl

end Nat

section RingIdentities

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, $4(x^2 + 3y^2) = (x + 3y)^2 + 3(x - y)^2$. -/
theorem four_mul_sq_add_three_mul_sq_eq_add (x y : R) :
    4 * (x ^ 2 + 3 * y ^ 2) = (x + 3 * y) ^ 2 + 3 * (x - y) ^ 2 := by ring

/-- Over any commutative ring $R$, $4(x^2 + 3y^2) = (x - 3y)^2 + 3(x + y)^2$. -/
theorem four_mul_sq_add_three_mul_sq_eq_sub (x y : R) :
    4 * (x ^ 2 + 3 * y ^ 2) = (x - 3 * y) ^ 2 + 3 * (x + y) ^ 2 := by ring

/-- Over any commutative ring $R$, $3(x^2 + 2y^2) = (x + 2y)^2 + 2(x - y)^2$. -/
theorem three_mul_sq_add_two_mul_sq (x y : R) :
    3 * (x ^ 2 + 2 * y ^ 2) = (x + 2 * y) ^ 2 + 2 * (x - y) ^ 2 := by ring

/-- Over any commutative ring $R$, $9(a^2 + 2b^2) = (a - 4b)^2 + 2(2a + b)^2$. -/
theorem nine_mul_sq_add_two_mul_sq_sub (a b : R) :
    9 * (a ^ 2 + 2 * b ^ 2) = (a - 4 * b) ^ 2 + 2 * (2 * a + b) ^ 2 := by ring

/-- Over any commutative ring $R$, $9(a^2 + 2b^2) = (a + 4b)^2 + 2(2a - b)^2$. -/
theorem nine_mul_sq_add_two_mul_sq_add (a b : R) :
    9 * (a ^ 2 + 2 * b ^ 2) = (a + 4 * b) ^ 2 + 2 * (2 * a - b) ^ 2 := by ring

/-- Jacobi's ternary identity: over any commutative ring $R$,
$12(x^2 + y^2 + z^2) = 4(x + y + z)^2 + 2(x + y - 2z)^2 + 6(x - y)^2$. -/
theorem twelve_mul_sq_add_sq_add_sq (x y z : R) :
    12 * (x ^ 2 + y ^ 2 + z ^ 2) =
      4 * (x + y + z) ^ 2 + 2 * (x + y - 2 * z) ^ 2 + 6 * (x - y) ^ 2 := by ring

end RingIdentities

namespace Int

/-- If $x, y \in \mathbb{Z}$ satisfy $x^2 + 3y^2 \equiv 4 \pmod 8$, then $x^2 + 3y^2 = u^2 + 3v^2$
for some odd integers $u, v \in \mathbb{Z}$. -/
theorem exists_odd_sq_add_three_mul_sq_of_emod_eight_eq_four {x y : ℤ}
    (hmod : (x ^ 2 + 3 * y ^ 2) % 8 = 4) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ u ^ 2 + 3 * v ^ 2 = x ^ 2 + 3 * y ^ 2 := by
  have hx8 := sq_emod_eight_mem_int x
  have hy8 := sq_emod_eight_mem_int y
  have hx4 := Int.sq_emod_four x
  have hy4 := Int.sq_emod_four y
  rcases (by omega : (x % 2 = 1 ∧ y % 2 = 1) ∨ (x % 2 = 0 ∧ y % 2 = 0)) with
    ⟨hx1, hy1⟩ | ⟨hx0, hy0⟩
  · exact ⟨x, y, Int.odd_iff.mpr hx1, Int.odd_iff.mpr hy1, rfl⟩
  · obtain ⟨x₁, rfl⟩ := Int.dvd_of_emod_eq_zero hx0
    obtain ⟨y₁, rfl⟩ := Int.dvd_of_emod_eq_zero hy0
    have hsum4 : (2 * x₁) ^ 2 + 3 * (2 * y₁) ^ 2 = 4 * (x₁ ^ 2 + 3 * y₁ ^ 2) := by ring
    have hpar : (x₁ ^ 2 + 3 * y₁ ^ 2) % 2 = 1 := by omega
    rw [Int.add_emod, Int.mul_emod, Int.sq_emod_two, Int.sq_emod_two] at hpar
    refine ⟨x₁ + 3 * y₁, x₁ - y₁, Int.odd_iff.mpr (by omega), Int.odd_iff.mpr (by omega), ?_⟩
    rw [hsum4, four_mul_sq_add_three_mul_sq_eq_add]

/-- If $x, y \in \mathbb{Z}$ are odd and $3 \nmid x$, then $x^2 + 3y^2 = u^2 + 3v^2$ for some
$u, v \in \mathbb{Z}$ with $\gcd(u, 6) = \gcd(v, 6) = 1$. -/
theorem exists_gcd_six_eq_one_sq_add_three_mul_sq_of_odd {x y : ℤ}
    (hx : Odd x) (hy : Odd y) (hx3 : ¬ (3 : ℤ) ∣ x) :
    ∃ u v : ℤ, Int.gcd u 6 = 1 ∧ Int.gcd v 6 = 1 ∧ u ^ 2 + 3 * v ^ 2 = x ^ 2 + 3 * y ^ 2 := by
  by_cases hy3 : (3 : ℤ) ∣ y
  · obtain ⟨y', hy'_sign, hy'_sq, _, hdiff4, hsum4, _⟩ :=
      exists_sign_emod_four (Int.odd_iff.mp hx) (Int.odd_iff.mp hy) 2 (Or.inr rfl)
    obtain ⟨ky', hky'⟩ : (3 : ℤ) ∣ y' :=
      hy'_sign.elim (fun h ↦ h ▸ hy3) (fun h ↦ h ▸ dvd_neg.mpr hy3)
    set u := (x + 3 * y') / 2
    set v := (x - y') / 2
    have hu2 : 2 * u = x + 3 * y' := by dsimp only [u]; omega
    have hv2 : 2 * v = x - y' := by dsimp only [v]; omega
    have hu3 : ¬ (3 : ℤ) ∣ u := fun ⟨ku, hku⟩ ↦ hx3 ⟨2 * ku - 3 * ky', by linarith⟩
    have hv3 : ¬ (3 : ℤ) ∣ v := fun ⟨kv, hkv⟩ ↦ hx3 ⟨2 * kv + ky', by linarith⟩
    refine ⟨u, v, gcd_six_eq_one_of_odd_of_not_three_dvd (Int.odd_iff.mpr (by omega)) hu3,
      gcd_six_eq_one_of_odd_of_not_three_dvd (Int.odd_iff.mpr (by omega)) hv3, ?_⟩
    have h4 : 4 * (u ^ 2 + 3 * v ^ 2) = (2 * u) ^ 2 + 3 * (2 * v) ^ 2 := by ring
    rw [hu2, hv2, ← four_mul_sq_add_three_mul_sq_eq_add, hy'_sq] at h4
    linarith only [h4]
  · exact ⟨x, y, gcd_six_eq_one_of_odd_of_not_three_dvd hx hx3,
      gcd_six_eq_one_of_odd_of_not_three_dvd hy hy3, rfl⟩

/-- `IsCoprime` formulation of `Int.exists_gcd_six_eq_one_sq_add_three_mul_sq_of_odd`. -/
theorem exists_isCoprime_six_sq_add_three_mul_sq_of_odd {x y : ℤ}
    (hx : Odd x) (hy : Odd y) (hx3 : ¬ (3 : ℤ) ∣ x) :
    ∃ u v : ℤ, IsCoprime u 6 ∧ IsCoprime v 6 ∧ u ^ 2 + 3 * v ^ 2 = x ^ 2 + 3 * y ^ 2 := by
  obtain ⟨u, v, hu, hv, h⟩ := exists_gcd_six_eq_one_sq_add_three_mul_sq_of_odd hx hy hx3
  exact ⟨u, v, Int.isCoprime_iff_gcd_eq_one.mpr hu, Int.isCoprime_iff_gcd_eq_one.mpr hv, h⟩

private lemma exists_gcd_three_eq_one_sq_add_two_mul_sq_nat :
    ∀ n : ℕ, 0 < n → ∀ s u : ℤ, s ^ 2 + 2 * u ^ 2 = (n : ℤ) → (3 : ℤ) ∣ s ^ 2 + 2 * u ^ 2 →
      ∃ x y : ℤ, Int.gcd x 3 = 1 ∧ Int.gcd y 3 = 1 ∧ x ^ 2 + 2 * y ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos s u hsu hdvd3
    by_cases hs3 : (3 : ℤ) ∣ s
    · obtain ⟨a, rfl⟩ := hs3
      have hu3 : (3 : ℤ) ∣ u := by
        obtain ⟨k, hk⟩ := hdvd3
        have hu_sq_mod : u ^ 2 % 3 = 0 := by
          have : (3 * a) ^ 2 + 2 * u ^ 2 = 9 * a ^ 2 + 2 * u ^ 2 := by ring
          have := sq_emod_three_eq_zero_or_one_int u; omega
        exact Int.dvd_of_emod_eq_zero (emod_three_eq_zero_of_sq_emod_three_eq_zero hu_sq_mod)
      obtain ⟨b, rfl⟩ := hu3
      have h9 : 9 * (a ^ 2 + 2 * b ^ 2) = (n : ℤ) := by
        linarith [hsu, show (3 * a) ^ 2 + 2 * (3 * b) ^ 2 = 9 * (a ^ 2 + 2 * b ^ 2) by ring]
      set n' := (a ^ 2 + 2 * b ^ 2).toNat
      have hn'_eq : a ^ 2 + 2 * b ^ 2 = (n' : ℤ) := by dsimp only [n']; omega
      obtain ⟨a', b', ha'3, hab'⟩ :
          ∃ a' b' : ℤ, ¬ ((3 : ℤ) ∣ a' ∧ (3 : ℤ) ∣ b') ∧ a' ^ 2 + 2 * b' ^ 2 = (n' : ℤ) := by
        by_cases hab3 : (3 : ℤ) ∣ a ^ 2 + 2 * b ^ 2
        · obtain ⟨x', y', hx'3, _, hxy'⟩ := ih n' (by omega) (by omega) a b hn'_eq hab3
          exact ⟨x', y', fun ⟨hx, _⟩ ↦ gcd_three_eq_one_iff.mp hx'3 hx, hxy'⟩
        · exact ⟨a, b, fun ⟨⟨ta, hta⟩, ⟨tb, htb⟩⟩ ↦
            hab3 ⟨3 * ta ^ 2 + 6 * tb ^ 2, by rw [hta, htb]; ring⟩, hn'_eq⟩
      have hnot_both : ¬ ((3 : ℤ) ∣ a' - b' ∧ (3 : ℤ) ∣ a' + b') := by
        rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
        exact ha'3 ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
      by_cases hsub : (3 : ℤ) ∣ a' - b'
      · have hadd : ¬ (3 : ℤ) ∣ a' + b' := fun h ↦ hnot_both ⟨hsub, h⟩
        refine ⟨a' + 4 * b', 2 * a' - b',
          gcd_three_eq_one_iff.mpr fun ⟨t, ht⟩ ↦ hadd ⟨t - b', by linarith⟩,
          gcd_three_eq_one_iff.mpr fun ⟨t, ht⟩ ↦ hadd ⟨a' - t, by linarith⟩, ?_⟩
        rw [← nine_mul_sq_add_two_mul_sq_add, hab', ← hn'_eq, h9]
      · refine ⟨a' - 4 * b', 2 * a' + b',
          gcd_three_eq_one_iff.mpr fun ⟨t, ht⟩ ↦ hsub ⟨t + b', by linarith⟩,
          gcd_three_eq_one_iff.mpr fun ⟨t, ht⟩ ↦ hsub ⟨a' - t, by linarith⟩, ?_⟩
        rw [← nine_mul_sq_add_two_mul_sq_sub, hab', ← hn'_eq, h9]
    · have hu3 : ¬ (3 : ℤ) ∣ u := by
        rintro ⟨b, rfl⟩
        obtain ⟨k, hk⟩ := hdvd3
        have hs_sq_mod : s ^ 2 % 3 = 0 := by
          have : s ^ 2 + 2 * (3 * b) ^ 2 = s ^ 2 + 18 * b ^ 2 := by ring
          have := sq_emod_three_eq_zero_or_one_int s; omega
        exact hs3 (Int.dvd_of_emod_eq_zero (emod_three_eq_zero_of_sq_emod_three_eq_zero hs_sq_mod))
      exact ⟨s, u, gcd_three_eq_one_iff.mpr hs3, gcd_three_eq_one_iff.mpr hu3, hsu⟩

/-- If $s, u \in \mathbb{Z}$ satisfy $s^2 + 2u^2 > 0$ and $3 \mid (s^2 + 2u^2)$, then
$s^2 + 2u^2 = x^2 + 2y^2$ for some $x, y \in \mathbb{Z}$ with $\gcd(x, 3) = \gcd(y, 3) = 1$. -/
theorem exists_gcd_three_eq_one_sq_add_two_mul_sq {s u : ℤ}
    (hpos : 0 < s ^ 2 + 2 * u ^ 2) (hdvd : (3 : ℤ) ∣ s ^ 2 + 2 * u ^ 2) :
    ∃ x y : ℤ, Int.gcd x 3 = 1 ∧ Int.gcd y 3 = 1 ∧ x ^ 2 + 2 * y ^ 2 = s ^ 2 + 2 * u ^ 2 := by
  set n := (s ^ 2 + 2 * u ^ 2).toNat
  have hn_eq : s ^ 2 + 2 * u ^ 2 = (n : ℤ) := by dsimp only [n]; omega
  rw [hn_eq]
  exact exists_gcd_three_eq_one_sq_add_two_mul_sq_nat n (by omega) s u hn_eq hdvd

/-- If $s, u \in \mathbb{Z}$ satisfy $3 \mid (s^2 + 2u^2)$ and $s^2 + 2u^2 \equiv 3 \pmod 8$, then
$s^2 + 2u^2 = x^2 + 2y^2$ for some $x, y \in \mathbb{Z}$ with $\gcd(x, 6) = \gcd(y, 6) = 1$. -/
theorem exists_gcd_six_eq_one_sq_add_two_mul_sq_of_emod_eight_eq_three {s u : ℤ}
    (hdvd : (3 : ℤ) ∣ s ^ 2 + 2 * u ^ 2) (hmod : (s ^ 2 + 2 * u ^ 2) % 8 = 3) :
    ∃ x y : ℤ, Int.gcd x 6 = 1 ∧ Int.gcd y 6 = 1 ∧ x ^ 2 + 2 * y ^ 2 = s ^ 2 + 2 * u ^ 2 := by
  have hnn : 0 ≤ s ^ 2 + 2 * u ^ 2 := by positivity
  obtain ⟨x, y, hx3, hy3, hxy⟩ := exists_gcd_three_eq_one_sq_add_two_mul_sq (by omega) hdvd
  have hx8 := sq_emod_eight_mem_int x
  have hy8 := sq_emod_eight_mem_int y
  have hx4 := Int.sq_emod_four x
  have hy4 := Int.sq_emod_four y
  have hxy8 : (x ^ 2 + 2 * y ^ 2) % 8 = 3 := hxy ▸ hmod
  exact ⟨x, y,
    gcd_six_eq_one_of_odd_of_not_three_dvd
      (Int.odd_iff.mpr (by omega))
      (gcd_three_eq_one_iff.mp hx3),
    gcd_six_eq_one_of_odd_of_not_three_dvd
      (Int.odd_iff.mpr (by omega))
      (gcd_three_eq_one_iff.mp hy3), hxy⟩

/-- For any odd integers $x, y, z \in \mathbb{Z}$, there exist odd integers $u, v, w \in \mathbb{Z}$
such that $u^2 + 2v^2 + 6w^2 = 3(x^2 + y^2 + z^2)$. -/
theorem exists_odd_sq_add_two_mul_sq_add_six_mul_sq_of_odd {x y z : ℤ}
    (hx : Odd x) (hy : Odd y) (hz : Odd z) :
    ∃ u v w : ℤ, Odd u ∧ Odd v ∧ Odd w ∧
      u ^ 2 + 2 * v ^ 2 + 6 * w ^ 2 = 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hz2 : z % 2 = 1 := Int.odd_iff.mp hz
  obtain ⟨y', _, hy'_sq, _, hdiff4, _, hsum4⟩ :=
    exists_sign_emod_four (Int.odd_iff.mp hx) (Int.odd_iff.mp hy) 2 (Or.inr rfl)
  set u := x + y' + z
  set v := (x + y' - 2 * z) / 2
  set w := (x - y') / 2
  have hv2 : 2 * v = x + y' - 2 * z := by dsimp only [v]; omega
  have hw2 : 2 * w = x - y' := by dsimp only [w]; omega
  refine ⟨u, v, w, Int.odd_iff.mpr (by dsimp only [u]; omega), Int.odd_iff.mpr (by omega),
    Int.odd_iff.mpr (by omega), ?_⟩
  have h4 : 4 * (u ^ 2 + 2 * v ^ 2 + 6 * w ^ 2) =
      4 * u ^ 2 + 2 * (2 * v) ^ 2 + 6 * (2 * w) ^ 2 := by ring
  rw [hv2, hw2, show u = x + y' + z from rfl, ← twelve_mul_sq_add_sq_add_sq, hy'_sq] at h4
  linarith only [h4]

end Int

end DefinitionsAndIdentities
