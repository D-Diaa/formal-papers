module

public import PaperLib.Algebra.DivisionRing.HuaIdentity

import PaperLib.Algebra.DivisionRing.KaplanskyCentralPower
import PaperLib.Algebra.DivisionRing.PowerAdditivity
import Mathlib.Tactic.NoncommRing

/-!
# Characteristic-Two Hua Unit Identity, Artin--Schreier Hua Polynomials, and Higher-Weight Vanishing

This module develops the characteristic-$2$ Hua unit identity, the Artin--Schreier Hua compatibility
expression $\Delta_n(y) = \Phi_n(y^2 + y) + \Phi_n(y) + \Phi_n(y)^2$ and its universal lift in
$\mathbb{F}_2[X]$, the binary-weight trichotomy for positive exponents, and inversion vanishing for
exponents of binary weight $\ge 3$ on noncommutative division rings of characteristic $2$.

## Main declarations
- `DivisionRing.add_pow_two_pow`, `DivisionRing.huaPhi_mul_apply_one_eq_zero_of_charP_two`,
  `DivisionRing.add_apply_one_eq_zero_of_charP_two`
- `DivisionRing.huaDelta`, `DivisionRing.huaPhiPoly`, `DivisionRing.huaDeltaPoly`
- `DivisionRing.huaDelta_mul_apply_eq_zero_of_commute`, `DivisionRing.eval₂_huaDeltaPoly`,
  `DivisionRing.huaDeltaPoly_ne_zero_of_odd_weight_ge_three`,
  `DivisionRing.eq_zero_of_charP_two_of_odd_ge_three_of_apply_eq_pow_mul_self_inv`
- `DivisionRing.eq_two_pow_or_add_two_pow_or_exists_odd_ge_three`,
  `DivisionRing.huaDeltaPoly_seven_ne_zero`
-/

@[expose] public section

open Polynomial

namespace DivisionRing

/-- In a characteristic-$2$ ring, commuting elements satisfy $(a + b)^{2^k} = a^{2^k} + b^{2^k}$. -/
theorem add_pow_two_pow {R : Type*} [Ring R] [CharP R 2] {a b : R} (hab : Commute a b) (k : ℕ) :
    (a + b) ^ 2 ^ k = a ^ 2 ^ k + b ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k hk =>
    have hcomm : Commute (a ^ 2 ^ k) (b ^ 2 ^ k) := (hab.pow_left (2 ^ k)).pow_right (2 ^ k)
    rw [pow_succ, pow_mul, hk, sq, add_mul, mul_add, mul_add, ← sq, ← sq, hcomm.eq,
      ← pow_mul, ← pow_mul, ← pow_succ]
    abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]

section DivisionRingDefs

variable {D : Type*} [DivisionRing D]

/-- The Artin--Schreier Hua expression $\Delta_n(y) = \Phi_n(y^2 + y) + \Phi_n(y) + \Phi_n(y)^2$. -/
def huaDelta (n : ℕ) (y : D) : D := huaPhi n (y ^ 2 + y) + huaPhi n y + huaPhi n y ^ 2

/-- Definitional unfolding of `DivisionRing.huaDelta`. -/
lemma huaDelta_def (n : ℕ) : (huaDelta n : D → D) =
    fun y ↦ huaPhi n (y ^ 2 + y) + huaPhi n y + huaPhi n y ^ 2 := rfl

/-- Evaluating `DivisionRing.huaDelta n y` unfolds to its defining sum on $D$. -/
@[simp, defeq, grind =] lemma huaDelta_apply (n : ℕ) (y : D) :
    huaDelta n y = huaPhi n (y ^ 2 + y) + huaPhi n y + huaPhi n y ^ 2 := rfl

end DivisionRingDefs

/-- Universal Hua polynomial $\Phi_n(X) = 1 + X^n + (1 + X)^n \in \mathbb{F}_2[X]$. -/
noncomputable def huaPhiPoly (n : ℕ) : (ZMod 2)[X] := 1 + X ^ n + (1 + X) ^ n

/-- Definitional unfolding of `DivisionRing.huaPhiPoly`. -/
lemma huaPhiPoly_def : huaPhiPoly = fun n ↦ 1 + X ^ n + (1 + X) ^ n := rfl

/-- Evaluating `DivisionRing.huaPhiPoly` at degree $n$ unfolds to $1 + X^n + (1 + X)^n$. -/
@[simp, defeq, grind =] lemma huaPhiPoly_apply (n : ℕ) :
    huaPhiPoly n = 1 + X ^ n + (1 + X) ^ n := rfl

/-- Universal Artin--Schreier Hua polynomial $\Delta_n(X) \in \mathbb{F}_2[X]$. -/
noncomputable def huaDeltaPoly (n : ℕ) : (ZMod 2)[X] :=
  (1 + (X ^ 2 + X) ^ n + (1 + (X ^ 2 + X)) ^ n) + huaPhiPoly n + huaPhiPoly n ^ 2

/-- Definitional unfolding of `DivisionRing.huaDeltaPoly`. -/
lemma huaDeltaPoly_def : huaDeltaPoly = fun n ↦
    (1 + (X ^ 2 + X) ^ n + (1 + (X ^ 2 + X)) ^ n) + huaPhiPoly n + huaPhiPoly n ^ 2 := rfl

/-- Evaluating `DivisionRing.huaDeltaPoly` at $n$ unfolds to its defining sum. -/
@[simp, defeq, grind =] lemma huaDeltaPoly_apply (n : ℕ) : huaDeltaPoly n =
    (1 + (X ^ 2 + X) ^ n + (1 + (X ^ 2 + X)) ^ n) + huaPhiPoly n + huaPhiPoly n ^ 2 := rfl

private lemma sq_eq_sum_range_zmod_two (P : (ZMod 2)[X]) :
    P ^ 2 = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i ^ 2) * X ^ (2 * i) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [CharTwo.sum_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← C_pow, ← pow_mul, mul_comm i 2]

/-- Every odd-degree coefficient $(P^2)_{2k+1}$ of a square in $\mathbb{F}_2[X]$ vanishes. -/
lemma coeff_sq_two_mul_add_one_zmod_two (P : (ZMod 2)[X]) (k : ℕ) :
    (P ^ 2).coeff (2 * k + 1) = 0 := by
  rw [sq_eq_sum_range_zmod_two P, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For $P \in \mathbb{F}_2[X]$ and $k \in \mathbb{N}$, $(P^2)_{2k} = (P_k)^2$. -/
lemma coeff_sq_two_mul_zmod_two (P : (ZMod 2)[X]) (k : ℕ) :
    (P ^ 2).coeff (2 * k) = P.coeff k ^ 2 := by
  rw [sq_eq_sum_range_zmod_two P, finsetSum_coeff]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i _ hik; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (by decide)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- In $\mathbb{F}_2[X]$, $((X^2 + X)^{2k_1 + 1})_{4k_1 + 1} = 1$ for every $k_1 \in \mathbb{N}$. -/
lemma coeff_X_sq_add_X_pow_odd_top_zmod_two (k₁ : ℕ) :
    ((X ^ 2 + X : (ZMod 2)[X]) ^ (2 * k₁ + 1)).coeff (4 * k₁ + 1) = 1 := by
  rcases eq_or_ne k₁ 0 with rfl | hk0; · simp
  let Z : (ZMod 2)[X] := X ^ 2 + X
  have hZ_monic : Z.Monic :=
    monic_X_pow_add (by rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by decide))
  have hZk_monic : (Z ^ k₁).Monic := hZ_monic.pow k₁
  have hZ_deg : Z.natDegree = 2 := by
    dsimp only [Z]; rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hZk_deg : (Z ^ k₁).natDegree = 2 * k₁ := by rw [hZ_monic.natDegree_pow, hZ_deg, mul_comm]
  have hsplit : (X ^ 2 + X : (ZMod 2)[X]) ^ (2 * k₁ + 1) =
      X ^ 2 * (Z ^ k₁) ^ 2 + X * (Z ^ k₁) ^ 2 := by dsimp only [Z]; ring
  have hd_shift : 4 * k₁ + 1 = (2 * (2 * k₁ - 1) + 1) + 2 := by omega
  have hc1 : (X ^ 2 * (Z ^ k₁) ^ 2).coeff (4 * k₁ + 1) = 0 := by
    rw [hd_shift, coeff_X_pow_mul, coeff_sq_two_mul_add_one_zmod_two]
  have hc2 : (X * (Z ^ k₁) ^ 2).coeff (4 * k₁ + 1) = 1 := by
    rw [show 4 * k₁ + 1 = 2 * (2 * k₁) + 1 by ring, coeff_X_mul, coeff_sq_two_mul_zmod_two,
      ← hZk_deg, ← leadingCoeff, hZk_monic.leadingCoeff, one_pow]
  rw [hsplit, coeff_add, hc1, hc2, zero_add]

/-- Degree bound $\deg((1 + X^2 + X)(X^2 + X)^m) \le 2m + 2$ in $\mathbb{F}_2[X]$. -/
lemma natDegree_one_add_X_sq_add_X_mul_pow_le {m : ℕ} :
    ((1 + (X ^ 2 + X : (ZMod 2)[X])) * (X ^ 2 + X) ^ m).natDegree ≤ 2 * m + 2 := by
  let Z : (ZMod 2)[X] := X ^ 2 + X; have hZ_deg : Z.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (by simp)
  have h1Z_deg : (1 + Z).natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simpa using hZ_deg)
  have hZm_deg : (Z ^ m).natDegree ≤ 2 * m :=
    natDegree_pow_le.trans (mul_comm m 2 ▸ Nat.mul_le_mul_left m hZ_deg)
  exact natDegree_mul_le.trans (by linarith [h1Z_deg, hZm_deg])

/-- Expansion of $1 + Z^{2^r q + 1} + (1 + Z)^{2^r q + 1}$ ($Z = X^2 + X \in \mathbb{F}_2[X]$)
separating low-degree terms, squares, and the top odd power $Z^{2(2^{r-1}(q-1)) + 1}$. -/
lemma one_add_X_sq_add_X_pow_odd_weight_decomp {r q : ℕ} (hr : 1 ≤ r) (hq_odd : Odd q) :
    1 + (X ^ 2 + X : (ZMod 2)[X]) ^ (2 ^ r * q + 1) + (1 + (X ^ 2 + X)) ^ (2 ^ r * q + 1) =
    (1 + ∑ s ∈ Finset.range (q - 1), (q.choose s : (ZMod 2)[X]) *
      ((1 + (X ^ 2 + X)) * (X ^ 2 + X) ^ (2 ^ r * s))) + ((X ^ 2 + X) ^ (2 ^ (r - 1) * q)) ^ 2 +
      (((X ^ 2 + X) ^ (2 ^ (r - 1) * (q - 1))) ^ 2 +
        (X ^ 2 + X) ^ (2 * (2 ^ (r - 1) * (q - 1)) + 1)) := by
  have hq : 1 ≤ q := hq_odd.pos; let Z : (ZMod 2)[X] := X ^ 2 + X
  have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
  have h2k₁ : 2 * (2 ^ (r - 1) * (q - 1)) = 2 ^ r * (q - 1) := by rw [← mul_assoc, h2r]
  have h1Z_pow : (1 + Z) ^ (2 ^ r * q + 1) = (1 + Z) * ∑ s ∈ Finset.range (q + 1),
      (q.choose s : (ZMod 2)[X]) * Z ^ (2 ^ r * s) := by
    rw [pow_add, pow_one, mul_comm, pow_mul, add_pow_two_pow (Commute.all 1 Z) r, one_pow,
      add_comm 1 (Z ^ 2 ^ r), add_pow]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [one_pow, mul_one, mul_comm _ (q.choose s : (ZMod 2)[X]), pow_mul]
  have hq_choose_top : (q.choose (q - 1) : (ZMod 2)[X]) = 1 := by
    rw [(Nat.choose_symm (by omega : 1 ≤ q)).trans (Nat.choose_one_right q)]
    rcases hq_odd with ⟨u, rfl⟩; push_cast
    rw [show (2 : (ZMod 2)[X]) = 0 by simpa using CharP.cast_eq_zero (ZMod 2)[X] 2,
      zero_mul, zero_add]
  dsimp only [Z] at h1Z_pow ⊢
  rw [h1Z_pow, show q + 1 = (q - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    show q - 1 + 1 = q by omega, Nat.choose_self, Nat.cast_one, one_mul, hq_choose_top, one_mul,
    mul_add, mul_add, Finset.mul_sum]
  have hex1 : (1 + (X ^ 2 + X : (ZMod 2)[X])) * (X ^ 2 + X) ^ (2 ^ r * q) =
      ((X ^ 2 + X) ^ (2 ^ (r - 1) * q)) ^ 2 + (X ^ 2 + X) ^ (2 ^ r * q + 1) := by
    rw [add_mul, one_mul, pow_add, pow_one, mul_comm (X ^ 2 + X), ← pow_mul,
      show 2 ^ (r - 1) * q * 2 = (2 * 2 ^ (r - 1)) * q by ring, h2r]
  have hex2 : (1 + (X ^ 2 + X : (ZMod 2)[X])) * (X ^ 2 + X) ^ (2 ^ r * (q - 1)) =
      ((X ^ 2 + X) ^ (2 ^ (r - 1) * (q - 1))) ^ 2 +
        (X ^ 2 + X) ^ (2 * (2 ^ (r - 1) * (q - 1)) + 1) := by
    rw [← h2k₁, add_mul, one_mul, pow_add, pow_one, mul_comm (X ^ 2 + X), ← pow_mul, mul_comm _ 2]
  have hcomm_sum : ∀ s ∈ Finset.range (q - 1),
      (1 + (X ^ 2 + X : (ZMod 2)[X])) * ((q.choose s : (ZMod 2)[X]) * (X ^ 2 + X) ^ (2 ^ r * s)) =
        (q.choose s : (ZMod 2)[X]) * ((1 + (X ^ 2 + X)) * (X ^ 2 + X) ^ (2 ^ r * s)) :=
    fun _ _ ↦ by ring
  rw [hex1, hex2, Finset.sum_congr rfl hcomm_sum]
  abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]

/-- For every odd integer $m = 2^r q + 1$ of binary weight $\ge 3$ ($r \ge 1$, $q \ge 3$ odd),
$\Delta_m(X) \in \mathbb{F}_2[X]$ is nonzero. -/
theorem huaDeltaPoly_ne_zero_of_odd_weight_ge_three {r q : ℕ} (hr : 1 ≤ r) (hq : 3 ≤ q)
    (hq_odd : Odd q) : huaDeltaPoly (2 ^ r * q + 1) ≠ 0 := by
  let m := 2 ^ r * q + 1; let k₁ := 2 ^ (r - 1) * (q - 1)
  have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
  have h2k₁ : 2 * k₁ = 2 ^ r * (q - 1) := by dsimp only [k₁]; rw [← mul_assoc, h2r]
  suffices hcoeff : (huaDeltaPoly m).coeff (4 * k₁ + 1) = 1 by
    intro h0; rw [h0, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hd_odd : 4 * k₁ + 1 = 2 * (2 * k₁) + 1 := by ring
  have hc_sq : (huaPhiPoly m ^ 2).coeff (4 * k₁ + 1) = 0 := by
    rw [hd_odd, coeff_sq_two_mul_add_one_zmod_two]
  have h2r_ge : 2 ≤ 2 ^ r := by rw [← h2r]; linarith [Nat.one_le_two_pow (n := r - 1)]
  have hq_sub : (q - 1) + 1 = q := (by omega); have hq_sub2 : (q - 2) + 2 = q := by omega
  have hm_lt : m < 4 * k₁ + 1 := by dsimp only [m]; nlinarith [h2k₁, h2r_ge, hq_sub]
  have hc_phi : (huaPhiPoly m).coeff (4 * k₁ + 1) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt ?_ hm_lt)
    rw [huaPhiPoly_apply]; refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans ?_; simp
    · refine natDegree_pow_le.trans ?_
      have h1X : (1 + X : (ZMod 2)[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      nlinarith
  have hc_low : (1 + ∑ s ∈ Finset.range (q - 1), (q.choose s : (ZMod 2)[X]) *
      ((1 + (X ^ 2 + X)) * (X ^ 2 + X) ^ (2 ^ r * s))).coeff (4 * k₁ + 1) = 0 := by
    rw [coeff_add, coeff_one, ite_eq_right (by omega), zero_add, finsetSum_coeff]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_le : s ≤ q - 2 := by have := Finset.mem_range.mp hs; omega
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have hmul_le : 2 ^ r * s ≤ 2 ^ r * (q - 2) := Nat.mul_le_mul_left _ hs_le
    have hterm := natDegree_one_add_X_sq_add_X_mul_pow_le (m := 2 ^ r * s)
    rw [natDegree_natCast, zero_add]; nlinarith [hmul_le, hterm, h2k₁, h2r_ge, hq_sub, hq_sub2]
  rw [huaDeltaPoly_apply, coeff_add _ (huaPhiPoly m ^ 2), coeff_add _ (huaPhiPoly m), hc_phi,
    hc_sq, add_zero, add_zero]
  dsimp only [m, k₁] at hc_low hd_odd ⊢
  rw [one_add_X_sq_add_X_pow_odd_weight_decomp hr hq_odd, coeff_add, coeff_add, hc_low, zero_add,
    coeff_add, hd_odd, coeff_sq_two_mul_add_one_zmod_two, coeff_sq_two_mul_add_one_zmod_two,
    ← hd_odd, coeff_X_sq_add_X_pow_odd_top_zmod_two]; simp

/-- For all $i, m \in \mathbb{N}$, $\Delta_{2^i m}(X) = \Delta_m(X)^{2^i}$ in $\mathbb{F}_2[X]$. -/
theorem huaDeltaPoly_two_pow_mul (i m : ℕ) :
    huaDeltaPoly (2 ^ i * m) = huaDeltaPoly m ^ 2 ^ i := by
  have hphi : huaPhiPoly (2 ^ i * m) = huaPhiPoly m ^ 2 ^ i := by
    rw [huaPhiPoly_apply, huaPhiPoly_apply, mul_comm (2 ^ i) m, pow_mul, pow_mul,
      add_pow_two_pow (Commute.all _ _) i, add_pow_two_pow (Commute.all _ _) i, one_pow]
  rw [huaDeltaPoly_apply, huaDeltaPoly_apply, hphi, mul_comm (2 ^ i) m, pow_mul, pow_mul,
    add_pow_two_pow (Commute.all _ _) i, add_pow_two_pow (Commute.all _ _) i,
    add_pow_two_pow (Commute.all _ _) i, add_pow_two_pow (Commute.all _ _) i, one_pow]
  congr 1; rw [← pow_mul, ← pow_mul, mul_comm]

section DivisionRingCharTwo

variable {D : Type*} [DivisionRing D] [CharP D 2]

/-- **Characteristic-$2$ Hua unit identity**: on a characteristic-$2$ division ring $D$, if
$1 \le n$ and $f : D \to+ D$ satisfies $f(x) = x^n f(x^{-1})$ for all $x \ne 0$, then
$\Phi_n(y) f(1) = 0$ for every $y \in D$. -/
theorem huaPhi_mul_apply_one_eq_zero_of_charP_two {f : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) (y : D) : huaPhi n y * f 1 = 0 := by
  have hn0 : n ≠ 0 := by omega
  by_cases hy0 : y = 0; · simp [hy0, zero_pow hn0]
  by_cases hy1 : y = 1; · simp [hy1, zero_pow hn0, CharTwo.add_self_eq_zero]
  have h1y : 1 - y ≠ 0 := one_sub_ne_zero hy1; have h1yinv := one_sub_inv_ne_zero hy0 hy1
  have hinv_eq : (1 - y⁻¹)⁻¹ = (1 - y)⁻¹ * y := by
    have hprod : (1 - y⁻¹) * ((1 - y)⁻¹ * y) = 1 := by
      have hcomm : (1 - y) * y⁻¹ = y⁻¹ * (1 - y) := by
        rw [sub_mul, one_mul, mul_sub, mul_one, mul_inv_cancel₀ hy0, inv_mul_cancel₀ hy0]
      have hsub : 1 - y⁻¹ = (1 - y) * y⁻¹ := by
        rw [sub_mul, one_mul, mul_inv_cancel₀ hy0, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
      rw [hsub, hcomm, mul_assoc y⁻¹, ← mul_assoc (1 - y), mul_inv_cancel₀ h1y, one_mul,
        inv_mul_cancel₀ hy0]
    calc (1 - y⁻¹)⁻¹ = (1 - y⁻¹)⁻¹ * ((1 - y⁻¹) * ((1 - y)⁻¹ * y)) := by rw [hprod, mul_one]
      _ = (1 - y)⁻¹ * y := by rw [← mul_assoc, inv_mul_cancel₀ h1yinv, one_mul]
  have hpow : ((1 - y⁻¹)⁻¹) ^ n = ((1 - y) ^ n)⁻¹ * y ^ n := by
    have hcy : Commute ((1 - y)⁻¹) y := ((Commute.one_left y).sub_left (Commute.refl y)).inv_left₀
    rw [hinv_eq, hcy.mul_pow, inv_pow]
  have heq := congrArg f (inv_one_sub_eq_one_sub_inv hy0 hy1)
  rw [map_sub, hf _ (inv_ne_zero h1y), inv_inv, inv_pow, map_sub, hf _ (inv_ne_zero h1yinv),
    inv_inv, hpow, map_sub, mul_assoc (((1 - y) ^ n)⁻¹), mul_sub (y ^ n), ← hf y hy0] at heq
  let w : D := (1 - y) ^ n
  have hmul : w * (((1 - y) ^ n)⁻¹ * (f 1 - f y)) =
      w * (f 1 - ((1 - y) ^ n)⁻¹ * (y ^ n * f 1 - f y)) := congrArg (w * ·) heq
  dsimp only [w] at hmul
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h1y), one_mul, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n h1y), one_mul] at hmul
  have htwo : 2 * f y = huaPhi n y * f 1 := by
    rw [huaPhi_apply]; linear_combination (norm := noncomm_ring) -hmul
  rw [show (2 : D) = 0 by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero], zero_mul] at htwo
  exact htwo.symm

/-- On a characteristic-$2$ division ring $D$, $f(x) = x^n g(x^{-1})$ ($x \ne 0$) implies
$(f + g)(1) = 0$. -/
theorem add_apply_one_eq_zero_of_charP_two {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : (f + g) 1 = 0 := by
  rw [AddMonoidHom.add_apply, show f 1 = g 1 by simpa using hfg 1 one_ne_zero,
    CharTwo.add_self_eq_zero]

/-- On a characteristic-$2$ division ring $D$, $\Phi_n(y^2) = \Phi_n(y)^2$ for all $n$ and $y$. -/
lemma huaPhi_sq_of_charP_two (n : ℕ) (y : D) : huaPhi n (y ^ 2) = huaPhi n y ^ 2 := by
  have hc1y : Commute (1 + y) y := (Commute.one_left y).add_left (Commute.refl y)
  have hc_sum : Commute (1 + (1 + y) ^ n) (y ^ n) :=
    (Commute.one_left (y ^ n)).add_left ((hc1y.pow_left n).pow_right n)
  have h1y2 : (1 + y) ^ 2 = 1 + y ^ 2 := by simpa using add_pow_two_pow (Commute.one_left y) 1
  have hphi2 := add_pow_two_pow hc_sum 1
  have hsub := add_pow_two_pow (Commute.one_left ((1 + y) ^ n)) 1
  simp only [pow_one] at hphi2 hsub; simp only [huaPhi_apply, CharTwo.sub_eq_add]
  rw [hphi2, hsub, one_pow, ← pow_mul, ← pow_mul, mul_comm n 2, pow_mul, pow_mul, h1y2,
    ← pow_mul, ← pow_mul, mul_comm 2 n]

/-- **Artin--Schreier Hua compatibility**: on a characteristic-$2$ division ring $D$, for $n \ge 1$
and $f(x) = x^n f(x^{-1})$ ($x \ne 0$), commuting $x, y \in D$ satisfy $\Delta_n(y) f(x) = 0$. -/
theorem huaDelta_mul_apply_eq_zero_of_commute {n : ℕ} (hn : 1 ≤ n) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) {x y : D} (hxy : Commute x y) :
    huaDelta n y * f x = 0 := by
  have hn0 : n ≠ 0 := by omega
  by_cases hy0 : y = 0; · simp [hy0, zero_pow hn0]
  by_cases hy1 : y = 1; · simp [hy1, zero_pow hn0, CharTwo.add_self_eq_zero]
  let z : D := y ^ 2 + y; have hz_fac : z = y * (y + 1) := by dsimp only [z]; noncomm_ring
  have hz0 : z ≠ 0 := hz_fac ▸ mul_ne_zero hy0 fun h ↦ hy1 (CharTwo.add_eq_zero.mp h)
  let a : D := z⁻¹ * x
  have hzy : Commute z y := ((Commute.refl y).pow_left 2).add_left (Commute.refl y)
  have hay : Commute a y := hzy.inv_left₀.mul_left hxy; have hay2 := hay.pow_right 2
  have haz : Commute a z := hay2.add_right hay; have hza : z * a = x := mul_inv_cancel_left₀ hz0 x
  have eq1 := apply_sq_mul_of_commute hn hf hay; have eq2 := apply_sq_mul_of_commute hn hf hay2
  have eq3 := apply_sq_mul_of_commute hn hf haz; rw [CharTwo.sub_eq_add] at eq1 eq2 eq3
  rw [huaPhi_sq_of_charP_two] at eq2
  have hz_sq : z ^ 2 * a = (y ^ 2) ^ 2 * a + y ^ 2 * a := by
    have h := add_pow_two_pow ((Commute.refl y).pow_left 2) 1
    simp only [pow_one] at h; dsimp only [z]; rw [h, add_mul]
  have hza_rel : (huaPhi n y + 1) * f (y * a) = f (z * a) + y ^ n * f a := by
    have hsplit : f (z * a) = f (y ^ 2 * a) + f (y * a) := by
      dsimp only [z]; rw [add_mul, map_add]
    rw [hsplit, eq1, add_mul, one_mul]; abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]
  have hzn_eq : z ^ n = (huaPhi n y + 1) * y ^ n + (y ^ 2) ^ n := by
    have hc1y : Commute (y + 1) y := (Commute.refl y).add_left (Commute.one_left y)
    have hphi1 : huaPhi n y + 1 = (y + 1) ^ n + y ^ n := by
      simp only [huaPhi_apply, CharTwo.sub_eq_add]
      rw [add_comm (1 : D) y]; abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]
    have hyy : y ^ n * y ^ n = (y ^ 2) ^ n := by rw [← pow_add, ← two_mul, pow_mul]
    rw [hphi1, add_mul, ← hc1y.mul_pow, hc1y.eq, ← hz_fac, hyy, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  have hway2 : f (z ^ 2 * a) = (huaPhi n y + huaPhi n y ^ 2) * f (z * a) + z ^ n * f a := by
    have hΦ_assoc : huaPhi n y ^ 2 * (huaPhi n y * f (y * a)) + huaPhi n y * f (y * a) =
        (huaPhi n y + huaPhi n y ^ 2) * ((huaPhi n y + 1) * f (y * a)) := by
      simp only [sq, add_mul, mul_add, one_mul, mul_assoc]
      abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]
    have hstep1 : f (z ^ 2 * a) =
        (huaPhi n y ^ 2 * (huaPhi n y * f (y * a)) + huaPhi n y * f (y * a)) +
          (huaPhi n y ^ 2 * (y ^ n * f a) + y ^ n * f a + (y ^ 2) ^ n * f a) := by
      rw [hz_sq, map_add, eq2, eq1, mul_add]; abel
    rw [hstep1, hΦ_assoc, hza_rel, mul_add, hzn_eq]
    simp only [add_mul, one_mul, mul_assoc]; abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]
  have hcmp : (huaPhi n z * f (z * a) + z ^ n * f a) +
      ((huaPhi n y + huaPhi n y ^ 2) * f (z * a) + z ^ n * f a) = 0 :=
    CharTwo.add_eq_zero.mpr (eq3.symm.trans hway2)
  rw [hza] at hcmp; dsimp only [z] at hcmp; simp only [huaDelta_apply, add_mul] at hcmp ⊢
  abel_nf at hcmp ⊢; simpa [two_smul, CharTwo.add_self_eq_zero] using hcmp

/-- Evaluating `DivisionRing.huaDeltaPoly` at $y \in D$ recovers `DivisionRing.huaDelta`. -/
theorem eval₂_huaDeltaPoly (n : ℕ) (y : D) :
    eval₂ (ZMod.castHom (dvd_refl 2) D) y (huaDeltaPoly n) = huaDelta n y := by
  have hcomm : ∀ a : ZMod 2, Commute (ZMod.castHom (dvd_refl 2) D a) y := fun a ↦ by
    rcases ZMod.intCast_surjective a with ⟨z, rfl⟩; simp
  let ev : (ZMod 2)[X] →+* D := eval₂RingHom' (ZMod.castHom (dvd_refl 2) D) y hcomm
  have hev : ∀ P : (ZMod 2)[X], eval₂ (ZMod.castHom (dvd_refl 2) D) y P = ev P :=
    fun P ↦ (eval₂RingHom'_apply _ _ _ P).symm
  have hphi : ∀ u : D, 1 + u ^ n + (1 + u) ^ n = huaPhi n u := fun u ↦ by
    simp only [huaPhi_apply, CharTwo.sub_eq_add]; abel
  rw [hev, huaDeltaPoly_apply, huaPhiPoly_apply]
  simp only [map_add, map_pow, map_one, show ev X = y by rw [← hev, eval₂_X], hphi, huaDelta_apply]

/-- On a characteristic-$2$ division ring $D$, if $P \in \mathbb{F}_2[X]$ is nonzero, $t \in D$
is nonzero with $t^k \ne 1$ ($k \ge 1$), and $P(t^s) w = 0$ ($s \in \mathbb{N}$), then $w = 0$. -/
theorem eq_zero_of_eval₂_zmod_two_mul_eq_zero_of_forall_pow_ne_one {t : D} (ht0 : t ≠ 0)
    (ht_ord : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) {P : (ZMod 2)[X]} (hP : P ≠ 0) {w : D}
    (heval : ∀ s : ℕ, eval₂ (ZMod.castHom (dvd_refl 2) D) (t ^ s) P * w = 0) : w = 0 := by
  have hop0 : MulOpposite.op t ≠ 0 := fun h ↦ ht0 (MulOpposite.op_injective h)
  have hop_ord : ∀ k : ℕ, 1 ≤ k → (MulOpposite.op t) ^ k ≠ 1 := fun k hk h ↦
    ht_ord k hk (MulOpposite.op_injective (by simpa [← MulOpposite.op_pow] using h))
  let ι := ZMod.castHom (dvd_refl 2) D
  have hcomm_ι : ∀ (c : ZMod 2) (a : D), ι c * a = a * ι c := fun c a ↦ by
    rcases ZMod.intCast_surjective c with ⟨z, rfl⟩
    rw [map_intCast]; exact (Int.commute_cast a z).symm.eq
  have hop_sum : ∀ s : ℕ, ∑ j ∈ Finset.range (P.natDegree + 1),
      MulOpposite.op (ι (P.coeff j) * w) * ((MulOpposite.op t) ^ s) ^ j = 0 := fun s ↦ by
    have hs := congrArg (MulOpposite.opAddEquiv : D ≃+ Dᵐᵒᵖ) (heval s)
    rw [eval₂_eq_sum_range, Finset.sum_mul, map_sum, map_zero] at hs
    refine (Finset.sum_congr rfl fun j _ ↦ MulOpposite.unop_injective ?_).trans hs
    simp only [MulOpposite.opAddEquiv_apply, MulOpposite.unop_mul, MulOpposite.unop_pow,
      MulOpposite.unop_op]
    rw [← mul_assoc ((t ^ s) ^ j), ← hcomm_ι (P.coeff j) ((t ^ s) ^ j), mul_assoc]
  have hlead_op := eq_zero_of_sum_mul_pow_eq_zero_of_infinite
    (infinite_range_pow_of_forall_pow_ne_one hop0 hop_ord)
    (fun _ ha _ hb ↦ commute_range_pow _ ha hb) (by rintro _ ⟨s, rfl⟩; exact hop_sum s)
    (Nat.lt_succ_self P.natDegree)
  have hlead : ι P.leadingCoeff * w = 0 := MulOpposite.op_injective hlead_op
  have hι_ne : ι P.leadingCoeff ≠ 0 := fun h0 ↦
    leadingCoeff_ne_zero.mpr hP ((RingHom.injective ι) (h0.trans (map_zero ι).symm))
  exact (mul_eq_zero.mp hlead).resolve_left hι_ne

/-- **Characteristic-$2$ higher-weight vanishing ($\mathrm{wt}_2(n) \ge 3$)**: on a noncommutative
characteristic-$2$ division ring $D$, if $n = 2^i (2^r q + 1)$ with $1 \le r$ and $3 \le q$ odd,
every additive map $f : D \to+ D$ satisfying $f(x) = x^n f(x^{-1})$ ($x \ne 0$) vanishes. -/
theorem eq_zero_of_charP_two_of_odd_ge_three_of_apply_eq_pow_mul_self_inv
    (hD : ¬ IsMulCommutative D) {i r q : ℕ} (hr : 1 ≤ r) (hq : 3 ≤ q) (hq_odd : Odd q)
    {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ (2 ^ i * (2 ^ r * q + 1)) * f x⁻¹) : f = 0 := by
  have hn1 : 1 ≤ 2 ^ i * (2 ^ r * q + 1) := Nat.mul_pos Nat.one_le_two_pow (by omega)
  have hP_ne : huaDeltaPoly (2 ^ i * (2 ^ r * q + 1)) ≠ 0 := by
    rw [huaDeltaPoly_two_pow_mul]
    exact pow_ne_zero (2 ^ i) (huaDeltaPoly_ne_zero_of_odd_weight_ge_three hr hq hq_odd)
  ext x; obtain ⟨t, ht0, hxt_comm, ht_ord⟩ :=
    exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD x
  refine eq_zero_of_eval₂_zmod_two_mul_eq_zero_of_forall_pow_ne_one ht0 ht_ord hP_ne fun s ↦ ?_
  rw [eval₂_huaDeltaPoly]; exact huaDelta_mul_apply_eq_zero_of_commute hn1 hf (hxt_comm.pow_right s)

end DivisionRingCharTwo

/-- **Binary-weight trichotomy for positive exponents**: every $n \ge 1$ is either $2^k$,
$2^i + 2^k$ ($i < k$), or $2^i (2^r q + 1)$ with $1 \le r$ and $3 \le q$ odd. -/
theorem eq_two_pow_or_add_two_pow_or_exists_odd_ge_three {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, n = 2 ^ k) ∨ (∃ i k : ℕ, i < k ∧ n = 2 ^ i + 2 ^ k) ∨
      ∃ i r q : ℕ, 1 ≤ r ∧ 3 ≤ q ∧ Odd q ∧ n = 2 ^ i * (2 ^ r * q + 1) := by
  obtain ⟨i, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rcases eq_or_ne m 1 with rfl | hm1; · exact Or.inl ⟨i, by simp⟩
  rcases hm_odd with ⟨u, hu⟩
  obtain ⟨r, q, hq_odd, hmq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m - 1 ≠ 0)
  have hr1 : 1 ≤ r := by obtain ⟨_, _⟩ := hq_odd; rcases r with _ | _ <;> omega
  rcases eq_or_ne q 1 with rfl | hq1
  · refine Or.inr (Or.inl ⟨i, i + r, by omega, ?_⟩)
    rw [show m = 1 + 2 ^ r by omega, mul_add, mul_one, ← pow_add]
  · rcases hq_odd with ⟨v, hv⟩
    exact Or.inr (Or.inr ⟨i, r, q, hr1, by omega, ⟨v, hv⟩, by rw [show m = 2 ^ r * q + 1 by omega]⟩)

/-- `DivisionRing.huaDeltaPoly 7` is nonzero in $\mathbb{F}_2[X]$ ($7 = 2^1 \cdot 3 + 1$). -/
theorem huaDeltaPoly_seven_ne_zero : huaDeltaPoly 7 ≠ 0 :=
  huaDeltaPoly_ne_zero_of_odd_weight_ge_three (r := 1) (q := 3) le_rfl le_rfl ⟨1, rfl⟩

end DivisionRing
