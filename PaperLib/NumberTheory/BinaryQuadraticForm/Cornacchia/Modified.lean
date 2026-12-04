module

public import PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.Euclidean
public import PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.GaussReduction

/-!
# Modified Cornacchia Equation $u^2 + D v^2 = 4 m$

Building on the Euclidean continuant infrastructure of
`PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.Euclidean`, this module establishes
Cornacchia's criterion for primitive solutions to the modified equation
$u^2 + D v^2 = 4 m$ ($D \ge 7$, $-D \equiv 0 \text{ or } 1 \pmod{4}$, $m \ge 2$).

## Main declarations

- `Nat.exists_sq_add_mul_sq_eq_four_mul_iff`
-/

public section

private lemma exists_nat_emod (a : ℤ) {n : ℕ} (hn : 0 < n) :
    ∃ (k : ℤ) (r : ℕ), r < n ∧ (n : ℤ) * k + r = a := by
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨a / n, (a % n).natAbs, ?_, ?_⟩
  · have := Int.emod_nonneg a hn_pos.ne'
    have := Int.emod_lt_of_pos a hn_pos
    omega
  · rw [Int.natAbs_of_nonneg (Int.emod_nonneg a hn_pos.ne')]
    exact Int.mul_ediv_add_emod a n

namespace Nat

section ModifiedCornacchia

private lemma diophantus_solve {c d M x y rk tk εk Zk U : ℤ}
    (hM : M ≠ 0) (hm : x ^ 2 + d * y ^ 2 = c * M) (hεk : εk ^ 2 = 1)
    (hZk : rk * y - εk * x * tk = M * Zk) (hU : rk * εk * x + d * tk * y = M * U) :
    c * rk = U * εk * x + d * Zk * y ∧ c * tk = U * y - Zk * εk * x :=
  ⟨mul_left_cancel₀ hM
    (by linear_combination -rk * hm - rk * x ^ 2 * hεk + εk * x * hU + d * y * hZk),
   mul_left_cancel₀ hM
    (by linear_combination -tk * hm - tk * x ^ 2 * hεk + y * hU - εk * x * hZk)⟩

private lemma int_mul_eq_zero_of_abs_lt {a z : ℤ} (ha : 0 < a)
    (h1 : -a < a * z) (h2 : a * z < a) : z = 0 := by
  have : -1 < z ∧ z < 1 := ⟨by nlinarith, by nlinarith⟩; omega

private lemma cornacchia_nat_mul_eq_of_int {rk y x tk : ℕ} {εk : ℤ}
    (htk : 0 < tk) (hεk : εk ^ 2 = 1) (h : (rk : ℤ) * y = εk * x * tk) :
    rk * y = x * tk := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul]; exact_mod_cast (by simpa using h : (rk : ℤ) * y = 0)
  · have hεk1 : εk = 1 := by
      have hnn : (0 : ℤ) ≤ εk * ((x : ℤ) * tk) := by rw [← mul_assoc, ← h]; positivity
      have : (0 : ℤ) < (x : ℤ) * tk := by positivity
      exact (sq_eq_one_iff.mp hεk).resolve_right (fun hneg1 ↦ by
        rw [hneg1, neg_one_mul] at hnn; omega)
    rw [hεk1, one_mul] at h; exact_mod_cast h

private lemma diophantus_prev_four {D m u v rk tk rprev tprev εk Zprev U Zk : ℤ}
    (hm_ne : m ≠ 0) (hm : u ^ 2 + D * v ^ 2 = 4 * m)
    (hsum : rprev * tk + rk * tprev = 2 * m)
    (hZprev : rprev * v + εk * u * tprev = 2 * m * Zprev) (hεk : εk ^ 2 = 1)
    (hrk : 2 * rk = U * εk * u + D * Zk * v) (htk : 2 * tk = U * v - Zk * εk * u) :
    tk * Zprev = v - Zk * tprev :=
  mul_left_cancel₀ (mul_ne_zero (by decide : (4 : ℤ) ≠ 0) hm_ne) (by
    linear_combination -2 * tk * hZprev + 2 * v * hsum - tprev * v * hrk +
      tprev * εk * u * htk - Zk * tprev * hm - Zk * tprev * u ^ 2 * hεk)

private lemma Zk_eq_one_and_v_lt_tk_four {D m u v rk tk : ℕ} {εk Zk U : ℤ}
    (hD : 7 ≤ D) (hv : 1 ≤ v) (htk_pos : 0 < tk)
    (hm_int : (u : ℤ) ^ 2 + D * (v : ℤ) ^ 2 = 4 * m)
    (htk_sq_int : 4 * (tk : ℤ) ^ 2 ≤ 4 * m) (hrk_sq_int : (rk : ℤ) ^ 2 < 4 * m)
    (hεk : εk ^ 2 = 1) (hZk_sq1 : Zk ^ 2 = 1) (hU_cases : U = -1 ∨ U = 0 ∨ U = 1)
    (hrk_eq : 2 * (rk : ℤ) = U * εk * u + D * Zk * v)
    (htk_eq : 2 * (tk : ℤ) = U * v - Zk * εk * u) : Zk = 1 ∧ v < tk := by
  have hD_int : (7 : ℤ) ≤ D := by exact_mod_cast hD
  have hv_int : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have hZk1 : Zk = 1 := by
    rcases sq_eq_one_iff.mp hZk_sq1 with h1 | hneg1
    · exact h1
    · exfalso
      rw [hneg1] at hrk_eq htk_eq
      rcases hU_cases with rfl | rfl | rfl
      · have : (0 : ℤ) < 2 * rk + 2 * tk := by positivity
        have : 2 * (rk : ℤ) + 2 * tk = -(((D : ℤ) + 1) * v) := by
          linear_combination hrk_eq + htk_eq
        have := neg_neg_of_pos (by positivity : (0 : ℤ) < ((D : ℤ) + 1) * v); omega
      · have : (0 : ℤ) ≤ 2 * rk := by positivity
        have : 2 * (rk : ℤ) < 0 := by
          rw [show 2 * (rk : ℤ) = -((D : ℤ) * v) by linear_combination hrk_eq]
          exact neg_neg_of_pos (by positivity)
        omega
      · have htk_sum : 2 * (tk : ℤ) = (2 * rk + D * v) + v := by linear_combination htk_eq - hrk_eq
        have hεu_sq : (2 * (rk : ℤ) + D * v) ^ 2 = (u : ℤ) ^ 2 := by
          rw [show 2 * (rk : ℤ) + D * v = εk * u by linear_combination hrk_eq]
          ring_nf; rw [hεk, one_mul]
        have h2rv : (D : ℤ) * v ≤ 2 * rk + D * v := le_add_of_nonneg_left (by positivity)
        have hprod : (D : ℤ) * (v : ℤ) ^ 2 ≤ (2 * (rk : ℤ) + D * v) * v := by
          simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right h2rv (by positivity : (0 : ℤ) ≤ v)
        have : (0 : ℤ) < (v : ℤ) ^ 2 := by positivity
        have : (0 : ℤ) < (D : ℤ) * (v : ℤ) ^ 2 := by positivity
        have htk4 : 4 * (m : ℤ) < 4 * (tk : ℤ) ^ 2 := by
          calc 4 * (m : ℤ) = (u : ℤ) ^ 2 + D * (v : ℤ) ^ 2 := hm_int.symm
            _ < (u : ℤ) ^ 2 + 2 * ((2 * (rk : ℤ) + D * v) * v) + (v : ℤ) ^ 2 := by omega
            _ = (2 * (rk : ℤ) + D * v + v) ^ 2 := by rw [← hεu_sq]; ring
            _ = 4 * (tk : ℤ) ^ 2 := by rw [← htk_sum]; ring
        omega
  refine ⟨hZk1, ?_⟩
  by_contra! htk_le_v
  have htk_le_v_int : (tk : ℤ) ≤ v := by exact_mod_cast htk_le_v
  rw [hZk1] at hrk_eq htk_eq
  have h4rk_lt : 4 * (rk : ℤ) ^ 2 < 16 * m := by omega
  rcases hU_cases with rfl | rfl | rfl
  · have hu_sq : (u : ℤ) ^ 2 = (2 * (tk : ℤ) + v) ^ 2 := by
      calc (u : ℤ) ^ 2 = (εk * u) ^ 2 := by rw [mul_pow, hεk, one_mul]
        _ = (2 * (tk : ℤ) + v) ^ 2 := by
          rw [show εk * u = -(2 * (tk : ℤ) + v) by linear_combination htk_eq]; ring
    have h2rk : 2 * (rk : ℤ) = 2 * tk + ((D : ℤ) + 1) * v := by linear_combination hrk_eq - htk_eq
    have hdiff : 16 * (m : ℤ) - 4 * (rk : ℤ) ^ 2 =
        4 * (tk : ℤ) * (3 * tk - ((D : ℤ) - 3) * v) - ((D : ℤ) - 3) * ((D : ℤ) + 1) * v ^ 2 := by
      calc 16 * (m : ℤ) - 4 * (rk : ℤ) ^ 2
          = 4 * ((u : ℤ) ^ 2 + D * (v : ℤ) ^ 2) - (2 * (rk : ℤ)) ^ 2 := by rw [hm_int]; ring
        _ = 4 * (tk : ℤ) * (3 * tk - ((D : ℤ) - 3) * v) -
            ((D : ℤ) - 3) * ((D : ℤ) + 1) * v ^ 2 := by rw [hu_sq, h2rk]; ring
    have ht1 : 3 * (tk : ℤ) - ((D : ℤ) - 3) * v < 0 := by
      have := mul_le_mul_of_nonneg_right (by omega : 4 ≤ (D : ℤ) - 3) (by positivity : (0 : ℤ) ≤ v)
      omega
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℤ) < 4 * tk) ht1
    have : 0 < ((D : ℤ) - 3) * ((D : ℤ) + 1) * (v : ℤ) ^ 2 :=
      mul_pos (mul_pos (by omega) (by omega)) (by positivity)
    omega
  · have hu_sq : (u : ℤ) ^ 2 = 4 * (tk : ℤ) ^ 2 := by
      calc (u : ℤ) ^ 2 = (εk * u) ^ 2 := by rw [mul_pow, hεk, one_mul]
        _ = 4 * (tk : ℤ) ^ 2 := by
          rw [show εk * u = -(2 * (tk : ℤ)) by linear_combination htk_eq]; ring
    have h2rk : 2 * (rk : ℤ) = D * v := by linear_combination hrk_eq
    have := pow_le_pow_left₀ (by positivity) htk_le_v_int 2
    have hdiff : 16 * (m : ℤ) - 4 * (rk : ℤ) ^ 2 ≤ (20 - ((D : ℤ) - 2) ^ 2) * (v : ℤ) ^ 2 := by
      calc 16 * (m : ℤ) - 4 * (rk : ℤ) ^ 2
          = 4 * (4 * (tk : ℤ) ^ 2 + D * (v : ℤ) ^ 2) - ((D : ℤ) * v) ^ 2 := by
            rw [← hu_sq, hm_int, ← h2rk]; ring
        _ ≤ 4 * (4 * (v : ℤ) ^ 2 + D * (v : ℤ) ^ 2) - ((D : ℤ) * v) ^ 2 := by omega
        _ = (20 - ((D : ℤ) - 2) ^ 2) * (v : ℤ) ^ 2 := by ring
    have : 25 ≤ ((D : ℤ) - 2) ^ 2 := by
      simpa using pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 5) (by omega : 5 ≤ (D : ℤ) - 2) 2
    have := mul_neg_of_neg_of_pos (by omega : 20 - ((D : ℤ) - 2) ^ 2 < 0)
      (by positivity : (0 : ℤ) < (v : ℤ) ^ 2)
    omega
  · have hu_sq_le : (u : ℤ) ^ 2 ≤ (v : ℤ) ^ 2 := by
      have hu_sq : (u : ℤ) ^ 2 = (v - 2 * (tk : ℤ)) ^ 2 := by
        calc (u : ℤ) ^ 2 = (εk * u) ^ 2 := by rw [mul_pow, hεk, one_mul]
          _ = (v - 2 * (tk : ℤ)) ^ 2 := by
            rw [show εk * u = v - 2 * (tk : ℤ) by linear_combination htk_eq]
      have : (v : ℤ) ^ 2 - (v - 2 * (tk : ℤ)) ^ 2 = 4 * tk * (v - tk) := by ring
      have : 0 ≤ 4 * (tk : ℤ) * (v - tk) := mul_nonneg (by positivity) (by omega)
      omega
    have h2rk_ge : ((D : ℤ) - 1) * v ≤ 2 * (rk : ℤ) := by
      have : 2 * (rk : ℤ) - ((D : ℤ) - 1) * v = 2 * ((v : ℤ) - tk) := by
        linear_combination hrk_eq + htk_eq
      omega
    have h4rk_ge : (((D : ℤ) - 1) * v) ^ 2 ≤ 4 * (rk : ℤ) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg (by omega) (by positivity)) h2rk_ge 2
    have h16m_le : 16 * (m : ℤ) ≤ 4 * ((D : ℤ) + 1) * (v : ℤ) ^ 2 := by
      have : 16 * (m : ℤ) = 4 * ((u : ℤ) ^ 2 + D * (v : ℤ) ^ 2) := by rw [hm_int]; ring
      have : 4 * ((D : ℤ) + 1) * (v : ℤ) ^ 2 = 4 * ((v : ℤ) ^ 2 + D * (v : ℤ) ^ 2) := by ring
      omega
    have : 16 ≤ ((D : ℤ) - 3) ^ 2 := by
      simpa using pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 4) (by omega : 4 ≤ (D : ℤ) - 3) 2
    have : (((D : ℤ) - 1) * v) ^ 2 - 4 * ((D : ℤ) + 1) * (v : ℤ) ^ 2 =
        (((D : ℤ) - 3) ^ 2 - 12) * (v : ℤ) ^ 2 := by ring
    have : 0 < (((D : ℤ) - 3) ^ 2 - 12) * (v : ℤ) ^ 2 := mul_pos (by omega) (by positivity)
    omega

private lemma not_Zk_ne_zero_four {D m u v rk tk rprev tprev L : ℕ} {εk Zk Zprev U : ℤ}
    (hD : 7 ≤ D) (hm2 : 2 ≤ m) (hv : 1 ≤ v) (hm : u ^ 2 + D * v ^ 2 = 4 * m)
    (hrprev : (4 * m - 1).sqrt < rprev) (hrk_sq : rk ^ 2 < 4 * m)
    (htk_pos : 0 < tk) (htk_strict : tk = 1 ∨ tprev < tk)
    (hsum : rprev * tk + rk * tprev = 2 * m) (hεk : εk ^ 2 = 1)
    (hZk : (rk : ℤ) * v - εk * u * tk = 2 * (m : ℤ) * Zk)
    (hZprev : (rprev : ℤ) * v + εk * u * tprev = 2 * (m : ℤ) * Zprev)
    (hU : (rk : ℤ) * εk * u + D * tk * v = 2 * (m : ℤ) * U)
    (hL : rk ^ 2 + D * tk ^ 2 = 4 * m * L)
    (h4LUZ : 4 * (L : ℤ) = U ^ 2 + D * Zk ^ 2) : Zk = 0 := by
  by_contra hZk_ne
  have hm_int : (u : ℤ) ^ 2 + D * (v : ℤ) ^ 2 = 4 * m := by exact_mod_cast hm
  have hm_ne : (m : ℤ) ≠ 0 := by positivity
  have hrprev_sq : 4 * m ≤ rprev ^ 2 := by
    have := Nat.lt_succ_sqrt (4 * m - 1); have := Nat.pow_le_pow_left hrprev 2
    simp only [sq] at *; omega
  have htk_sq : tk ^ 2 ≤ m := by
    have h1 : rprev * tk ≤ 2 * m := hsum ▸ Nat.le_add_right _ _
    have h2 : 4 * m * tk ^ 2 ≤ (2 * m) ^ 2 := by
      calc 4 * m * tk ^ 2 ≤ (rprev * tk) ^ 2 := by
            rw [mul_pow]; exact Nat.mul_le_mul_right _ hrprev_sq
        _ ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left h1 2
    exact Nat.le_of_mul_le_mul_left (by simpa [ (by ring : (2 * m) ^ 2 = 4 * m * m) ] using h2)
      (by omega)
  have h4L_le : 4 * L ≤ D + 3 := by
    have h1 : m * (4 * L) < m * (D + 4) := by
      calc m * (4 * L) = rk ^ 2 + D * tk ^ 2 := by rw [hL]; ring
        _ < 4 * m + D * m := lt_of_lt_of_le (Nat.add_lt_add_right hrk_sq _)
            (Nat.add_le_add_left (Nat.mul_le_mul_left D htk_sq) _)
        _ = m * (D + 4) := by ring
    have := Nat.lt_of_mul_lt_mul_left h1; omega
  have hZk_sq_pos : 1 ≤ Zk ^ 2 := by
    have := pow_ne_zero 2 hZk_ne; have := sq_nonneg Zk; omega
  have h4L_int : 4 * (L : ℤ) ≤ D + 3 := by exact_mod_cast h4L_le
  have hZk_sq1 : Zk ^ 2 = 1 := by
    by_contra hne1
    have := mul_le_mul_of_nonneg_left (by omega : 2 ≤ Zk ^ 2) (by positivity : (0 : ℤ) ≤ D)
    have := sq_nonneg U; omega
  have hU_sq_le : U ^ 2 ≤ 3 := by rw [hZk_sq1, mul_one] at h4LUZ; omega
  have hU_cases : U = -1 ∨ U = 0 ∨ U = 1 := by
    by_contra! hno
    rcases le_or_gt 2 U with hge | hlt
    · have := mul_le_mul hge hge (by omega) (by omega); simp only [sq] at hU_sq_le; omega
    · have hle : 2 ≤ -U := by omega
      have := mul_le_mul hle hle (by omega) (by omega)
      have : (-U) * (-U) = U ^ 2 := by ring
      omega
  obtain ⟨hrk_eq, htk_eq⟩ := diophantus_solve (c := 2)
    (mul_ne_zero two_ne_zero hm_ne) (by linear_combination hm_int) hεk hZk hU
  have hsum_int : (rprev : ℤ) * tk + (rk : ℤ) * tprev = 2 * m := by exact_mod_cast hsum
  have hZp_eq := diophantus_prev_four hm_ne hm_int hsum_int hZprev hεk hrk_eq htk_eq
  have htk_sq_int : 4 * (tk : ℤ) ^ 2 ≤ 4 * m := by
    have : (tk : ℤ) ^ 2 ≤ m := by exact_mod_cast htk_sq
    omega
  have hrk_sq_int : (rk : ℤ) ^ 2 < 4 * m := by exact_mod_cast hrk_sq
  obtain ⟨hZk1, hv_lt_tk⟩ :=
    Zk_eq_one_and_v_lt_tk_four hD hv htk_pos hm_int htk_sq_int hrk_sq_int
      hεk hZk_sq1 hU_cases hrk_eq htk_eq
  rw [hZk1, one_mul] at hZp_eq
  have htprev_lt_tk : tprev < tk := htk_strict.resolve_left (by omega)
  have hZprev0 : Zprev = 0 :=
    int_mul_eq_zero_of_abs_lt (by exact_mod_cast htk_pos : (0 : ℤ) < tk) (by omega) (by omega)
  have hv_eq_tprev : v = tprev := by
    have : (tk : ℤ) * 0 = v - tprev := hZprev0 ▸ hZp_eq; omega
  rw [hZk1] at hrk_eq htk_eq
  have hrprev_bound : rprev ^ 2 < 4 * m := by
    have hv_eq_int : (tprev : ℤ) = v := by exact_mod_cast hv_eq_tprev.symm
    have hmul_eq : (rprev : ℤ) * (2 * tk) = (-εk * u) * (2 * tk) := by
      linear_combination 2 * hsum_int - 2 * (rk : ℤ) * hv_eq_int - hm_int - v * hrk_eq +
        (εk * u) * htk_eq - (u : ℤ) ^ 2 * hεk
    have hrprev_eq : (rprev : ℤ) = -εk * u :=
      mul_right_cancel₀ (by positivity : (2 * (tk : ℤ)) ≠ 0) hmul_eq
    have hrprev_sq_eq : (rprev : ℤ) ^ 2 = (u : ℤ) ^ 2 := by
      rw [hrprev_eq]; ring_nf; rw [hεk, one_mul]
    have : rprev ^ 2 = u ^ 2 := by exact_mod_cast hrprev_sq_eq
    have : 0 < D * v ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
    omega
  omega

private lemma exists_r₀_modified_cornacchia {D m u v : ℕ}
    (hmod : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1) (hm2 : 2 ≤ m)
    (heq : u ^ 2 + D * v ^ 2 = 4 * m) (hpar : u % 2 = (D % 2 * v) % 2)
    (hcop : (((u : ℤ) - (D % 2 : ℕ) * v) / 2).gcd v = 1 ∨
      ((-(u : ℤ) - (D % 2 : ℕ) * v) / 2).gcd v = 1) :
    1 ≤ v ∧ (∃ x : ℤ, IsCoprime x v ∧
      (2 * x + (D % 2 : ℕ) * v = u ∨ 2 * x + (D % 2 : ℕ) * v = -(u : ℤ))) ∧
      ∃ r₀ < 2 * m, 4 * m ∣ r₀ ^ 2 + D ∧
        ∃ σ₀ : ℤ, (σ₀ = 1 ∨ σ₀ = -1) ∧ ∃ q : ℤ,
          (r₀ : ℤ) * v = σ₀ * u + 2 * m * q := by
  set ε : ℕ := D % 2
  have hε_int : (ε : ℤ) = (-D : ℤ) % 2 := by
    have : (ε : ℤ) = (D : ℤ) % 2 := by simp [ε]
    omega
  have hpar_int : ((u : ℤ) - (ε : ℤ) * v) % 2 = 0 ∧ (-(u : ℤ) - (ε : ℤ) * v) % 2 = 0 := by
    have : (u : ℤ) % 2 = ((ε : ℤ) * v) % 2 := by exact_mod_cast hpar
    omega
  obtain ⟨x, hx_cop, hx_u⟩ :
      ∃ x : ℤ, IsCoprime x v ∧ (2 * x + (ε : ℤ) * v = u ∨ 2 * x + (ε : ℤ) * v = -(u : ℤ)) := by
    rcases hcop with hc1 | hc2
    · refine ⟨((u : ℤ) - (ε : ℤ) * v) / 2, Int.isCoprime_iff_gcd_eq_one.mpr hc1, Or.inl ?_⟩
      have := Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr hpar_int.1); omega
    · refine ⟨(-(u : ℤ) - (ε : ℤ) * v) / 2, Int.isCoprime_iff_gcd_eq_one.mpr hc2, Or.inr ?_⟩
      have := Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr hpar_int.2); omega
  have hv1 : 1 ≤ v := by
    by_contra! hv0
    have hv_z : v = 0 := by omega
    subst hv_z
    have hx_unit : IsUnit x := isCoprime_zero_right.mp (by simpa using hx_cop)
    have hx_sq1 : x ^ 2 = 1 := by rcases Int.isUnit_iff.mp hx_unit with rfl | rfl <;> norm_num
    have hu_sq4 : (u : ℤ) ^ 2 = 4 := by
      rcases hx_u with hu1 | hu2
      · rw [show (u : ℤ) = 2 * x by simpa using hu1.symm]; linear_combination 4 * hx_sq1
      · rw [show (u : ℤ) = -(2 * x) by omega]; linear_combination 4 * hx_sq1
    have : u ^ 2 = 4 := by exact_mod_cast hu_sq4
    omega
  refine ⟨hv1, ⟨x, hx_cop, hx_u⟩, ?_⟩
  obtain ⟨p, s, hps⟩ := hx_cop
  have hε_sq : (ε : ℤ) ^ 2 = ε := by
    have hε01 : ε = 0 ∨ ε = 1 := Nat.mod_two_eq_zero_or_one D
    rcases hε01 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have h4D : 4 ∣ ((ε : ℤ) + D) := Int.dvd_iff_emod_eq_zero.mpr (by rw [hε_int]; omega)
  set c₀ : ℤ := ((ε : ℤ) + D) / 4
  have hc₀ : 4 * c₀ = (ε : ℤ) + D := Int.mul_ediv_cancel' h4D
  have hf0_eq : x ^ 2 + (ε : ℤ) * x * v + c₀ * (v : ℤ) ^ 2 = m := by
    refine mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) ?_
    have heq_int : (u : ℤ) ^ 2 + D * (v : ℤ) ^ 2 = 4 * m := by exact_mod_cast heq
    have hu_sq_x : (2 * x + (ε : ℤ) * v) ^ 2 = (u : ℤ) ^ 2 := by
      rcases hx_u with h1 | h2 <;> [rw [h1]; (rw [h2]; ring)]
    linear_combination (v : ℤ) ^ 2 * hc₀ - (v : ℤ) ^ 2 * hε_sq + hu_sq_x + heq_int
  obtain ⟨b₁, hb₁_def⟩ :
      ∃ b₁ : ℤ, b₁ = s * (2 * x + (ε : ℤ) * v) - p * ((ε : ℤ) * x + 2 * c₀ * v) := ⟨_, rfl⟩
  have hvb₁ : (v : ℤ) * b₁ = (2 * x + (ε : ℤ) * v) - 2 * m * p := by
    rw [hb₁_def, ← hf0_eq]; linear_combination (2 * x + (ε : ℤ) * v) * hps
  have hb₁_dvd : (4 * (m : ℤ)) ∣ (b₁ ^ 2 + D) := by
    refine ⟨s ^ 2 - p * s * ε + p ^ 2 * c₀, ?_⟩
    have hps2 : (p * x + s * (v : ℤ)) ^ 2 = 1 := by rw [hps]; norm_num
    have hD_eq : (D : ℤ) = 4 * c₀ - (ε : ℤ) ^ 2 := by linear_combination -hc₀ + hε_sq
    rw [hb₁_def, hD_eq, ← mul_one (4 * c₀ - (ε : ℤ) ^ 2), ← hps2, ← hf0_eq]; ring
  obtain ⟨k, r₀, hr₀_lt, hb₁_div⟩ := exists_nat_emod b₁ (by omega : 0 < 2 * m)
  push_cast at hb₁_div
  have hr₀_sub : (r₀ : ℤ) = b₁ - 2 * (m : ℤ) * k := by linear_combination hb₁_div
  have hr₀_dvd : 4 * m ∣ r₀ ^ 2 + D := by
    obtain ⟨C, hC⟩ := hb₁_dvd
    have hdvd_int : (4 * (m : ℤ)) ∣ ((r₀ : ℤ) ^ 2 + D) := by
      refine ⟨C - k * r₀ - m * k ^ 2, ?_⟩
      calc (r₀ : ℤ) ^ 2 + D = (b₁ - 2 * (m : ℤ) * k) ^ 2 + D := by rw [hr₀_sub]
        _ = (b₁ ^ 2 + D) - 4 * m * k * (b₁ - m * k) := by ring
        _ = 4 * (m : ℤ) * (C - k * r₀ - m * k ^ 2) := by
            rw [hC, show b₁ - (m : ℤ) * k = r₀ + m * k by linear_combination -hb₁_div]; ring
    exact_mod_cast hdvd_int
  refine ⟨r₀, hr₀_lt, hr₀_dvd, ?_⟩
  rcases hx_u with hu_pos | hu_neg
  · refine ⟨1, Or.inl rfl, -(p + v * k), ?_⟩
    rw [hr₀_sub]; linear_combination hvb₁ + hu_pos
  · refine ⟨-1, Or.inr rfl, -(p + v * k), ?_⟩
    rw [hr₀_sub]; linear_combination hvb₁ + hu_neg

/-- **Cornacchia's criterion for the modified equation $u^2 + D v^2 = 4 m$**: for all $D \ge 7$ with
$-D \equiv 0 \text{ or } 1 \pmod{4}$ and all $m \ge 2$, setting $s' = \lfloor\sqrt{4 m - 1}\rfloor$
and $\varepsilon = D \bmod 2$, there exist $u, v \in \mathbb{N}$ satisfying $u^2 + D v^2 = 4 m$,
$u \equiv \varepsilon v \pmod{2}$, and $\gcd((u - \varepsilon v)/2, v) = 1$ or
$\gcd((-u - \varepsilon v)/2, v) = 1$ if and only if there exists $r_0 \in \{0, \dots, 2 m - 1\}$
with $4 m \mid r_0^2 + D$ such that $u = \mathrm{cornacchiaRem}(2 m, r_0, s')$ admits $v \in
\mathbb{N}$ satisfying those conditions. -/
theorem exists_sq_add_mul_sq_eq_four_mul_iff {D m : ℕ}
    (hD : 7 ≤ D) (hmod : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1) (hm2 : 2 ≤ m) :
    (∃ u v : ℕ, u ^ 2 + D * v ^ 2 = 4 * m ∧ u % 2 = (D % 2 * v) % 2 ∧
      ((((u : ℤ) - (D % 2 : ℕ) * v) / 2).gcd v = 1 ∨
        ((-(u : ℤ) - (D % 2 : ℕ) * v) / 2).gcd v = 1)) ↔
      ∃ r₀ ∈ Finset.range (2 * m), 4 * m ∣ r₀ ^ 2 + D ∧
        let u := cornacchiaRem (2 * m) r₀ (4 * m - 1).sqrt
        ∃ v : ℕ, u ^ 2 + D * v ^ 2 = 4 * m ∧ u % 2 = (D % 2 * v) % 2 ∧
          ((((u : ℤ) - (D % 2 : ℕ) * v) / 2).gcd v = 1 ∨
            ((-(u : ℤ) - (D % 2 : ℕ) * v) / 2).gcd v = 1) := by
  constructor
  · rintro ⟨u, v, heq, hpar, hcop⟩
    obtain ⟨hv1, hx_cop, r₀, hr₀_lt, hr₀_dvd, σ₀, hσ₀, q, hq⟩ :=
      exists_r₀_modified_cornacchia hmod hm2 heq hpar hcop
    refine ⟨r₀, Finset.mem_range.mpr hr₀_lt, hr₀_dvd, ?_⟩
    suffices hrem_eq : cornacchiaRem (2 * m) r₀ (4 * m - 1).sqrt = u by
      dsimp only; rw [hrem_eq]; exact ⟨v, heq, hpar, hcop⟩
    have hs'_lt_2m : (4 * m - 1).sqrt < 2 * m := by
      have h1 : (4 * m - 1).sqrt ^ 2 ≤ 4 * m - 1 := by simpa [sq] using Nat.sqrt_le (4 * m - 1)
      have h2 : (4 * m - 1).sqrt ^ 2 < (2 * m) ^ 2 := by
        have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
        have : 4 * m ≤ 4 * m ^ 2 := by nlinarith
        omega
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
    obtain ⟨rprev, rk, tk, tprev, sk, sprev, σ, hrk_eq, hrprev_gt, hrk_le, htk_pos, htk_strict,
      hsum, hrel1, hrel0, hdet, hσ⟩ := exists_cornacchia_continuant hs'_lt_2m hr₀_lt
    rw [← hrk_eq]
    have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨εk, hεk_def, hεk_sq⟩ : ∃ εk : ℤ, εk = σ₀ * σ ∧ εk ^ 2 = 1 :=
      ⟨σ₀ * σ, rfl, by rcases hσ₀ with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num⟩
    have hrel1' : sk * (2 * (m : ℤ)) + σ * (tk : ℤ) * (r₀ : ℤ) = (rk : ℤ) := by simpa using hrel1
    have hrel0' : sprev * (2 * (m : ℤ)) + (-σ) * (tprev : ℤ) * (r₀ : ℤ) = (rprev : ℤ) := by
      simpa using hrel0
    obtain ⟨Zk, hZk_def, hZk_eq⟩ :
        ∃ Zk : ℤ, Zk = sk * v + σ * tk * q ∧ (rk : ℤ) * v - εk * u * tk = 2 * (m : ℤ) * Zk :=
      ⟨sk * v + σ * tk * q, rfl, by
        rw [hεk_def]; linear_combination -(v : ℤ) * hrel1' + σ * (tk : ℤ) * hq⟩
    obtain ⟨Zprev, hZprev_eq⟩ :
        ∃ Zprev : ℤ, (rprev : ℤ) * v + εk * u * tprev = 2 * (m : ℤ) * Zprev :=
      ⟨sprev * v - σ * tprev * q, by
        rw [hεk_def]; linear_combination -(v : ℤ) * hrel0' - σ * (tprev : ℤ) * hq⟩
    obtain ⟨L, hL⟩ : 4 * m ∣ rk ^ 2 + D * tk ^ 2 :=
      rk_sq_add_mul_tk_sq_dvd hσ_sq hrel1 ⟨m, by ring⟩ ⟨1, by ring⟩ hr₀_dvd
    have hrk_sq : rk ^ 2 < 4 * m := by
      have : rk ^ 2 ≤ 4 * m - 1 := by
        simpa [sq] using (Nat.mul_le_mul hrk_le hrk_le).trans (Nat.sqrt_le (4 * m - 1))
      omega
    have hm_int : (u : ℤ) ^ 2 + D * (v : ℤ) ^ 2 = 4 * m := by exact_mod_cast heq
    have hL_int : (rk : ℤ) ^ 2 + D * (tk : ℤ) ^ 2 = 4 * m * L := by exact_mod_cast hL
    obtain ⟨U, hU, h4LUZ⟩ := diophantus_brahmagupta_step (c := 2) (d := D) (L := L)
      (by positivity : 2 * (m : ℤ) ≠ 0) hεk_sq hZk_eq
      (by linear_combination hm_int) (by linear_combination hL_int)
    have h4LUZ' : 4 * (L : ℤ) = U ^ 2 + D * Zk ^ 2 := by linear_combination h4LUZ
    have hZk0 : Zk = 0 :=
      not_Zk_ne_zero_four hD hm2 hv1 heq hrprev_gt hrk_sq htk_pos htk_strict
        hsum hεk_sq hZk_eq hZprev_eq hU hL h4LUZ'
    have hrk_v_nat : rk * v = u * tk :=
      cornacchia_nat_mul_eq_of_int htk_pos hεk_sq
        (by rw [hZk0, mul_zero, sub_eq_zero] at hZk_eq; exact hZk_eq)
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · exact (Nat.mul_eq_zero.mp (by simpa using hrk_v_nat)).resolve_right (by omega)
    · obtain ⟨c, hc_pos, hc_dvd_g, hrk_c, htk_cv'⟩ :=
        cornacchia_factor_dvd_gcd hu_pos hv1 htk_pos hdet (hZk_def ▸ hZk0) hrk_v_nat
      set g : ℕ := u.gcd v
      have hu_eq : u = g * (u / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
      have hv_eq : v = g * (v / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
      obtain ⟨x, hx_c, hxu⟩ := hx_cop
      have hg_dvd_2 : g ∣ 2 := by
        obtain ⟨u0, hu0_eq⟩ : (g : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.gcd_dvd_left u v
        obtain ⟨v0, hv0_eq⟩ : (g : ℤ) ∣ (v : ℤ) := by exact_mod_cast Nat.gcd_dvd_right u v
        have hg_2x : (g : ℤ) ∣ 2 * x := by
          rcases hxu with h1 | h2
          · exact ⟨u0 - (D % 2 : ℕ) * v0, by linear_combination h1 + hu0_eq - (D % 2 : ℕ) * hv0_eq⟩
          · exact ⟨-u0 - (D % 2 : ℕ) * v0, by linear_combination h2 - hu0_eq - (D % 2 : ℕ) * hv0_eq⟩
        obtain ⟨p, s, hps⟩ := hx_c
        have hg_2 : (g : ℤ) ∣ 2 := by
          rw [show (2 : ℤ) = p * (2 * x) + (2 * s) * (v : ℤ) by linear_combination -2 * hps]
          exact dvd_add (hg_2x.mul_left p) ⟨2 * s * v0, by rw [hv0_eq]; ring⟩
        exact_mod_cast hg_2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu_pos
      have hg_cases : g = 1 ∨ g = 2 := by
        have := Nat.le_of_dvd (by decide) hg_dvd_2; omega
      set u' : ℕ := u / g; set v' : ℕ := v / g
      change rk = c * u' at hrk_c; change tk = c * v' at htk_cv'
      change u = g * u' at hu_eq; change v = g * v' at hv_eq
      rcases hg_cases with hg1 | hg2
      · have hc1 : c = 1 := Nat.dvd_one.mp (hg1 ▸ hc_dvd_g)
        rw [hrk_c, hu_eq, hg1, hc1]
      · have hc_cases : c = 1 ∨ c = 2 := by
          have := Nat.le_of_dvd (by decide) (hg2 ▸ hc_dvd_g); omega
        rcases hc_cases with hc1 | hc2
        · exfalso
          have h4 : 4 * (u' ^ 2 + D * v' ^ 2) = 4 * m := by
            calc 4 * (u' ^ 2 + D * v' ^ 2) = (2 * u') ^ 2 + D * (2 * v') ^ 2 := by ring
              _ = u ^ 2 + D * v ^ 2 := by rw [← hg2, ← hu_eq, ← hv_eq]
              _ = 4 * m := heq
          have hrk_tk_m : rk ^ 2 + D * tk ^ 2 = m := by
            rw [hrk_c, htk_cv', hc1, one_mul, one_mul]; omega
          have := Nat.le_of_dvd (by omega) ⟨L, hrk_tk_m ▸ hL⟩
          omega
        · rw [hrk_c, hu_eq, hg2, hc2]
  · rintro ⟨r₀, -, -, v, heq, hpar, hcop⟩
    exact ⟨cornacchiaRem (2 * m) r₀ (4 * m - 1).sqrt, v, heq, hpar, hcop⟩

end ModifiedCornacchia

end Nat
