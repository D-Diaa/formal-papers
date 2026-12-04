module

public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Cornacchia's Truncated Euclidean Algorithm for $x^2 + d y^2 = m$

This module develops Cornacchia's truncated Euclidean remainder `Nat.cornacchiaRem`, its continuant
and Diophantus–Brahmagupta identities, and the complete characterization of primitive natural-number
solutions to the classical Cornacchia equation $x^2 + d y^2 = m$ ($d \ge 1$, $m \ge 1$).

## Main declarations

- `Nat.cornacchiaRem`, `Nat.cornacchiaRem_def`, `Nat.cornacchiaRem_of_le`,
  `Nat.cornacchiaRem_zero_right_of_lt`, `Nat.cornacchiaRem_of_lt_of_pos`, `Nat.cornacchiaRem_le`
- `Nat.exists_cornacchia_continuant`, `Nat.cornacchia_factor_dvd_gcd`,
  `Nat.rk_sq_add_mul_tk_sq_dvd`, `Nat.diophantus_brahmagupta_step`
- `Nat.cornacchiaRem_eq_of_sq_add_mul_sq`, `Nat.exists_coprime_sq_add_mul_sq_eq_iff`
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

section Cornacchia

/-- Truncated Euclidean remainder $\mathrm{rem}(a_0, a_1, B) \in \mathbb{N}$, stopping at the first
remainder $\le B$ along Euclidean division of $(a_0, a_1)$ (and returning $0$ if $a_0 > B$ and
$a_1 = 0$). -/
def cornacchiaRem (a₀ a₁ B : ℕ) : ℕ :=
  if a₀ ≤ B then a₀
  else if a₁ = 0 then 0
  else cornacchiaRem a₁ (a₀ % a₁) B
termination_by a₁
decreasing_by
  rename_i ha₁
  exact Nat.mod_lt a₀ (Nat.pos_of_ne_zero ha₁)

/-- Recursive defining equation for `Nat.cornacchiaRem`. -/
theorem cornacchiaRem_def (a₀ a₁ B : ℕ) : cornacchiaRem a₀ a₁ B =
    if a₀ ≤ B then a₀ else if a₁ = 0 then 0 else cornacchiaRem a₁ (a₀ % a₁) B := by
  rw [cornacchiaRem]

/-- When `a₀ ≤ B`, the truncated Euclidean remainder stops immediately at `a₀`. -/
@[simp, grind =] theorem cornacchiaRem_of_le {a₀ a₁ B : ℕ} (h : a₀ ≤ B) :
    cornacchiaRem a₀ a₁ B = a₀ := by rw [cornacchiaRem, ite_eq_left h]

/-- When `B < a₀` and `a₁ = 0`, `cornacchiaRem a₀ 0 B` returns `0`. -/
@[simp, grind =] theorem cornacchiaRem_zero_right_of_lt {a₀ B : ℕ} (h : B < a₀) :
    cornacchiaRem a₀ 0 B = 0 := by rw [cornacchiaRem, ite_eq_right (not_le.mpr h), ite_eq_left rfl]

/-- One recursive Euclidean step of `cornacchiaRem` when `B < a₀` and `0 < a₁`. -/
theorem cornacchiaRem_of_lt_of_pos {a₀ a₁ B : ℕ} (h : B < a₀) (ha₁ : 0 < a₁) :
    cornacchiaRem a₀ a₁ B = cornacchiaRem a₁ (a₀ % a₁) B := by
  rw [cornacchiaRem, ite_eq_right (not_le.mpr h), ite_eq_right ha₁.ne']

/-- The truncated Euclidean remainder `cornacchiaRem a₀ a₁ B` never exceeds the bound `B`. -/
theorem cornacchiaRem_le (a₀ a₁ B : ℕ) : cornacchiaRem a₀ a₁ B ≤ B := by
  induction a₀, a₁ using cornacchiaRem.induct B with
  | case1 a₀ a₁ h => rw [cornacchiaRem_of_le h]; exact h
  | case2 a₀ h => rw [cornacchiaRem_zero_right_of_lt (not_le.mp h)]; exact Nat.zero_le B
  | case3 a₀ a₁ h ha₁ ih =>
    rw [cornacchiaRem_of_lt_of_pos (not_le.mp h) (Nat.pos_of_ne_zero ha₁)]; exact ih

/-- Extended Euclidean continuants at the Cornacchia stopping index for $(A_0, r_0)$ with threshold
$B < A_0$ and $r_0 < A_0$: produces consecutive remainders $r_{k-1} > B \ge r_k =
\mathrm{cornacchiaRem}(A_0, r_0, B)$ together with continuants $t_k > 0$ and $t_{k-1} \in
\mathbb{N}$ (with $t_k = 1$ or $t_{k-1} < t_k$), Bézout coefficients $s_k, s_{k-1}$, and sign
$\sigma \in \{\pm 1\}$ satisfying $r_{k-1} t_k + r_k t_{k-1} = A_0$,
$s_k A_0 + \sigma t_k r_0 = r_k$, $s_{k-1} A_0 - \sigma t_{k-1} r_0 = r_{k-1}$, and
$s_{k-1} t_k + s_k t_{k-1} = 1$. -/
theorem exists_cornacchia_continuant {A₀ r₀ B : ℕ} (hB : B < A₀) (hr₀ : r₀ < A₀) :
    ∃ rprev rk tk tprev : ℕ, ∃ sk sprev σ : ℤ,
      rk = cornacchiaRem A₀ r₀ B ∧ B < rprev ∧ rk ≤ B ∧ 0 < tk ∧ (tk = 1 ∨ tprev < tk) ∧
      rprev * tk + rk * tprev = A₀ ∧ sk * (A₀ : ℤ) + σ * (tk : ℤ) * (r₀ : ℤ) = (rk : ℤ) ∧
      sprev * (A₀ : ℤ) + (-σ) * (tprev : ℤ) * (r₀ : ℤ) = (rprev : ℤ) ∧
      sprev * (tk : ℤ) + sk * (tprev : ℤ) = 1 ∧ (σ = 1 ∨ σ = -1) := by
  suffices ∀ (a₀ a₁ tk tprev : ℕ) (sk sprev σ : ℤ),
      B < a₀ → a₁ < a₀ → 0 < tk → (tk = 1 ∨ tprev < tk) →
      a₀ * tk + a₁ * tprev = A₀ →
      sk * (A₀ : ℤ) + σ * (tk : ℤ) * (r₀ : ℤ) = (a₁ : ℤ) →
      sprev * (A₀ : ℤ) + (-σ) * (tprev : ℤ) * (r₀ : ℤ) = (a₀ : ℤ) →
      sprev * (tk : ℤ) + sk * (tprev : ℤ) = 1 → (σ = 1 ∨ σ = -1) →
      ∃ rprev' rk' tk' tprev' : ℕ, ∃ sk' sprev' σ' : ℤ,
        rk' = cornacchiaRem a₀ a₁ B ∧ B < rprev' ∧ rk' ≤ B ∧
        0 < tk' ∧ (tk' = 1 ∨ tprev' < tk') ∧ rprev' * tk' + rk' * tprev' = A₀ ∧
        sk' * (A₀ : ℤ) + σ' * (tk' : ℤ) * (r₀ : ℤ) = (rk' : ℤ) ∧
        sprev' * (A₀ : ℤ) + (-σ') * (tprev' : ℤ) * (r₀ : ℤ) = (rprev' : ℤ) ∧
        sprev' * (tk' : ℤ) + sk' * (tprev' : ℤ) = 1 ∧ (σ' = 1 ∨ σ' = -1) by
    exact this A₀ r₀ 1 0 0 1 1 hB hr₀ (by omega) (Or.inl rfl)
      (by omega) (by simp) (by simp) (by ring) (Or.inl rfl)
  intro a₀ a₁
  induction a₀, a₁ using cornacchiaRem.induct B with
  | case1 a₀ a₁ hle => intro _ _ _ _ _ hlt; exact absurd hlt (not_lt.mpr hle)
  | case2 a₀ hle =>
    intro tk tprev sk sprev σ hlt _ htk hstrict hsum hrel1 hrel0 hdet hσ
    refine ⟨a₀, 0, tk, tprev, sk, sprev, σ, ?_⟩
    rw [cornacchiaRem_zero_right_of_lt hlt]
    exact ⟨rfl, hlt, Nat.zero_le B, htk, hstrict, hsum, hrel1, hrel0, hdet, hσ⟩
  | case3 a₀ a₁ hle ha₁ ih =>
    intro tk tprev sk sprev σ hlt ha₁_lt htk hstrict hsum hrel1 hrel0 hdet hσ
    have ha₁_pos : 0 < a₁ := Nat.pos_of_ne_zero ha₁
    rw [cornacchiaRem_of_lt_of_pos hlt ha₁_pos]
    by_cases ha₁B : a₁ ≤ B
    · refine ⟨a₀, a₁, tk, tprev, sk, sprev, σ, ?_⟩
      rw [cornacchiaRem_of_le ha₁B]
      exact ⟨rfl, hlt, ha₁B, htk, hstrict, hsum, hrel1, hrel0, hdet, hσ⟩
    · have hlt₁ : B < a₁ := not_le.mp ha₁B
      set q : ℕ := a₀ / a₁
      set rem : ℕ := a₀ % a₁
      have hq_pos : 0 < q := Nat.div_pos ha₁_lt.le ha₁_pos
      have hdiv : a₁ * q + rem = a₀ := Nat.div_add_mod a₀ a₁
      have hqtk : tk ≤ q * tk := Nat.le_mul_of_pos_left tk hq_pos
      have htk_strict : tprev + q * tk = 1 ∨ tk < tprev + q * tk := by
        by_cases hgt : tk < tprev + q * tk
        · exact Or.inr hgt
        · left
          have ht0 : tprev = 0 := by omega
          have hdet0 : sprev * (tk : ℤ) = 1 := by rw [ht0] at hdet; simpa using hdet
          have : (tk : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨sprev, by linarith⟩
          omega
      refine ih (tprev + q * tk) tk (sprev - (q : ℤ) * sk) sk (-σ)
        hlt₁ (Nat.mod_lt a₀ ha₁_pos) (by omega) htk_strict ?_ ?_ ?_ ?_ ?_
      · calc a₁ * (tprev + q * tk) + rem * tk = (a₁ * q + rem) * tk + a₁ * tprev := by ring
          _ = A₀ := by rw [hdiv, hsum]
      · have hdiv_int : (a₁ : ℤ) * (q : ℤ) + (rem : ℤ) = (a₀ : ℤ) := by exact_mod_cast hdiv
        push_cast; linear_combination hrel0 - (q : ℤ) * hrel1 - hdiv_int
      · simpa using hrel1
      · push_cast; linear_combination hdet
      · rcases hσ with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)]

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

/-- Common final step for Cornacchia's Euclidean remainder recovery: once $Z_k = 0$ so that
$r_k v = u t_k$ ($u > 0$, $v > 0$, $t_k > 0$) with $g = \gcd(u, v)$, $s_k v + \sigma t_k q = 0$,
and $s_{k-1} t_k + s_k t_{k-1} = 1$, writing $u = g u'$ and $v = g v'$ forces $r_k = c u'$,
$t_k = c v'$, and $c \mid g$. -/
theorem cornacchia_factor_dvd_gcd {u v rk tk tprev : ℕ} {sk sprev σ q : ℤ}
    (hu : 0 < u) (hv : 0 < v) (htk_pos : 0 < tk)
    (hdet : sprev * (tk : ℤ) + sk * (tprev : ℤ) = 1)
    (hZk0 : sk * v + σ * tk * q = 0)
    (hrk_v : rk * v = u * tk) :
    ∃ c : ℕ, 0 < c ∧ c ∣ u.gcd v ∧ rk = c * (u / u.gcd v) ∧ tk = c * (v / u.gcd v) := by
  set g : ℕ := u.gcd v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
  set u' : ℕ := u / g
  set v' : ℕ := v / g
  have hu_eq : u = g * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
  have hv_eq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
  have hcop' : u'.Coprime v' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu'_pos : 0 < u' := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hu_eq; omega)
  have hv'_pos : 0 < v' := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hv_eq; omega)
  have hrk_v' : rk * v' = u' * tk :=
    Nat.eq_of_mul_eq_mul_left hg_pos (by
      calc g * (rk * v') = rk * (g * v') := by ring
        _ = u * tk := by rw [← hv_eq, hrk_v]
        _ = g * (u' * tk) := by rw [hu_eq]; ring)
  obtain ⟨c, hc⟩ : u' ∣ rk := hcop'.dvd_of_dvd_mul_right ⟨tk, hrk_v'⟩
  have htk_cv' : tk = c * v' :=
    Nat.eq_of_mul_eq_mul_left hu'_pos (by
      calc u' * tk = rk * v' := hrk_v'.symm
        _ = u' * (c * v') := by rw [hc]; ring)
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at htk_cv'; omega)
  have hgsk : (g : ℤ) * sk + σ * c * q = 0 := by
    refine mul_left_cancel₀ (by positivity : (v' : ℤ) ≠ 0) ?_
    have hv_int : (v : ℤ) = g * v' := by exact_mod_cast hv_eq
    have htk_int : (tk : ℤ) = c * v' := by exact_mod_cast htk_cv'
    calc (v' : ℤ) * ((g : ℤ) * sk + σ * c * q) = sk * (g * v') + σ * (c * v') * q := by ring
      _ = sk * v + σ * tk * q := by rw [← hv_int, ← htk_int]
      _ = 0 := hZk0
  have hc_dvd_g : c ∣ g := by
    have htk_int : (tk : ℤ) = c * v' := by exact_mod_cast htk_cv'
    have hgsk_eq : (g : ℤ) * sk = -(σ * q) * c := by linear_combination hgsk
    have hdvd_int : (c : ℤ) ∣ g := by
      refine ⟨sprev * g * v' - σ * q * tprev, ?_⟩
      have hdet_g : sprev * ((g : ℤ) * tk) + ((g : ℤ) * sk) * tprev = g := by
        linear_combination (g : ℤ) * hdet
      calc (g : ℤ) = sprev * ((g : ℤ) * tk) + ((g : ℤ) * sk) * tprev := hdet_g.symm
        _ = sprev * ((g : ℤ) * (c * v')) + (-(σ * q) * c) * tprev := by rw [htk_int, hgsk_eq]
        _ = (c : ℤ) * (sprev * g * v' - σ * q * tprev) := by ring
    exact_mod_cast hdvd_int
  exact ⟨c, hc_pos, hc_dvd_g, by rw [hc, mul_comm], htk_cv'⟩

/-- Divisibility of $r_k^2 + d t_k^2$ by $N$ along a Cornacchia continuant relation
$s_k A_0 + \sigma t_k r_0 = r_k$ ($\sigma^2 = 1$) whenever $N \mid A_0^2$, $N \mid 2 A_0$, and
$N \mid r_0^2 + d$. -/
theorem rk_sq_add_mul_tk_sq_dvd {A₀ N d r₀ rk tk : ℕ} {sk σ : ℤ}
    (hσ : σ ^ 2 = 1) (hrel : sk * (A₀ : ℤ) + σ * (tk : ℤ) * (r₀ : ℤ) = (rk : ℤ))
    (hN1 : N ∣ A₀ ^ 2) (hN2 : N ∣ 2 * A₀) (hdvd : N ∣ r₀ ^ 2 + d) :
    N ∣ rk ^ 2 + d * tk ^ 2 := by
  obtain ⟨K, hK⟩ := hdvd
  obtain ⟨q₁, hq₁⟩ := hN1
  obtain ⟨q₂, hq₂⟩ := hN2
  have hK_int : (r₀ : ℤ) ^ 2 + d = N * K := by exact_mod_cast hK
  have hq₁_int : (A₀ : ℤ) ^ 2 = N * q₁ := by exact_mod_cast hq₁
  have hq₂_int : 2 * (A₀ : ℤ) = N * q₂ := by exact_mod_cast hq₂
  have hdvd_int : (N : ℤ) ∣ ((rk : ℤ) ^ 2 + d * (tk : ℤ) ^ 2) :=
    ⟨sk ^ 2 * q₁ + sk * σ * tk * r₀ * q₂ + (tk : ℤ) ^ 2 * K, by
      linear_combination -(sk * A₀ + σ * tk * r₀ + rk) * hrel +
        sk ^ 2 * hq₁_int + sk * σ * tk * r₀ * hq₂_int +
        (tk : ℤ) ^ 2 * (r₀ : ℤ) ^ 2 * hσ + (tk : ℤ) ^ 2 * hK_int⟩
  exact_mod_cast hdvd_int

/-- Diophantus–Brahmagupta factorization step for Cornacchia's algorithm: from
$x^2 + d y^2 = c M$, $r_k^2 + d t_k^2 = c M L$, $\varepsilon_k^2 = 1$, and
$r_k y - \varepsilon_k x t_k = M Z_k$ ($M \ne 0$), produces $U \in \mathbb{Z}$ with
$r_k \varepsilon_k x + d t_k y = M U$ and $c^2 L = U^2 + d Z_k^2$. -/
theorem diophantus_brahmagupta_step {c d M x y rk tk L εk Zk : ℤ}
    (hM : M ≠ 0) (hεk : εk ^ 2 = 1) (hZk : rk * y - εk * x * tk = M * Zk)
    (hxy : x ^ 2 + d * y ^ 2 = c * M) (hL : rk ^ 2 + d * tk ^ 2 = c * M * L) :
    ∃ U : ℤ, rk * εk * x + d * tk * y = M * U ∧ c ^ 2 * L = U ^ 2 + d * Zk ^ 2 := by
  have hDB : (rk * εk * x + d * tk * y) ^ 2 + d * M ^ 2 * Zk ^ 2 = M ^ 2 * (c ^ 2 * L) := by
    calc (rk * εk * x + d * tk * y) ^ 2 + d * M ^ 2 * Zk ^ 2
        = (rk * εk * x + d * tk * y) ^ 2 + d * (M * Zk) ^ 2 := by ring
      _ = (rk ^ 2 + d * tk ^ 2) * (εk ^ 2 * x ^ 2 + d * y ^ 2) := by rw [← hZk]; ring
      _ = M ^ 2 * (c ^ 2 * L) := by rw [hL, hεk, one_mul, hxy]; ring
  obtain ⟨U, hU⟩ : M ∣ (rk * εk * x + d * tk * y) :=
    (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      ⟨c ^ 2 * L - d * Zk ^ 2, by linear_combination hDB⟩
  refine ⟨U, hU, mul_left_cancel₀ (pow_ne_zero 2 hM) ?_⟩
  linear_combination -hDB + (rk * εk * x + d * tk * y + M * U) * hU

private lemma not_Zk_ne_zero_classical {d m x y rprev rk tk tprev L : ℕ}
    {εk Zk Zprev U : ℤ} (hd : 1 ≤ d) (hy : 0 < y) (hm_pos : 0 < m)
    (hm : x ^ 2 + d * y ^ 2 = m) (hside : 2 ≤ d ∨ y < x)
    (hrprev_gt : m.sqrt < rprev) (hrk_sq : rk ^ 2 ≤ m)
    (htk_pos : 0 < tk) (htk_strict : tk = 1 ∨ tprev < tk)
    (hsum : rprev * tk + rk * tprev = m) (hεk_sq : εk ^ 2 = 1)
    (hZk_eq : (rk : ℤ) * y - εk * x * tk = (m : ℤ) * Zk)
    (hZprev_eq0 : (rprev : ℤ) * y + εk * x * tprev = (m : ℤ) * Zprev)
    (hU : (rk : ℤ) * εk * x + d * tk * y = (m : ℤ) * U)
    (hL_le : (L : ℤ) ≤ d) (hLUZ : (L : ℤ) = U ^ 2 + d * Zk ^ 2) : Zk = 0 := by
  by_contra hZk_ne
  have hm_int : (x : ℤ) ^ 2 + d * (y : ℤ) ^ 2 = m := by exact_mod_cast hm
  have hm_int_ne : (m : ℤ) ≠ 0 := by positivity
  have hZk_sq_pos : 1 ≤ Zk ^ 2 := by
    have := pow_ne_zero 2 hZk_ne; have := sq_nonneg Zk; omega
  have hU0_sq : U ^ 2 = 0 := by
    have := mul_le_mul_of_nonneg_left hZk_sq_pos (by positivity : (0 : ℤ) ≤ d)
    have := sq_nonneg U; omega
  have hU0 : U = 0 := sq_eq_zero_iff.mp hU0_sq
  have hZk_sq1 : Zk ^ 2 = 1 := by
    have h2 : (d : ℤ) * Zk ^ 2 ≤ (d : ℤ) * 1 := by rw [hU0_sq, zero_add] at hLUZ; omega
    have := le_of_mul_le_mul_left h2 (by positivity); omega
  obtain ⟨hrk_solve, htk_solve⟩ :=
    diophantus_solve (c := 1) hm_int_ne (by simpa using hm_int) hεk_sq hZk_eq (by rw [hU, hU0])
  simp only [one_mul, zero_mul, zero_add, zero_sub] at hrk_solve htk_solve
  have htk_eq_x : tk = x := by
    have hsq_eq : (tk : ℤ) ^ 2 = (x : ℤ) ^ 2 := by
      rw [htk_solve]; ring_nf; rw [hεk_sq, hZk_sq1]; ring
    exact Nat.mul_self_inj.mp (by simpa [sq] using Int.ofNat_inj.mp hsq_eq)
  have hZk_pos : 0 < Zk := by
    by_contra! hle0
    have : (rk : ℤ) ≤ 0 := by
      rw [hrk_solve, mul_right_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    have hrk0 : rk = 0 := by omega
    have hdyZ : ((d : ℤ) * y) * Zk = 0 := by rw [mul_right_comm, ← hrk_solve, hrk0]; rfl
    rcases _root_.mul_eq_zero.mp hdyZ with hdy | hZ0
    · have : (0 : ℤ) < (d : ℤ) * y := by positivity
      omega
    · exact hZk_ne hZ0
  have hZk1 : Zk = 1 := (sq_eq_one_iff.mp hZk_sq1).resolve_right (by omega)
  have hrk_eq_dy : rk = d * y := by
    have : (rk : ℤ) = (d * y : ℕ) := by push_cast; rw [hrk_solve, hZk1, mul_one]
    exact_mod_cast this
  have hεk_neg1 : εk = -1 := by
    have hx_pos : 0 < x := htk_eq_x ▸ htk_pos
    have h1 : (tk : ℤ) = -(εk * x) := by rw [htk_solve, hZk1, one_mul]
    rw [htk_eq_x] at h1
    exact (sq_eq_one_iff.mp hεk_sq).resolve_left (fun hε1 ↦ by rw [hε1, one_mul] at h1; omega)
  have hsum_int : (rprev : ℤ) * x + (d : ℤ) * y * tprev = m := by
    have hsum' : rprev * x + d * y * tprev = m := by simpa [htk_eq_x, hrk_eq_dy] using hsum
    exact_mod_cast hsum'
  have hZprev_solve : (x : ℤ) * Zprev = y - tprev := by
    refine mul_left_cancel₀ hm_int_ne ?_
    have hZp : (rprev : ℤ) * y - x * tprev = (m : ℤ) * Zprev := by
      rw [← hZprev_eq0, hεk_neg1]; ring
    linear_combination -(x : ℤ) * hZp + (y : ℤ) * hsum_int - (tprev : ℤ) * hm_int
  have hy_lt_x : y < x := by
    rcases hside with hd2 | hyx
    · have hdy_sq : d ^ 2 * y ^ 2 ≤ x ^ 2 + d * y ^ 2 := by
        calc d ^ 2 * y ^ 2 = rk ^ 2 := by rw [hrk_eq_dy]; ring
          _ ≤ x ^ 2 + d * y ^ 2 := hm ▸ hrk_sq
      have hd_strict : d + 2 ≤ d ^ 2 := by
        have := Nat.mul_le_mul_right d hd2; simpa [sq] using (by omega : d + 2 ≤ d * d)
      have h4 := (Nat.mul_le_mul_right _ hd_strict).trans hdy_sq
      have hy2_pos := pow_pos hy 2
      have hsplit : (d + 2) * y ^ 2 = 2 * y ^ 2 + d * y ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le x) (by omega)
    · exact hyx
  have htprev_lt_x : tprev < x := htk_eq_x ▸ htk_strict.resolve_left (by omega)
  have hZprev0 : Zprev = 0 :=
    int_mul_eq_zero_of_abs_lt (by omega : (0 : ℤ) < x) (by omega) (by omega)
  have hy_eq_tprev : y = tprev := by
    have : (x : ℤ) * 0 = y - tprev := hZprev0 ▸ hZprev_solve; omega
  have hrprev_eq_x : rprev = x := by
    have h1 : rprev * x + (d * y) * y = x * x + (d * y) * y := by
      calc rprev * x + (d * y) * y = m := by rw [← hsum, htk_eq_x, hrk_eq_dy, hy_eq_tprev]
        _ = x * x + (d * y) * y := by rw [← hm]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h1)
  have hx_le_sqrt : x ≤ m.sqrt := Nat.le_sqrt.mpr (by rw [← hm]; simp [sq])
  omega

/-- **Cornacchia's recovery theorem for $x^2 + d y^2 = m$**: if $d \ge 1$, $\gcd(x, y) = 1$,
$x^2 + d y^2 = m$, $y > 0$, and either $d \ge 2$ or $y < x$, then $\gcd(y, m) = 1$, and any
$r_0 < m$ with $r_0 y \equiv \pm x \pmod{m}$ satisfies $m \mid r_0^2 + d$,
$\mathrm{cornacchiaRem}(m, r_0, \lfloor\sqrt{m}\rfloor) = x$, and $m - x^2 = d y^2$. -/
theorem cornacchiaRem_eq_of_sq_add_mul_sq {d m x y r₀ : ℕ}
    (hd : 1 ≤ d) (hcop : x.Coprime y) (hm : x ^ 2 + d * y ^ 2 = m)
    (hy : 0 < y) (hside : 2 ≤ d ∨ y < x) (hr₀ : r₀ < m)
    (hcong : (r₀ : ℤ) * y ≡ x [ZMOD m] ∨ (r₀ : ℤ) * y ≡ -x [ZMOD m]) :
    y.Coprime m ∧ m ∣ r₀ ^ 2 + d ∧ cornacchiaRem m r₀ m.sqrt = x ∧ m - x ^ 2 = d * y ^ 2 := by
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero (by rintro rfl; cases y with | zero => omega | succ _ => simp at hm; omega)
  have hm_sub : m - x ^ 2 = d * y ^ 2 := by omega
  have hym : y.Coprime m := by
    rw [← hm, show d * y ^ 2 = (d * y) * y by ring, Nat.coprime_add_mul_right_right]
    exact hcop.symm.pow_right 2
  obtain ⟨σ₀, hσ₀, q, hq⟩ : ∃ σ₀ : ℤ, (σ₀ = 1 ∨ σ₀ = -1) ∧ ∃ q : ℤ,
      (r₀ : ℤ) * y = σ₀ * x + q * m := by
    rcases hcong with h1 | h1
    · obtain ⟨q, hq⟩ := h1.symm.dvd; exact ⟨1, Or.inl rfl, q, by linarith⟩
    · obtain ⟨q, hq⟩ := h1.symm.dvd; exact ⟨-1, Or.inr rfl, q, by linarith⟩
  have hσ₀_sq : σ₀ ^ 2 = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hm_int : (x : ℤ) ^ 2 + d * (y : ℤ) ^ 2 = m := by exact_mod_cast hm
  have hdvd : m ∣ r₀ ^ 2 + d := by
    have hmul : (y : ℤ) ^ 2 * ((r₀ : ℤ) ^ 2 + d) =
        m * (1 + 2 * σ₀ * x * q + m * q ^ 2) := by
      linear_combination ((r₀ : ℤ) * y + σ₀ * x + q * m) * hq + (x : ℤ) ^ 2 * hσ₀_sq + hm_int
    exact_mod_cast Int.dvd_of_dvd_mul_right_of_gcd_one ⟨_, hmul⟩
      (by exact_mod_cast hym.symm.pow_right 2)
  refine ⟨hym, hdvd, ?_, hm_sub⟩
  by_cases hsm : m ≤ m.sqrt
  · exfalso
    have hmsq : m ≤ 1 := by by_contra! hm2; exact not_lt.mpr hsm (Nat.sqrt_lt_self hm2)
    have hdy_ge : d ≤ d * y ^ 2 := Nat.le_mul_of_pos_right d (pow_pos hy 2)
    have hx_sq_ge : x ≤ x ^ 2 := Nat.le_self_pow (by decide) x
    omega
  · obtain ⟨rprev, rk, tk, tprev, sk, sprev, σ, hrk_eq, hrprev_gt, hrk_le, htk_pos, htk_strict,
      hsum, hrel1, hrel0, hdet, hσ⟩ := exists_cornacchia_continuant (not_le.mp hsm) hr₀
    rw [← hrk_eq]
    have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨εk, hεk_def, hεk_sq⟩ : ∃ εk : ℤ, εk = σ₀ * σ ∧ εk ^ 2 = 1 :=
      ⟨σ₀ * σ, rfl, by rcases hσ₀ with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num⟩
    obtain ⟨Zk, hZk_def, hZk_eq⟩ :
        ∃ Zk : ℤ, Zk = sk * y + σ * tk * q ∧ (rk : ℤ) * y - εk * x * tk = (m : ℤ) * Zk :=
      ⟨sk * y + σ * tk * q, rfl, by
        rw [hεk_def]; linear_combination -(y : ℤ) * hrel1 + σ * (tk : ℤ) * hq⟩
    obtain ⟨Zprev, hZprev_eq0⟩ : ∃ Zprev : ℤ, (rprev : ℤ) * y + εk * x * tprev = (m : ℤ) * Zprev :=
      ⟨sprev * y - σ * tprev * q, by
        rw [hεk_def]; linear_combination -(y : ℤ) * hrel0 - σ * (tprev : ℤ) * hq⟩
    obtain ⟨L, hL⟩ : m ∣ rk ^ 2 + d * tk ^ 2 :=
      rk_sq_add_mul_tk_sq_dvd hσ_sq hrel1 ⟨m, by ring⟩ ⟨2, by ring⟩ hdvd
    have hrprev_sq : m < rprev ^ 2 :=
      lt_of_lt_of_le (by simpa [sq] using Nat.lt_succ_sqrt m) (Nat.pow_le_pow_left hrprev_gt 2)
    have hrk_sq : rk ^ 2 ≤ m := by
      simpa [sq] using (Nat.mul_le_mul hrk_le hrk_le).trans (Nat.sqrt_le m)
    have htk_sq : tk ^ 2 < m := by
      have h1 : rprev * tk ≤ m := hsum ▸ Nat.le_add_right _ _
      have h2 : m * tk ^ 2 < (rprev * tk) ^ 2 := by
        rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right hrprev_sq (pow_pos htk_pos 2)
      exact Nat.lt_of_mul_lt_mul_left
        (by simpa [sq] using lt_of_lt_of_le h2 (Nat.pow_le_pow_left h1 2))
    have hL_int : (rk : ℤ) ^ 2 + d * (tk : ℤ) ^ 2 = m * L := by exact_mod_cast hL
    have hL_le : (L : ℤ) ≤ d := by
      have h1 : m * L + d ≤ m + d * (tk ^ 2 + 1) := by
        calc m * L + d = rk ^ 2 + d * (tk ^ 2 + 1) := by rw [← hL]; ring
          _ ≤ m + d * (tk ^ 2 + 1) := Nat.add_le_add_right hrk_sq _
      have h2 : m + d * (tk ^ 2 + 1) ≤ m * (d + 1) := by
        calc m + d * (tk ^ 2 + 1) ≤ m + d * m :=
              Nat.add_le_add_left (Nat.mul_le_mul_left d htk_sq) m
          _ = m * (d + 1) := by ring
      exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (by omega : m * L < m * (d + 1)))
    obtain ⟨U, hU, hLUZ⟩ := diophantus_brahmagupta_step (c := 1)
      (by positivity : (m : ℤ) ≠ 0) hεk_sq hZk_eq
      (by simpa using hm_int) (by simpa using hL_int)
    rw [one_pow, one_mul] at hLUZ
    have hZk0 : Zk = 0 :=
      not_Zk_ne_zero_classical hd hy hm_pos hm hside hrprev_gt hrk_sq htk_pos htk_strict
        hsum hεk_sq hZk_eq hZprev_eq0 hU hL_le hLUZ
    have hrk_y_nat : rk * y = x * tk :=
      cornacchia_nat_mul_eq_of_int htk_pos hεk_sq
        (by rw [hZk0, mul_zero, sub_eq_zero] at hZk_eq; exact hZk_eq)
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · exact (Nat.mul_eq_zero.mp (by simpa using hrk_y_nat)).resolve_right hy.ne'
    · obtain ⟨c, -, hc_dvd, hrk_c, -⟩ :=
        cornacchia_factor_dvd_gcd hx_pos hy htk_pos hdet (hZk_def ▸ hZk0) hrk_y_nat
      have hg1 : x.gcd y = 1 := hcop
      have hc1 : c = 1 := Nat.dvd_one.mp (hg1 ▸ hc_dvd)
      rw [hrk_c, hg1, hc1, one_mul, Nat.div_one]

/-- **Cornacchia's criterion for $x^2 + d y^2 = m$**: for all $d \ge 1$ and $m \ge 1$, there exist
coprime natural numbers $x, y$ with $x^2 + d y^2 = m$ if and only if there exists
$r_0 \in \{0, \dots, m - 1\}$ with $m \mid r_0^2 + d$ whose stopped Euclidean remainder
$x = \mathrm{cornacchiaRem}(m, r_0, \lfloor\sqrt{m}\rfloor)$ admits $y \in \mathbb{N}$ with
$\gcd(x, y) = 1$ and $x^2 + d y^2 = m$. -/
theorem exists_coprime_sq_add_mul_sq_eq_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (∃ x y : ℕ, x.Coprime y ∧ x ^ 2 + d * y ^ 2 = m) ↔
      ∃ r₀ ∈ Finset.range m, m ∣ r₀ ^ 2 + d ∧
        ∃ y : ℕ, (cornacchiaRem m r₀ m.sqrt).Coprime y ∧
          (cornacchiaRem m r₀ m.sqrt) ^ 2 + d * y ^ 2 = m := by
  constructor
  · rintro ⟨x, y, hcop, heq⟩
    by_cases hy0 : y = 0
    · subst hy0; obtain rfl : x = 1 := by simpa using hcop
      obtain rfl : m = 1 := by simpa using heq.symm
      exact ⟨0, Finset.mem_range.mpr zero_lt_one, one_dvd _, 0, by simp⟩
    · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
      suffices ∀ x' y' : ℕ, x'.Coprime y' → x' ^ 2 + d * y' ^ 2 = m → 0 < y' →
          (2 ≤ d ∨ y' < x') →
          ∃ r₀ ∈ Finset.range m, m ∣ r₀ ^ 2 + d ∧
            ∃ y : ℕ, (cornacchiaRem m r₀ m.sqrt).Coprime y ∧
              (cornacchiaRem m r₀ m.sqrt) ^ 2 + d * y ^ 2 = m by
        by_cases hd2 : 2 ≤ d
        · exact this x y hcop heq hy_pos (Or.inl hd2)
        · have hd1 : d = 1 := by omega
          rcases lt_trichotomy y x with hyx | rfl | hxy
          · exact this x y hcop heq hy_pos (Or.inr hyx)
          · obtain rfl : y = 1 := by simpa using hcop
            subst hd1; obtain rfl : m = 2 := by simpa using heq.symm
            refine ⟨1, Finset.mem_range.mpr (by decide), ⟨1, by ring⟩, 1, ?_⟩
            have hsqrt2 : (2 : ℕ).sqrt = 1 :=
              le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide)))
                (Nat.le_sqrt.mpr (by decide))
            rw [hsqrt2, cornacchiaRem_of_lt_of_pos (by decide) zero_lt_one,
              cornacchiaRem_of_le (by decide)]; norm_num
          · by_cases hx0 : x = 0
            · subst hx0; subst hd1; obtain rfl : y = 1 := by simpa using hcop
              obtain rfl : m = 1 := by simpa using heq.symm
              exact ⟨0, Finset.mem_range.mpr zero_lt_one, ⟨1, by ring⟩, 0, by simp⟩
            · exact this y x hcop.symm (by subst hd1; linarith) (Nat.pos_of_ne_zero hx0)
                (Or.inr hxy)
      intro x' y' hcop' heq' hy'_pos hside'
      have hym' : y'.Coprime m := by
        rw [← heq', show d * y' ^ 2 = (d * y') * y' by ring, Nat.coprime_add_mul_right_right]
        exact hcop'.symm.pow_right 2
      obtain ⟨u, v, huv⟩ : IsCoprime (y' : ℤ) (m : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr hym'
      obtain ⟨k, r₀, hr₀_lt, hdiv⟩ := exists_nat_emod (u * x') hm
      have hcong : (r₀ : ℤ) * y' ≡ x' [ZMOD m] :=
        Int.modEq_iff_dvd.mpr ⟨v * x' + k * y', by
          linear_combination -(x' : ℤ) * huv - (y' : ℤ) * hdiv⟩
      obtain ⟨-, hdvd, hrem_eq, -⟩ :=
        cornacchiaRem_eq_of_sq_add_mul_sq hd hcop' heq' hy'_pos hside' hr₀_lt (Or.inl hcong)
      exact ⟨r₀, Finset.mem_range.mpr hr₀_lt, hdvd, y', hrem_eq ▸ ⟨hcop', heq'⟩⟩
  · rintro ⟨r₀, -, -, y, hcop, heq⟩
    exact ⟨cornacchiaRem m r₀ m.sqrt, y, hcop, heq⟩

end Cornacchia

end Nat
