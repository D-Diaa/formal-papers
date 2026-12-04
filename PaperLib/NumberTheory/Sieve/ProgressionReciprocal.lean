module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal Sums of Primes in Arithmetic Progressions

Finite sets `Nat.primesMod` of primes $p \le \lfloor z \rfloor_+$ in a residue class $a \pmod n$,
lower-cut sharpness witnesses showing why $n < p$ is essential for general $a \not\equiv 1$,
general-residue and upper-tail Brun--Titchmarsh reciprocal bounds, the two-parameter unconditional
Siegel--Walfisz theorem for `Chebyshev.thetaIntMod`, unconditional prime-reciprocal asymptotics in
coprime progressions on $(y, x]$ and $(d, x]$ via discrete Abel summation from $\vartheta(t; d, a)$,
and the geometric prime-power reciprocal asymptotic for $\sum_{p \le x} \nu_q(p - 1) / p$.

## Main declarations

- `Nat.primesMod`, `Nat.primesMod_def`, `Nat.mem_primesMod_iff_le_floor`, `Nat.mem_primesMod_iff`,
  `Nat.primesMod_congr`, `Nat.primesMod_mono`, `Nat.primesMod_one_left`, `Nat.primesMod_one_right`,
  `Nat.card_primesMod_eq_primeCountingMod`, `Nat.primesMod_eq_empty_of_lt_two`,
  `Nat.primesCongrOne_filter_gt`, `Nat.exists_mem_primesMod`, `Nat.exists_not_mem_primesMod`.
- `Nat.half_le_sum_inv_primesMod_two`, `Nat.exists_coprime_sum_inv_primesMod_gt`.
- `Nat.sum_inv_primesMod_filter_gt_le_two_mul`, `Nat.sum_inv_primesMod_dyadic_le`,
  `Nat.sum_inv_primesMod_gt_le`, `Nat.sum_inv_primesMod_filter_gt_le_div`,
  `Nat.sum_inv_primesMod_filter_gt_le`, `Nat.sum_inv_primesCongrOne_filter_gt_le_div`,
  `Nat.sum_inv_primesCongrOne_filter_gt_le`.
- `Chebyshev.exists_siegel_walfisz_thetaIntMod`.
- `Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le`,
  `Nat.exists_abs_sum_inv_primesCongrOne_filter_gt_sub_le`,
  `Nat.exists_abs_sum_inv_primesMod_gt_sub_le`, `Nat.exists_abs_sum_inv_primesCongrOne_sub_le`.
- `Nat.sum_primesLE_factorization_sub_one_div_eq`,
  `Nat.exists_abs_sum_prime_pow_primesCongrOne_sub_le`,
  `Nat.exists_abs_sum_primesLE_factorization_sub_one_div_sub_le`.
-/

public section

open Finset

/-! ### Elementary logarithm difference bounds -/

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hx)

private lemma exp_one_le_log_of_exp_exp {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    Real.exp 1 ≤ Real.log x := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx

private lemma one_le_log_log_of_exp_exp {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    1 ≤ Real.log (Real.log x) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (exp_one_le_log_of_exp_exp hx)

private lemma log_sub_log_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
  have h2 := Real.log_le_sub_one_of_pos (_root_.div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at h1; rw [Real.log_div hb.ne' ha.ne'] at h2
  exact ⟨by linarith [show a / b - 1 = -((b - a) / b) by field_simp [hb.ne']; ring],
    by linarith [show b / a - 1 = (b - a) / a by field_simp [ha.ne']]⟩

private lemma sum_inv_Icc_le_one_add_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Icc a b, (k : ℝ)⁻¹) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  induction b, hab using Nat.le_induction with
  | base => simp [div_self ha_pos.ne', one_div]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hst := (log_sub_log_bounds hm_pos
      (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))).1
    rw [Real.log_div hm_pos.ne' ha_pos.ne'] at ih; rw [Real.log_div hm1_pos.ne' ha_pos.ne']
    linarith [show (((m + 1 : ℕ) : ℝ) - m) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ by
      push_cast; field_simp [hm1_pos.ne']; ring]

/-! ### Progression prime finsets and lower-cut sharpness -/

/-- Finite set of primes $p \le \lfloor z \rfloor_+$ satisfying $p \equiv a \pmod n$. -/
noncomputable def Nat.primesMod (n : ℕ) (a : ℤ) (z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ (p : ℤ) ≡ a [ZMOD (n : ℤ)])

/-- Definitional equation for `Nat.primesMod`. -/
theorem Nat.primesMod_def (n : ℕ) (a : ℤ) (z : ℝ) : Nat.primesMod n a z =
    (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ (p : ℤ) ≡ a [ZMOD (n : ℤ)]) := by rfl

/-- Floor-level membership characterization of `Nat.primesMod`. -/
theorem Nat.mem_primesMod_iff_le_floor {n : ℕ} {a : ℤ} {z : ℝ} {p : ℕ} :
    p ∈ Nat.primesMod n a z ↔ p.Prime ∧ p ≤ ⌊z⌋₊ ∧ (p : ℤ) ≡ a [ZMOD (n : ℤ)] := by
  rw [Nat.primesMod_def, mem_filter, Nat.mem_primesLE]; tauto

/-- Real-threshold membership characterization of `Nat.primesMod`. -/
@[simp, grind =]
theorem Nat.mem_primesMod_iff {n : ℕ} {a : ℤ} {z : ℝ} {p : ℕ} :
    p ∈ Nat.primesMod n a z ↔ p.Prime ∧ (p : ℝ) ≤ z ∧ (p : ℤ) ≡ a [ZMOD (n : ℤ)] := by
  rw [Nat.mem_primesMod_iff_le_floor]
  refine and_congr_right fun hp ↦ and_congr_left fun _ ↦ ?_
  by_cases hz : 0 ≤ z
  · exact Nat.le_floor_iff hz
  · rw [Nat.floor_of_nonpos (not_le.mp hz).le]
    exact ⟨fun h0 ↦ absurd h0 (by have := hp.two_le; omega),
      fun h ↦ by linarith [show (0 : ℝ) < p by exact_mod_cast hp.pos]⟩

/-- Residue congruence invariance of `Nat.primesMod`. -/
theorem Nat.primesMod_congr (n : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD (n : ℤ)]) (z : ℝ) :
    Nat.primesMod n a z = Nat.primesMod n b z := by
  ext p; simp only [Nat.mem_primesMod_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨(·.trans hab), (·.trans hab.symm)⟩

/-- Monotonicity of `Nat.primesMod` in the real cutoff $z$. -/
theorem Nat.primesMod_mono {n : ℕ} {a : ℤ} {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    Nat.primesMod n a z₁ ⊆ Nat.primesMod n a z₂ := fun _ hp ↦ by
  rcases Nat.mem_primesMod_iff.mp hp with ⟨h1, h2, h3⟩
  exact Nat.mem_primesMod_iff.mpr ⟨h1, h2.trans hz, h3⟩

/-- At modulus $n = 1$, `Nat.primesMod 1 a z` equals `Nat.primesLE ⌊z⌋₊`. -/
theorem Nat.primesMod_one_left (a : ℤ) (z : ℝ) : Nat.primesMod 1 a z = Nat.primesLE ⌊z⌋₊ := by
  ext p; rw [Nat.mem_primesMod_iff_le_floor, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hle, _⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨hp, hle, Int.modEq_one⟩⟩

/-- At residue $a = 1$, `Nat.primesMod n 1 z` equals `Nat.primesCongrOne n z`. -/
@[simp, grind =]
theorem Nat.primesMod_one_right (n : ℕ) (z : ℝ) : Nat.primesMod n 1 z = Nat.primesCongrOne n z := by
  ext p; rw [Nat.mem_primesMod_iff, Nat.mem_primesCongrOne_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    simpa using (Int.natCast_modEq_iff (a := p) (b := 1) (n := n))

/-- Cardinality bridge between `Nat.primesMod` and `Nat.primeCountingMod`. -/
theorem Nat.card_primesMod_eq_primeCountingMod (n : ℕ) (a : ℤ) (z : ℝ) :
    (Nat.primesMod n a z).card = Nat.primeCountingMod z n a := by
  rw [Nat.primeCountingMod_def]; congr 1; ext p
  rw [Nat.mem_primesMod_iff_le_floor, mem_filter, mem_Icc]
  exact ⟨fun ⟨hp, hle, hm⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp, hm⟩, fun ⟨⟨_, hle⟩, hp, hm⟩ ↦ ⟨hp, hle, hm⟩⟩

/-- When $z < 2$, `Nat.primesMod n a z` is empty. -/
theorem Nat.primesMod_eq_empty_of_lt_two {n : ℕ} {a : ℤ} {z : ℝ} (hz : z < 2) :
    Nat.primesMod n a z = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro p hp
  linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Nat.mem_primesMod_iff.mp hp).1.two_le,
    (Nat.mem_primesMod_iff.mp hp).2.1]

/-- Every element of `Nat.primesCongrOne n z` automatically satisfies $n < p$. -/
theorem Nat.primesCongrOne_filter_gt (n : ℕ) (z : ℝ) :
    (Nat.primesCongrOne n z).filter (fun p ↦ n < p) = Nat.primesCongrOne n z :=
  filter_true_of_mem fun _ hp ↦ (Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mp hp).1.lt

/-- Concrete positive witness: $5 \in \mathrm{primesMod}\, 3\, 2\, 5$. -/
theorem Nat.mem_primesMod_three_two_five : 5 ∈ Nat.primesMod 3 2 5 := by
  rw [Nat.mem_primesMod_iff]; exact ⟨by decide, by norm_num, by decide⟩

/-- Concrete negative witness: $7 \notin \mathrm{primesMod}\, 3\, 2\, 7$. -/
theorem Nat.not_mem_primesMod_three_two_seven : 7 ∉ Nat.primesMod 3 2 7 := by
  rw [Nat.mem_primesMod_iff]; rintro ⟨_, _, hmod⟩; revert hmod; decide

/-- Non-vacuity witness for `Nat.primesMod`. -/
theorem Nat.exists_mem_primesMod : ∃ (n : ℕ) (a : ℤ) (z : ℝ) (p : ℕ), p ∈ Nat.primesMod n a z :=
  ⟨3, 2, 5, 5, Nat.mem_primesMod_three_two_five⟩

/-- Non-tautology witness for `Nat.primesMod`. -/
theorem Nat.exists_not_mem_primesMod :
    ∃ (n : ℕ) (a : ℤ) (z : ℝ) (p : ℕ), p.Prime ∧ (p : ℝ) ≤ z ∧ p ∉ Nat.primesMod n a z :=
  ⟨3, 2, 7, 7, by decide, by norm_num, Nat.not_mem_primesMod_three_two_seven⟩

/-- Without the lower cut $n < p$, $p = 2 \le n$ already contributes $1/2$ for $z \ge 2$. -/
theorem Nat.half_le_sum_inv_primesMod_two (n : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    (1 / 2 : ℝ) ≤ ∑ p ∈ Nat.primesMod n 2 z, (1 / (p : ℝ)) := by
  simpa using single_le_sum (f := fun p : ℕ ↦ 1 / (p : ℝ)) (fun _ _ ↦ by positivity)
    (Nat.mem_primesMod_iff.mpr ⟨Nat.prime_two, by exact_mod_cast hz, Int.ModEq.refl 2⟩)

/-- Sharpness witness for $n < p$: for every $C \in \mathbb{R}$ and $z \ge 2$, some odd prime $n$
gives $C (\log\log z) / \varphi(n) < \sum_{p \in \mathrm{primesMod}\, n\, 2\, z} 1/p$. -/
theorem Nat.exists_coprime_sum_inv_primesMod_gt (C : ℝ) {z : ℝ} (hz : 2 ≤ z) :
    ∃ n : ℕ, 1 ≤ n ∧ IsCoprime (2 : ℤ) (n : ℤ) ∧
      C * (Real.log (Real.log z) / (n.totient : ℝ)) <
        ∑ p ∈ Nat.primesMod n 2 z, (1 / (p : ℝ)) := by
  obtain ⟨q, hqM, hqp⟩ :=
    Nat.exists_infinite_primes (max 3 (⌊2 * (|C| * |Real.log (Real.log z)|)⌋₊ + 2))
  have hq3 : 3 ≤ q := (le_max_left _ _).trans hqM
  have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
    exact_mod_cast ((Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)).isCoprime
  have htot : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
  have h1 : (⌊2 * (|C| * |Real.log (Real.log z)|)⌋₊ : ℝ) + 2 ≤ q := by
    exact_mod_cast (le_max_right _ _).trans hqM
  have htp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  refine ⟨q, by omega, hcop, lt_of_lt_of_le ?_ (Nat.half_le_sum_inv_primesMod_two q hz)⟩
  calc _ ≤ |C * (Real.log (Real.log z) / (q.totient : ℝ))| := le_abs_self _
    _ = |C| * |Real.log (Real.log z)| / (q.totient : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos htp, mul_div_assoc]
    _ < 1 / 2 := by
        rw [div_lt_iff₀ htp, htot]
        linarith [Nat.lt_floor_add_one (2 * (|C| * |Real.log (Real.log z)|))]

/-! ### General-residue and short-interval Brun--Titchmarsh reciprocal bounds -/

/-- Initial-block bound: $\sum_{n < p \le 2n,\, p \equiv a \pmod n} 1/p \le 1/\varphi(n)$. -/
theorem Nat.sum_inv_primesMod_filter_gt_le_two_mul {n : ℕ} (hn : 1 ≤ n) (a : ℤ) (z : ℝ) :
    (∑ p ∈ (Nat.primesMod n a z).filter (fun p ↦ n < p ∧ p ≤ 2 * n), (1 / (p : ℝ))) ≤
      1 / (n.totient : ℝ) := by
  let S := (Nat.primesMod n a z).filter (fun p ↦ n < p ∧ p ≤ 2 * n)
  have hcard : S.card ≤ 1 := card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
    rcases mem_filter.mp hp₁ with ⟨h1, _, _⟩; rcases mem_filter.mp hp₂ with ⟨h2, _, _⟩
    obtain ⟨c, hc⟩ := Int.ModEq.dvd
      ((Nat.mem_primesMod_iff.mp h2).2.2.trans (Nat.mem_primesMod_iff.mp h1).2.2.symm)
    have hc0 : c = 0 := by
      by_contra hne
      have : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
      have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
      have : |(p₁ : ℤ) - p₂| < n := by rw [abs_lt]; omega
      linarith [show (n : ℤ) ≤ |(p₁ : ℤ) - p₂| by rw [hc, abs_mul, abs_of_pos hnZ]; nlinarith]
    subst hc0; omega
  have htp : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  refine (sum_le_sum (g := fun _ ↦ 1 / (n.totient : ℝ)) fun p hp ↦ one_div_le_one_div_of_le htp
    (by exact_mod_cast (Nat.totient_le n).trans (mem_filter.mp hp).2.1.le)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (S.card : ℝ) ≤ 1)
    (by positivity : (0 : ℝ) ≤ 1 / (n.totient : ℝ))

/-- Dyadic-block bound: $\sum_{2^k n < p \le 2^{k+1} n,\, p \equiv a \pmod n} 1/p \le
\frac{36}{\varphi(n) k}$ for $n, k \ge 1$. -/
theorem Nat.sum_inv_primesMod_dyadic_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (a : ℤ) :
    (∑ p ∈ (Nat.primesMod n a ((2 ^ (k + 1) * n : ℕ) : ℝ)).filter (fun p ↦ 2 ^ k * n < p),
      (1 / (p : ℝ))) ≤ 36 / ((n.totient : ℝ) * (k : ℝ)) := by
  let zk : ℝ := ((2 ^ (k + 1) * n : ℕ) : ℝ)
  let Bk := (Nat.primesMod n a zk).filter (fun p ↦ 2 ^ k * n < p)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have htp : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hsc : (∑ p ∈ Bk, (1 / (p : ℝ))) ≤ (Bk.card : ℝ) * (1 / ((2 ^ k * n : ℕ) : ℝ)) :=
    (sum_le_sum (g := fun _ ↦ 1 / ((2 ^ k * n : ℕ) : ℝ)) fun p hp ↦ one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast (mem_filter.mp hp).2.le)).trans (by simp)
  have hcl : (Bk.card : ℝ) ≤ (Nat.primeCountingMod zk n a : ℝ) := by
    rw [← Nat.card_primesMod_eq_primeCountingMod]; exact_mod_cast card_le_card (filter_subset _ _)
  have hlt : (n : ℝ) < zk := by
    have := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ k + 1))
    dsimp [zk]; exact_mod_cast (by nlinarith : n < 2 ^ (k + 1) * n)
  have hbt := Nat.primeCountingMod_le_nine_mul_div hn a hlt
  rw [show zk / (n : ℝ) = (2 : ℝ) ^ (k + 1) by
    dsimp [zk]; push_cast; exact mul_div_cancel_right₀ _ hnp.ne', Real.log_pow] at hbt
  have hlg : (k : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    nlinarith [Real.half_le_log_two, show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith]
  have hbt' : (Bk.card : ℝ) ≤ 9 * (zk / ((n.totient : ℝ) * ((k : ℝ) / 2))) :=
    hcl.trans (hbt.trans (by gcongr))
  refine hsc.trans ((mul_le_mul_of_nonneg_right hbt' (by positivity)).trans ?_)
  dsimp [zk]; push_cast; rw [pow_succ]; field_simp [hnp.ne', hkp.ne', htp.ne']; norm_num

private lemma sum_inv_primesMod_gt_dyadic_le {d : ℕ} (hd : 1 ≤ d) (a : ℤ) {u z : ℝ}
    (hu : 2 * (d : ℝ) ≤ u) (huz : u ≤ z) :
    (∑ p ∈ (Nat.primesMod d a z).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ))) ≤
      (36 / (d.totient : ℝ)) * ∑ k ∈ Icc ⌊Real.log (u / (d : ℝ)) / Real.log 2⌋₊
        ⌊Real.log (z / (d : ℝ)) / Real.log 2⌋₊, (k : ℝ)⁻¹ := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) Real.half_le_log_two
  have hlu_ge := Real.log_le_log zero_lt_two ((le_div_iff₀ hdp).mpr hu)
  have hlu_pos : 0 < Real.log (u / (d : ℝ)) := lt_of_lt_of_le hlog2 hlu_ge
  have hlz_pos : 0 < Real.log (z / (d : ℝ)) := lt_of_lt_of_le hlu_pos (Real.log_le_log
    (_root_.div_pos (by linarith) hdp) (div_le_div_of_nonneg_right huz hdp.le))
  let k₀ := ⌊Real.log (u / (d : ℝ)) / Real.log 2⌋₊; let K := ⌊Real.log (z / (d : ℝ)) / Real.log 2⌋₊
  let blk (k : ℕ) := (Nat.primesMod d a ((2 ^ (k + 1) * d : ℕ) : ℝ)).filter (fun p ↦ 2 ^ k * d < p)
  have hk₀1 : 1 ≤ k₀ := Nat.le_floor <| by rwa [Nat.cast_one, le_div_iff₀ hlog2, one_mul]
  have hdisj : ((Icc k₀ K : Finset ℕ) : Set ℕ).PairwiseDisjoint blk := by
    intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [disjoint_left]; intro p h₁ h₂
    have h1 : p ≤ 2 ^ (k₁ + 1) * d := by
      exact_mod_cast (Nat.mem_primesMod_iff.mp (mem_filter.mp h₁).1).2.1
    have h2 : p ≤ 2 ^ (k₂ + 1) * d := by
      exact_mod_cast (Nat.mem_primesMod_iff.mp (mem_filter.mp h₂).1).2.1
    have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2
    have hstep : ∀ {a b : ℕ}, a < b → 2 ^ (a + 1) * d ≤ 2 ^ b * d := fun h ↦ by
      simpa [Nat.succ_eq_add_one] using Nat.mul_le_mul_right d
        (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt h))
    rcases lt_or_gt_of_ne hne with h | h <;> have := hstep h <;> omega
  have hcov : (Nat.primesMod d a z).filter (fun p : ℕ ↦ u < (p : ℝ)) ⊆ (Icc k₀ K).biUnion blk := by
    intro p hp; rcases mem_filter.mp hp with ⟨hpP, hpu⟩
    rcases Nat.mem_primesMod_iff.mp hpP with ⟨hpr, hpz, hmod⟩
    have hp2d : 2 * d < p := by exact_mod_cast lt_of_le_of_lt hu hpu
    set q : ℕ := (p - 1) / d; set k : ℕ := Nat.log 2 q
    have hq2 : 2 ≤ q := by rw [← Nat.mul_div_cancel 2 hd]; exact Nat.div_le_div_right (by omega)
    have hlo : 2 ^ k * d < p := by
      have h1 : 2 ^ k * d ≤ q * d := Nat.mul_le_mul_right d (Nat.pow_log_le_self 2 (by omega))
      have h2 : q * d ≤ p - 1 := Nat.div_mul_le_self (p - 1) d
      omega
    have hhi : p ≤ 2 ^ (k + 1) * d := by
      have hdiv : d * q + (p - 1) % d = p - 1 := Nat.div_add_mod (p - 1) d
      have hmod_lt : (p - 1) % d < d := Nat.mod_lt (p - 1) hd
      have h1 : q + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
      have := lt_of_lt_of_le (by nlinarith : p - 1 < (q + 1) * d) (Nat.mul_le_mul_right d h1)
      omega
    have hk_le : k ≤ K := (Nat.le_floor_iff (div_nonneg hlz_pos.le hlog2.le)).mpr <| by
      rw [le_div_iff₀ hlog2, ← Real.log_pow]
      have hloR : (2 : ℝ) ^ k * d < p := by
        simpa [Nat.cast_mul, Nat.cast_pow] using (by exact_mod_cast hlo : ((2 ^ k * d : ℕ) : ℝ) < p)
      exact (Real.log_lt_log (by positivity) ((lt_div_iff₀ hdp).mpr (hloR.trans_le hpz))).le
    have hk₀_le : k₀ ≤ k := Nat.lt_succ_iff.mp <| by
      have hdiv_lt : u / (d : ℝ) < (2 : ℝ) ^ (k + 1) := (div_lt_iff₀ hdp).mpr <| by
        simpa [Nat.cast_mul, Nat.cast_pow] using
          lt_of_lt_of_le hpu (by exact_mod_cast hhi : (p : ℝ) ≤ ((2 ^ (k + 1) * d : ℕ) : ℝ))
      have hlt : Real.log (u / (d : ℝ)) / Real.log 2 < ((k + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hlog2]
        simpa [Real.log_pow] using Real.log_lt_log (_root_.div_pos (by linarith) hdp) hdiv_lt
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le (div_nonneg hlu_pos.le hlog2.le)) hlt
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk₀_le, hk_le⟩,
      mem_filter.mpr ⟨Nat.mem_primesMod_iff.mpr ⟨hpr, by exact_mod_cast hhi, hmod⟩, hlo⟩⟩
  refine ((sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans_eq
    (sum_biUnion hdisj)).trans ((sum_le_sum fun k hk ↦
      Nat.sum_inv_primesMod_dyadic_le hd (hk₀1.trans (mem_Icc.mp hk).1) a).trans_eq ?_)
  rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- General-residue Brun--Titchmarsh reciprocal upper bound ($z \ge e^e$):
$\sum_{p \in \mathrm{primesMod}\, n\, a\, z,\, n < p} 1/p \le 109 (\log\log z) / \varphi(n)$. -/
theorem Nat.sum_inv_primesMod_gt_le {n : ℕ} (hn : 1 ≤ n) (a : ℤ) {z : ℝ}
    (hz : Real.exp (Real.exp 1) ≤ z) :
    (∑ p ∈ (Nat.primesMod n a z).filter (fun p ↦ n < p), (1 / (p : ℝ))) ≤
      109 * (Real.log (Real.log z) / (n.totient : ℝ)) := by
  have hlogz_ge := exp_one_le_log_of_exp_exp hz; have hll := one_le_log_log_of_exp_exp hz
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have htp : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  let P := (Nat.primesMod n a z).filter (fun p ↦ n < p)
  rw [(sum_filter_add_sum_filter_not P (fun p ↦ p ≤ 2 * n) (fun p ↦ 1 / (p : ℝ))).symm]
  have hA : (∑ p ∈ P.filter (fun p ↦ p ≤ 2 * n), (1 / (p : ℝ))) ≤
      Real.log (Real.log z) / (n.totient : ℝ) := by
    rw [show P.filter (fun p ↦ p ≤ 2 * n) =
      (Nat.primesMod n a z).filter (fun p ↦ n < p ∧ p ≤ 2 * n) by ext p; simp [P, and_assoc]]
    exact (Nat.sum_inv_primesMod_filter_gt_le_two_mul hn a z).trans
      (div_le_div_of_nonneg_right hll htp.le)
  suffices hB : (∑ p ∈ P.filter (fun p ↦ ¬ p ≤ 2 * n), (1 / (p : ℝ))) ≤
      108 * (Real.log (Real.log z) / (n.totient : ℝ)) by linarith
  by_cases hz2n : z ≤ 2 * (n : ℝ)
  · rw [show P.filter (fun p ↦ ¬ p ≤ 2 * n) = ∅ by
      rw [eq_empty_iff_forall_notMem]; intro p hp
      have : (2 * n : ℝ) < p := by exact_mod_cast (not_le.mp (mem_filter.mp hp).2)
      linarith [(Nat.mem_primesMod_iff.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1], sum_empty]
    positivity
  · have hlog2 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) Real.half_le_log_two
    rw [show P.filter (fun p ↦ ¬ p ≤ 2 * n) =
        (Nat.primesMod n a z).filter (fun p : ℕ ↦ 2 * (n : ℝ) < (p : ℝ)) by
      ext p; simp only [P, mem_filter]
      refine ⟨fun ⟨⟨hp, _⟩, hgt⟩ ↦ ⟨hp, by exact_mod_cast not_le.mp hgt⟩, fun ⟨hp, hgt⟩ ↦ ?_⟩
      have : 2 * n < p := by exact_mod_cast hgt
      exact ⟨⟨hp, by omega⟩, by omega⟩]
    have hdyd := sum_inv_primesMod_gt_dyadic_le hn a le_rfl (not_le.mp hz2n).le
    rw [show 2 * (n : ℝ) / (n : ℝ) = 2 by field_simp [hnp.ne'], div_self hlog2.ne',
      Nat.floor_one] at hdyd
    let K := ⌊Real.log (z / (n : ℝ)) / Real.log 2⌋₊
    have hlogzn := Real.log_le_log zero_lt_two ((le_div_iff₀ hnp).mpr (not_le.mp hz2n).le)
    have hK1 : 1 ≤ K := Nat.le_floor <| by rwa [Nat.cast_one, le_div_iff₀ hlog2, one_mul]
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hlogz_ge
    have hK_le : (K : ℝ) ≤ 2 * Real.log z :=
      ((Nat.floor_le (div_nonneg (hlog2.le.trans hlogzn) hlog2.le)).trans
        (div_le_div_of_nonneg_right (Real.log_le_log
          (_root_.div_pos (lt_of_lt_of_le (Real.exp_pos _) hz) hnp)
          (_root_.div_le_self (lt_of_lt_of_le (Real.exp_pos _) hz).le
            (by exact_mod_cast hn))) hlog2.le)).trans
        ((div_le_div_of_nonneg_left hlogz_pos.le (by norm_num)
          Real.half_le_log_two).trans_eq (by ring))
    have hharm : (∑ k ∈ Icc 1 K, (k : ℝ)⁻¹) ≤ 3 * Real.log (Real.log z) := by
      have h1 := sum_inv_Icc_le_one_add_log_div le_rfl hK1; simp only [Nat.cast_one, div_one] at h1
      have hlogK := Real.log_le_log (by exact_mod_cast hK1) hK_le
      rw [Real.log_mul two_ne_zero hlogz_pos.ne'] at hlogK; linarith [Real.log_two_le_one]
    exact hdyd.trans ((mul_le_mul_of_nonneg_left hharm (by positivity)).trans_eq (by ring))

/-- Upper-tail Brun--Titchmarsh reciprocal bound on $(u, z]$ for $2 d \le u \le z$:
$\sum_{p \in \mathrm{primesMod}\, d\, a\, z,\, u < p} 1/p \le
\frac{36}{\varphi(d)} (2 + \log\log(z / d) - \log\log(u / d))$. -/
theorem Nat.sum_inv_primesMod_filter_gt_le_div {d : ℕ} (hd : 1 ≤ d) (a : ℤ) {u z : ℝ}
    (hu : 2 * (d : ℝ) ≤ u) (huz : u ≤ z) :
    (∑ p ∈ (Nat.primesMod d a z).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ))) ≤
      36 * (2 + Real.log (Real.log (z / (d : ℝ))) - Real.log (Real.log (u / (d : ℝ)))) /
        (d.totient : ℝ) := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) Real.half_le_log_two
  have hlu_ge := Real.log_le_log zero_lt_two ((le_div_iff₀ hdp).mpr hu)
  have hlu_pos : 0 < Real.log (u / (d : ℝ)) := lt_of_lt_of_le hlog2 hlu_ge
  have hlz_ge := Real.log_le_log (_root_.div_pos (by linarith) hdp)
    (div_le_div_of_nonneg_right huz hdp.le)
  have hlz_pos : 0 < Real.log (z / (d : ℝ)) := lt_of_lt_of_le hlu_pos hlz_ge
  let k₀ := ⌊Real.log (u / (d : ℝ)) / Real.log 2⌋₊; let K := ⌊Real.log (z / (d : ℝ)) / Real.log 2⌋₊
  have hk₀1 : 1 ≤ k₀ := Nat.le_floor <| by rwa [Nat.cast_one, le_div_iff₀ hlog2, one_mul]
  have hk₀_le_K : k₀ ≤ K := Nat.floor_mono (div_le_div_of_nonneg_right hlz_ge hlog2.le)
  have hk₀_pos : (0 : ℝ) < k₀ := by exact_mod_cast hk₀1
  have hinv_le : 1 / (k₀ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk₀1) hk₀_pos.le
  have hk₀_gt : Real.log (u / (d : ℝ)) / (2 * Real.log 2) < k₀ := by
    have h2 : (k₀ : ℝ) + 1 ≤ 2 * k₀ := by linarith [show (1 : ℝ) ≤ k₀ by exact_mod_cast hk₀1]
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hlog2).mp (lt_of_lt_of_le (Nat.lt_floor_add_one _) h2)]
  have hratio : (K : ℝ) / k₀ ≤ 2 * (Real.log (z / (d : ℝ)) / Real.log (u / (d : ℝ))) :=
    (div_le_div₀ (by positivity) (Nat.floor_le (div_nonneg hlz_pos.le hlog2.le))
      (by positivity) hk₀_gt.le).trans_eq (by field_simp [hlog2.ne', hlu_pos.ne'])
  have hlr := Real.log_le_log
    (_root_.div_pos (by exact_mod_cast hk₀1.trans hk₀_le_K) hk₀_pos) hratio
  rw [Real.log_mul two_ne_zero (_root_.div_pos hlz_pos hlu_pos).ne',
    Real.log_div hlz_pos.ne' hlu_pos.ne'] at hlr
  have hharm : (∑ k ∈ Icc k₀ K, (k : ℝ)⁻¹) ≤
      2 + Real.log (Real.log (z / (d : ℝ))) - Real.log (Real.log (u / (d : ℝ))) := by
    linarith [sum_inv_Icc_le_one_add_log_div hk₀1 hk₀_le_K, Real.log_two_le_one]
  exact (sum_inv_primesMod_gt_dyadic_le hd a hu huz).trans
    ((mul_le_mul_of_nonneg_left hharm (by positivity)).trans_eq (by ring))

/-- Upper-tail Brun--Titchmarsh reciprocal bound on $(u, z]$ when $2 \le u \le z$ and $d^2 \le u$:
$\sum_{p \in \mathrm{primesMod}\, d\, a\, z,\, u < p} 1/p \le
\frac{36}{\varphi(d)} (3 + \log\log z - \log\log u)$. -/
theorem Nat.sum_inv_primesMod_filter_gt_le {d : ℕ} (hd : 1 ≤ d) (a : ℤ) {u z : ℝ}
    (hu2 : 2 ≤ u) (hd2 : (d : ℝ) ^ 2 ≤ u) (huz : u ≤ z) :
    (∑ p ∈ (Nat.primesMod d a z).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ))) ≤
      36 * (3 + Real.log (Real.log z) - Real.log (Real.log u)) / (d.totient : ℝ) := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hu2d : 2 * (d : ℝ) ≤ u := by
    rcases eq_or_lt_of_le hd with rfl | h2
    · simpa using hu2
    · have : (2 : ℝ) ≤ d := by exact_mod_cast h2
      nlinarith
  have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hlu_d_ge : Real.log u / 2 ≤ Real.log (u / (d : ℝ)) := by
    rw [Real.log_div (by linarith) hdp.ne']
    have : 2 * Real.log (d : ℝ) ≤ Real.log u := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < (d : ℝ) ^ 2) hd2
    linarith
  have hll_z := Real.log_le_log (lt_of_lt_of_le (by linarith) (Real.log_le_log
    (_root_.div_pos (by linarith) hdp) (div_le_div_of_nonneg_right huz hdp.le)))
    (Real.log_le_log (_root_.div_pos (by linarith) hdp)
      (_root_.div_le_self (by linarith) (by exact_mod_cast hd)))
  have hll_u := Real.log_le_log (_root_.div_pos hlu_pos zero_lt_two) hlu_d_ge
  rw [Real.log_div hlu_pos.ne' two_ne_zero] at hll_u
  exact (Nat.sum_inv_primesMod_filter_gt_le_div hd a hu2d huz).trans
    (div_le_div_of_nonneg_right (by linarith [Real.log_two_le_one]) htp.le)

/-- Specialization of `Nat.sum_inv_primesMod_filter_gt_le_div` to `Nat.primesCongrOne`. -/
theorem Nat.sum_inv_primesCongrOne_filter_gt_le_div {d : ℕ} (hd : 1 ≤ d) {u z : ℝ}
    (hu : 2 * (d : ℝ) ≤ u) (huz : u ≤ z) :
    (∑ p ∈ (Nat.primesCongrOne d z).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ))) ≤
      36 * (2 + Real.log (Real.log (z / (d : ℝ))) - Real.log (Real.log (u / (d : ℝ)))) /
        (d.totient : ℝ) := by
  simpa [Nat.primesMod_one_right] using Nat.sum_inv_primesMod_filter_gt_le_div hd 1 hu huz

/-- Specialization of `Nat.sum_inv_primesMod_filter_gt_le` to `Nat.primesCongrOne`. -/
theorem Nat.sum_inv_primesCongrOne_filter_gt_le {d : ℕ} (hd : 1 ≤ d) {u z : ℝ}
    (hu2 : 2 ≤ u) (hd2 : (d : ℝ) ^ 2 ≤ u) (huz : u ≤ z) :
    (∑ p ∈ (Nat.primesCongrOne d z).filter (fun p : ℕ ↦ u < (p : ℝ)), (1 / (p : ℝ))) ≤
      36 * (3 + Real.log (Real.log z) - Real.log (Real.log u)) / (d.totient : ℝ) := by
  simpa [Nat.primesMod_one_right] using Nat.sum_inv_primesMod_filter_gt_le hd 1 hu2 hd2 huz

/-! ### Two-parameter polynomial-log Siegel--Walfisz theorem for $\vartheta(x; d, a)$ -/

private lemma isUnit_zmod_of_isCoprime {d : ℕ} {a : ℤ} (hc : IsCoprime a (d : ℤ)) :
    IsUnit (a : ZMod d) := by
  rcases hc with ⟨u, v, huv⟩
  have h := congr_arg (Int.cast : ℤ → ZMod d) huv; push_cast at h
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at h
  exact IsUnit.of_mul_eq_one (u : ZMod d) h

/-- Two-parameter polynomial-log Siegel--Walfisz theorem for `Chebyshev.thetaIntMod`: for $A > 0$
and $B \in \mathbb{R}$, $|\vartheta(x; d, a) - x / \varphi(d)| \le C x / (\log x)^B$ uniformly
for $x \ge 3$, $1 \le d \le (\log x)^A$, and $\gcd(a, d) = 1$. -/
theorem Chebyshev.exists_siegel_walfisz_thetaIntMod (A B : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (x : ℝ), 3 ≤ x → ∀ (d : ℕ), 1 ≤ d → (d : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ℤ), IsCoprime a (d : ℤ) →
        |Chebyshev.thetaIntMod x d a - x / (d.totient : ℝ)| ≤ C * x / (Real.log x) ^ B := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error A hA
  obtain ⟨K₁, hK₁, hK₁_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c₁ B hc₁
  obtain ⟨K₂, hK₂, hK₂_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (1 / 2) (B + 1) (by norm_num)
  refine ⟨C₁ * K₁ + 2 * K₂, by positivity, fun x hx d hd hd_le a hc ↦ ?_⟩
  have hlog_ge1 := one_le_log_of_three_le hx
  have hlog_pos : 0 < Real.log x := by linarith
  let hnd : NeZero d := ⟨by omega⟩
  have hpsi : |Chebyshev.psiIntMod x d a - x / (d.totient : ℝ)| ≤
      (C₁ * K₁) * x / (Real.log x) ^ B := by
    rw [Chebyshev.psiIntMod_eq_psiMod, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)]
    calc _ ≤ (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) * (Real.log x) ^ B :=
          mul_le_mul_of_nonneg_right
            (@hSW x hx d hnd hd_le (a : ZMod d) (isUnit_zmod_of_isCoprime hc)) (by positivity)
      _ = C₁ * x * ((Real.log x) ^ B * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by ring
      _ ≤ C₁ * x * K₁ := mul_le_mul_of_nonneg_left (hK₁_bd x hx) (by positivity)
      _ = C₁ * K₁ * x := by ring
  have hdiff : |Chebyshev.psiIntMod x d a - Chebyshev.thetaIntMod x d a| ≤
      (2 * K₂) * x / (Real.log x) ^ B := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod x d a)),
      le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)]
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      simpa [Real.sqrt_sq hlog_pos.le] using
        Real.sqrt_le_sqrt (by nlinarith : Real.log x ≤ (Real.log x) ^ 2)
    have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith),
        show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
        Real.exp_add, Real.exp_log (by linarith)]
    have hexp_le := Real.exp_le_exp.mpr (by linarith :
      -(1 / 2 : ℝ) * Real.log x ≤ -(1 / 2 : ℝ) * Real.sqrt (Real.log x))
    calc _ ≤ (2 * Real.sqrt x * Real.log x) * (Real.log x) ^ B := mul_le_mul_of_nonneg_right
          ((Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta x d a).trans
            (Chebyshev.psi_sub_theta_le (by linarith))) (by positivity)
      _ = 2 * x * (Real.log x ^ (B + 1) * Real.exp (-(1 / 2 : ℝ) * Real.log x)) := by
          rw [hsqrt_x, Real.rpow_add hlog_pos, Real.rpow_one]; ring
      _ ≤ 2 * x * (Real.log x ^ (B + 1) *
            Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x))) := by gcongr
      _ ≤ 2 * x * K₂ := mul_le_mul_of_nonneg_left (hK₂_bd x hx) (by positivity)
      _ = 2 * K₂ * x := by ring
  have htri : |Chebyshev.thetaIntMod x d a - x / (d.totient : ℝ)| ≤
      |Chebyshev.psiIntMod x d a - x / (d.totient : ℝ)| +
        |Chebyshev.psiIntMod x d a - Chebyshev.thetaIntMod x d a| := by
    simpa [sub_sub_sub_cancel_left] using abs_sub
      (Chebyshev.psiIntMod x d a - x / (d.totient : ℝ))
      (Chebyshev.psiIntMod x d a - Chebyshev.thetaIntMod x d a)
  exact (htri.trans (add_le_add hpsi hdiff)).trans_eq (by ring)

/-! ### Unconditional prime-reciprocal asymptotics via Siegel--Walfisz and Abel summation -/

private lemma log_log_succ_sub_bounds {k : ℕ} (hk : 3 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ∧
    Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
      1 / ((k : ℝ) * Real.log (k : ℝ)) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlkp : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have h1 := log_sub_log_bounds hkp hkle
  have h2 := log_sub_log_bounds hlkp (Real.log_le_log hkp hkle)
  rw [show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring] at h1
  exact ⟨((div_div ..).symm.trans_le (div_le_div_of_nonneg_right h1.1
      (lt_of_lt_of_le hlkp (Real.log_le_log hkp hkle)).le)).trans h2.1,
    h2.2.trans ((div_le_div_of_nonneg_right h1.2 hlkp.le).trans_eq (div_div ..))⟩

private lemma abs_sum_Ioc_inv_mul_log_sub_log_log_le {y x : ℝ} (hy : 3 ≤ y) (hyx : y ≤ x) :
    |(∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, 1 / ((n : ℝ) * Real.log (n : ℝ))) -
        (Real.log (Real.log x) - Real.log (Real.log y))| ≤
      1 / ((⌊y⌋₊ : ℝ) * Real.log (⌊y⌋₊ : ℝ)) := by
  have hsum_bd : ∀ M N : ℕ, 3 ≤ M → M ≤ N →
      Real.log (Real.log ((N + 1 : ℕ) : ℝ)) - Real.log (Real.log ((M + 1 : ℕ) : ℝ)) ≤
        (∑ n ∈ Ioc M N, 1 / ((n : ℝ) * Real.log (n : ℝ))) ∧
      (∑ n ∈ Ioc M N, 1 / ((n : ℝ) * Real.log (n : ℝ))) ≤
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) := by
    intro M N hM hMN; induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top (by omega)]
      exact ⟨by linarith [ih.1, (log_log_succ_sub_bounds (by omega : 3 ≤ k + 1)).2],
        by linarith [ih.2, (log_log_succ_sub_bounds (hM.trans hk)).1]⟩
  have hM3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor hy
  have hbd := hsum_bd ⌊y⌋₊ ⌊x⌋₊ hM3 (Nat.floor_mono hyx)
  have hll : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b → Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    fun ha hab ↦ Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hab)
  have hfl : ∀ {t : ℝ}, 3 ≤ t → (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := fun {t} ht ↦ by
    have : 3 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_cast : ((3 : ℕ) : ℝ) ≤ t)
    exact_mod_cast (by omega : 2 ≤ ⌊t⌋₊)
  have := hll (hfl hy) (Nat.floor_le (by linarith))
  have := hll (by linarith : (2 : ℝ) ≤ y)
    (show y ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) by push_cast; exact (Nat.lt_floor_add_one y).le)
  have := hll (hfl (hy.trans hyx)) (Nat.floor_le (by linarith))
  have := hll (by linarith : (2 : ℝ) ≤ x)
    (show x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) by push_cast; exact (Nat.lt_floor_add_one x).le)
  rw [abs_le]; constructor <;> linarith [(log_log_succ_sub_bounds hM3).2, hbd.1, hbd.2]

private lemma inv_mul_log_sub_succ_bounds {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ∧
    1 / ((k : ℝ) * Real.log (k : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlk1_ge : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    one_le_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ k + 1))
  have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hk_pos hlk_pos)
    (mul_le_mul hk_le (Real.log_le_log hk_pos hk_le) hlk_pos.le hk1_pos.le)), ?_⟩
  have hdiff := (log_sub_log_bounds hk_pos hk_le).2
  rw [show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring] at hdiff
  have h1 : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdiff hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])
  have hnum : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log k ≤
      2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    linarith [show ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log k =
      Real.log ((k + 1 : ℕ) : ℝ) + (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) by
        rw [Nat.cast_add, Nat.cast_one]; ring]
  calc _ = (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log k) /
          ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log k * Real.log ((k + 1 : ℕ) : ℝ)) := by
        field_simp [hk_pos.ne', hk1_pos.ne', hlk_pos.ne', hlk1_pos.ne']
    _ ≤ (2 * Real.log ((k + 1 : ℕ) : ℝ)) /
          ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log k * Real.log ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log k) := by
        field_simp [hk_pos.ne', hk1_pos.ne', hlk_pos.ne', hlk1_pos.ne']
    _ ≤ 2 / ((k : ℝ) ^ 2 * Real.log k) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk_le hk_pos.le) hlk_pos.le

private lemma sum_Ico_inv_mul_log_sq_le {M N : ℕ} (hM : 3 ≤ M) (hMN : M ≤ N) :
    (∑ k ∈ Ico (M + 1) N, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) ≤ 1 / Real.log (M : ℝ) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity
  have hstep : ∀ k : ℕ, 4 ≤ k → 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
      1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    set u := Real.log ((k - 1 : ℕ) : ℝ); set v := Real.log (k : ℝ)
    have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (by omega : 1 < k - 1))
    have huv : u ≤ v := Real.log_le_log hk1_pos (by exact_mod_cast (by omega : k - 1 ≤ k))
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hlog_step : 1 / (k : ℝ) ≤ v - u := by
      have h := (log_sub_log_bounds hk1_pos
        (by exact_mod_cast (by omega : k - 1 ≤ k) : ((k - 1 : ℕ) : ℝ) ≤ k)).1
      rwa [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring] at h
    calc _ = (1 / (k : ℝ)) / v ^ 2 := (div_div ..).symm
      _ ≤ (v - u) / v ^ 2 := div_le_div_of_nonneg_right hlog_step (by positivity)
      _ ≤ (v - u) / (u * v) := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by positivity)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right huv hv_pos.le)
      _ = 1 / u - 1 / v := by field_simp [hu_pos.ne', hv_pos.ne']
  have htel : ∀ K : ℕ, M + 1 ≤ K → (∑ k ∈ Ico (M + 1) K, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) ≤
      1 / Real.log (M : ℝ) - 1 / Real.log ((K - 1 : ℕ) : ℝ) := by
    intro K hK; induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [sum_Ico_succ_top hk, Nat.add_sub_cancel]; linarith [hstep k (by omega)]
  have : 0 < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N - 1))
  linarith [htel N hlt, show (0 : ℝ) ≤ 1 / Real.log ((N - 1 : ℕ) : ℝ) by positivity]

private lemma sum_Ioc_abel_diff {E w : ℕ → ℝ} {M N : ℕ} (hMN : M < N) :
    (∑ n ∈ Ioc M N, (E n - E (n - 1)) * w n) =
      E N * w N - E M * w (M + 1) + ∑ k ∈ Ico (M + 1) N, E k * (w k - w (k + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, sum_singleton, Ico_self, sum_empty, Nat.add_sub_cancel]; ring
  | succ k hk ih =>
    rw [sum_Ioc_succ_top (by omega), ih, sum_Ico_succ_top hk, Nat.add_sub_cancel]; ring

private lemma thetaIntMod_step (n d : ℕ) (a : ℤ) (hn : 1 ≤ n) :
    Chebyshev.thetaIntMod (n : ℝ) d a - Chebyshev.thetaIntMod ((n - 1 : ℕ) : ℝ) d a =
      if n.Prime ∧ (n : ℤ) ≡ a [ZMOD (d : ℤ)] then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def, Nat.floor_natCast, Nat.floor_natCast]
  have hsp : Ioc 0 n = Ioc 0 (n - 1) ∪ {n} := by
    ext m; simp only [mem_Ioc, mem_union, mem_singleton]; omega
  rw [hsp, filter_union, sum_union (disjoint_left.mpr fun m h1 h2 ↦ by
      have := (mem_Ioc.mp (mem_filter.mp h1).1).2
      have := mem_singleton.mp (mem_filter.mp h2).1; omega)]
  simp only [filter_singleton]; split_ifs <;> simp

private lemma thetaIntMod_triv_error (k d : ℕ) (hd : 1 ≤ d) (a : ℤ) (hk : 3 ≤ k) :
    |Chebyshev.thetaIntMod (k : ℝ) d a - (k : ℝ) / (d.totient : ℝ)| ≤
      (k : ℝ) * Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog1 := one_le_log_of_three_le (by exact_mod_cast hk : (3 : ℝ) ≤ k)
  have hθ_nn : 0 ≤ Chebyshev.thetaIntMod (k : ℝ) d a := by
    rw [Chebyshev.thetaIntMod_def]; exact sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
  have hθ_le : Chebyshev.thetaIntMod (k : ℝ) d a ≤ (k : ℝ) * Real.log (k : ℝ) := by
    rw [Chebyshev.thetaIntMod_def, Nat.floor_natCast]
    exact (sum_le_sum (g := fun _ ↦ Real.log (k : ℝ)) fun _ hp ↦ Real.log_le_log
      (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1)
      (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by linarith).trans_eq
        (by simp))
  have htot1 : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdiv_le :=
    (_root_.div_le_self hk_pos.le htot1).trans (le_mul_of_one_le_right hk_pos.le hlog1)
  have hdiv_nn : (0 : ℝ) ≤ (k : ℝ) / (d.totient : ℝ) := by positivity
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma abs_abel_err_le {E : ℕ → ℝ} {C_e : ℝ} (hCe : 0 < C_e) {m : ℕ} (hm : 1 ≤ m)
    {M N : ℕ} (hM3 : 3 ≤ M) (hMN : M ≤ N)
    (hE : ∀ k : ℕ, M ≤ k → |E k| ≤ C_e * (k : ℝ) / (Real.log (k : ℝ)) ^ m) :
    |∑ n ∈ Ioc M N, (E n - E (n - 1)) * (1 / ((n : ℝ) * Real.log (n : ℝ)))| ≤
      4 * C_e / (Real.log (M : ℝ)) ^ m := by
  let w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))
  have hlogM_ge1 := one_le_log_of_three_le (by exact_mod_cast hM3 : (3 : ℝ) ≤ M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · rw [Ioc_eq_empty_of_le le_rfl, sum_empty, abs_zero]; positivity
  rw [sum_Ioc_abel_diff (w := w) hlt]
  have hbd : ∀ {j r : ℕ}, M ≤ j → j ≤ r → |E j * w r| ≤ C_e / (Real.log (M : ℝ)) ^ m := by
    intro j r hMj hjr
    have hjp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hlj_ge : Real.log (M : ℝ) ≤ Real.log (j : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMj)
    have hljp : 0 < Real.log (j : ℝ) := lt_of_lt_of_le hlogM_pos hlj_ge
    have hlrp : 0 < Real.log (r : ℝ) :=
      lt_of_lt_of_le hljp (Real.log_le_log hjp (by exact_mod_cast hjr))
    have hwr_pos : 0 < w r := by dsimp [w]; positivity
    have hwr_le : w r ≤ w j := one_div_le_one_div_of_le (mul_pos hjp hljp)
      (mul_le_mul (by exact_mod_cast hjr) (Real.log_le_log hjp (by exact_mod_cast hjr))
        hljp.le hrp.le)
    rw [abs_mul, abs_of_pos hwr_pos]
    calc _ ≤ (C_e * j / (Real.log (j : ℝ)) ^ m) * (1 / (j * Real.log (j : ℝ))) :=
          mul_le_mul (hE j hMj) hwr_le hwr_pos.le (by positivity)
      _ = C_e / ((Real.log (j : ℝ)) ^ m * Real.log (j : ℝ)) := by
          field_simp [hjp.ne', hljp.ne', pow_ne_zero m hljp.ne']
      _ ≤ C_e / (Real.log (M : ℝ)) ^ m := div_le_div_of_nonneg_left hCe.le (pow_pos hlogM_pos m)
          ((pow_le_pow_left₀ hlogM_pos.le hlj_ge m).trans
            (le_mul_of_one_le_right (by positivity) (hlogM_ge1.trans hlj_ge)))
  have hts : |∑ k ∈ Ico (M + 1) N, E k * (w k - w (k + 1))| ≤
      2 * C_e / (Real.log (M : ℝ)) ^ m := by
    calc _ ≤ ∑ k ∈ Ico (M + 1) N, |E k * (w k - w (k + 1))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico (M + 1) N,
            (2 * C_e / (Real.log (M : ℝ)) ^ (m - 1)) * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) :=
          sum_le_sum fun k hk ↦ by
            have hkM : M ≤ k := by have := (mem_Ico.mp hk).1; omega
            have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            have hlge : Real.log (M : ℝ) ≤ Real.log (k : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hkM)
            have hlkp : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlogM_pos hlge
            have hwb := inv_mul_log_sub_succ_bounds (hM3.trans hkM)
            have hpm : (Real.log (k : ℝ)) ^ (m - 1) * Real.log (k : ℝ) =
                (Real.log (k : ℝ)) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
            rw [abs_mul, abs_of_nonneg hwb.1]
            calc _ ≤ (C_e * k / (Real.log (k : ℝ)) ^ m) * (2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ))) :=
                  mul_le_mul (hE k hkM) hwb.2 hwb.1 (by positivity)
              _ = (2 * C_e / (Real.log (k : ℝ)) ^ (m - 1)) *
                    (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
                  field_simp [hkp.ne', hlkp.ne', pow_ne_zero m hlkp.ne',
                    pow_ne_zero (m - 1) hlkp.ne']; rw [← hpm]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
                    (pow_pos hlogM_pos _) (pow_le_pow_left₀ hlogM_pos.le hlge _)) (by positivity)
      _ = (2 * C_e / (Real.log (M : ℝ)) ^ (m - 1)) *
            ∑ k ∈ Ico (M + 1) N, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := (mul_sum ..).symm
      _ ≤ (2 * C_e / (Real.log (M : ℝ)) ^ (m - 1)) * (1 / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_log_sq_le hM3 hlt.le) (by positivity)
      _ = 2 * C_e / (Real.log (M : ℝ)) ^ m := by
          rw [mul_one_div, div_div, ← pow_succ, Nat.sub_add_cancel hm]
  linarith [abs_add_le (E N * w N - E M * w (M + 1))
      (∑ k ∈ Ico (M + 1) N, E k * (w k - w (k + 1))),
    abs_sub (E N * w N) (E M * w (M + 1)), hbd hlt.le le_rfl, hbd le_rfl (Nat.le_succ M),
    show C_e / (Real.log (M : ℝ)) ^ m + C_e / (Real.log (M : ℝ)) ^ m +
      2 * C_e / (Real.log (M : ℝ)) ^ m = 4 * C_e / (Real.log (M : ℝ)) ^ m by ring]

/-- Unconditional prime-reciprocal asymptotic on $(y, x]$ in coprime progressions
$p \equiv a \pmod d$, proved under standard Lean axioms via Siegel--Walfisz and Abel summation
from
$\vartheta(t; d, a)$. Holds for every real $A > 0$ and arbitrary $B \in \mathbb{R}$. -/
theorem Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le (A B : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ), IsCoprime a (d : ℤ) →
      ∀ (y x : ℝ), 3 ≤ y → y ≤ x → (d : ℝ) ≤ (Real.log y) ^ A →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ)), (1 / (p : ℝ))) -
            (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ)| ≤
          C / ((d.totient : ℝ) * (Real.log y) ^ B) := by
  let m : ℕ := Nat.ceil (A + B) + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_ge : A + B ≤ (m : ℝ) := by have := Nat.le_ceil (A + B); push_cast [m]; linarith
  obtain ⟨C₁, hC₁, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod (A + 1) (m : ℝ) (by linarith)
  let C_e : ℝ := max C₁ (((2 : ℝ) ^ A) ^ (m + 1))
  have hCe_pos : 0 < C_e := lt_max_of_lt_left hC₁
  obtain ⟨K_y, hK_y, hK_y_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le 1 B (by norm_num)
  refine ⟨4 * K_y + 4 * C_e * (2 : ℝ) ^ m, by positivity, fun d hd a hc y x hy3 hyx hd_le ↦ ?_⟩
  let M := ⌊y⌋₊; let N := ⌊x⌋₊
  have hM3 : 3 ≤ M := Nat.le_floor hy3
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlogM_ge1 := one_le_log_of_three_le (by exact_mod_cast hM3 : (3 : ℝ) ≤ M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlogy_ge1 := one_le_log_of_three_le hy3
  have hlogy_pos : 0 < Real.log y := by linarith
  have hlogy_le_2logM : Real.log y ≤ 2 * Real.log (M : ℝ) := by
    have hM3r : (3 : ℝ) ≤ M := by exact_mod_cast hM3
    simpa [Real.log_pow] using Real.log_le_log (by linarith)
      (by nlinarith [Nat.lt_floor_add_one y] : y ≤ (M : ℝ) ^ 2)
  let E : ℕ → ℝ := fun k ↦ Chebyshev.thetaIntMod (k : ℝ) d a - (k : ℝ) / (d.totient : ℝ)
  let w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))
  have hsum_eq : (∑ p ∈ (Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ)), (1 / (p : ℝ))) =
      (∑ n ∈ Ioc M N, w n) / (d.totient : ℝ) + ∑ n ∈ Ioc M N, (E n - E (n - 1)) * w n := by
    rw [show (Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ)) =
      (Ioc M N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (d : ℤ)]) by
        ext p; rw [mem_filter, Nat.mem_primesMod_iff_le_floor, mem_filter, mem_Ioc,
          ← Nat.floor_lt (by linarith : 0 ≤ y)]; tauto, sum_filter, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    have hln : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by have := (mem_Ioc.mp hn).1; omega : 1 < n))
    rw [show w n / (d.totient : ℝ) + (E n - E (n - 1)) * w n =
        (Chebyshev.thetaIntMod (n : ℝ) d a -
          Chebyshev.thetaIntMod ((n - 1 : ℕ) : ℝ) d a) * w n by
      dsimp only [E]; rw [Nat.cast_sub hn1, Nat.cast_one]; ring, thetaIntMod_step n d a hn1]
    split_ifs
    · dsimp only [w]; field_simp [hnp.ne', hln.ne']
    · simp
  have hdisc_err : |(∑ n ∈ Ioc M N, w n) / (d.totient : ℝ) -
      (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ)| ≤
      4 * K_y / ((d.totient : ℝ) * (Real.log y) ^ B) := by
    rw [← sub_div, abs_div, abs_of_pos htp]
    have hM3r : (3 : ℝ) ≤ M := by exact_mod_cast hM3
    have hMy : y / 2 ≤ M := by linarith [Nat.lt_floor_add_one y]
    have hinv_le : 1 / ((M : ℝ) * Real.log (M : ℝ)) ≤ 4 / (y * Real.log y) := by
      rw [div_le_div_iff₀ (mul_pos (by positivity) hlogM_pos) (by positivity)]; nlinarith
    have hy_exp : (Real.log y) ^ B / y ≤ K_y := by
      have hsq : Real.sqrt (Real.log y) ≤ Real.log y := by
        simpa [Real.sqrt_sq hlogy_pos.le] using
          Real.sqrt_le_sqrt (by nlinarith : Real.log y ≤ (Real.log y) ^ 2)
      calc _ = (Real.log y) ^ B * Real.exp (-Real.log y) := by
            rw [div_eq_mul_inv, Real.exp_neg, Real.exp_log (by linarith)]
        _ ≤ (Real.log y) ^ B * Real.exp (-1 * Real.sqrt (Real.log y)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ K_y := hK_y_bd y hy3
    have h4y : 4 / (y * Real.log y) ≤ 4 * K_y / (Real.log y) ^ B :=
      (div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (le_mul_of_one_le_right (by linarith) hlogy_ge1)).trans
        ((by field_simp [(Real.rpow_pos_of_pos hlogy_pos B).ne'] :
          4 / y = 4 * ((Real.log y) ^ B / y) / (Real.log y) ^ B).trans_le (by gcongr))
    exact (div_le_div_of_nonneg_right
      ((abs_sum_Ioc_inv_mul_log_sub_log_log_le hy3 hyx).trans (hinv_le.trans h4y))
      htp.le).trans_eq (by rw [div_div, mul_comm (Real.log y ^ B)])
  have hE_bd : ∀ k : ℕ, M ≤ k → |E k| ≤ C_e * (k : ℝ) / (Real.log (k : ℝ)) ^ m := by
    intro k hk; have hk3 : 3 ≤ k := hM3.trans hk
    have hlk_ge : Real.log (M : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hk)
    have hlk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlogM_pos hlk_ge
    by_cases hbig : (2 : ℝ) ^ A ≤ Real.log (k : ℝ)
    · have hd_k : (d : ℝ) ≤ (Real.log (k : ℝ)) ^ (A + 1) := calc
        _ ≤ (Real.log y) ^ A := hd_le
        _ ≤ (2 * Real.log (k : ℝ)) ^ A := Real.rpow_le_rpow hlogy_pos.le (by linarith) hA.le
        _ = (2 : ℝ) ^ A * (Real.log (k : ℝ)) ^ A := Real.mul_rpow zero_le_two hlk_pos.le
        _ ≤ Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ A :=
            mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = (Real.log (k : ℝ)) ^ (A + 1) := by rw [Real.rpow_add hlk_pos, Real.rpow_one, mul_comm]
      have hsw := hSW (k : ℝ) (by exact_mod_cast hk3) d hd hd_k a hc
      rw [Real.rpow_natCast] at hsw
      exact hsw.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    · rw [le_div_iff₀ (pow_pos hlk_pos m)]
      calc _ ≤ ((k : ℝ) * Real.log (k : ℝ)) * (Real.log (k : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_right (thetaIntMod_triv_error k d hd a hk3) (by positivity)
        _ = (Real.log (k : ℝ)) ^ (m + 1) * k := by rw [pow_succ]; ring
        _ ≤ ((2 : ℝ) ^ A) ^ (m + 1) * k := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hlk_pos.le (le_of_not_ge hbig) (m + 1)) (by positivity)
        _ ≤ C_e * k := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hpow_M : (Real.log y) ^ m / (2 : ℝ) ^ m ≤ (Real.log (M : ℝ)) ^ m :=
    (div_pow (Real.log y) 2 m).symm.trans_le (pow_le_pow_left₀ (by positivity) (by linarith) m)
  have htot_rpow : (d.totient : ℝ) * (Real.log y) ^ B ≤ (Real.log y) ^ m := calc
    _ ≤ (d : ℝ) * (Real.log y) ^ B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (by positivity)
    _ ≤ (Real.log y) ^ A * (Real.log y) ^ B := mul_le_mul_of_nonneg_right hd_le (by positivity)
    _ = (Real.log y) ^ (A + B) := (Real.rpow_add hlogy_pos A B).symm
    _ ≤ (Real.log y) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogy_ge1 hm_ge
    _ = (Real.log y) ^ m := Real.rpow_natCast _ m
  have habel_err : |∑ n ∈ Ioc M N, (E n - E (n - 1)) * w n| ≤
      (4 * C_e * (2 : ℝ) ^ m) / ((d.totient : ℝ) * (Real.log y) ^ B) :=
    (abs_abel_err_le hCe_pos hm1 hM3 (Nat.floor_mono hyx) hE_bd).trans <|
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_M).trans <|
      (by field_simp [pow_ne_zero m two_ne_zero, pow_ne_zero m hlogy_pos.ne'] :
        4 * C_e / ((Real.log y) ^ m / (2 : ℝ) ^ m) =
        (4 * C_e * (2 : ℝ) ^ m) / (Real.log y) ^ m).trans_le
        (div_le_div_of_nonneg_left (by positivity) (by positivity) htot_rpow)
  rw [hsum_eq, show (∑ n ∈ Ioc M N, w n) / (d.totient : ℝ) +
      (∑ n ∈ Ioc M N, (E n - E (n - 1)) * w n) -
      (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ) =
      ((∑ n ∈ Ioc M N, w n) / (d.totient : ℝ) -
        (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ)) +
      ∑ n ∈ Ioc M N, (E n - E (n - 1)) * w n by ring]
  exact ((abs_add_le _ _).trans (_root_.add_le_add hdisc_err habel_err)).trans_eq (by ring)

/-- Specialization of `Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le` to
`Nat.primesCongrOne`. -/
theorem Nat.exists_abs_sum_inv_primesCongrOne_filter_gt_sub_le (A B : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (d : ℕ), 1 ≤ d → ∀ (y x : ℝ), 3 ≤ y → y ≤ x →
      (d : ℝ) ≤ (Real.log y) ^ A →
        |(∑ p ∈ (Nat.primesCongrOne d x).filter (fun p : ℕ ↦ y < (p : ℝ)), (1 / (p : ℝ))) -
            (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ)| ≤
          C / ((d.totient : ℝ) * (Real.log y) ^ B) := by
  obtain ⟨C, hC, hmain⟩ := Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le A B hA
  exact ⟨C, hC, fun d hd y x hy3 hyx hd_le ↦ by
    simpa [Nat.primesMod_one_right] using hmain d hd 1 isCoprime_one_left y x hy3 hyx hd_le⟩

/-- Full-range unconditional prime-reciprocal asymptotic in coprime progressions ($x \ge e^e$):
$\bigl|\sum_{p \in \mathrm{primesMod}\, d\, a\, x,\, d < p} 1/p - (\log\log x)/\varphi(d)\bigr|
\le C (1 + \log d) / \varphi(d)$ when $d \le (\log x)^A$. -/
theorem Nat.exists_abs_sum_inv_primesMod_gt_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ), IsCoprime a (d : ℤ) →
      ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ A →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p ↦ d < p), (1 / (p : ℝ))) -
            Real.log (Real.log x) / (d.totient : ℝ)| ≤
          C * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) := by
  obtain ⟨C₁, hC₁, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le A 1 hA
  let C : ℝ := 109 * max 1 (1 / A) + C₁
  refine ⟨C, by positivity, fun d hd a hc x hx hd_le ↦ ?_⟩
  let S (t : ℝ) : ℝ := ∑ p ∈ (Nat.primesMod d a t).filter (fun p ↦ d < p), (1 / (p : ℝ))
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hld_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  let u := max (Real.exp 1) ((d : ℝ) ^ (1 / A)); let y₀ := Real.exp u; let y := max y₀ (d : ℝ)
  have hy₀_ge : Real.exp (Real.exp 1) ≤ y₀ := Real.exp_le_exp.mpr (le_max_left _ _)
  have hy_ge : Real.exp (Real.exp 1) ≤ y := hy₀_ge.trans (le_max_left _ _)
  have hlogy_ge_u : u ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) (le_max_left y₀ (d : ℝ)); rwa [Real.log_exp] at this
  have hlogy_ge_e : Real.exp 1 ≤ Real.log y := (le_max_left _ _).trans hlogy_ge_u
  have hll_y_le : Real.log (Real.log y) ≤ max 1 (1 / A) * (1 + Real.log (d : ℝ)) := by
    rcases le_total y₀ (d : ℝ) with h | h
    · rw [show y = d from max_eq_right h]
      have hld : 0 < Real.log (d : ℝ) :=
        lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_log_of_exp_exp (hy₀_ge.trans h))
      exact (((Real.log_le_sub_one_of_pos hld).trans (by linarith)).trans
        (by linarith : Real.log (d : ℝ) ≤ 1 + Real.log (d : ℝ))).trans
        (le_mul_of_one_le_left (by linarith) (le_max_left _ _))
    · rw [show y = y₀ from max_eq_left h, show Real.log y₀ = u from Real.log_exp u]
      rcases le_total (Real.exp 1) ((d : ℝ) ^ (1 / A)) with h' | h'
      · rw [show u = (d : ℝ) ^ (1 / A) from max_eq_right h', Real.log_rpow hdp]
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hld_nn).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · rw [show u = Real.exp 1 from max_eq_left h', Real.log_exp]
        exact (by linarith : (1 : ℝ) ≤ 1 + Real.log (d : ℝ)).trans
          (le_mul_of_one_le_left (by linarith) (le_max_left _ _))
  have hbt_abs : ∀ {t : ℝ}, Real.exp (Real.exp 1) ≤ t →
      |S t - Real.log (Real.log t) / (d.totient : ℝ)| ≤
        109 * (Real.log (Real.log t) / (d.totient : ℝ)) := fun {t} ht ↦ by
    have hnn : 0 ≤ S t := sum_nonneg fun _ _ ↦ by positivity
    have hll : 0 ≤ Real.log (Real.log t) := by linarith [one_le_log_log_of_exp_exp ht]
    rw [abs_le]; constructor <;>
      linarith [Nat.sum_inv_primesMod_gt_le hd a ht, div_nonneg hll htp.le]
  by_cases hxy : x ≤ y
  · have hllx := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_log_of_exp_exp hx))
      (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hx) hxy)
    calc |S x - Real.log (Real.log x) / (d.totient : ℝ)|
        ≤ 109 * (Real.log (Real.log x) / (d.totient : ℝ)) := hbt_abs hx
      _ ≤ 109 * (max 1 (1 / A) * (1 + Real.log (d : ℝ)) / (d.totient : ℝ)) := by
          gcongr; exact hllx.trans hll_y_le
      _ ≤ C * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) := by
          rw [show 109 * (max 1 (1 / A) * (1 + Real.log (d : ℝ)) / (d.totient : ℝ)) =
            (109 * max 1 (1 / A)) * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) by ring]
          gcongr; dsimp [C]; linarith
  · have hyx : y ≤ x := (not_le.mp hxy).le
    have hy3 : 3 ≤ y := ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))).trans hy_ge
    have hd_logy : (d : ℝ) ≤ (Real.log y) ^ A :=
      (by rw [← Real.rpow_mul hdp.le, one_div_mul_cancel hA.ne', Real.rpow_one] :
        (d : ℝ) = ((d : ℝ) ^ (1 / A)) ^ A).trans_le
        (Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlogy_ge_u) hA.le)
    let T := ∑ p ∈ (Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ)), (1 / (p : ℝ))
    have hSx : S x = S y + T := by
      have hpart : (Nat.primesMod d a x).filter (fun p ↦ d < p) =
          (Nat.primesMod d a y).filter (fun p ↦ d < p) ∪
            (Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ)) := by
        ext p; simp only [mem_filter, mem_union, Nat.mem_primesMod_iff]
        exact ⟨fun ⟨⟨hpr, hpx, hmod⟩, hdp⟩ ↦ if hpy : (p : ℝ) ≤ y then
            Or.inl ⟨⟨hpr, hpy, hmod⟩, hdp⟩ else Or.inr ⟨⟨hpr, hpx, hmod⟩, not_le.mp hpy⟩,
          fun h ↦ h.elim (fun ⟨⟨hpr, hpy, hmod⟩, hdp⟩ ↦ ⟨⟨hpr, hpy.trans hyx, hmod⟩, hdp⟩)
            (fun ⟨⟨hpr, hpx, hmod⟩, hpy⟩ ↦
              ⟨⟨hpr, hpx, hmod⟩, by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hpy⟩)⟩
      have hdisj : Disjoint ((Nat.primesMod d a y).filter (fun p ↦ d < p))
          ((Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ))) :=
        disjoint_left.mpr fun p h1 h2 ↦ by
          linarith [(Nat.mem_primesMod_iff.mp (mem_filter.mp h1).1).2.1, (mem_filter.mp h2).2]
      dsimp only [S, T]; rw [hpart, sum_union hdisj]
    have hhi_abs := hSW d hd a hc y x hy3 hyx hd_logy; rw [Real.rpow_one] at hhi_abs
    have hhi_le : C₁ / ((d.totient : ℝ) * Real.log y) ≤ C₁ / (d.totient : ℝ) :=
      div_le_div_of_nonneg_left hC₁.le htp (le_mul_of_one_le_right htp.le
        (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlogy_ge_e))
    change |S x - Real.log (Real.log x) / (d.totient : ℝ)| ≤ _
    rw [hSx, show S y + T - Real.log (Real.log x) / (d.totient : ℝ) =
      (S y - Real.log (Real.log y) / (d.totient : ℝ)) +
      (T - (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ)) by ring]
    calc _ ≤ 109 * (Real.log (Real.log y) / (d.totient : ℝ)) + C₁ / (d.totient : ℝ) :=
          (abs_add_le _ _).trans (_root_.add_le_add (hbt_abs hy_ge) (hhi_abs.trans hhi_le))
      _ ≤ 109 * (max 1 (1 / A) * (1 + Real.log (d : ℝ)) / (d.totient : ℝ)) +
            C₁ * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) :=
          _root_.add_le_add (by gcongr) (div_le_div_of_nonneg_right
            (le_mul_of_one_le_right hC₁.le (by linarith)) htp.le)
      _ = C * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) := by dsimp [C]; ring

/-- Specialization of `Nat.exists_abs_sum_inv_primesMod_gt_sub_le` to `Nat.primesCongrOne`. -/
theorem Nat.exists_abs_sum_inv_primesCongrOne_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (d : ℕ), 1 ≤ d → ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x →
      (d : ℝ) ≤ (Real.log x) ^ A →
        |(∑ p ∈ Nat.primesCongrOne d x, (1 / (p : ℝ))) -
            Real.log (Real.log x) / (d.totient : ℝ)| ≤
          C * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le A hA
  exact ⟨C, hC, fun d hd x hx hd_le ↦ by
    simpa [Nat.primesMod_one_right, Nat.primesCongrOne_filter_gt] using
      hmain d hd 1 isCoprime_one_left x hx hd_le⟩

/-! ### Prime-power geometric reciprocal sums and $v_q(p - 1)$ weighted average -/

private lemma sum_Icc_inv_totient_prime_pow {q : ℕ} (hq : q.Prime) (K : ℕ) :
    (∑ α ∈ Icc 1 K, (1 / (((q ^ α).totient : ℕ) : ℝ))) =
      ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * (1 - 1 / (q : ℝ) ^ K) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqn : (q : ℝ) ≠ 0 := by linarith
  have hq1n : (q : ℝ) - 1 ≠ 0 := by linarith
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.totient_prime_pow hq (by omega),
      Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.one_le, Nat.cast_one,
      pow_succ]; field_simp [hqn, hq1n, pow_ne_zero k hqn]; ring

private lemma sum_Icc_mul_inv_totient_prime_pow_le {q : ℕ} (hq : q.Prime) (w : ℕ) :
    (∑ α ∈ Icc 1 w, (α : ℝ) / (((q ^ α).totient : ℕ) : ℝ)) ≤ 8 / (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqp : (0 : ℝ) < q := by linarith
  have hq1p : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hS : ∀ m : ℕ, ((q : ℝ) - 1) / q * (∑ α ∈ Icc 1 m, (α : ℝ) / ((q ^ α).totient : ℝ)) =
      (∑ α ∈ Icc 1 m, 1 / ((q ^ α).totient : ℝ)) - (m : ℝ) / ((q : ℝ) ^ m * ((q : ℝ) - 1)) := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega), mul_add, ih, sum_Icc_succ_top (by omega),
        Nat.totient_prime_pow hq (by omega), Nat.add_sub_cancel,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.one_le, Nat.cast_one, pow_succ]
      push_cast; field_simp [hqp.ne', hq1p.ne', pow_ne_zero k hqp.ne']; ring
  have hmul : ((q : ℝ) - 1) / q *
      (∑ α ∈ Icc 1 w, (α : ℝ) / (((q ^ α).totient : ℕ) : ℝ)) ≤ (q : ℝ) / ((q : ℝ) - 1) ^ 2 := by
    rw [hS w, sum_Icc_inv_totient_prime_pow hq w]
    have := mul_le_of_le_one_right (show (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) ^ 2 by positivity)
      (show (1 : ℝ) - 1 / (q : ℝ) ^ w ≤ 1 by
        linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ w by positivity])
    linarith [show (0 : ℝ) ≤ (w : ℝ) / ((q : ℝ) ^ w * ((q : ℝ) - 1)) by positivity]
  exact ((le_div_iff₀' (_root_.div_pos hq1p hqp)).mpr hmul).trans <|
    (by field_simp [hqp.ne', hq1p.ne'] : ((q : ℝ) / ((q : ℝ) - 1) ^ 2) / (((q : ℝ) - 1) / q) =
      (q : ℝ) ^ 2 / ((q : ℝ) - 1) ^ 3).trans_le (by
        rw [div_le_div_iff₀ (pow_pos hq1p 3) hqp]; nlinarith [sq_nonneg ((q : ℝ) - 1)])

/-- Exact double-sum identity: $\sum_{p \le x} \nu_q(p - 1)/p =
\sum_{\alpha = 1}^K \sum_{p \in \mathcal{P}_{q^\alpha}(x)} 1/p$ for
$\lfloor \log_q \lfloor x \rfloor_+ \rfloor \le K$. -/
theorem Nat.sum_primesLE_factorization_sub_one_div_eq {q : ℕ} (hq : q.Prime) (x : ℝ) {K : ℕ}
    (hK : Nat.log q ⌊x⌋₊ ≤ K) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (((p - 1).factorization q : ℝ) / (p : ℝ))) =
      ∑ α ∈ Icc 1 K, ∑ p ∈ Nat.primesCongrOne (q ^ α) x, (1 / (p : ℝ)) := by
  have hstep : ∀ p ∈ Nat.primesLE ⌊x⌋₊, (((p - 1).factorization q : ℝ) / (p : ℝ)) =
      ∑ α ∈ Icc 1 K, if q ^ α ∣ p - 1 then (1 / (p : ℝ)) else 0 := by
    intro p hp; rcases Nat.mem_primesLE.mp hp with ⟨hpx, hpr⟩
    have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpr.one_lt
    have he_le : (p - 1).factorization q ≤ K := by
      by_cases h0 : (p - 1).factorization q = 0
      · omega
      · exact (Nat.le_log_of_pow_le hq.one_lt ((Nat.le_of_dvd (Nat.pos_of_ne_zero hp1_ne)
          (Nat.ordProj_dvd (p - 1) q)).trans (by omega))).trans hK
    rw [← sum_filter, show (Icc 1 K).filter (fun α ↦ q ^ α ∣ p - 1) =
        Icc 1 ((p - 1).factorization q) by
      ext α; simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hp1_ne]; omega,
      sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  rw [sum_congr rfl hstep, sum_comm]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← sum_filter]; congr 1; ext p
  rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor]
  exact ⟨fun ⟨⟨hle, hpr⟩, hdvd⟩ ↦
      ⟨hpr, hle, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hdvd⟩).modEq⟩,
    fun ⟨hpr, hle, hmod⟩ ↦ ⟨⟨hle, hpr⟩, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
      (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2⟩⟩

/-- Geometric prime-power reciprocal asymptotic ($A > 0$, $x \ge e^e$,
$K \ge \lfloor \log_q \lfloor x \rfloor_+ \rfloor$):
$\bigl|\sum_{\alpha=1}^K \sum_{p \in \mathcal{P}_{q^\alpha}(x)} 1/p -
\frac{q}{(q - 1)^2} \log\log x\bigr| \le C (\frac{\log q}{q} + \frac{\log\log x}{(\log x)^A})$. -/
theorem Nat.exists_abs_sum_prime_pow_primesCongrOne_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (q : ℕ), q.Prime → ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x →
      ∀ (K : ℕ), Nat.log q ⌊x⌋₊ ≤ K →
        |(∑ α ∈ Icc 1 K, ∑ p ∈ Nat.primesCongrOne (q ^ α) x, (1 / (p : ℝ))) -
            ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * Real.log (Real.log x)| ≤
          C * (Real.log (q : ℝ) / (q : ℝ) + Real.log (Real.log x) / (Real.log x) ^ A) := by
  obtain ⟨C₁, hC₁, hSW⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le A hA
  let C : ℝ := max (16 * C₁) 440
  refine ⟨C, by positivity, fun q hq x hx K hK ↦ ?_⟩
  let f (α : ℕ) := ∑ p ∈ Nat.primesCongrOne (q ^ α) x, (1 / (p : ℝ))
  let g := (q : ℝ) / ((q : ℝ) - 1) ^ 2; let llx := Real.log (Real.log x)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqp : (0 : ℝ) < q := by linarith
  have hq1p : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hg_nn : 0 ≤ g := by dsimp [g]; positivity
  have hllx_pos : 0 < llx := lt_of_lt_of_le zero_lt_one (one_le_log_log_of_exp_exp hx)
  have hpowA_gt1 : 1 < (Real.log x) ^ A := Real.one_lt_rpow
    (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_one_le_log_of_exp_exp hx)) hA
  let M := ⌊(Real.log x) ^ A⌋₊; have hM1 : 1 ≤ M := Nat.floor_pos.mpr hpowA_gt1.le
  let w := Nat.log q M; let K' := max K w
  have hqw_le : ((q ^ w : ℕ) : ℝ) ≤ (Real.log x) ^ A :=
    (by exact_mod_cast Nat.pow_log_le_self q (by omega) : ((q ^ w : ℕ) : ℝ) ≤ M).trans
      (Nat.floor_le (by positivity))
  have hpowA_lt : (Real.log x) ^ A < ((q ^ (w + 1) : ℕ) : ℝ) := by
    have : (M : ℝ) + 1 ≤ ((q ^ (w + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self hq.one_lt M
    linarith [Nat.lt_floor_add_one ((Real.log x) ^ A)]
  have hsum_ext : (∑ α ∈ Icc 1 K, f α) = ∑ α ∈ Icc 1 K', f α :=
    sum_subset (Icc_subset_Icc_right (le_max_left K w)) fun α hα hnot ↦ by
      have hα_gt : K < α := by rw [mem_Icc] at hα hnot; omega
      have hfl : ⌊x⌋₊ < q ^ α := lt_of_lt_of_le (Nat.lt_pow_succ_log_self hq.one_lt ⌊x⌋₊)
        (Nat.pow_le_pow_right hq.pos (by omega))
      have hx_le : x ≤ ((q ^ α : ℕ) : ℝ) := by
        have : (⌊x⌋₊ : ℝ) + 1 ≤ ((q ^ α : ℕ) : ℝ) := by exact_mod_cast hfl
        linarith [Nat.lt_floor_add_one x]
      simp [f, Nat.primesCongrOne_eq_empty_of_le hx_le]
  have hpart : Icc 1 K' = Icc 1 w ∪ Icc (w + 1) K' := by
    ext α; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 w) (Icc (w + 1) K') :=
    disjoint_left.mpr fun α h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega
  have htail_geom : g * (1 / (q : ℝ) ^ w) ≤ 4 / (Real.log x) ^ A := by
    have hq_sq : (q : ℝ) ^ 2 / ((q : ℝ) - 1) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (pow_pos hq1p 2)]; nlinarith
    rw [show g * (1 / (q : ℝ) ^ w) = ((q : ℝ) ^ 2 / ((q : ℝ) - 1) ^ 2) / ((q ^ (w + 1) : ℕ) : ℝ) by
      dsimp [g]; rw [Nat.cast_pow]; field_simp [hqp.ne', hq1p.ne', pow_ne_zero w hqp.ne']
      rw [pow_succ]; ring]
    exact (div_le_div_of_nonneg_right hq_sq (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpowA_lt.le)
  have hmain_head : (∑ α ∈ Icc 1 w, llx / (((q ^ α).totient : ℕ) : ℝ)) =
      g * llx - g * (1 / (q : ℝ) ^ w) * llx := by
    rw [show (∑ α ∈ Icc 1 w, llx / (((q ^ α).totient : ℕ) : ℝ)) =
      llx * ∑ α ∈ Icc 1 w, 1 / (((q ^ α).totient : ℕ) : ℝ) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      sum_Icc_inv_totient_prime_pow hq w]; dsimp [g]; ring
  have hhead_err : |(∑ α ∈ Icc 1 w, f α) - ∑ α ∈ Icc 1 w, llx / (((q ^ α).totient : ℕ) : ℝ)| ≤
      (16 * C₁) * (Real.log (q : ℝ) / (q : ℝ)) := by
    rw [← sum_sub_distrib]
    have hinv_le : (∑ α ∈ Icc 1 w, 1 / (((q ^ α).totient : ℕ) : ℝ)) ≤ 4 / (q : ℝ) := by
      rw [sum_Icc_inv_totient_prime_pow hq w]
      refine (mul_le_of_le_one_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ w by positivity])).trans ?_
      rw [div_le_div_iff₀ (pow_pos hq1p 2) hqp]; nlinarith
    have hlogq := Real.half_le_log_two.trans (Real.log_le_log zero_lt_two hq2)
    calc _ ≤ ∑ α ∈ Icc 1 w, |f α - llx / (((q ^ α).totient : ℕ) : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ Icc 1 w, C₁ * (1 + Real.log ((q ^ α : ℕ) : ℝ)) / (((q ^ α).totient : ℕ) : ℝ) :=
          sum_le_sum fun α hα ↦ hSW (q ^ α) (Nat.one_le_pow α q hq.pos) x hx
            ((Nat.cast_le.mpr (Nat.pow_le_pow_right hq.pos (mem_Icc.mp hα).2)).trans hqw_le)
      _ = C₁ * (∑ α ∈ Icc 1 w, 1 / (((q ^ α).totient : ℕ) : ℝ)) +
            (C₁ * Real.log (q : ℝ)) * ∑ α ∈ Icc 1 w, (α : ℝ) / (((q ^ α).totient : ℕ) : ℝ) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun α _ ↦ by rw [Nat.cast_pow, Real.log_pow]; ring
      _ ≤ C₁ * (4 / (q : ℝ)) + (C₁ * Real.log (q : ℝ)) * (8 / (q : ℝ)) :=
          _root_.add_le_add (mul_le_mul_of_nonneg_left hinv_le hC₁.le)
            (mul_le_mul_of_nonneg_left (sum_Icc_mul_inv_totient_prime_pow_le hq w)
              (mul_nonneg hC₁.le (Real.log_natCast_nonneg q)))
      _ ≤ (16 * C₁) * (Real.log (q : ℝ) / (q : ℝ)) := by
          rw [show C₁ * (4 / (q : ℝ)) + (C₁ * Real.log (q : ℝ)) * (8 / (q : ℝ)) =
              (4 * C₁ + 8 * C₁ * Real.log (q : ℝ)) / q by ring,
            show (16 * C₁) * (Real.log (q : ℝ) / q) = (16 * C₁ * Real.log (q : ℝ)) / q by ring]
          exact div_le_div_of_nonneg_right (by nlinarith) hqp.le
  have htail_sum : (∑ α ∈ Icc (w + 1) K', f α) ≤ 436 * (llx / (Real.log x) ^ A) := by
    have hbt : (∑ α ∈ Icc (w + 1) K', f α) ≤
        (109 * llx) * ∑ α ∈ Icc (w + 1) K', 1 / (((q ^ α).totient : ℕ) : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun α _ ↦ ?_
      have h := Nat.sum_inv_primesMod_gt_le (Nat.one_le_pow α q hq.pos) 1 hx
      rw [Nat.primesMod_one_right, Nat.primesCongrOne_filter_gt] at h; exact h.trans_eq (by ring)
    have hdiff_sum : (∑ α ∈ Icc (w + 1) K', 1 / (((q ^ α).totient : ℕ) : ℝ)) ≤
        g * (1 / (q : ℝ) ^ w) := by
      have heq := sum_union hdisj (f := fun α : ℕ ↦ 1 / (((q ^ α).totient : ℕ) : ℝ))
      rw [← hpart, sum_Icc_inv_totient_prime_pow hq K', sum_Icc_inv_totient_prime_pow hq w] at heq
      have hnn : (0 : ℝ) ≤ g * (1 / (q : ℝ) ^ K') := by positivity
      dsimp [g] at heq hnn ⊢; linarith
    exact (hbt.trans (mul_le_mul_of_nonneg_left (hdiff_sum.trans htail_geom)
      (by positivity))).trans_eq (by ring)
  have htail_abs : |(∑ α ∈ Icc (w + 1) K', f α) - g * (1 / (q : ℝ) ^ w) * llx| ≤
      440 * (llx / (Real.log x) ^ A) := by
    have hnn : 0 ≤ ∑ α ∈ Icc (w + 1) K', f α :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
    have hgn : 0 ≤ g * (1 / (q : ℝ) ^ w) * llx := by positivity
    have htr : g * (1 / (q : ℝ) ^ w) * llx ≤ 4 * (llx / (Real.log x) ^ A) :=
      (mul_le_mul_of_nonneg_right htail_geom hllx_pos.le).trans_eq (by ring)
    have h1 := abs_sub (∑ α ∈ Icc (w + 1) K', f α) (g * (1 / (q : ℝ) ^ w) * llx)
    rw [abs_of_nonneg hnn, abs_of_nonneg hgn] at h1; linarith
  change |(∑ α ∈ Icc 1 K, f α) - g * llx| ≤ _
  rw [hsum_ext, hpart, sum_union hdisj,
    show (∑ α ∈ Icc 1 w, f α) + (∑ α ∈ Icc (w + 1) K', f α) - g * llx =
      ((∑ α ∈ Icc 1 w, f α) - ∑ α ∈ Icc 1 w, llx / (((q ^ α).totient : ℕ) : ℝ)) +
      ((∑ α ∈ Icc (w + 1) K', f α) - g * (1 / (q : ℝ) ^ w) * llx) by rw [hmain_head]; ring]
  calc _ ≤ (16 * C₁) * (Real.log (q : ℝ) / (q : ℝ)) + 440 * (llx / (Real.log x) ^ A) :=
        (abs_add_le _ _).trans (_root_.add_le_add hhead_err htail_abs)
    _ ≤ C * (Real.log (q : ℝ) / (q : ℝ)) + C * (llx / (Real.log x) ^ A) :=
        _root_.add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (div_nonneg (Real.log_natCast_nonneg q) hqp.le))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = C * (Real.log (q : ℝ) / (q : ℝ) + llx / (Real.log x) ^ A) := by ring

/-- Unconditional asymptotic for $\sum_{p \le x} \nu_q(p - 1)/p$ ($A > 0$, $x \ge e^e$):
$\bigl|\sum_{p \le x} \frac{\nu_q(p - 1)}{p} - \frac{q}{(q - 1)^2} \log\log x\bigr|
\le C (\frac{\log q}{q} + \frac{\log\log x}{(\log x)^A})$. -/
theorem Nat.exists_abs_sum_primesLE_factorization_sub_one_div_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (q : ℕ), q.Prime → ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (((p - 1).factorization q : ℝ) / (p : ℝ))) -
          ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * Real.log (Real.log x)| ≤
        C * (Real.log (q : ℝ) / (q : ℝ) + Real.log (Real.log x) / (Real.log x) ^ A) := by
  obtain ⟨C, hC, hmain⟩ := Nat.exists_abs_sum_prime_pow_primesCongrOne_sub_le A hA
  refine ⟨C, hC, fun q hq x hx ↦ ?_⟩
  rw [Nat.sum_primesLE_factorization_sub_one_div_eq hq x le_rfl]
  exact hmain q hq x hx (Nat.log q ⌊x⌋₊) le_rfl
