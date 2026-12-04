module

public import PaperLib.NumberTheory.Discrepancy.CosecantDedekind
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.Discrepancy.GoldenNormSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries

/-!
# Hyperbolic Fibonacci Cone Decomposition and Borda's Cosecant-Squared Asymptotic

Consecutive Fibonacci lattice identities, the hyperbolic simplicial-cone decomposition of the
Fibonacci congruence lattice $\Lambda^*(F_n, F_{n+1})$, Borda's exact asymptotic for the Fibonacci
cosecant-squared lattice sum (both parameterized by the golden norm series and unconditionally),
and the Binet logarithmic growth rate of Fibonacci numbers.

## Main declarations

- `NumberTheory.Discrepancy.isCoprime_fib_nat_succ`
- `NumberTheory.Discrepancy.fibBasisVec`, `fibBasisVec_def`, `fibBasisVec_fst`,
  `fibBasisVec_snd`, `fibBasisVec_zero`, `fibBasisVec_dvd_congruence`, `fibBasisVec_det`,
  `fibBasisVec_span_iff`, `fibBasisVec_coords_unique`
- `NumberTheory.Discrepancy.tendsto_fibCongruenceLattice_inv_sq_of_hasSum`
- `NumberTheory.Discrepancy.tendsto_cosecantSqLatticeSum_fib_of_hasSum`
- `NumberTheory.Discrepancy.tendsto_fibCongruenceLattice_inv_sq`
- `NumberTheory.Discrepancy.tendsto_cosecantSqLatticeSum_fib`
- `NumberTheory.Discrepancy.tendsto_log_fib_succ_div_nat`
-/

public section

open Finset Filter
open scoped Topology goldenRatio

namespace NumberTheory.Discrepancy

/-! ### Fibonacci lattice identities -/

section FibonacciLattice

/-- Consecutive Fibonacci numbers are coprime as integers. -/
theorem isCoprime_fib_nat_succ (n : ℕ) :
    IsCoprime (Nat.fib n : ℤ) (Nat.fib (n + 1) : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using Nat.fib_coprime_fib_succ n)

/-- The $k$-th signed Fibonacci lattice vector
$(F_{n+1-k}, (-1)^k F_k) \in \mathbb{Z} \times \mathbb{Z}$ associated with the congruence lattice
modulo $F_{n+1}$. -/
@[expose] def fibBasisVec (n k : ℕ) : ℤ × ℤ :=
  ((Nat.fib (n + 1 - k) : ℤ), (-1 : ℤ) ^ k * (Nat.fib k : ℤ))

/-- Definitional unfolding of `fibBasisVec`. -/
theorem fibBasisVec_def (n k : ℕ) :
    fibBasisVec n k = ((Nat.fib (n + 1 - k) : ℤ), (-1 : ℤ) ^ k * (Nat.fib k : ℤ)) := rfl

@[simp, grind =] theorem fibBasisVec_fst (n k : ℕ) :
    (fibBasisVec n k).1 = (Nat.fib (n + 1 - k) : ℤ) := rfl

@[simp, grind =] theorem fibBasisVec_snd (n k : ℕ) :
    (fibBasisVec n k).2 = (-1 : ℤ) ^ k * (Nat.fib k : ℤ) := rfl

@[simp, grind =] theorem fibBasisVec_zero (n : ℕ) :
    fibBasisVec n 0 = ((Nat.fib (n + 1) : ℤ), 0) := by simp [fibBasisVec]

private lemma fib_congruence_exact (n : ℕ) : ∀ k, 1 ≤ k → k ≤ n + 1 →
    (Nat.fib (n + 1 - k) : ℤ) + (-1 : ℤ) ^ k * (Nat.fib k : ℤ) * (Nat.fib n : ℤ) =
      (-1 : ℤ) ^ k * (Nat.fib (n + 1) : ℤ) * (Nat.fib (k - 1) : ℤ) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hkn
    match k with
    | 0 => omega
    | 1 => simp
    | 2 =>
      have hfib : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := Nat.fib_add_one (by omega)
      rw [show n + 1 - 2 = n - 1 by omega]
      simp only [Nat.reduceSub, Nat.fib_two, Nat.fib_one, Nat.cast_one,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul, mul_one]
      exact_mod_cast hfib.symm
    | m + 3 =>
      have ih1 := ih (m + 1) (by omega) (by omega) (by omega)
      have ih2 := ih (m + 2) (by omega) (by omega) (by omega)
      have hf1 : Nat.fib (n + 1 - (m + 1)) =
          Nat.fib (n + 1 - (m + 3)) + Nat.fib (n + 1 - (m + 2)) := by
        rw [show n + 1 - (m + 1) = (n + 1 - (m + 3)) + 2 by omega,
          show n + 1 - (m + 2) = (n + 1 - (m + 3)) + 1 by omega, Nat.fib_add_two]
      have hf2 := Nat.fib_add_two (n := m + 1); have hf3 := Nat.fib_add_two (n := m)
      have hp1 : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by rw [pow_succ]; ring
      have hp2 : (-1 : ℤ) ^ (m + 3) = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ, pow_succ]; ring
      rw [show m + 1 - 1 = m by omega] at ih1; rw [show m + 2 - 1 = m + 1 by omega] at ih2
      rw [show m + 3 - 1 = m + 2 by omega]; zify at hf1 hf2 hf3
      linear_combination ih1 - ih2 - hf1 + (-1 : ℤ) ^ (m + 1) * (Nat.fib n : ℤ) * hf2 -
        (-1 : ℤ) ^ (m + 1) * (Nat.fib (n + 1) : ℤ) * hf3 +
        ((Nat.fib (m + 2) : ℤ) * (Nat.fib n : ℤ) -
          (Nat.fib (n + 1) : ℤ) * (Nat.fib (m + 1) : ℤ)) * hp1 +
        ((Nat.fib (m + 3) : ℤ) * (Nat.fib n : ℤ) -
          (Nat.fib (n + 1) : ℤ) * (Nat.fib (m + 2) : ℤ)) * hp2

/-- For every $0 \le k \le n + 1$, the Fibonacci vector `fibBasisVec n k` lies in the congruence
lattice $\Lambda_n = \{v \in \mathbb{Z}^2 : F_{n+1} \mid v_1 + v_2 F_n\}$. -/
theorem fibBasisVec_dvd_congruence {n k : ℕ} (hk : k ≤ n + 1) :
    (Nat.fib (n + 1) : ℤ) ∣
      (fibBasisVec n k).1 + (fibBasisVec n k).2 * (Nat.fib n : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [fibBasisVec_fst, fibBasisVec_snd, fib_congruence_exact n k (Nat.pos_of_ne_zero hk0) hk]
    exact ⟨(-1 : ℤ) ^ k * (Nat.fib (k - 1) : ℤ), by ring⟩

private lemma fib_det_identity (m r : ℕ) :
    (Nat.fib (m + 2) : ℤ) * (Nat.fib (r + 2) : ℤ) - (Nat.fib m : ℤ) * (Nat.fib r : ℤ) =
      (Nat.fib (m + r + 2) : ℤ) := by
  have h1 : Nat.fib (m + r + 2) =
      Nat.fib (m + 1) * Nat.fib r + Nat.fib (m + 2) * Nat.fib (r + 1) := by
    simpa [show m + 1 + r + 1 = m + r + 2 by omega] using Nat.fib_add (m + 1) r
  have h2 := Nat.fib_add_two (n := m); have h3 := Nat.fib_add_two (n := r)
  zify at h1 h2 h3
  linear_combination -h1 + (Nat.fib r : ℤ) * h2 + (Nat.fib (m + 2) : ℤ) * h3

/-- Consecutive same-parity Fibonacci lattice vectors have determinant
$(-1)^r F_{n+1}$. -/
theorem fibBasisVec_det {n r : ℕ} (hr : r + 2 ≤ n + 1) :
    (fibBasisVec n r).1 * (fibBasisVec n (r + 2)).2 -
      (fibBasisVec n r).2 * (fibBasisVec n (r + 2)).1 =
    (-1 : ℤ) ^ r * (Nat.fib (n + 1) : ℤ) := by
  simp only [fibBasisVec_fst, fibBasisVec_snd,
    show (-1 : ℤ) ^ (r + 2) = (-1 : ℤ) ^ r by rw [pow_succ, pow_succ]; ring]
  have hid := fib_det_identity (n - 1 - r) r
  rw [show n - 1 - r + r + 2 = n + 1 by omega, show n - 1 - r + 2 = n + 1 - r by omega,
    show n - 1 - r = n + 1 - (r + 2) by omega] at hid
  linear_combination (-1 : ℤ) ^ r * hid

/-- Every consecutive same-parity pair `(fibBasisVec n r, fibBasisVec n (r + 2))` spans the
Fibonacci congruence lattice $\Lambda_n$ over $\mathbb{Z}$. -/
theorem fibBasisVec_span_iff {n r : ℕ} (hr : r + 2 ≤ n + 1) (v : ℤ × ℤ) :
    (Nat.fib (n + 1) : ℤ) ∣ v.1 + v.2 * (Nat.fib n : ℤ) ↔
      ∃ a b : ℤ, v = a • fibBasisVec n r + b • fibBasisVec n (r + 2) := by
  set u := fibBasisVec n r; set w := fibBasisVec n (r + 2); set F : ℤ := (Nat.fib (n + 1) : ℤ)
  obtain ⟨tu, htu⟩ := fibBasisVec_dvd_congruence (n := n) (k := r) (by omega)
  obtain ⟨tw, htw⟩ := fibBasisVec_dvd_congruence hr
  have hdet : u.1 * w.2 - u.2 * w.1 = (-1 : ℤ) ^ r * F := fibBasisVec_det hr
  have hFne : F ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos n)).ne'
  constructor
  · rintro ⟨tv, htv⟩
    set s : ℤ := (-1 : ℤ) ^ r
    have hs : s * s = 1 := by rw [← mul_pow]; simp
    have hn1 : (tv * w.2 - v.2 * tw) * F = v.1 * w.2 - v.2 * w.1 := by
      linear_combination -w.2 * htv + v.2 * htw
    have hn2 : (tu * v.2 - u.2 * tv) * F = u.1 * v.2 - u.2 * v.1 := by
      linear_combination -v.2 * htu + u.2 * htv
    refine ⟨s * (tv * w.2 - v.2 * tw), s * (tu * v.2 - u.2 * tv), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact (mul_right_cancel₀ hFne (by
        linear_combination s * u.1 * hn1 + s * w.1 * hn2 + s * v.1 * hdet + v.1 * F * hs)).symm
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact (mul_right_cancel₀ hFne (by
        linear_combination s * u.2 * hn1 + s * w.2 * hn2 + s * v.2 * hdet + v.2 * F * hs)).symm
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * tu + b * tw, by simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul]; linear_combination a * htu + b * htw⟩

/-- Uniqueness of coordinates in the $\mathbb{Z}$-basis `(fibBasisVec n r, fibBasisVec n (r + 2))`
of the Fibonacci congruence lattice. -/
theorem fibBasisVec_coords_unique {n r : ℕ} (hr : r + 2 ≤ n + 1) {a₁ b₁ a₂ b₂ : ℤ}
    (h : a₁ • fibBasisVec n r + b₁ • fibBasisVec n (r + 2) =
      a₂ • fibBasisVec n r + b₂ • fibBasisVec n (r + 2)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  set u := fibBasisVec n r; set w := fibBasisVec n (r + 2)
  have hDne : u.1 * w.2 - u.2 * w.1 ≠ 0 := by
    rw [fibBasisVec_det hr]
    exact mul_ne_zero (pow_ne_zero r (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos n)).ne')
  have h1 : a₁ * u.1 + b₁ * w.1 = a₂ * u.1 + b₂ * w.1 := by
    simpa [smul_eq_mul] using congrArg Prod.fst h
  have h2 : a₁ * u.2 + b₁ * w.2 = a₂ * u.2 + b₂ * w.2 := by
    simpa [smul_eq_mul] using congrArg Prod.snd h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination w.2 * h1 - w.1 * h2 : (a₁ - a₂) * _ = 0)).resolve_right hDne),
    sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination u.1 * h2 - u.2 * h1 : (b₁ - b₂) * _ = 0)).resolve_right hDne)⟩

end FibonacciLattice

/-! ### Binet bounds and logarithmic growth -/

section BinetGrowth

private lemma inv_goldenRatio_sq_lt_half : (φ ^ 2)⁻¹ < (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ) < φ ^ 2 := by rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio]
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith

private lemma fib_binet_bounds {M m : ℕ} (hm : M ≤ m) :
    (1 - (φ ^ 2)⁻¹ ^ M) * (φ ^ m / Real.sqrt 5) ≤ (Nat.fib m : ℝ) ∧
      (Nat.fib m : ℝ) ≤ (1 + (φ ^ 2)⁻¹ ^ M) * (φ ^ m / Real.sqrt 5) := by
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hrpos : 0 ≤ (φ ^ 2)⁻¹ := by positivity
  have hdiv : ψ / φ = -(φ ^ 2)⁻¹ := by
    rw [show ψ = -φ⁻¹ by linarith [Real.inv_goldenRatio]]; field_simp [hφpos.ne']
  have habs : |(ψ / φ) ^ m| ≤ (φ ^ 2)⁻¹ ^ M := by
    rw [hdiv, abs_pow, abs_neg, abs_of_nonneg hrpos]
    exact pow_le_pow_of_le_one hrpos (by linarith [inv_goldenRatio_sq_lt_half]) hm
  have hbin : (Nat.fib m : ℝ) = (1 - (ψ / φ) ^ m) * (φ ^ m / Real.sqrt 5) := by
    rw [Real.coe_fib_eq, sub_mul, one_mul, div_pow ψ φ m, div_mul_div_comm,
      mul_comm (ψ ^ m), mul_div_mul_left _ _ (pow_ne_zero m hφpos.ne'), ← sub_div]
  rw [hbin]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp habs).2]) (by positivity),
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp habs).1]) (by positivity)⟩

/-- Binet logarithmic growth rate of Fibonacci numbers:
$\lim_{n \to \infty} \frac{\log F_{n+1}}{n} = \log \varphi$. -/
theorem tendsto_log_fib_succ_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.fib (n + 1) : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.log Real.goldenRatio)) := by
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h_shift : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ Real.log φ + c / (n : ℝ)) atTop (𝓝 (Real.log φ)) := fun c ↦ by
    simpa using (tendsto_const_nhds (x := Real.log φ)).add
      ((tendsto_const_nhds (x := c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h_shift (Real.log ((1 / 2) * (φ / Real.sqrt 5))))
    (h_shift (Real.log ((3 / 2) * (φ / Real.sqrt 5)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h12 : (1 / 2 : ℝ) ≤ 1 - (φ ^ 2)⁻¹ ^ 1 := by
      rw [pow_one]; linarith [inv_goldenRatio_sq_lt_half]
    have hlow : (1 / 2) * (φ / Real.sqrt 5) * φ ^ n ≤ (Nat.fib (n + 1) : ℝ) :=
      (by rw [pow_succ]; ring : _ = (1 / 2) * (φ ^ (n + 1) / Real.sqrt 5)).trans_le
        ((mul_le_mul_of_nonneg_right h12 (by positivity)).trans
          (fib_binet_bounds (M := 1) (m := n + 1) (by omega)).1)
    have hlog := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by positivity) (pow_ne_zero n hφpos.ne'), Real.log_pow] at hlog
    rw [le_div_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h32 : 1 + (φ ^ 2)⁻¹ ^ 1 ≤ (3 / 2 : ℝ) := by
      rw [pow_one]; linarith [inv_goldenRatio_sq_lt_half]
    have hup : (Nat.fib (n + 1) : ℝ) ≤ (3 / 2) * (φ / Real.sqrt 5) * φ ^ n :=
      ((fib_binet_bounds (M := 1) (m := n + 1) (by omega)).2.trans
        (mul_le_mul_of_nonneg_right h32 (by positivity))).trans_eq (by rw [pow_succ]; ring)
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))) hup
    rw [Real.log_mul (by positivity) (pow_ne_zero n hφpos.ne'), Real.log_pow] at hlog
    rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']; linarith

end BinetGrowth

/-! ### Hyperbolic cone decomposition and Borda's Fibonacci asymptotic -/

section HyperbolicCones

private noncomputable abbrev invSqZ (v : ℤ × ℤ) : ℝ := (1 : ℝ) / ((v.1 : ℝ) ^ 2 * (v.2 : ℝ) ^ 2)

private noncomputable abbrev invSqN (v : ℕ × ℕ) : ℝ := (1 : ℝ) / ((v.1 : ℝ) ^ 2 * (v.2 : ℝ) ^ 2)

private abbrev detZ (u v : ℕ × ℕ) : ℤ := (u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ)

private noncomputable abbrev goldenTerm (p : ℕ × ℕ) : ℝ :=
  (1 : ℝ) / (((p.1 + 1 : ℕ) : ℝ) ^ 2 + 3 * ((p.1 + 1 : ℕ) : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) ^ 2

private def fullCongrSet (p : ℤ) (q : ℕ) : Set (ℤ × ℤ) :=
  {k | k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ (q : ℤ) ∣ k.1 + k.2 * p}

private def multCongrSet (q : ℕ) : Set (ℤ × ℤ) :=
  {k | k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ (q : ℤ) ∣ k.1 ∧ (q : ℤ) ∣ k.2}

private def posCongrSet (p : ℤ) (q : ℕ) : Set (ℕ × ℕ) :=
  {v | 0 < v.1 ∧ 0 < v.2 ∧ (q : ℤ) ∣ (v.1 : ℤ) + (v.2 : ℤ) * p}

private noncomputable def doubleMultConst : ℝ :=
  ∑' m : {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0}, invSqZ (m.1.1, m.2.1)

private lemma summable_nonzero_int_prod_inv_sq :
    Summable fun m : {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} ↦ invSqZ (m.1.1, m.2.1) := by
  have hZ : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else 1 / (m : ℝ) ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr Nat.one_lt_two
    exact ⟨hnat.congr_atTop (by filter_upwards [eventually_ge_atTop 1] with n hn
                                simp [Nat.ne_of_gt hn]),
      hnat.congr_atTop (by filter_upwards [eventually_ge_atTop 1] with n hn
                           simp [neg_ne_zero.mpr (show (n : ℤ) ≠ 0 by omega)])⟩
  have h1 : Summable fun m : {m : ℤ // m ≠ 0} ↦ ‖(1 : ℝ) / (m.1 : ℝ) ^ 2‖ :=
    ((hZ.subtype (fun m : ℤ ↦ m ≠ 0)).congr fun m ↦ by simp [m.2]).congr fun _ ↦
      (Real.norm_of_nonneg (by positivity)).symm
  exact (summable_mul_of_summable_norm h1 h1).congr fun _ ↦ by dsimp [invSqZ]; ring

private lemma multCongrSet_tsum {q : ℕ} (hq : 0 < q) :
    Summable (fun k : multCongrSet q ↦ invSqZ k.1) ∧
      ∑' k : multCongrSet q, invSqZ k.1 = doubleMultConst / (q : ℝ) ^ 4 := by
  have hqZ : (q : ℤ) ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv_ne : ∀ {x : ℤ}, x ≠ 0 → (q : ℤ) ∣ x → x / (q : ℤ) ≠ 0 := fun hx hd h0 ↦
    hx (by have := Int.mul_ediv_cancel' hd; rw [h0, mul_zero] at this; exact this.symm)
  let e : ({m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0}) ≃ multCongrSet q :=
    { toFun := fun m ↦ ⟨((q : ℤ) * m.1.1, (q : ℤ) * m.2.1),
        ⟨mul_ne_zero hqZ m.1.2, mul_ne_zero hqZ m.2.2, dvd_mul_right _ _, dvd_mul_right _ _⟩⟩
      invFun := fun k ↦ ⟨⟨k.1.1 / (q : ℤ), hdiv_ne k.2.1 k.2.2.2.1⟩,
        ⟨k.1.2 / (q : ℤ), hdiv_ne k.2.2.1 k.2.2.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> dsimp <;> exact Int.mul_ediv_cancel_left _ hqZ
      right_inv := fun ⟨⟨_, _⟩, hk⟩ ↦ Subtype.ext (Prod.ext
        (Int.mul_ediv_cancel' hk.2.2.1) (Int.mul_ediv_cancel' hk.2.2.2)) }
  have hcomp : ∀ m, invSqZ (e m).1 = (1 / (q : ℝ) ^ 4) * invSqZ (m.1.1, m.2.1) := fun m ↦ by
    dsimp [e, invSqZ]; push_cast; field_simp [hqR]
  refine ⟨e.summable_iff.mp ((summable_nonzero_int_prod_inv_sq.mul_left _).congr fun m ↦
    (hcomp m).symm), ?_⟩
  rw [← e.tsum_eq, tsum_congr hcomp, tsum_mul_left, doubleMultConst]; ring

private lemma fullCongr_tsum_eq {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime p (q : ℤ)) :
    Summable (fun k : fullCongrSet p q ↦ invSqZ k.1) ∧
      ∑' k : fullCongrSet p q, invSqZ k.1 =
        (∑' k : nonMultCongruenceLattice p q, invSqZ k.1) + doubleMultConst / (q : ℝ) ^ 4 := by
  have hunion : fullCongrSet p q = nonMultCongruenceLattice p q ∪ multCongrSet q := by
    ext ⟨k₁, k₂⟩
    simp only [fullCongrSet, multCongrSet, Set.mem_union, Set.mem_ofPred_eq,
      mem_nonMultCongruenceLattice]
    constructor
    · rintro ⟨h1, h2, hdvd⟩; by_cases hq1 : (q : ℤ) ∣ k₁
      · exact Or.inr ⟨h1, h2, hq1, hcop.symm.dvd_of_dvd_mul_right
          (by simpa [mul_comm] using (dvd_add_right hq1).mp hdvd)⟩
      · exact Or.inl ⟨h1, h2, hq1,
          fun hq2 ↦ hq1 ((dvd_add_left (dvd_mul_of_dvd_left hq2 p)).mp hdvd), hdvd⟩
    · rintro (⟨h1, h2, _, _, hdvd⟩ | ⟨h1, h2, hq1, hq2⟩)
      · exact ⟨h1, h2, hdvd⟩
      · exact ⟨h1, h2, dvd_add hq1 (dvd_mul_of_dvd_left hq2 p)⟩
  have hdisj : Disjoint (nonMultCongruenceLattice p q) (multCongrSet q) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_nonMultCongruenceLattice.mp h1).2.2.1 h2.2.2.1
  have hs1 : HasSum (invSqZ ∘ Subtype.val : nonMultCongruenceLattice p q → ℝ)
      (∑' k : nonMultCongruenceLattice p q, invSqZ k.1) :=
    (summable_nonMultCongruenceLattice_inv_sq hq hcop).hasSum
  have ⟨hs2, heq2⟩ := multCongrSet_tsum hq
  have hhas := hs1.add_disjoint hdisj
    (hs2.hasSum : HasSum (invSqZ ∘ Subtype.val : multCongrSet q → ℝ) _)
  rw [← hunion] at hhas
  exact ⟨hhas.summable, hhas.tsum_eq.trans (by rw [heq2])⟩

private lemma fullCongr_tsum_eq_two_mul_pos {p : ℤ} {q : ℕ}
    (hsum : Summable fun k : fullCongrSet p q ↦ invSqZ k.1) :
    Summable (fun v : posCongrSet p q ↦ invSqN v.1) ∧
      Summable (fun v : posCongrSet (-p) q ↦ invSqN v.1) ∧
      ∑' k : fullCongrSet p q, invSqZ k.1 =
        2 * ((∑' v : posCongrSet p q, invSqN v.1) + (∑' v : posCongrSet (-p) q, invSqN v.1)) := by
  let e : (Bool × (posCongrSet p q ⊕ posCongrSet (-p) q)) ≃ fullCongrSet p q :=
    { toFun := fun
        | (false, Sum.inl ⟨⟨a, b⟩, ha, hb, hd⟩) => ⟨(a, b), by omega, by omega, hd⟩
        | (true, Sum.inl ⟨⟨a, b⟩, ha, hb, hd⟩) => ⟨(-(a : ℤ), -(b : ℤ)), by omega, by omega, by
            obtain ⟨t, ht⟩ := hd; exact ⟨-t, by dsimp at ht ⊢; linear_combination -ht⟩⟩
        | (false, Sum.inr ⟨⟨a, b⟩, ha, hb, hd⟩) => ⟨(a, -(b : ℤ)), by omega, by omega, by
            obtain ⟨t, ht⟩ := hd; exact ⟨t, by dsimp at ht ⊢; linear_combination ht⟩⟩
        | (true, Sum.inr ⟨⟨a, b⟩, ha, hb, hd⟩) => ⟨(-(a : ℤ), b), by omega, by omega, by
            obtain ⟨t, ht⟩ := hd; exact ⟨-t, by dsimp at ht ⊢; linear_combination -ht⟩⟩
      invFun := fun ⟨⟨k₁, k₂⟩, h1ne, h2ne, hd⟩ ↦
        if h1 : 0 < k₁ then
          if h2 : 0 < k₂ then (false, Sum.inl ⟨(k₁.toNat, k₂.toNat), by omega, by omega, by
            rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]⟩)
          else (false, Sum.inr ⟨(k₁.toNat, (-k₂).toNat), by omega, by omega, by
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
            obtain ⟨t, ht⟩ := hd; exact ⟨t, by dsimp at ht ⊢; linear_combination ht⟩⟩)
        else
          if h2 : 0 < k₂ then (true, Sum.inr ⟨((-k₁).toNat, k₂.toNat), by omega, by omega, by
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
            obtain ⟨t, ht⟩ := hd; exact ⟨-t, by dsimp at ht ⊢; linear_combination -ht⟩⟩)
          else (true, Sum.inl ⟨((-k₁).toNat, (-k₂).toNat), by omega, by omega, by
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
            obtain ⟨t, ht⟩ := hd; exact ⟨-t, by dsimp at ht ⊢; linear_combination -ht⟩⟩)
      left_inv := fun x ↦ by
        rcases x with ⟨false | true, ⟨⟨a, b⟩, ha, hb, _⟩ | ⟨⟨a, b⟩, ha, hb, _⟩⟩ <;>
          dsimp only at ha hb ⊢ <;>
          first
          | (rw [dite_eq_left (by omega), dite_eq_left (by omega)]; simp)
          | (rw [dite_eq_left (by omega), dite_eq_right (by omega)]; simp)
          | (rw [dite_eq_right (by omega), dite_eq_right (by omega)]; simp)
          | (rw [dite_eq_right (by omega), dite_eq_left (by omega)]; simp)
      right_inv := fun ⟨⟨k₁, k₂⟩, h1ne, h2ne, _⟩ ↦ by
        dsimp only at h1ne h2ne ⊢
        split_ifs with h1 h2 h2 <;> apply Subtype.ext <;> apply Prod.ext <;> dsimp only <;> omega }
  let g : posCongrSet p q ⊕ posCongrSet (-p) q → ℝ :=
    Sum.elim (fun v ↦ invSqN v.1) (fun v ↦ invSqN v.1)
  have hcomp : ∀ x, invSqZ (e x).1 = g x.2 := by
    rintro ⟨false | true, ⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩⟩ <;> dsimp [e, g, invSqZ, invSqN] <;>
      push_cast <;> ring
  have hsum_e : Summable (fun x : Bool × (posCongrSet p q ⊕ posCongrSet (-p) q) ↦ g x.2) :=
    (e.summable_iff.mpr hsum).congr hcomp
  have hsum_g : Summable g :=
    hsum_e.comp_injective (i := fun y ↦ (false, y)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hs_pos : Summable (g ∘ Sum.inl) := hsum_g.comp_injective Sum.inl_injective
  have hs_neg : Summable (g ∘ Sum.inr) := hsum_g.comp_injective Sum.inr_injective
  refine ⟨hs_pos, hs_neg, ?_⟩
  rw [← e.tsum_eq, tsum_congr hcomp, hsum_e.tsum_prod' (fun _ ↦ hsum_g), tsum_bool,
    Summable.tsum_sum hs_pos hs_neg]
  dsimp [g]; ring

private def fanMap (w : ℕ → ℕ × ℕ) (i : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let a := x.1 + 1; let b := if i = 0 then x.2 + 1 else x.2
  (a * (w i).1 + b * (w (i + 1)).1, a * (w i).2 + b * (w (i + 1)).2)

private lemma fan_det_pos {L F : ℕ} {w : ℕ → ℕ × ℕ} (hF : 0 < F) (hw0 : w 0 = (F, 0))
    (hw_pos : ∀ i, 0 < i → i < L → 0 < (w i).1 ∧ 0 < (w i).2)
    (hw_det : ∀ i < L, detZ (w i) (w (i + 1)) = (F : ℤ)) :
    ∀ i j, i < j → j ≤ L → (0 : ℤ) < detZ (w i) (w j) := by
  intro i j; induction j with
  | zero => omega
  | succ j ih =>
    intro hij hjL
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · rw [hw_det i (by omega)]; exact_mod_cast hF
    · have ih' := ih hlt (by omega)
      have hwi1 : (0 : ℤ) < ((w i).1 : ℤ) := by
        rcases eq_or_ne i 0 with rfl | hi0
        · rw [hw0]; exact_mod_cast hF
        · exact_mod_cast (hw_pos i (Nat.pos_of_ne_zero hi0) (by omega)).1
      have hwj1 : (0 : ℤ) < ((w j).1 : ℤ) :=
        Nat.cast_pos.mpr (hw_pos j (by omega) (by omega)).1
      have hid : ((w j).1 : ℤ) * detZ (w i) (w (j + 1)) =
          ((w (j + 1)).1 : ℤ) * detZ (w i) (w j) + ((w i).1 : ℤ) * (F : ℤ) := by
        dsimp [detZ]; linear_combination ((w i).1 : ℤ) * hw_det j (by omega)
      have h1 := mul_nonneg (Nat.cast_nonneg ((w (j + 1)).1)) ih'.le
      have h2 := mul_pos hwi1 (Nat.cast_pos.mpr hF)
      exact pos_of_mul_pos_right (by linarith : (0 : ℤ) < _) hwj1.le

private lemma fan_bijective {L F : ℕ} {p : ℤ} {w : ℕ → ℕ × ℕ}
    (hL : 2 ≤ L) (hF : 0 < F) (hw0 : w 0 = (F, 0)) (hwL : w L = (0, F))
    (hw_pos : ∀ i, 0 < i → i < L → 0 < (w i).1 ∧ 0 < (w i).2)
    (hw_mem : ∀ i ≤ L, (F : ℤ) ∣ ((w i).1 : ℤ) + ((w i).2 : ℤ) * p)
    (hw_det : ∀ i < L, detZ (w i) (w (i + 1)) = (F : ℤ)) :
    ∃ hmem : ∀ x : Fin L × ℕ × ℕ, fanMap w x.1.1 x.2 ∈ posCongrSet p F,
      Function.Bijective fun x : Fin L × ℕ × ℕ ↦
        (⟨fanMap w x.1.1 x.2, hmem x⟩ : posCongrSet p F) := by
  classical
  have hdet_pos := fan_det_pos hF hw0 hw_pos hw_det
  have hFposZ : (0 : ℤ) < (F : ℤ) := Nat.cast_pos.mpr hF
  have hmem : ∀ x : Fin L × ℕ × ℕ, fanMap w x.1.1 x.2 ∈ posCongrSet p F := by
    rintro ⟨⟨i, hi⟩, a0, b0⟩
    have hpos12 : 0 < (fanMap w i (a0, b0)).1 ∧ 0 < (fanMap w i (a0, b0)).2 := by
      dsimp only [fanMap]; rcases eq_or_ne i 0 with rfl | hi0
      · rw [hw0]; dsimp only; have hw1 := hw_pos 1 (by omega) (by omega)
        exact ⟨Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) hF) _,
          Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hw1.2)⟩
      · have hwi := hw_pos i (Nat.pos_of_ne_zero hi0) hi
        exact ⟨Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) hwi.1) _,
          Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) hwi.2) _⟩
    obtain ⟨t1, ht1⟩ := hw_mem i (by omega); obtain ⟨t2, ht2⟩ := hw_mem (i + 1) (by omega)
    set aZ : ℤ := (a0 : ℤ) + 1; set bZ : ℤ := if i = 0 then (b0 : ℤ) + 1 else (b0 : ℤ)
    refine ⟨hpos12.1, hpos12.2, aZ * t1 + bZ * t2, ?_⟩
    dsimp only [fanMap]; push_cast; linear_combination aZ * ht1 + bZ * ht2
  refine ⟨hmem, ?_, ?_⟩
  · rintro ⟨⟨i₁, hi₁⟩, a₁, b₁⟩ ⟨⟨i₂, hi₂⟩, a₂, b₂⟩ heq
    have hv_eq : fanMap w i₁ (a₁, b₁) = fanMap w i₂ (a₂, b₂) := congrArg Subtype.val heq
    set v := fanMap w i₁ (a₁, b₁); have hv1 : 0 < v.1 := (hmem (⟨i₁, hi₁⟩, a₁, b₁)).1
    have hcross : ∀ i j, i < j → j ≤ L → detZ (w i) v ≤ 0 → detZ (w j) v < 0 := by
      intro i j hij hjL hci
      have hwi1 : (0 : ℤ) < ((w i).1 : ℤ) := by
        rcases eq_or_ne i 0 with rfl | hi0
        · rw [hw0]; exact hFposZ
        · exact_mod_cast (hw_pos i (Nat.pos_of_ne_zero hi0) (by omega)).1
      have hpos := mul_pos (Nat.cast_pos.mpr hv1) (hdet_pos i j hij hjL)
      have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ((w j).1)) hci
      have hid : (v.1 : ℤ) * detZ (w i) (w j) =
          ((w j).1 : ℤ) * detZ (w i) v - ((w i).1 : ℤ) * detZ (w j) v := by dsimp [detZ]; ring
      exact neg_of_mul_neg_right (by linarith : ((w i).1 : ℤ) * detZ (w j) v < 0) hwi1.le
    have hcalc : ∀ i (hi : i < L) a0 b0, fanMap w i (a0, b0) = v →
        detZ (w i) v = ((if i = 0 then b0 + 1 else b0 : ℕ) : ℤ) * (F : ℤ) ∧
        detZ (w (i + 1)) v = -(((a0 + 1 : ℕ) : ℤ) * (F : ℤ)) := fun i hi a0 b0 hv ↦ by
      have hv1e : (v.1 : ℤ) = ((a0 + 1 : ℕ) : ℤ) * ((w i).1 : ℤ) +
          ((if i = 0 then b0 + 1 else b0 : ℕ) : ℤ) * ((w (i + 1)).1 : ℤ) := by
        rw [← hv]; dsimp only [fanMap]; exact_mod_cast rfl
      have hv2e : (v.2 : ℤ) = ((a0 + 1 : ℕ) : ℤ) * ((w i).2 : ℤ) +
          ((if i = 0 then b0 + 1 else b0 : ℕ) : ℤ) * ((w (i + 1)).2 : ℤ) := by
        rw [← hv]; dsimp only [fanMap]; exact_mod_cast rfl
      dsimp only [detZ] at *
      exact ⟨by linear_combination ((w i).1 : ℤ) * hv2e - ((w i).2 : ℤ) * hv1e +
          ((if i = 0 then b0 + 1 else b0 : ℕ) : ℤ) * hw_det i hi,
        by linear_combination ((w (i + 1)).1 : ℤ) * hv2e - ((w (i + 1)).2 : ℤ) * hv1e -
          ((a0 + 1 : ℕ) : ℤ) * hw_det i hi⟩
    have hc1 := hcalc i₁ hi₁ a₁ b₁ rfl; have hc2 := hcalc i₂ hi₂ a₂ b₂ hv_eq.symm
    have hlt_absurd : ∀ (r s ar bs : ℕ), r < s → s < L →
        detZ (w (r + 1)) v = -(((ar + 1 : ℕ) : ℤ) * (F : ℤ)) →
        detZ (w s) v = (bs : ℤ) * (F : ℤ) → False := fun r s ar bs hrs hsL hr hs ↦ by
      have hneg : detZ (w (r + 1)) v < 0 := by
        rw [hr]; have : (0 : ℤ) < ((ar + 1 : ℕ) : ℤ) * (F : ℤ) := by positivity
        linarith
      have hnegs : detZ (w s) v < 0 := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hrs) with rfl | hlt'
        · exact hneg
        · exact hcross (r + 1) s hlt' (by omega) hneg.le
      have hnns : (0 : ℤ) ≤ detZ (w s) v := by rw [hs]; positivity
      linarith
    have hi_eq : i₁ = i₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_absurd i₁ i₂ a₁ _ hlt hi₂ hc1.2 hc2.1
      · exact hlt_absurd i₂ i₁ a₂ _ hgt hi₁ hc2.2 hc1.1
    subst hi_eq
    have hb_eq := mul_right_cancel₀ hFposZ.ne' (hc1.1.symm.trans hc2.1)
    have ha_eq := mul_right_cancel₀ hFposZ.ne' (neg_inj.mp (hc1.2.symm.trans hc2.2))
    have ha_nat : a₁ = a₂ := by omega
    have hb_nat : b₁ = b₂ := by split_ifs at hb_eq <;> omega
    subst ha_nat; subst hb_nat; rfl
  · rintro ⟨⟨k₁, k₂⟩, hk1, hk2, hkdvd⟩; dsimp only at hk1 hk2 hkdvd
    have hk1Z : (0 : ℤ) < (k₁ : ℤ) := Nat.cast_pos.mpr hk1
    have hk2Z : (0 : ℤ) < (k₂ : ℤ) := Nat.cast_pos.mpr hk2
    have hex : ∃ j, j ≤ L ∧ detZ (w j) (k₁, k₂) < 0 :=
      ⟨L, le_rfl, by dsimp [detZ]; rw [hwL]; simp only [Nat.cast_zero, zero_mul, zero_sub,
        neg_lt_zero]; exact mul_pos hFposZ hk1Z⟩
    have hj_spec := Nat.find_spec hex
    have hj0 : 0 < Nat.find hex := by
      by_contra h0; have hlt := hj_spec.2; dsimp [detZ] at hlt
      rw [show Nat.find hex = 0 by omega, hw0] at hlt
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hlt; linarith [mul_pos hFposZ hk2Z]
    let i := Nat.find hex - 1; have hiL : i < L := by omega
    have hci_nn : 0 ≤ detZ (w i) (k₁, k₂) := by
      by_contra hlt; exact Nat.find_min hex (show i < Nat.find hex by omega) ⟨by omega, by linarith⟩
    have hci1_neg : detZ (w (i + 1)) (k₁, k₂) < 0 := by
      rw [show i + 1 = Nat.find hex by omega]; exact hj_spec.2
    have hdvd_cross : ∀ r ≤ L, (F : ℤ) ∣ detZ (w r) (k₁, k₂) := fun r hr ↦ by
      obtain ⟨tr, htr⟩ := hw_mem r hr; obtain ⟨tk, htk⟩ := hkdvd
      exact ⟨tr * (k₂ : ℤ) - ((w r).2 : ℤ) * tk, by
        dsimp [detZ]; linear_combination (k₂ : ℤ) * htr - ((w r).2 : ℤ) * htk⟩
    obtain ⟨bZ, hbZ⟩ := hdvd_cross i (by omega)
    obtain ⟨aZ, haZ⟩ := dvd_neg.mpr (hdvd_cross (i + 1) (by omega))
    have hbZ_nn : 0 ≤ bZ := by nlinarith
    have haZ_pos : 0 < aZ := by nlinarith
    have hb0_pos : i = 0 → 0 < bZ := fun hi0 ↦ by
      dsimp [detZ] at hbZ; rw [hi0, hw0] at hbZ
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hbZ
      exact pos_of_mul_pos_right (hbZ ▸ mul_pos hFposZ hk2Z) hFposZ.le
    let a0 : ℕ := (aZ - 1).toNat; let b0 : ℕ := if i = 0 then (bZ - 1).toNat else bZ.toNat
    have ha_eq : (a0 : ℤ) + 1 = aZ := by dsimp [a0]; omega
    have hb_eq : (if i = 0 then (b0 : ℤ) + 1 else (b0 : ℤ)) = bZ := by
      dsimp [b0]; split_ifs with h0
      · have := hb0_pos h0; omega
      · omega
    refine ⟨(⟨i, hiL⟩, a0, b0), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact_mod_cast mul_right_cancel₀ hFposZ.ne'
        (show ((fanMap w i (a0, b0)).1 : ℤ) * (F : ℤ) = (k₁ : ℤ) * (F : ℤ) by
          dsimp only [fanMap, detZ] at haZ hbZ ⊢; push_cast; rw [ha_eq, hb_eq]
          linear_combination ((w i).1 : ℤ) * (-haZ) + ((w (i + 1)).1 : ℤ) * (-hbZ) +
            (k₁ : ℤ) * hw_det i hiL)
    · exact_mod_cast mul_right_cancel₀ hFposZ.ne'
        (show ((fanMap w i (a0, b0)).2 : ℤ) * (F : ℤ) = (k₂ : ℤ) * (F : ℤ) by
          dsimp only [fanMap, detZ] at haZ hbZ ⊢; push_cast; rw [ha_eq, hb_eq]
          linear_combination ((w i).2 : ℤ) * (-haZ) + ((w (i + 1)).2 : ℤ) * (-hbZ) +
            (k₂ : ℤ) * hw_det i hiL)

private lemma tsum_posCongrSet_eq_fan_sum {L F : ℕ} {p : ℤ} {w : ℕ → ℕ × ℕ}
    (hL : 2 ≤ L) (hF : 0 < F) (hw0 : w 0 = (F, 0)) (hwL : w L = (0, F))
    (hw_pos : ∀ i, 0 < i → i < L → 0 < (w i).1 ∧ 0 < (w i).2)
    (hw_mem : ∀ i ≤ L, (F : ℤ) ∣ ((w i).1 : ℤ) + ((w i).2 : ℤ) * p)
    (hw_det : ∀ i < L, detZ (w i) (w (i + 1)) = (F : ℤ))
    (hsum : Summable fun v : posCongrSet p F ↦ invSqN v.1) :
    ∑' v : posCongrSet p F, invSqN v.1 =
      ∑ i ∈ Finset.range L, ∑' x : ℕ × ℕ, invSqN (fanMap w i x) := by
  obtain ⟨_, hbij⟩ := fan_bijective hL hF hw0 hwL hw_pos hw_mem hw_det
  let e := Equiv.ofBijective _ hbij
  have hsum_e : Summable fun x : Fin L × ℕ × ℕ ↦ invSqN (fanMap w x.1.1 x.2) :=
    e.summable_iff.mpr hsum
  have hsum_fiber : ∀ i : Fin L, Summable fun x : ℕ × ℕ ↦ invSqN (fanMap w i.1 x) := fun i ↦
    hsum_e.comp_injective (i := fun x ↦ (i, x)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [← e.tsum_eq]
  change ∑' x : Fin L × ℕ × ℕ, invSqN (fanMap w x.1.1 x.2) = _
  rw [hsum_e.tsum_prod' hsum_fiber, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ∑' c : ℕ × ℕ, invSqN (fanMap w i c)) L

private def fibFanEven (n i : ℕ) : ℕ × ℕ :=
  if i < n / 2 + 1 then (Nat.fib (n + 1 - 2 * i), Nat.fib (2 * i)) else (0, Nat.fib (n + 1))

private def fibFanOdd (n i : ℕ) : ℕ × ℕ :=
  if i = 0 then (Nat.fib (n + 1), 0)
  else if i < (n + 1) / 2 + 1 then (Nat.fib (n + 2 - 2 * i), Nat.fib (2 * i - 1))
  else (0, Nat.fib (n + 1))

private noncomputable def fibConeSum (n k : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, invSqN ((p.1 + 1) * Nat.fib (n + 1 - k) + p.2 * Nat.fib (n - 1 - k),
    (p.1 + 1) * Nat.fib k + p.2 * Nat.fib (k + 2))

private noncomputable def boundaryRefSum : ℝ :=
  ∑' p : ℕ × ℕ, invSqN (p.1 + 1, max p.2 1)

private lemma summable_boundaryRef :
    Summable fun p : ℕ × ℕ ↦ invSqN (p.1 + 1, max p.2 1) := by
  have h1 : Summable fun a : ℕ ↦ ‖(1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2‖ :=
    ((Real.summable_nat_pow_inv.mpr Nat.one_lt_two).comp_injective
      (add_left_injective 1)).congr fun a ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; simp [one_div]
  have h2 : Summable fun b : ℕ ↦ ‖(1 : ℝ) / ((max b 1 : ℕ) : ℝ) ^ 2‖ := by
    refine ((Real.summable_nat_pow_inv.mpr Nat.one_lt_two).congr_atTop ?_).congr fun b ↦
      (Real.norm_of_nonneg (by positivity)).symm
    filter_upwards [eventually_ge_atTop 1] with b hb; simp [one_div, max_eq_left hb]
  exact (summable_mul_of_summable_norm h1 h2).congr fun _ ↦ by dsimp [invSqN]; ring

private lemma boundary_tsum_le {n : ℕ} {f : ℕ × ℕ → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ (9 / (Nat.fib (n + 1) : ℝ) ^ 2) * invSqN (x.1 + 1, max x.2 1)) :
    ∑' x : ℕ × ℕ, f x ≤ 9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 := by
  have hs := summable_boundaryRef.mul_left (9 / (Nat.fib (n + 1) : ℝ) ^ 2)
  exact ((Summable.of_nonneg_of_le hnn hle hs).tsum_le_tsum hle hs).trans_eq
    (by rw [tsum_mul_left, boundaryRefSum]; ring)

private lemma boundary_lower_cone_le (n m : ℕ) :
    ∑' x : ℕ × ℕ, invSqN ((x.1 + 1) * Nat.fib (n + 1) + (x.2 + 1) * m, x.2 + 1) ≤
      9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 := by
  have hFpos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))
  refine boundary_tsum_le (fun _ ↦ by positivity) fun x ↦ ?_
  have h1 : ((x.1 + 1 : ℕ) : ℝ) * (Nat.fib (n + 1) : ℝ) ≤
      (((x.1 + 1) * Nat.fib (n + 1) + (x.2 + 1) * m : ℕ) : ℝ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ((x.2 + 1) * m)]
  have h2 : ((max x.2 1 : ℕ) : ℝ) ≤ ((x.2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : max x.2 1 ≤ x.2 + 1)
  have hprod : ((x.1 + 1 : ℕ) : ℝ) ^ 2 * (Nat.fib (n + 1) : ℝ) ^ 2 * ((max x.2 1 : ℕ) : ℝ) ^ 2 ≤
      ((((x.1 + 1) * Nat.fib (n + 1) + (x.2 + 1) * m : ℕ) : ℝ) ^ 2) * (((x.2 + 1 : ℕ) : ℝ) ^ 2) :=
    mul_le_mul (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2)
      (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)
  dsimp only [invSqN]
  calc _ ≤ 1 / (((x.1 + 1 : ℕ) : ℝ) ^ 2 * (Nat.fib (n + 1) : ℝ) ^ 2 *
          ((max x.2 1 : ℕ) : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hprod
    _ ≤ 9 / (((x.1 + 1 : ℕ) : ℝ) ^ 2 * (Nat.fib (n + 1) : ℝ) ^ 2 *
          ((max x.2 1 : ℕ) : ℝ) ^ 2) := by gcongr; norm_num
    _ = _ := by ring

private lemma boundary_upper_cone_le {n m : ℕ} (hn : 2 ≤ n) (hm : Nat.fib (n - 1) ≤ m) :
    ∑' x : ℕ × ℕ, invSqN (x.1 + 1, (x.1 + 1) * m + x.2 * Nat.fib (n + 1)) ≤
      9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 := by
  have hFpos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))
  have h3_nat : Nat.fib (n + 1) ≤ 3 * m := by
    have h1 := Nat.fib_add_one (n := n) (by omega)
    have h2 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
      simpa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] using
        Nat.fib_add_two (n := n - 2)
    have h3 := Nat.fib_mono (show n - 2 ≤ n - 1 by omega); omega
  have h3 : (Nat.fib (n + 1) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h3_nat
  refine boundary_tsum_le (fun _ ↦ by positivity) fun x ↦ ?_
  have hlow : (Nat.fib (n + 1) : ℝ) / 3 * ((max x.2 1 : ℕ) : ℝ) ≤
      (((x.1 + 1) * m + x.2 * Nat.fib (n + 1) : ℕ) : ℝ) := by
    rcases eq_or_ne x.2 0 with hx2 | hx2
    · rw [hx2]; simp only [Nat.max_eq_right (Nat.zero_le 1), Nat.cast_one, mul_one,
        zero_mul, add_zero, Nat.cast_mul]
      have hx1 : (1 : ℝ) ≤ ((x.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos x.1
      nlinarith
    · rw [max_eq_left (Nat.pos_of_ne_zero hx2)]; push_cast
      nlinarith [show (0 : ℝ) ≤ ((x.1 + 1 : ℕ) : ℝ) * (m : ℝ) by positivity]
  have hden := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 2)
    (show (0 : ℝ) ≤ ((x.1 + 1 : ℕ) : ℝ) ^ 2 by positivity)
  dsimp only [invSqN]
  calc _ ≤ 1 / (((x.1 + 1 : ℕ) : ℝ) ^ 2 *
          ((Nat.fib (n + 1) : ℝ) / 3 * ((max x.2 1 : ℕ) : ℝ)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hden
    _ = _ := by field_simp [hFpos.ne']; ring

private lemma fib_one_or_two {m : ℕ} (h : m = 1 ∨ m = 2) : Nat.fib m = 1 := by
  rcases h with rfl | rfl <;> rfl

private lemma sum_range_split {L : ℕ} (hL : 2 ≤ L) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range L, f i = f 0 + f (L - 1) + ∑ i ∈ Finset.Icc 1 (L - 2), f i := by
  have hset : Finset.range L = insert 0 (insert (L - 1) (Finset.Icc 1 (L - 2))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]; ring

private lemma fibFanEven_sum {n : ℕ} (hn : 4 ≤ n)
    (hs : Summable fun v : posCongrSet (Nat.fib n : ℤ) (Nat.fib (n + 1)) ↦ invSqN v.1) :
    ∑' v : posCongrSet (Nat.fib n : ℤ) (Nat.fib (n + 1)), invSqN v.1 =
      ∑ i ∈ Finset.range (n / 2 + 1), ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanEven n) i x) := by
  refine tsum_posCongrSet_eq_fan_sum (by omega) (Nat.fib_pos.mpr (Nat.succ_pos n))
    (by simp [fibFanEven]) (by simp [fibFanEven]) ?_ ?_ ?_ hs
  · intro i hi0 hiL; simp only [fibFanEven, ite_eq_left hiL]
    exact ⟨Nat.fib_pos.mpr (by omega), Nat.fib_pos.mpr (by omega)⟩
  · intro i hiL; by_cases hlt : i < n / 2 + 1
    · simp only [fibFanEven, ite_eq_left hlt]
      simpa only [fibBasisVec_fst, fibBasisVec_snd, pow_mul, neg_one_sq, one_pow, one_mul] using
        fibBasisVec_dvd_congruence (n := n) (k := 2 * i) (by omega)
    · simp only [fibFanEven, ite_eq_right hlt]; exact ⟨(Nat.fib n : ℤ), by ring⟩
  · intro i hiL; dsimp [detZ]; by_cases hlt : i + 1 < n / 2 + 1
    · simp only [fibFanEven, ite_eq_left hiL, ite_eq_left hlt]
      have hd := fibBasisVec_det (n := n) (r := 2 * i) (by omega)
      have hev2 : (-1 : ℤ) ^ (2 * i + 2) = 1 := by
        rw [show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul]; norm_num
      simp only [fibBasisVec_fst, fibBasisVec_snd, pow_mul, neg_one_sq, one_pow, one_mul,
        show 2 * (i + 1) = 2 * i + 2 by omega] at hd ⊢
      rw [hev2, one_mul] at hd; exact hd
    · simp only [fibFanEven, ite_eq_left hiL, ite_eq_right hlt]
      rw [fib_one_or_two (by omega : n + 1 - 2 * i = 1 ∨ n + 1 - 2 * i = 2)]; simp

private lemma fibFanOdd_sum {n : ℕ} (hn : 4 ≤ n)
    (hs : Summable fun v : posCongrSet (-(Nat.fib n : ℤ)) (Nat.fib (n + 1)) ↦ invSqN v.1) :
    ∑' v : posCongrSet (-(Nat.fib n : ℤ)) (Nat.fib (n + 1)), invSqN v.1 =
      ∑ i ∈ Finset.range ((n + 1) / 2 + 1), ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanOdd n) i x) := by
  refine tsum_posCongrSet_eq_fan_sum (by omega) (Nat.fib_pos.mpr (Nat.succ_pos n))
    (by simp [fibFanOdd]) (by simp [fibFanOdd]) ?_ ?_ ?_ hs
  · intro i hi0 hiL; simp only [fibFanOdd, ite_eq_right hi0.ne', ite_eq_left hiL]
    exact ⟨Nat.fib_pos.mpr (by omega), Nat.fib_pos.mpr (by omega)⟩
  · intro i hiL; rcases eq_or_ne i 0 with rfl | hi0
    · simp [fibFanOdd]
    · by_cases hlt : i < (n + 1) / 2 + 1
      · simp only [fibFanOdd, ite_eq_right hi0, ite_eq_left hlt]
        have hd := fibBasisVec_dvd_congruence (n := n) (k := 2 * i - 1) (by omega)
        have hodd : (-1 : ℤ) ^ (2 * i - 1) = -1 :=
          (show Odd (2 * i - 1) from ⟨i - 1, by omega⟩).neg_one_pow
        simp only [fibBasisVec_fst, fibBasisVec_snd, hodd, neg_one_mul] at hd
        rw [show n + 1 - (2 * i - 1) = n + 2 - 2 * i by omega] at hd
        simpa [mul_neg, neg_mul] using hd
      · simp only [fibFanOdd, ite_eq_right hi0, ite_eq_right hlt]; exact ⟨-(Nat.fib n : ℤ), by ring⟩
  · intro i hiL; dsimp [detZ]; rcases eq_or_ne i 0 with rfl | hi0
    · simp only [fibFanOdd, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
        show 1 < (n + 1) / 2 + 1 by omega]; simp
    · by_cases hlt : i + 1 < (n + 1) / 2 + 1
      · simp only [fibFanOdd, ite_eq_right hi0, ite_eq_left hiL,
          ite_eq_right (Nat.succ_ne_zero i), ite_eq_left hlt]
        have hd := fibBasisVec_det (n := n) (r := 2 * i - 1) (by omega)
        have hodd : (-1 : ℤ) ^ (2 * i - 1) = -1 :=
          (show Odd (2 * i - 1) from ⟨i - 1, by omega⟩).neg_one_pow
        have hodd2 : (-1 : ℤ) ^ (2 * i - 1 + 2) = -1 := by rw [pow_succ, pow_succ, hodd]; ring
        simp only [fibBasisVec_fst, fibBasisVec_snd, hodd, hodd2, neg_one_mul] at hd
        rw [show n + 1 - (2 * i - 1) = n + 2 - 2 * i by omega,
          show n + 1 - (2 * i - 1 + 2) = n + 2 - 2 * (i + 1) by omega,
          show 2 * i - 1 + 2 = 2 * (i + 1) - 1 by omega] at hd
        linear_combination -hd
      · simp only [fibFanOdd, ite_eq_right hi0, ite_eq_left hiL,
          ite_eq_right (Nat.succ_ne_zero i), ite_eq_right hlt]
        rw [fib_one_or_two (by omega : n + 2 - 2 * i = 1 ∨ n + 2 - 2 * i = 2)]; simp

private lemma fib_posCongr_decomp {n : ℕ} (hn : 4 ≤ n)
    (hs_pos : Summable fun v : posCongrSet (Nat.fib n : ℤ) (Nat.fib (n + 1)) ↦ invSqN v.1)
    (hs_neg : Summable fun v : posCongrSet (-(Nat.fib n : ℤ)) (Nat.fib (n + 1)) ↦ invSqN v.1) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ 36 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 ∧
      (∑' v : posCongrSet (Nat.fib n : ℤ) (Nat.fib (n + 1)), invSqN v.1) +
        (∑' v : posCongrSet (-(Nat.fib n : ℤ)) (Nat.fib (n + 1)), invSqN v.1) =
      (∑ k ∈ Finset.Icc 1 (n - 2), fibConeSum n k) + B := by
  rw [fibFanEven_sum hn hs_pos, fibFanOdd_sum hn hs_neg,
    sum_range_split (by omega), sum_range_split (by omega)]
  set B1 := ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanEven n) 0 x)
  set B2 := ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanEven n) (n / 2) x)
  set B3 := ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanOdd n) 0 x)
  set B4 := ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanOdd n) ((n + 1) / 2) x)
  have hB1 : B1 ≤ 9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 :=
    (tsum_congr fun x ↦ by
      simp [fanMap, fibFanEven, show 1 < n / 2 + 1 by omega,
        show n + 1 - 2 = n - 1 by omega]).trans_le (boundary_lower_cone_le n (Nat.fib (n - 1)))
  have hB3 : B3 ≤ 9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 :=
    (tsum_congr fun x ↦ by
      simp [fanMap, fibFanOdd, show 1 < (n + 1) / 2 + 1 by omega]).trans_le
      (boundary_lower_cone_le n (Nat.fib n))
  have hB2 : B2 ≤ 9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 :=
    (tsum_congr fun x ↦ by
      have h1 := fib_one_or_two (by omega : n + 1 - 2 * (n / 2) = 1 ∨ n + 1 - 2 * (n / 2) = 2)
      simp [fanMap, fibFanEven, h1, show n / 2 ≠ 0 by omega]).trans_le
      (boundary_upper_cone_le (n := n) (m := Nat.fib (2 * (n / 2)))
        (by omega) (Nat.fib_mono (by omega)))
  have hB4 : B4 ≤ 9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 :=
    (tsum_congr fun x ↦ by
      have h1 := fib_one_or_two
        (by omega : n + 2 - 2 * ((n + 1) / 2) = 1 ∨ n + 2 - 2 * ((n + 1) / 2) = 2)
      simp [fanMap, fibFanOdd, h1, show (n + 1) / 2 ≠ 0 by omega]).trans_le
      (boundary_upper_cone_le (n := n) (m := Nat.fib (2 * ((n + 1) / 2) - 1))
        (by omega) (Nat.fib_mono (by omega)))
  have hint_even : ∑ i ∈ Finset.Icc 1 (n / 2 + 1 - 2),
        ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanEven n) i x) =
      ∑ k ∈ (Finset.Icc 1 (n - 2)).filter Even, fibConeSum n k := by
    refine Finset.sum_bij (fun i _ ↦ 2 * i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩⟩
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk; obtain ⟨m, hm⟩ := hk.2
      exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hi
      exact tsum_congr fun x ↦ by
        simp only [fanMap, fibFanEven, ite_eq_right (show i ≠ 0 by omega),
          ite_eq_left (show i < n / 2 + 1 by omega), ite_eq_left (show i + 1 < n / 2 + 1 by omega),
          show 2 * (i + 1) = 2 * i + 2 by omega, show n + 1 - (2 * i + 2) = n - 1 - 2 * i by omega]
  have hint_odd : ∑ i ∈ Finset.Icc 1 ((n + 1) / 2 + 1 - 2),
        ∑' x : ℕ × ℕ, invSqN (fanMap (fibFanOdd n) i x) =
      ∑ k ∈ (Finset.Icc 1 (n - 2)).filter (fun k ↦ ¬ Even k), fibConeSum n k := by
    refine Finset.sum_bij (fun i _ ↦ 2 * i - 1) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun k hk ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hodd : k % 2 = 1 := by
        rcases Nat.even_or_odd k with hev | ⟨m, hm⟩
        · exact absurd hev hk.2
        · omega
      exact ⟨(k + 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hi
      exact tsum_congr fun x ↦ by
        simp only [fanMap, fibFanOdd, ite_eq_right (show i ≠ 0 by omega),
          ite_eq_left (show i < (n + 1) / 2 + 1 by omega), ite_eq_right (Nat.succ_ne_zero i),
          ite_eq_left (show i + 1 < (n + 1) / 2 + 1 by omega),
          show n + 2 - 2 * i = n + 1 - (2 * i - 1) by omega,
          show n + 2 - 2 * (i + 1) = n - 1 - (2 * i - 1) by omega,
          show 2 * (i + 1) - 1 = 2 * i - 1 + 2 by omega]
  refine ⟨B1 + B2 + B3 + B4,
    add_nonneg (add_nonneg (add_nonneg (tsum_nonneg fun _ ↦ by positivity)
      (tsum_nonneg fun _ ↦ by positivity)) (tsum_nonneg fun _ ↦ by positivity))
      (tsum_nonneg fun _ ↦ by positivity),
    by linarith [show 9 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 * 4 =
      36 * boundaryRefSum / (Nat.fib (n + 1) : ℝ) ^ 2 by ring], ?_⟩
  rw [show n / 2 + 1 - 1 = n / 2 by omega, show (n + 1) / 2 + 1 - 1 = (n + 1) / 2 by omega,
    hint_even, hint_odd]
  linear_combination Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - 2)) Even (fibConeSum n)

private lemma goldenRatio_cone_prod (x y : ℝ) :
    (x * φ ^ 2 + y) * (x + y * φ ^ 2) = φ ^ 2 * (x ^ 2 + 3 * x * y + y ^ 2) := by
  have hφ2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ4 : φ ^ 4 + 1 = 3 * φ ^ 2 := by
    calc φ ^ 4 + 1 = (φ + 1) ^ 2 + 1 := by rw [← hφ2]; ring
      _ = 3 * (φ + 1) := by linarith [hφ2]
      _ = 3 * φ ^ 2 := by rw [hφ2]
  linear_combination x * y * hφ4

private lemma fibCone_pointwise_bounds {M n k : ℕ} (hM : 1 ≤ M) (hk1 : M ≤ k)
    (hk2 : k + M + 1 ≤ n) (p : ℕ × ℕ) :
    let ε := (φ ^ 2)⁻¹ ^ M
    let t := (Nat.fib (n + 1) : ℝ) ^ 2 *
      invSqN ((p.1 + 1) * Nat.fib (n + 1 - k) + p.2 * Nat.fib (n - 1 - k),
        (p.1 + 1) * Nat.fib k + p.2 * Nat.fib (k + 2))
    5 * ((1 - ε) / (1 + ε) ^ 2) ^ 2 * goldenTerm p ≤ t ∧
      t ≤ 5 * ((1 + ε) / (1 - ε) ^ 2) ^ 2 * goldenTerm p := by
  intro ε t
  have hε_lt : ε < 1 / 2 := (pow_le_pow_of_le_one (by positivity)
    (by linarith [inv_goldenRatio_sq_lt_half]) hM).trans_lt (by
      simpa using inv_goldenRatio_sq_lt_half)
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by positivity
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hF := fib_binet_bounds (M := M) (m := n + 1) (by omega)
  have hf1 := fib_binet_bounds (M := M) (m := n + 1 - k) (by omega)
  have hf2 := fib_binet_bounds (M := M) (m := n - 1 - k) (by omega)
  have hf3 := fib_binet_bounds (M := M) (m := k) (by omega)
  have hf4 := fib_binet_bounds (M := M) (m := k + 2) (by omega)
  set x : ℝ := ((p.1 + 1 : ℕ) : ℝ); set y : ℝ := (p.2 : ℝ); set Q : ℝ := x ^ 2 + 3 * x * y + y ^ 2
  have hx : 0 < x := by positivity
  have hy : 0 ≤ y := by positivity
  have hQ : 0 < Q := by positivity
  have hpow1 : φ ^ (n + 1 - k) = φ ^ (n - 1 - k) * φ ^ 2 := by
    rw [← pow_add, show n - 1 - k + 2 = n + 1 - k by omega]
  have hpow2 : φ ^ (k + 2) = φ ^ k * φ ^ 2 := pow_add φ k 2
  have hpow3 : φ ^ (n - 1 - k) * φ ^ k * φ ^ 2 = φ ^ (n + 1) := by
    rw [← pow_add, ← pow_add, show n - 1 - k + k + 2 = n + 1 by omega]
  set k1 : ℝ := (((p.1 + 1) * Nat.fib (n + 1 - k) + p.2 * Nat.fib (n - 1 - k) : ℕ) : ℝ)
  set k2 : ℝ := (((p.1 + 1) * Nat.fib k + p.2 * Nat.fib (k + 2) : ℕ) : ℝ)
  have hk1_eq : k1 = x * (Nat.fib (n + 1 - k) : ℝ) + y * (Nat.fib (n - 1 - k) : ℝ) := by
    dsimp [k1, x, y]; push_cast; ring
  have hk2_eq : k2 = x * (Nat.fib k : ℝ) + y * (Nat.fib (k + 2) : ℝ) := by
    dsimp [k2, x, y]; push_cast; ring
  have hk1_lo : (1 - ε) * (φ ^ (n - 1 - k) / Real.sqrt 5) * (x * φ ^ 2 + y) ≤ k1 := by
    rw [hk1_eq]; exact (by rw [hpow1]; ring : _ = _).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hf1.1 hx.le) (mul_le_mul_of_nonneg_left hf2.1 hy))
  have hk1_hi : k1 ≤ (1 + ε) * (φ ^ (n - 1 - k) / Real.sqrt 5) * (x * φ ^ 2 + y) := by
    rw [hk1_eq]; exact (add_le_add (mul_le_mul_of_nonneg_left hf1.2 hx.le)
      (mul_le_mul_of_nonneg_left hf2.2 hy)).trans_eq (by rw [hpow1]; ring)
  have hk2_lo : (1 - ε) * (φ ^ k / Real.sqrt 5) * (x + y * φ ^ 2) ≤ k2 := by
    rw [hk2_eq]; exact (by rw [hpow2]; ring : _ = _).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hf3.1 hx.le) (mul_le_mul_of_nonneg_left hf4.1 hy))
  have hk2_hi : k2 ≤ (1 + ε) * (φ ^ k / Real.sqrt 5) * (x + y * φ ^ 2) := by
    rw [hk2_eq]; exact (add_le_add (mul_le_mul_of_nonneg_left hf3.2 hx.le)
      (mul_le_mul_of_nonneg_left hf4.2 hy)).trans_eq (by rw [hpow2]; ring)
  have hprod_id : ∀ c : ℝ, c ^ 2 * (φ ^ (n + 1) / 5) * Q =
      (c * (φ ^ (n - 1 - k) / Real.sqrt 5) * (x * φ ^ 2 + y)) *
        (c * (φ ^ k / Real.sqrt 5) * (x + y * φ ^ 2)) := fun c ↦ by
    have hqprod := goldenRatio_cone_prod x y
    calc c ^ 2 * (φ ^ (n + 1) / 5) * Q
        = c ^ 2 * ((φ ^ (n - 1 - k) * φ ^ k) / (Real.sqrt 5 * Real.sqrt 5)) *
            (φ ^ 2 * (x ^ 2 + 3 * x * y + y ^ 2)) := by rw [← hpow3, hsq5_sq]; dsimp [Q]; ring
      _ = _ := by rw [← hqprod]; ring
  have hprod_lo : (1 - ε) ^ 2 * (φ ^ (n + 1) / 5) * Q ≤ k1 * k2 := by
    rw [hprod_id (1 - ε)]
    exact mul_le_mul hk1_lo hk2_lo (by positivity) (le_trans (by positivity) hk1_lo)
  have hprod_hi : k1 * k2 ≤ (1 + ε) ^ 2 * (φ ^ (n + 1) / 5) * Q := by
    rw [hprod_id (1 + ε)]; exact mul_le_mul hk1_hi hk2_hi (by positivity) (by positivity)
  have hk1k2_pos : 0 < k1 * k2 := lt_of_lt_of_le (by positivity) hprod_lo
  have hterm_eq : t = ((Nat.fib (n + 1) : ℝ) / (k1 * k2)) ^ 2 := by
    dsimp [t, invSqN, k1, k2]; rw [div_pow, mul_pow]; ring
  have hφn1 : φ ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hφpos.ne'
  have hgt_eq : goldenTerm p = 1 / Q ^ 2 := rfl
  rw [hterm_eq, hgt_eq]
  constructor
  · have hratio := (div_le_div_of_nonneg_right hF.1
      (show (0 : ℝ) ≤ (1 + ε) ^ 2 * (φ ^ (n + 1) / 5) * Q by positivity)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk1k2_pos hprod_hi)
    calc 5 * ((1 - ε) / (1 + ε) ^ 2) ^ 2 * (1 / Q ^ 2)
        = (((1 - ε) * (φ ^ (n + 1) / Real.sqrt 5)) /
            ((1 + ε) ^ 2 * (φ ^ (n + 1) / 5) * Q)) ^ 2 := by
          field_simp [hsq5.ne', hφn1, h1p.ne', hQ.ne']; rw [sq (Real.sqrt 5), hsq5_sq]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio 2
  · have hratio := (div_le_div_of_nonneg_left (Nat.cast_nonneg (Nat.fib (n + 1)))
      (show (0 : ℝ) < (1 - ε) ^ 2 * (φ ^ (n + 1) / 5) * Q by positivity) hprod_lo).trans
        (div_le_div_of_nonneg_right hF.2 (by positivity))
    calc ((Nat.fib (n + 1) : ℝ) / (k1 * k2)) ^ 2
        ≤ (((1 + ε) * (φ ^ (n + 1) / Real.sqrt 5)) /
            ((1 - ε) ^ 2 * (φ ^ (n + 1) / 5) * Q)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio 2
      _ = _ := by
          field_simp [hsq5.ne', hφn1, h1m.ne', hQ.ne']; rw [sq (Real.sqrt 5), hsq5_sq]

private lemma fibConeSum_binet_bounds {S : ℝ} (hS : HasSum goldenTerm S)
    {M n k : ℕ} (hM : 1 ≤ M) (hk1 : M ≤ k) (hk2 : k + M + 1 ≤ n) :
    let ε := (φ ^ 2)⁻¹ ^ M
    5 * ((1 - ε) / (1 + ε) ^ 2) ^ 2 * S ≤ (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k ∧
      (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k ≤ 5 * ((1 + ε) / (1 - ε) ^ 2) ^ 2 * S := by
  intro ε
  have hs_lo := hS.summable.mul_left (5 * ((1 - ε) / (1 + ε) ^ 2) ^ 2)
  have hs_hi := hS.summable.mul_left (5 * ((1 + ε) / (1 - ε) ^ 2) ^ 2)
  have hs_term : Summable fun p : ℕ × ℕ ↦ (Nat.fib (n + 1) : ℝ) ^ 2 *
      invSqN ((p.1 + 1) * Nat.fib (n + 1 - k) + p.2 * Nat.fib (n - 1 - k),
        (p.1 + 1) * Nat.fib k + p.2 * Nat.fib (k + 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun p ↦ (fibCone_pointwise_bounds hM hk1 hk2 p).2) hs_hi
  rw [fibConeSum, ← tsum_mul_left]
  exact ⟨(by rw [tsum_mul_left, hS.tsum_eq] : _ = ∑' p, _ * goldenTerm p).trans_le
      (hs_lo.tsum_le_tsum (fun p ↦ (fibCone_pointwise_bounds hM hk1 hk2 p).1) hs_term),
    (hs_term.tsum_le_tsum (fun p ↦ (fibCone_pointwise_bounds hM hk1 hk2 p).2) hs_hi).trans_eq
      (by rw [tsum_mul_left, hS.tsum_eq])⟩

private lemma fibCongr_sandwich {S : ℝ} (hS : HasSum goldenTerm S)
    {M n : ℕ} (hM : 1 ≤ M) (hn4 : 4 ≤ n) (hnM : 2 * M + 2 ≤ n) :
    let L := ((1 - (φ ^ 2)⁻¹ ^ M) / (1 + (φ ^ 2)⁻¹ ^ M) ^ 2) ^ 2
    let U := ((1 + (φ ^ 2)⁻¹ ^ M) / (1 - (φ ^ 2)⁻¹ ^ M) ^ 2) ^ 2
    let U1 := ((1 + (φ ^ 2)⁻¹ ^ 1) / (1 - (φ ^ 2)⁻¹ ^ 1) ^ 2) ^ 2
    let a := ((Nat.fib (n + 1) : ℝ) ^ 2 / ((n : ℝ) * Real.pi ^ 4)) *
      ∑' k : nonMultCongruenceLattice (Nat.fib n : ℤ) (Nat.fib (n + 1)), invSqZ k.1
    (10 / Real.pi ^ 4) * S * L -
        (20 * (M : ℝ) * L * S + doubleMultConst) / ((n : ℝ) * Real.pi ^ 4) ≤ a ∧
      a ≤ (10 / Real.pi ^ 4) * S * U +
        (20 * (M : ℝ) * U1 * S + 72 * boundaryRefSum) / ((n : ℝ) * Real.pi ^ 4) := by
  intro L U U1 a
  have hS_nn : 0 ≤ S := hS.tsum_eq ▸ tsum_nonneg fun _ ↦ by positivity
  have hdm_nn : 0 ≤ doubleMultConst := tsum_nonneg fun _ ↦ by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  have hFnat : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  have hFpos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := Nat.cast_pos.mpr hFnat
  have ⟨hs_full, hfull_eq⟩ := fullCongr_tsum_eq hFnat (isCoprime_fib_nat_succ n)
  have ⟨hs_pos, hs_neg, hquad_eq⟩ := fullCongr_tsum_eq_two_mul_pos hs_full
  obtain ⟨B, hB_nn, hB_le, hdecomp⟩ := fib_posCongr_decomp hn4 hs_pos hs_neg
  have hnm : ∑' k : nonMultCongruenceLattice (Nat.fib n : ℤ) (Nat.fib (n + 1)), invSqZ k.1 =
      2 * ((∑ k ∈ Finset.Icc 1 (n - 2), fibConeSum n k) + B) -
        doubleMultConst / (Nat.fib (n + 1) : ℝ) ^ 4 := by linarith
  set mid := Finset.Icc M (n - 1 - M); set all := Finset.Icc 1 (n - 2)
  have hsub : mid ⊆ all := fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
  have hmid_card : mid.card = n - 2 * M := by rw [Nat.card_Icc]; omega
  have hsdiff_card : (all \ mid).card = 2 * M - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc, hmid_card]; omega
  have hsplit : ∑ k ∈ all, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k =
      (∑ k ∈ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k) +
        (∑ k ∈ all \ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k) :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hmid_lo : ((n : ℝ) - 2 * (M : ℝ)) * (5 * L * S) ≤
      ∑ k ∈ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k := by
    rw [show (n : ℝ) - 2 * (M : ℝ) = ((n - 2 * M : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    exact (by rw [Finset.sum_const, hmid_card, nsmul_eq_mul] :
      _ = ∑ _k ∈ mid, (5 * L * S)).trans_le (Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact (fibConeSum_binet_bounds hS hM hk.1 (by omega)).1)
  have hmid_hi : ∑ k ∈ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k ≤
      (n : ℝ) * (5 * U * S) := by
    calc ∑ k ∈ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k
        ≤ ∑ _k ∈ mid, (5 * U * S) := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Icc] at hk; exact (fibConeSum_binet_bounds hS hM hk.1 (by omega)).2
      _ = ((n - 2 * M : ℕ) : ℝ) * (5 * U * S) := by rw [Finset.sum_const, hmid_card, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (5 * U * S) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n (2 * M)) (by positivity)
  have hsdiff_nn : 0 ≤ ∑ k ∈ all \ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  have hsdiff_hi : ∑ k ∈ all \ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k ≤
      2 * (M : ℝ) * (5 * U1 * S) := by
    calc ∑ k ∈ all \ mid, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k
        ≤ ∑ _k ∈ all \ mid, (5 * U1 * S) := Finset.sum_le_sum fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1
          exact (fibConeSum_binet_bounds hS le_rfl hk'.1 (by omega)).2
      _ = ((2 * M - 2 : ℕ) : ℝ) * (5 * U1 * S) := by
          rw [Finset.sum_const, hsdiff_card, nsmul_eq_mul]
      _ ≤ 2 * (M : ℝ) * (5 * U1 * S) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : 2 * M - 2 ≤ 2 * M)) (by positivity)
  have han_eq : a = (2 / ((n : ℝ) * Real.pi ^ 4)) *
        (∑ k ∈ all, (Nat.fib (n + 1) : ℝ) ^ 2 * fibConeSum n k) +
        (2 / ((n : ℝ) * Real.pi ^ 4)) * ((Nat.fib (n + 1) : ℝ) ^ 2 * B) -
        doubleMultConst / ((n : ℝ) * Real.pi ^ 4 * (Nat.fib (n + 1) : ℝ) ^ 2) := by
    dsimp [a]; rw [hnm, ← Finset.mul_sum]; field_simp [hFpos.ne', hnpos.ne', hpi4.ne']
  have hmult_le : doubleMultConst / ((n : ℝ) * Real.pi ^ 4 * (Nat.fib (n + 1) : ℝ) ^ 2) ≤
      doubleMultConst / ((n : ℝ) * Real.pi ^ 4) :=
    div_le_div_of_nonneg_left hdm_nn (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hFnat)))
  have hB_scaled : (Nat.fib (n + 1) : ℝ) ^ 2 * B ≤ 36 * boundaryRefSum :=
    (mul_le_mul_of_nonneg_left hB_le (sq_nonneg _)).trans_eq (by field_simp [hFpos.ne'])
  rw [han_eq, hsplit]
  constructor
  · have h2 := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hmid_lo hsdiff_nn)
      (show (0 : ℝ) ≤ 2 / ((n : ℝ) * Real.pi ^ 4) by positivity)
    have h3 : (0 : ℝ) ≤ 2 / ((n : ℝ) * Real.pi ^ 4) * ((Nat.fib (n + 1) : ℝ) ^ 2 * B) := by
      positivity
    have h4 : 2 / ((n : ℝ) * Real.pi ^ 4) * (((n : ℝ) - 2 * (M : ℝ)) * (5 * L * S)) -
        doubleMultConst / ((n : ℝ) * Real.pi ^ 4) =
        10 / Real.pi ^ 4 * S * L -
          (20 * (M : ℝ) * L * S + doubleMultConst) / ((n : ℝ) * Real.pi ^ 4) := by
      field_simp [hnpos.ne', hpi4.ne']; ring
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (add_le_add hmid_hi hsdiff_hi)
      (show (0 : ℝ) ≤ 2 / ((n : ℝ) * Real.pi ^ 4) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hB_scaled
      (show (0 : ℝ) ≤ 2 / ((n : ℝ) * Real.pi ^ 4) by positivity)
    have h4 : (0 : ℝ) ≤ doubleMultConst / ((n : ℝ) * Real.pi ^ 4 * (Nat.fib (n + 1) : ℝ) ^ 2) := by
      positivity
    have h5 : 2 / ((n : ℝ) * Real.pi ^ 4) * ((n : ℝ) * (5 * U * S) + 2 * (M : ℝ) * (5 * U1 * S)) +
        2 / ((n : ℝ) * Real.pi ^ 4) * (36 * boundaryRefSum) =
        10 / Real.pi ^ 4 * S * U +
          (20 * (M : ℝ) * U1 * S + 72 * boundaryRefSum) / ((n : ℝ) * Real.pi ^ 4) := by
      field_simp [hnpos.ne', hpi4.ne']; ring
    linarith

/-- Borda's Fibonacci congruence-lattice asymptotic, parameterized by the sum $S$ of the golden
norm series $\sum_{a \ge 1, b \ge 0} (a^2 + 3ab + b^2)^{-2}$. -/
theorem tendsto_fibCongruenceLattice_inv_sq_of_hasSum {S : ℝ}
    (hS : HasSum (fun p : ℕ × ℕ ↦
      (1 : ℝ) / (((p.1 + 1 : ℕ) : ℝ) ^ 2 + 3 * ((p.1 + 1 : ℕ) : ℝ) * (p.2 : ℝ) +
        (p.2 : ℝ) ^ 2) ^ 2) S) :
    Tendsto (fun n : ℕ ↦
      ((Nat.fib (n + 1) : ℝ) ^ 2 / ((n : ℝ) * Real.pi ^ 4)) *
        ∑' k : nonMultCongruenceLattice (Nat.fib n : ℤ) (Nat.fib (n + 1)),
          (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.1.2 : ℝ) ^ 2))
      atTop (𝓝 ((10 / Real.pi ^ 4) * S)) := by
  have hS_nn : 0 ≤ S := hS.tsum_eq ▸ tsum_nonneg fun _ ↦ by positivity
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  let ε : ℕ → ℝ := fun M ↦ (φ ^ 2)⁻¹ ^ M
  let L : ℕ → ℝ := fun M ↦ ((1 - ε M) / (1 + ε M) ^ 2) ^ 2
  let U : ℕ → ℝ := fun M ↦ ((1 + ε M) / (1 - ε M) ^ 2) ^ 2
  have hε_t : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith [inv_goldenRatio_sq_lt_half])
  have hL_t : Tendsto L atTop (𝓝 1) := by
    simpa [L] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_t).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add hε_t).pow 2) (by norm_num)).pow 2
  have hU_t : Tendsto U atTop (𝓝 1) := by
    simpa [U] using (((tendsto_const_nhds (x := (1 : ℝ))).add hε_t).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_t).pow 2) (by norm_num)).pow 2
  rw [Metric.tendsto_atTop]; intro δ hδ
  have h1 : Tendsto (fun M ↦ (10 / Real.pi ^ 4) * S * |L M - 1|) atTop (𝓝 0) := by
    simpa using ((hL_t.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).const_mul
      ((10 / Real.pi ^ 4) * S)
  have h2 : Tendsto (fun M ↦ (10 / Real.pi ^ 4) * S * |U M - 1|) atTop (𝓝 0) := by
    simpa using ((hU_t.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).const_mul
      ((10 / Real.pi ^ 4) * S)
  have hM_ev : ∀ᶠ M in atTop, 1 ≤ M ∧ (10 / Real.pi ^ 4) * S * |L M - 1| < δ / 2 ∧
      (10 / Real.pi ^ 4) * S * |U M - 1| < δ / 2 := by
    filter_upwards [eventually_ge_atTop 1, h1.eventually (gt_mem_nhds (half_pos hδ)),
      h2.eventually (gt_mem_nhds (half_pos hδ))] with M hM1 hM2 hM3
    exact ⟨hM1, hM2, hM3⟩
  obtain ⟨M, hM1, hML, hMU⟩ := hM_ev.exists
  set C_lo : ℝ := (20 * (M : ℝ) * L M * S + doubleMultConst) / Real.pi ^ 4
  set C_hi : ℝ := (20 * (M : ℝ) * U 1 * S + 72 * boundaryRefSum) / Real.pi ^ 4
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max C_lo C_hi / (δ / 2))
  refine ⟨max (max 4 (2 * M + 2)) (N0 + 1), fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ⟨hlo, hhi⟩ := fibCongr_sandwich hS hM1 (n := n) (by omega) (by omega)
  have hmul : max C_lo C_hi < (n : ℝ) * (δ / 2) :=
    (div_lt_iff₀ (half_pos hδ)).mp
      (hN0.trans (show (N0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : N0 < n)))
  have hClo_lt : (20 * (M : ℝ) * L M * S + doubleMultConst) / ((n : ℝ) * Real.pi ^ 4) < δ / 2 := by
    rw [show (20 * (M : ℝ) * L M * S + doubleMultConst) / ((n : ℝ) * Real.pi ^ 4) =
      C_lo / (n : ℝ) by dsimp [C_lo]; ring, div_lt_iff₀ hnpos]
    linarith [le_max_left C_lo C_hi]
  have hChi_lt : (20 * (M : ℝ) * U 1 * S + 72 * boundaryRefSum) /
      ((n : ℝ) * Real.pi ^ 4) < δ / 2 := by
    rw [show (20 * (M : ℝ) * U 1 * S + 72 * boundaryRefSum) / ((n : ℝ) * Real.pi ^ 4) =
      C_hi / (n : ℝ) by dsimp [C_hi]; ring, div_lt_iff₀ hnpos]
    linarith [le_max_right C_lo C_hi]
  have hcoeff : 0 ≤ (10 / Real.pi ^ 4) * S := by positivity
  have hLM_diff : -(δ / 2) < (10 / Real.pi ^ 4) * S * (L M - 1) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (L M - 1)) hcoeff; linarith
  have hUM_diff : (10 / Real.pi ^ 4) * S * (U M - 1) < δ / 2 := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (U M - 1)) hcoeff; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Borda's Fibonacci cosecant-squared lattice sum asymptotic, parameterized by the sum $S$ of the
golden norm series $\sum_{a \ge 1, b \ge 0} (a^2 + 3ab + b^2)^{-2}$. -/
theorem tendsto_cosecantSqLatticeSum_fib_of_hasSum {S : ℝ}
    (hS : HasSum (fun p : ℕ × ℕ ↦
      (1 : ℝ) / (((p.1 + 1 : ℕ) : ℝ) ^ 2 + 3 * ((p.1 + 1 : ℕ) : ℝ) * (p.2 : ℝ) +
        (p.2 : ℝ) ^ 2) ^ 2) S) :
    Tendsto (fun n : ℕ ↦
      cosecantSqLatticeSum (Nat.fib n : ℤ) (Nat.fib (n + 1)) /
        ((n : ℝ) * (Nat.fib (n + 1) : ℝ) ^ 2))
      atTop (𝓝 ((10 / Real.pi ^ 4) * S)) := by
  refine (tendsto_fibCongruenceLattice_inv_sq_of_hasSum hS).congr fun n ↦ ?_
  have hFpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  have hFne : (Nat.fib (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
  rw [tsum_nonMultCongruenceLattice_inv_sq hFpos (isCoprime_fib_nat_succ n)]
  have hpi4 : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hFne, hpi4, hnne]

private lemma hasSum_goldenNorm_cast :
    HasSum (fun p : ℕ × ℕ ↦
      (1 : ℝ) / (((p.1 + 1 : ℕ) : ℝ) ^ 2 + 3 * ((p.1 + 1 : ℕ) : ℝ) * (p.2 : ℝ) +
        (p.2 : ℝ) ^ 2) ^ 2)
      (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) := by
  convert hasSum_goldenNorm_inv_sq using 1
  ext p
  push_cast
  rfl

private lemma borda_fib_const_eq :
    (10 / Real.pi ^ 4) * (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) =
      4 / (15 * Real.sqrt 5) := by
  have hpi4 : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  field_simp [hpi4, h5]
  ring

/-- Unconditional Borda Fibonacci congruence-lattice asymptotic:
$\lim_{n \to \infty} \frac{F_{n+1}^2}{n \pi^4} \sum_{(k_1, k_2) \in \Lambda^*(F_n, F_{n+1})}
(k_1 k_2)^{-2} = \frac{4}{15\sqrt{5}}$. -/
theorem tendsto_fibCongruenceLattice_inv_sq :
    Tendsto (fun n : ℕ ↦
      ((Nat.fib (n + 1) : ℝ) ^ 2 / ((n : ℝ) * Real.pi ^ 4)) *
        ∑' k : nonMultCongruenceLattice (Nat.fib n : ℤ) (Nat.fib (n + 1)),
          (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.1.2 : ℝ) ^ 2))
      atTop (𝓝 (4 / (15 * Real.sqrt 5))) :=
  borda_fib_const_eq ▸ tendsto_fibCongruenceLattice_inv_sq_of_hasSum hasSum_goldenNorm_cast

/-- Unconditional Borda Fibonacci cosecant-squared lattice sum asymptotic:
$\lim_{n \to \infty} \frac{1}{n F_{n+1}^2} S(F_n, F_{n+1}) = \frac{4}{15\sqrt{5}}$. -/
theorem tendsto_cosecantSqLatticeSum_fib :
    Tendsto (fun n : ℕ ↦
      cosecantSqLatticeSum (Nat.fib n : ℤ) (Nat.fib (n + 1)) /
        ((n : ℝ) * (Nat.fib (n + 1) : ℝ) ^ 2))
      atTop (𝓝 (4 / (15 * Real.sqrt 5))) :=
  borda_fib_const_eq ▸ tendsto_cosecantSqLatticeSum_fib_of_hasSum hasSum_goldenNorm_cast

end HyperbolicCones

end NumberTheory.Discrepancy
