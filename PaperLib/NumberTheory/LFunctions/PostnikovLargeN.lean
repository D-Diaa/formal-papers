module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Large-$N$ Bounds for Twisted Dirichlet Character Sums

Establishes two large-$N$ bounds for dyadic twisted Dirichlet character sums
`∑_{N < n ≤ M} χ(n) n^{-it}` (`N < M ≤ 2 N`) modulo any positive modulus `q ≥ 1`:

* `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_abel`: Abel summation against Pólya–Vinogradov /
  trivial character sum cancellation (`‖∑ χ‖ ≤ q`), giving `≤ 2 * q * (1 + |t|)` for any
  nonprincipal `χ ≠ 1`.
* `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_residue_weyl`: residue-class decomposition modulo
  `q` combined with direct Kusmin–Landau and Weyl differencing on shifted progressions
  `m ↦ (q * m + r)^{-it}`, giving `≤ 6 * q + 34 * N * |t| ^ (-(1 / 10)) * (1 + log |t|)` whenever
  `32 ≤ |t|` and `2 * q * |t| ^ (3 / 5) ≤ N` (with no `q * |t|` shift error).
-/

@[expose] public section

open Complex Real Finset
open scoped ComplexConjugate

namespace DirichletCharacter

/-! ### Section 1: Elementary Exponential, Abel Summation, and Kusmin–Landau Helpers -/

private lemma norm_dirichletChar_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) : ‖χ n‖ ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod q)
  · have hpow : (χ n) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow]
      have h1 := congrArg Units.val (pow_card_eq_one (x := hu.unit))
      simp only [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] at h1
      rw [h1, map_one]
    have hnp : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hgt; push Not at hgt
    have := one_lt_pow₀ hgt (Fintype.card_pos (α := (ZMod q)ˣ)).ne'
    linarith
  · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ = 2 * |Real.sin ((a - b) / 2)| := by
    have htrig : Complex.exp (((a - b : ℝ) : ℂ) * I) - 1 =
        (Real.cos (a - b) - 1 : ℝ) + (Real.sin (a - b) : ℝ) * I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [htrig]
    have hnormsq : Complex.normSq ((Real.cos (a - b) - 1 : ℝ) + (Real.sin (a - b) : ℝ) * I) =
        (2 * Real.sin ((a - b) / 2)) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, add_zero, zero_add]
      have hsc := Real.sin_sq_add_cos_sq (a - b)
      have hcos2 : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
        have h := Real.cos_two_mul' ((a - b) / 2)
        rw [show 2 * ((a - b) / 2) = a - b by ring] at h
        linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
      nlinarith
    rw [Complex.norm_def, hnormsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
  rw [hsq]
  calc 2 * |Real.sin ((a - b) / 2)| ≤ 2 * |(a - b) / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) zero_le_two
    _ = |a - b| := by
        rw [abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]; ring

/-- **Abel summation bound** for twisted character sums of any nonprincipal character `χ ≠ 1`
modulo `q ≥ 1`: for `1 ≤ N < M ≤ 2 * N` and any `t : ℝ`,
`‖∑_{N < n ≤ M} χ(n) n^{-it}‖ ≤ 2 * q * (1 + |t|)`. -/
theorem norm_sum_mul_cpow_neg_I_le_abel {q N M : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hN : 1 ≤ N) (hNM : N < M) (hM2N : M ≤ 2 * N)
    (t : ℝ) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      2 * (q : ℝ) * (1 + |t|) := by
  let S : ℕ → ℂ := fun k ↦ ∑ n ∈ Finset.Icc (N + 1) k, χ n
  let g : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (-(I * (t : ℂ)))
  have hS_bd : ∀ k : ℕ, ‖S k‖ ≤ 2 * (q : ℝ) := fun k ↦ by
    dsimp only [S]
    by_cases hk : N + 1 ≤ k
    · have hsplit : ∑ n ∈ Finset.Icc 1 k, χ n =
          (∑ n ∈ Finset.Icc 1 N, χ n) + (∑ n ∈ Finset.Icc (N + 1) k, χ n) := by
        have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) k = Finset.Icc 1 k := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) k) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [← Finset.sum_union hdisj, hunion]
      have heq : ∑ n ∈ Finset.Icc (N + 1) k, χ n =
          (∑ n ∈ Finset.Icc 1 k, χ n) - (∑ n ∈ Finset.Icc 1 N, χ n) := by
        linear_combination hsplit.symm
      rw [heq]
      calc ‖(∑ n ∈ Finset.Icc 1 k, χ n) - (∑ n ∈ Finset.Icc 1 N, χ n)‖
          ≤ ‖∑ n ∈ Finset.Icc 1 k, χ n‖ + ‖∑ n ∈ Finset.Icc 1 N, χ n‖ := norm_sub_le _ _
        _ ≤ (q : ℝ) + (q : ℝ) :=
            add_le_add (χ.norm_sum_Icc_le_level hχ k) (χ.norm_sum_Icc_le_level hχ N)
        _ = 2 * (q : ℝ) := by ring
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  have habel : ∑ n ∈ Finset.Icc (N + 1) M, χ n * g n =
      S M * g M + ∑ k ∈ Finset.Ico (N + 1) M, S k * (g k - g (k + 1)) := by
    have hrec : ∀ m : ℕ, N + 1 ≤ m →
        ∑ n ∈ Finset.Icc (N + 1) m, χ n * g n =
          S m * g m + ∑ k ∈ Finset.Ico (N + 1) m, S k * (g k - g (k + 1)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp [S]
      | succ k hk ih =>
        have hIcc : Finset.Icc (N + 1) (k + 1) = insert (k + 1) (Finset.Icc (N + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco : Finset.Ico (N + 1) (k + 1) = insert k (Finset.Ico (N + 1) k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hSk1 : S (k + 1) = S k + χ ((k + 1 : ℕ) : ZMod q) := by
          dsimp only [S]; rw [hIcc, Finset.sum_insert (by simp)]; ring
        rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hSk1]
        ring
    exact hrec M hNM
  have hgnorm : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1 := fun n hn ↦ by
    dsimp only [g]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hgdiff : ∀ k ∈ Finset.Ico (N + 1) M, ‖g k - g (k + 1)‖ ≤ |t| / (N : ℝ) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hkN, _⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hgk : g k = Complex.exp (((-t * Real.log (k : ℝ) : ℝ) : ℂ) * I) := by
      dsimp only [g]
      rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk_pos.ne'),
        ← Complex.ofReal_log hk_pos.le]
      congr 1; push_cast; ring
    have hgk1 : g (k + 1) = Complex.exp (((-t * Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) := by
      dsimp only [g]
      rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk1_pos.ne'),
        ← Complex.ofReal_log hk1_pos.le]
      congr 1; push_cast; ring
    rw [hgk, hgk1]
    refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
    have hlog_diff : |-t * Real.log (k : ℝ) - (-t * Real.log ((k + 1 : ℕ) : ℝ))| =
        |t| * Real.log (1 + 1 / (k : ℝ)) := by
      have h1 : -t * Real.log (k : ℝ) - (-t * Real.log ((k + 1 : ℕ) : ℝ)) =
          t * Real.log (1 + 1 / (k : ℝ)) := by
        have hld : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = Real.log (1 + 1 / (k : ℝ)) := by
          rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
          congr 1; push_cast; field_simp [hk_pos.ne']
        rw [← hld]; ring
      rw [h1, abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith [div_pos one_pos hk_pos]))]
    rw [hlog_diff]
    have hlog_le : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))]
    have hinv_le : 1 / (k : ℝ) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr (by omega))
    calc |t| * Real.log (1 + 1 / (k : ℝ)) ≤ |t| * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans hinv_le) (abs_nonneg t)
      _ = |t| / (N : ℝ) := by ring
  rw [habel]
  have hcard : ((Finset.Ico (N + 1) M).card : ℝ) ≤ (N : ℝ) := by
    have : (Finset.Ico (N + 1) M).card ≤ N := by rw [Nat.card_Ico]; omega
    exact Nat.cast_le.mpr this
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc ‖S M * g M + ∑ k ∈ Finset.Ico (N + 1) M, S k * (g k - g (k + 1))‖
      ≤ ‖S M * g M‖ + ‖∑ k ∈ Finset.Ico (N + 1) M, S k * (g k - g (k + 1))‖ := norm_add_le _ _
    _ ≤ 2 * (q : ℝ) + ∑ k ∈ Finset.Ico (N + 1) M, ‖S k‖ * ‖g k - g (k + 1)‖ := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]))
        rw [norm_mul, hgnorm M (by omega), mul_one]; exact hS_bd M
    _ ≤ 2 * (q : ℝ) + ∑ _k ∈ Finset.Ico (N + 1) M, (2 * (q : ℝ) * (|t| / (N : ℝ))) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
        exact mul_le_mul (hS_bd k) (hgdiff k hk) (norm_nonneg _) (by positivity)
    _ = 2 * (q : ℝ) + ((Finset.Ico (N + 1) M).card : ℝ) * (2 * (q : ℝ) * (|t| / (N : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (q : ℝ) + (N : ℝ) * (2 * (q : ℝ) * (|t| / (N : ℝ))) := by gcongr
    _ = 2 * (q : ℝ) * (1 + |t|) := by field_simp [hNpos.ne']

/-! ### Section 2: Direct Kusmin–Landau and Weyl Differencing on Arithmetic Progressions -/

private lemma sum_Icc_mul_sub_succ {a b : ℕ} (hab : a ≤ b) (u z : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc a b, u n * (z (n + 1) - z n) =
      u b * z (b + 1) - u a * z a -
        ∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [mul_sub]
  | succ k hak ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hak, ih]; ring

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring

private lemma kusmin_factor_mul_eq_one {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0) :
    (-((1 / 2 : ℝ) : ℂ) - ((1 / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) * I) *
      (Complex.exp (I * (θ : ℂ)) - 1) = 1 := by
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  have hexp : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [hexp]; apply Complex.ext
  · simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, hcos2, hsin2]
    field_simp [hs]; linear_combination 2 * Real.sin (θ / 2) * hsc
  · simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, hcos2, hsin2]
    field_simp [hs]; ring

private lemma norm_sum_exp_I_le_of_antitone_diff {a b : ℕ} {g : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hlo : ∀ n ∈ Finset.Icc a b, δ ≤ g (n + 1) - g n)
    (hhi : ∀ n ∈ Finset.Icc a b, g (n + 1) - g n ≤ π)
    (hanti : ∀ n, a ≤ n → n < b → g (n + 1 + 1) - g (n + 1) ≤ g (n + 1) - g n) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (I * (g n : ℂ))‖ ≤ 8 / δ := by
  by_cases hab : a ≤ b
  · let Δ : ℕ → ℝ := fun n ↦ g (n + 1) - g n
    let z : ℕ → ℂ := fun n ↦ Complex.exp (I * (g n : ℂ))
    let cotH : ℕ → ℝ := fun n ↦ Real.cos (Δ n / 2) / Real.sin (Δ n / 2)
    let u : ℕ → ℂ := fun n ↦ -((1 / 2 : ℝ) : ℂ) - ((1 / 2 * cotH n : ℝ) : ℂ) * I
    have hsin_pos : ∀ n ∈ Finset.Icc a b, 0 < Real.sin (Δ n / 2) := fun n hn ↦
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hlo n hn]) (by linarith [hhi n hn, Real.pi_pos])
    have hcos_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ Real.cos (Δ n / 2) := fun n hn ↦
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlo n hn, Real.pi_pos], by linarith [hhi n hn]⟩
    have hcot_le : ∀ n ∈ Finset.Icc a b, cotH n ≤ π / δ := fun n hn ↦ by
      have h1 : 2 / π * (Δ n / 2) ≤ Real.sin (Δ n / 2) :=
        Real.mul_le_sin (by linarith [hlo n hn]) (by linarith [hhi n hn])
      have h2 : δ / π ≤ Real.sin (Δ n / 2) := by
        have : 2 / π * (Δ n / 2) = Δ n / π := by field_simp [Real.pi_ne_zero]
        have h3 : δ / π ≤ Δ n / π := div_le_div_of_nonneg_right (hlo n hn) Real.pi_pos.le
        linarith
      calc cotH n ≤ 1 / Real.sin (Δ n / 2) :=
            div_le_div_of_nonneg_right (Real.cos_le_one _) (hsin_pos n hn).le
        _ ≤ 1 / (δ / π) := one_div_le_one_div_of_le (div_pos hδ Real.pi_pos) h2
        _ = π / δ := one_div_div δ π
    have hcot_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ cotH n := fun n hn ↦
      div_nonneg (hcos_nn n hn) (hsin_pos n hn).le
    have hid : ∀ n ∈ Finset.Icc a b, u n * (z (n + 1) - z n) = z n := fun n hn ↦ by
      have hfac : z (n + 1) - z n = (Complex.exp (I * (Δ n : ℂ)) - 1) * z n := by
        dsimp only [z, Δ]; rw [sub_mul, one_mul, ← Complex.exp_add]; congr 2
        push_cast; ring
      rw [hfac, ← mul_assoc, kusmin_factor_mul_eq_one (hsin_pos n hn).ne', one_mul]
    have hsum_eq : ∑ n ∈ Finset.Icc a b, z n =
        u b * z (b + 1) - u a * z a - ∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1) := by
      rw [← Finset.sum_congr rfl hid, sum_Icc_mul_sub_succ hab]
    have hnorm_z : ∀ m, ‖z m‖ = 1 := fun m ↦ by
      simp only [z, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hnorm_u : ∀ n ∈ Finset.Icc a b, ‖u n‖ ≤ 1 / 2 + π / (2 * δ) := fun n hn ↦ by
      have h1 : ‖u n‖ ≤
          ‖-((1 / 2 : ℝ) : ℂ)‖ + ‖((1 / 2 * cotH n : ℝ) : ℂ) * I‖ := norm_sub_le _ _
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_nonneg (mul_nonneg (by norm_num) (hcot_nn n hn))] at h1
      have h3 : 1 / 2 * cotH n ≤ π / (2 * δ) :=
        (mul_le_mul_of_nonneg_left (hcot_le n hn) (by norm_num)).trans_eq (by ring)
      linarith
    have hcot_mono : ∀ n ∈ Finset.Ico a b, cotH n ≤ cotH (n + 1) := fun n hn ↦ by
      rcases Finset.mem_Ico.mp hn with ⟨han, hnb⟩
      have hnI : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨han, hnb.le⟩
      have hn1I : n + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hnb⟩
      have hd : Δ (n + 1) / 2 ≤ Δ n / 2 := by linarith [hanti n han hnb]
      have hs : Real.sin (Δ (n + 1) / 2) ≤ Real.sin (Δ n / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hlo (n + 1) hn1I, Real.pi_pos]) (by linarith [hhi n hnI]) hd
      have hc : Real.cos (Δ n / 2) ≤ Real.cos (Δ (n + 1) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hlo (n + 1) hn1I])
          (by linarith [hhi n hnI, Real.pi_pos]) hd
      exact (div_le_div_of_nonneg_right hc (hsin_pos n hnI).le).trans
        (div_le_div_of_nonneg_left (hcos_nn (n + 1) hn1I) (hsin_pos (n + 1) hn1I) hs)
    have hdiff_sum :
        ‖∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1)‖ ≤ π / (2 * δ) := by
      calc _ ≤ ∑ n ∈ Finset.Ico a b, ‖(u (n + 1) - u n) * z (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico a b, (1 / 2 * cotH (n + 1) - 1 / 2 * cotH n) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [norm_mul, hnorm_z, mul_one]
            have hsub : u (n + 1) - u n =
                -(((1 / 2 * cotH (n + 1) - 1 / 2 * cotH n : ℝ) : ℂ) * I) := by
              simp only [u]; push_cast; ring
            rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one, abs_of_nonneg (by linarith [hcot_mono n hn])]
        _ = 1 / 2 * cotH b - 1 / 2 * cotH a := sum_Ico_sub_succ hab (fun n ↦ 1 / 2 * cotH n)
        _ ≤ 1 / 2 * (π / δ) := by
            linarith [hcot_le b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩),
              hcot_nn a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
        _ = π / (2 * δ) := by ring
    have h1_le : 1 ≤ π / δ := (one_le_div hδ).mpr
      ((hlo a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)).trans
        (hhi a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)))
    have htri : ‖∑ n ∈ Finset.Icc a b, z n‖ ≤ ‖u b‖ + ‖u a‖ +
        ‖∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1)‖ := by
      rw [hsum_eq]
      have h1 := norm_sub_le (u b * z (b + 1) - u a * z a)
        (∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1))
      have h2 := norm_sub_le (u b * z (b + 1)) (u a * z a)
      rw [norm_mul, norm_mul, hnorm_z, hnorm_z, mul_one, mul_one] at h2
      linarith
    have hb := hnorm_u b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have ha := hnorm_u a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hcomb : 1 + π / (2 * δ) + π / (2 * δ) + π / (2 * δ) ≤ 5 * π / (2 * δ) := by
      have : π / δ + π / (2 * δ) + π / (2 * δ) + π / (2 * δ) = 5 * π / (2 * δ) := by ring
      linarith
    have hpi : 5 * π / (2 * δ) ≤ 8 / δ := by
      have : 5 * π / 2 ≤ 8 := by linarith [Real.pi_lt_d2]
      calc 5 * π / (2 * δ) = (5 * π / 2) / δ := by ring
        _ ≤ 8 / δ := div_le_div_of_nonneg_right this hδ.le
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero]; positivity

private lemma weyl_double_sum_bound {H : ℕ} {g : ℕ → ℕ → ℝ} {C : ℝ} {B : ℕ → ℝ}
    (hB_nn : ∀ d, 0 ≤ B d)
    (hdiag : ∀ h ∈ Finset.range H, g h h ≤ C)
    (hoff : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
      h₁ < h₂ → g h₁ h₂ ≤ B (h₂ - h₁))
    (hsymm : ∀ h₁ h₂, g h₂ h₁ = g h₁ h₂) :
    ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, g h₁ h₂ ≤
      (H : ℝ) * (C + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), B d) := by
  have hrow : ∀ h₁ ∈ Finset.range H,
      ∑ h₂ ∈ Finset.range H, g h₁ h₂ ≤ C + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
    intro h₁ hh₁
    have hh₁H := Finset.mem_range.mp hh₁
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range H) (· = h₁)]
    have hA : (Finset.range H).filter (· = h₁) = {h₁} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hh₁, h⟩⟩
    rw [hA, Finset.sum_singleton]
    have hne : ∑ h₂ ∈ (Finset.range H).filter (· ≠ h₁), g h₁ h₂ ≤
        2 * ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun h₂ ↦ h₁ < h₂)]
      set Shi := ((Finset.range H).filter (· ≠ h₁)).filter (fun h₂ ↦ h₁ < h₂)
      set Slo := ((Finset.range H).filter (· ≠ h₁)).filter (fun h₂ ↦ ¬h₁ < h₂)
      have hhi : ∑ h₂ ∈ Shi, g h₁ h₂ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d :=
        calc _ ≤ ∑ h₂ ∈ Shi, B (h₂ - h₁) := Finset.sum_le_sum fun h₂ hh₂ ↦
              hoff h₁ hh₁ h₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1
                (Finset.mem_filter.mp hh₂).2
          _ = ∑ d ∈ Shi.image (· - h₁), B d :=
              (Finset.sum_image fun x hx y hy hxy ↦ by
                have := (Finset.mem_filter.mp hx).2
                have := (Finset.mem_filter.mp hy).2; omega).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ hB_nn d)
              intro d hd; rcases Finset.mem_image.mp hd with ⟨h₂, hh₂, rfl⟩
              have hlt := (Finset.mem_filter.mp hh₂).2
              have hh₂H := Finset.mem_range.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hlo : ∑ h₂ ∈ Slo, g h₁ h₂ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d :=
        calc _ ≤ ∑ h₂ ∈ Slo, B (h₁ - h₂) := Finset.sum_le_sum fun h₂ hh₂ ↦ by
              have hne' := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).2
              have hlt : h₂ < h₁ := by have := (Finset.mem_filter.mp hh₂).2; omega
              rw [← hsymm]; exact hoff h₂
                (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1 h₁ hh₁ hlt
          _ = ∑ d ∈ Slo.image (h₁ - ·), B d :=
              (Finset.sum_image fun x hx y hy hxy ↦ by
                have := (Finset.mem_filter.mp hx).2
                have := (Finset.mem_filter.mp hy).2; omega).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), B d := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ hB_nn d)
              intro d hd; rcases Finset.mem_image.mp hd with ⟨h₂, hh₂, rfl⟩
              have hne' := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).2
              have hnlt := (Finset.mem_filter.mp hh₂).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      linarith
    linarith [hdiag h₁ hh₁]
  exact (Finset.sum_le_sum hrow).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

private lemma weyl_differencing_sq_le {a b H : ℕ} (ha : 1 ≤ a) (hH : 1 ≤ H) (f : ℕ → ℂ)
    (hf : ∀ n ∈ Finset.Icc a b, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 ≤
      (((Finset.Icc a b).card : ℝ) + H) / H *
        (((Finset.Icc a b).card : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.Icc a (b - d), f (n + d) * conj (f n)‖) := by
  by_cases hab : a ≤ b
  · let F : ℕ → ℕ → ℂ := fun m h ↦
      if h ≤ m ∧ m - h ∈ Finset.Icc a b then f (m - h) else 0
    have hF_mem : ∀ n h : ℕ, n ∈ Finset.Icc a b → F (n + h) h = f n := fun n h hn ↦ by
      dsimp only [F]; simp only [Nat.le_add_left, Nat.add_sub_cancel, hn, and_self, ite_true]
    have hF_nmem : ∀ m h : ℕ, ¬(h ≤ m ∧ m - h ∈ Finset.Icc a b) → F m h = 0 := by
      intro m h hc; dsimp only [F]; simp only [hc, ite_false]
    have hshift : ∀ h ∈ Finset.range H,
        ∑ m ∈ Finset.Icc a (b + H - 1), F m h = ∑ n ∈ Finset.Icc a b, f n := fun h hh ↦ by
      have hhH : h < H := Finset.mem_range.mp hh
      have hsub : (Finset.Icc a b).image (· + h) ⊆ Finset.Icc a (b + H - 1) := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
        exact Finset.sum_congr rfl fun n hn ↦ hF_mem n h hn
      · intro m _ hm
        exact hF_nmem m h fun ⟨h1, h2⟩ ↦
          hm (Finset.mem_image.mpr ⟨m - h, h2, Nat.sub_add_cancel h1⟩)
    have hH_sum : (H : ℂ) * ∑ n ∈ Finset.Icc a b, f n =
        ∑ m ∈ Finset.Icc a (b + H - 1), ∑ h ∈ Finset.range H, F m h := by
      rw [Finset.sum_comm, Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.Icc a b, f n‖) ^ 2 ≤
        ((Finset.Icc a (b + H - 1)).card : ℝ) *
          ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 := by
      have hnorm : (H : ℝ) * ‖∑ n ∈ Finset.Icc a b, f n‖ =
          ‖∑ m ∈ Finset.Icc a (b + H - 1), ∑ h ∈ Finset.range H, F m h‖ := by
        rw [← hH_sum, norm_mul, Complex.norm_natCast]
      rw [hnorm]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le (Finset.Icc a (b + H - 1)) fun m ↦ ∑ h ∈ Finset.range H, F m h) 2).trans
        (sq_sum_le_card_mul_sum_sq (s := Finset.Icc a (b + H - 1))
          (f := fun m ↦ ‖∑ h ∈ Finset.range H, F m h‖))
    have hcard_le : ((Finset.Icc a (b + H - 1)).card : ℝ) ≤
        ((Finset.Icc a b).card : ℝ) + H := by
      simp only [Nat.card_Icc]; exact_mod_cast (by omega : b + H - 1 + 1 - a ≤ b + 1 - a + H)
    let g : ℕ → ℕ → ℝ := fun h₁ h₂ ↦
      (∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂)).re
    have hre : ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, g h₁ h₂ := by
      have hC : (∑ m ∈ Finset.Icc a (b + H - 1),
          (‖∑ h ∈ Finset.range H, F m h‖ ^ 2 : ℂ)) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            ∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂) := by
        have h1 : ∀ m, (‖∑ h ∈ Finset.range H, F m h‖ ^ 2 : ℂ) =
            ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              F m h₁ * conj (F m h₂) := by
          intro m
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun h₁ _ ↦ Finset.mul_sum _ _ _
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_comm
      simpa only [g, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using
        congrArg Complex.re hC
    have hdiag : ∀ h ∈ Finset.range H, g h h ≤ (Finset.Icc a b).card := fun h hh ↦ by
      have hhH : h < H := Finset.mem_range.mp hh
      dsimp only [g]; rw [Complex.re_sum]
      have hsub : (Finset.Icc a b).image (· + h) ⊆ Finset.Icc a (b + H - 1) := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
        calc _ ≤ ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [hF_mem n h hn, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              exact (sq_le_one_iff_abs_le_one _).mpr
                (by rw [abs_of_nonneg (norm_nonneg _)]; exact hf n hn)
          _ = (Finset.Icc a b).card := by simp
      · intro m _ hm
        rw [hF_nmem m h fun ⟨h1, h2⟩ ↦
          hm (Finset.mem_image.mpr ⟨m - h, h2, Nat.sub_add_cancel h1⟩),
          zero_mul, Complex.zero_re]
    have hoff : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₁ < h₂ →
        g h₁ h₂ ≤ ‖∑ n ∈ Finset.Icc a (b - (h₂ - h₁)),
          f (n + (h₂ - h₁)) * conj (f n)‖ := fun h₁ hh₁ h₂ hh₂ hlt ↦ by
      have hh₁H := Finset.mem_range.mp hh₁; have hh₂H := Finset.mem_range.mp hh₂
      set d := h₂ - h₁
      have hsum_eq : ∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂) =
          ∑ n ∈ Finset.Icc a (b - d), f (n + d) * conj (f n) := by
        have hsub : (Finset.Icc a (b - d)).image (· + h₂) ⊆ Finset.Icc a (b + H - 1) := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
          have hmem1 : n + d ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hmem2 : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨han, by omega⟩
          have heq : n + h₂ = (n + d) + h₁ := by omega
          rw [heq, hF_mem (n + d) h₁ hmem1, ← heq, hF_mem n h₂ hmem2]
        · intro m _ hm
          by_cases h1 : h₁ ≤ m ∧ m - h₁ ∈ Finset.Icc a b
          · by_cases h2 : h₂ ≤ m ∧ m - h₂ ∈ Finset.Icc a b
            · rcases Finset.mem_Icc.mp h1.2 with ⟨_, h1r⟩
              rcases Finset.mem_Icc.mp h2.2 with ⟨h2l, _⟩
              exact absurd (Finset.mem_image.mpr
                ⟨m - h₂, Finset.mem_Icc.mpr ⟨h2l, by omega⟩, by omega⟩) hm
            · rw [hF_nmem m h₂ h2, map_zero, mul_zero]
          · rw [hF_nmem m h₁ h1, zero_mul]
      dsimp only [g]; rw [hsum_eq]; exact Complex.re_le_norm _
    have hsymm : ∀ h₁ h₂, g h₂ h₁ = g h₁ h₂ := fun h₁ h₂ ↦ by
      dsimp only [g]
      have : ∑ m ∈ Finset.Icc a (b + H - 1), F m h₂ * conj (F m h₁) =
          conj (∑ m ∈ Finset.Icc a (b + H - 1), F m h₁ * conj (F m h₂)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [this, Complex.conj_re]
    set S₂ : ℝ := ((Finset.Icc a b).card : ℝ) +
        2 * ∑ d ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.Icc a (b - d), f (n + d) * conj (f n)‖
    have hexpand : ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 ≤
        (H : ℝ) * S₂ := by
      rw [hre]; exact weyl_double_sum_bound (fun _ ↦ norm_nonneg _) hdiag hoff hsymm
    have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 ≤
        (((Finset.Icc a b).card : ℝ) + H) * ((H : ℝ) * S₂) := by
      have hnn1 :
          0 ≤ ∑ m ∈ Finset.Icc a (b + H - 1), ‖∑ h ∈ Finset.range H, F m h‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((Finset.Icc a b).card : ℝ) + H :=
        add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [show (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 =
        ((H : ℝ) * ‖∑ n ∈ Finset.Icc a b, f n‖) ^ 2 by ring]
      exact hcs.trans (mul_le_mul hcard_le hexpand hnn1 hnn2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
    have hmul : ‖∑ n ∈ Finset.Icc a b, f n‖ ^ 2 * (H : ℝ) * (H : ℝ) ≤
        (((Finset.Icc a b).card : ℝ) + H) * S₂ * (H : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hHpos
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero, zero_pow two_ne_zero]; positivity

private lemma sum_inv_Icc_le_one_add_log (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 / (d : ℝ)) ≤ 1 + Real.log (max (m : ℝ) 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hmax1 : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast hk1)
      have hmax2 : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]; exact max_eq_left (by linarith)
      rw [hmax1] at ih; rw [hmax2]
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos
          (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ))
        refine (le_of_eq ?_).trans h1; field_simp; ring
      push_cast; linarith

private lemma weyl_alg_finish {S N t : ℝ} (hN : 0 < N) (ht : 32 ≤ t)
    (hNlo : t ^ (3 / 5 : ℝ) ≤ N) (hmain : S ^ 2 ≤ 4 * t + 1024 * N * (1 + Real.log t)) :
    S ≤ 33 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t) := by
  have htpos : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  set P : ℝ := N ^ 2 * t ^ (-(1 / 5 : ℝ))
  have hP_pos : 0 ≤ P := by positivity
  have htP : t ≤ P := by
    have h1 : t * t ^ (1 / 5 : ℝ) ≤ N ^ 2 := by
      calc t * t ^ (1 / 5 : ℝ) = t ^ ((1 : ℝ) + 1 / 5) :=
            (Real.rpow_one_add' htpos.le (by norm_num)).symm
        _ = (t ^ (3 / 5 : ℝ)) ^ 2 := by
            rw [show (1 : ℝ) + 1 / 5 = (3 / 5 : ℝ) * 2 by norm_num, Real.rpow_mul htpos.le,
              Real.rpow_two]
        _ ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hNlo 2
    calc t = t * t ^ (1 / 5 : ℝ) * t ^ (-(1 / 5 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ P := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hNP : N ≤ P := by
    have h1 : t ^ (1 / 5 : ℝ) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)).trans
        hNlo
    calc N = N * (t ^ (1 / 5 : ℝ) * t ^ (-(1 / 5 : ℝ))) := by
          rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ N * (N * t ^ (-(1 / 5 : ℝ))) := by gcongr
      _ = P := by dsimp only [P]; ring
  have h1L : 1 ≤ 1 + Real.log t := by linarith
  have hL2 : 1 + Real.log t ≤ (1 + Real.log t) ^ 2 := by nlinarith
  have h4t : 4 * t ≤ 4 * P * (1 + Real.log t) ^ 2 := by nlinarith
  have h1024 : 1024 * N * (1 + Real.log t) ≤ 1024 * P * (1 + Real.log t) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNP (by norm_num)) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hL2 (by positivity))
  have hrpow_sq : (t ^ (-(1 / 10 : ℝ))) ^ 2 = t ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
  have hsq : S ^ 2 ≤ (33 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) ^ 2 := by
    rw [show (33 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) ^ 2 =
      1089 * P * (1 + Real.log t) ^ 2 by dsimp only [P]; rw [← hrpow_sq]; ring]
    linarith
  nlinarith [show 0 ≤ 33 * N * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t) by positivity]

private lemma cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(I * (t : ℂ))) = Complex.exp (-(I * ((t * Real.log n : ℝ) : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1; push_cast; ring

/-- Kusmin–Landau bound on an arithmetic progression `m ↦ (q * m + r)^{-it}` when `t ≤ N₀`
and `M₀ ≤ 2 * N₀`. -/
private lemma norm_sum_arithProg_large {q r N₀ M₀ : ℕ} {t : ℝ}
    (hq : 1 ≤ q) (hr : r < q) (ht : 1 ≤ t) (hNt : t ≤ N₀) (hMN : M₀ ≤ 2 * N₀) :
    ‖∑ m ∈ Finset.Icc (N₀ + 1) M₀, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      32 * (N₀ : ℝ) / t := by
  have hNpos : (0 : ℝ) < N₀ := by linarith
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hconj : ‖∑ m ∈ Finset.Icc (N₀ + 1) M₀, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ)))‖ =
      ‖∑ m ∈ Finset.Icc (N₀ + 1) M₀,
        Complex.exp (I * ((t * Real.log ((q * m + r : ℕ) : ℝ) : ℝ) : ℂ))‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hqmr : 1 ≤ q * m + r := by nlinarith
    rw [cpow_neg_I_mul_eq_exp hqmr, ← Complex.exp_conj]
    congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hconj]
  have hdiff_eq : ∀ m : ℕ, 1 ≤ m →
      t * Real.log ((q * (m + 1) + r : ℕ) : ℝ) - t * Real.log ((q * m + r : ℕ) : ℝ) =
        t * Real.log (1 + (q : ℝ) / ((q * m + r : ℕ) : ℝ)) := by
    intro m hm
    have h1 : (0 : ℝ) < ((q * m + r : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((q * (m + 1) + r : ℕ) : ℝ) := by positivity
    rw [← mul_sub, ← Real.log_div h2.ne' h1.ne']
    congr 2; push_cast; field_simp [h1.ne']; ring
  have hkl := norm_sum_exp_I_le_of_antitone_diff (a := N₀ + 1) (b := M₀)
    (g := fun m ↦ t * Real.log ((q * m + r : ℕ) : ℝ)) (δ := t / (4 * (N₀ : ℝ)))
    (by positivity) ?_ ?_ ?_
  · exact hkl.trans_eq (by field_simp; ring)
  · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    have hm_pos : 1 ≤ m := by omega
    rw [hdiff_eq m hm_pos]
    set x : ℝ := ((q * m + r : ℕ) : ℝ)
    have hx_pos : 0 < x := by
      dsimp only [x]; exact Nat.cast_pos.mpr (by nlinarith)
    have hlog : (q : ℝ) / (x + (q : ℝ)) ≤ Real.log (1 + (q : ℝ) / x) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + (q : ℝ) / x)
      refine (le_of_eq ?_).trans h1; field_simp [hx_pos.ne']; ring
    have hx_le : x + (q : ℝ) ≤ 4 * (q : ℝ) * (N₀ : ℝ) := by
      have hm2 : (m : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hmM.trans hMN
      have hrq : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr.le
      have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by linarith
      dsimp only [x]; push_cast; nlinarith
    calc t / (4 * (N₀ : ℝ))
        = t * ((q : ℝ) / (4 * (q : ℝ) * (N₀ : ℝ))) := by field_simp [hqpos.ne']
      _ ≤ t * ((q : ℝ) / (x + (q : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hqpos.le (by positivity) hx_le)
            (by positivity)
      _ ≤ t * Real.log (1 + (q : ℝ) / x) := mul_le_mul_of_nonneg_left hlog (by positivity)
  · intro m hm; have hm1 : N₀ + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [hdiff_eq m (by omega)]
    set x : ℝ := ((q * m + r : ℕ) : ℝ)
    have hx_pos : 0 < x := by
      dsimp only [x]; exact Nat.cast_pos.mpr (by nlinarith)
    have hlog : Real.log (1 + (q : ℝ) / x) ≤ (q : ℝ) / x := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (q : ℝ) / x)]
    have hqx : (q : ℝ) * (N₀ : ℝ) ≤ x := by
      have hNm : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      dsimp only [x]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have h1 : t * ((q : ℝ) / x) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hx_pos]; nlinarith
    calc t * Real.log (1 + (q : ℝ) / x) ≤ t * ((q : ℝ) / x) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 1 := h1
      _ ≤ π := by linarith [Real.pi_gt_three]
  · intro m ham _
    rw [hdiff_eq (m + 1) (by omega), hdiff_eq m (by omega)]
    have hden1 : (0 : ℝ) < ((q * m + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hden2 : (0 : ℝ) < ((q * (m + 1) + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    refine add_le_add le_rfl (div_le_div_of_nonneg_left hqpos.le hden1 ?_)
    exact Nat.cast_le.mpr (by nlinarith)

private lemma log_diff_shift_arithProg_eq {q r m d : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (t : ℝ) :
    t * (Real.log ((q * (m + 1) + r : ℕ) : ℝ) - Real.log ((q * (m + 1 + d) + r : ℕ) : ℝ)) -
      t * (Real.log ((q * m + r : ℕ) : ℝ) - Real.log ((q * (m + d) + r : ℕ) : ℝ)) =
      t * Real.log (1 + ((q : ℝ) ^ 2 * (d : ℝ)) /
        (((q * m + r : ℕ) : ℝ) * ((q * (m + 1 + d) + r : ℕ) : ℝ))) := by
  have h0 : (0 : ℝ) < ((q * m + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have h1 : (0 : ℝ) < ((q * (m + 1) + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have h2 : (0 : ℝ) < ((q * (m + d) + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have h3 : (0 : ℝ) < ((q * (m + 1 + d) + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  rw [← mul_sub, show (Real.log ((q * (m + 1) + r : ℕ) : ℝ) -
        Real.log ((q * (m + 1 + d) + r : ℕ) : ℝ)) -
      (Real.log ((q * m + r : ℕ) : ℝ) - Real.log ((q * (m + d) + r : ℕ) : ℝ)) =
      Real.log (((q * (m + 1) + r : ℕ) : ℝ) * ((q * (m + d) + r : ℕ) : ℝ)) -
        Real.log (((q * m + r : ℕ) : ℝ) * ((q * (m + 1 + d) + r : ℕ) : ℝ)) by
    rw [Real.log_mul h1.ne' h2.ne', Real.log_mul h0.ne' h3.ne']; ring,
    ← Real.log_div (mul_pos h1 h2).ne' (mul_pos h0 h3).ne']
  congr 2; push_cast; field_simp [(mul_pos h0 h3).ne']; ring

/-- Inner differenced sum bound for `norm_sum_arithProg_medium_large`. -/
private lemma norm_sum_arithProg_diff_le {q r N₀ M₀ d : ℕ} {t : ℝ}
    (hq : 1 ≤ q) (hr : r < q) (htpos : 0 < t) (hN1 : (1 : ℝ) ≤ N₀)
    (hM2N : M₀ ≤ 2 * N₀) (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N₀) (htd : t * (d : ℝ) ≤ (N₀ : ℝ) ^ 2) :
    ‖∑ m ∈ Finset.Icc (N₀ + 1) (M₀ - d),
      ((q * (m + d) + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))) *
        conj (((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))))‖ ≤
      128 * (N₀ : ℝ) ^ 2 / (t * (d : ℝ)) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hNpos : (0 : ℝ) < N₀ := by linarith
  have hterm : ∀ m ∈ Finset.Icc (N₀ + 1) (M₀ - d),
      ((q * (m + d) + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))) *
        conj (((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ)))) =
      Complex.exp (I * ((t * (Real.log ((q * m + r : ℕ) : ℝ) -
        Real.log ((q * (m + d) + r : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [cpow_neg_I_mul_eq_exp (by nlinarith), cpow_neg_I_mul_eq_exp (by nlinarith),
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  have hkl := norm_sum_exp_I_le_of_antitone_diff (a := N₀ + 1) (b := M₀ - d)
    (g := fun m ↦ t * (Real.log ((q * m + r : ℕ) : ℝ) - Real.log ((q * (m + d) + r : ℕ) : ℝ)))
    (δ := t * (d : ℝ) / (16 * (N₀ : ℝ) ^ 2)) (by positivity) ?_ ?_ ?_
  · exact hkl.trans_eq (by field_simp; ring)
  · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    have hm_pos : 1 ≤ m := by omega
    rw [log_diff_shift_arithProg_eq hq hm_pos t]
    set num : ℝ := (q : ℝ) ^ 2 * (d : ℝ)
    set den : ℝ := ((q * m + r : ℕ) : ℝ) * ((q * (m + 1 + d) + r : ℕ) : ℝ)
    have hnum_pos : 0 < num := by dsimp only [num]; positivity
    have hden_pos : 0 < den :=
      mul_pos (Nat.cast_pos.mpr (by nlinarith)) (Nat.cast_pos.mpr (by nlinarith))
    have hlog : num / (den + num) ≤ Real.log (1 + num / den) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + num / den)
      refine (le_of_eq ?_).trans h1
      have hdn : den + num ≠ 0 := by linarith
      have h1nd : 1 + num / den = (den + num) / den := by field_simp [hden_pos.ne']
      rw [h1nd, inv_div]; field_simp [hdn]; ring
    have hm2N : (m : ℝ) ≤ 2 * (N₀ : ℝ) :=
      by exact_mod_cast (hmM.trans (Nat.sub_le M₀ d)).trans hM2N
    have hrq : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr.le
    have hden_le : den + num ≤ 16 * (q : ℝ) ^ 2 * (N₀ : ℝ) ^ 2 := by
      have hfac1 : ((q * m + r : ℕ) : ℝ) ≤ 3 * (q : ℝ) * (N₀ : ℝ) := by push_cast; nlinarith
      have hfac2 : ((q * (m + 1 + d) + r : ℕ) : ℝ) ≤ 5 * (q : ℝ) * (N₀ : ℝ) := by
        push_cast; nlinarith
      have hden1 : den ≤ (3 * (q : ℝ) * (N₀ : ℝ)) * (5 * (q : ℝ) * (N₀ : ℝ)) :=
        mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      have hnum1 : num ≤ (q : ℝ) ^ 2 * (N₀ : ℝ) ^ 2 := by
        dsimp only [num]
        have hdN2 : (d : ℝ) ≤ (N₀ : ℝ) ^ 2 := hdN.trans (by nlinarith)
        exact mul_le_mul_of_nonneg_left hdN2 (sq_nonneg _)
      linarith
    calc t * (d : ℝ) / (16 * (N₀ : ℝ) ^ 2)
        = t * (num / (16 * (q : ℝ) ^ 2 * (N₀ : ℝ) ^ 2)) := by
            dsimp only [num]; field_simp [hqpos.ne']
      _ ≤ t * (num / (den + num)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hnum_pos.le (by linarith) hden_le) htpos.le
      _ ≤ t * Real.log (1 + num / den) := mul_le_mul_of_nonneg_left hlog htpos.le
  · intro m hm; have hm1 : N₀ + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [log_diff_shift_arithProg_eq hq (by omega) t]
    set num : ℝ := (q : ℝ) ^ 2 * (d : ℝ)
    set den : ℝ := ((q * m + r : ℕ) : ℝ) * ((q * (m + 1 + d) + r : ℕ) : ℝ)
    have hden_pos : 0 < den :=
      mul_pos (Nat.cast_pos.mpr (by nlinarith)) (Nat.cast_pos.mpr (by nlinarith))
    have hlog : Real.log (1 + num / den) ≤ num / den := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + num / den)]
    have hNm : (N₀ : ℝ) ≤ m := by exact_mod_cast (by omega : N₀ ≤ m)
    have hden_ge : (q : ℝ) ^ 2 * (N₀ : ℝ) ^ 2 ≤ den := by
      have hf1 : (q : ℝ) * (N₀ : ℝ) ≤ ((q * m + r : ℕ) : ℝ) := by push_cast; nlinarith
      have hf2 : (q : ℝ) * (N₀ : ℝ) ≤ ((q * (m + 1 + d) + r : ℕ) : ℝ) := by
        push_cast; nlinarith
      calc (q : ℝ) ^ 2 * (N₀ : ℝ) ^ 2 = ((q : ℝ) * (N₀ : ℝ)) * ((q : ℝ) * (N₀ : ℝ)) := by ring
        _ ≤ den := mul_le_mul hf1 hf2 (by positivity) (by positivity)
    have h1 : t * (num / den) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hden_pos]
      calc t * num = (q : ℝ) ^ 2 * (t * (d : ℝ)) := by dsimp only [num]; ring
        _ ≤ (q : ℝ) ^ 2 * (N₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left htd (by positivity)
        _ ≤ den := hden_ge
    calc t * Real.log (1 + num / den) ≤ t * (num / den) :=
          mul_le_mul_of_nonneg_left hlog htpos.le
      _ ≤ 1 := h1
      _ ≤ π := by linarith [Real.pi_gt_three]
  · intro m ham _
    rw [log_diff_shift_arithProg_eq hq (by omega) t, log_diff_shift_arithProg_eq hq (by omega) t]
    have hden1_pos : (0 : ℝ) < ((q * m + r : ℕ) : ℝ) * ((q * (m + 1 + d) + r : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by nlinarith)) (Nat.cast_pos.mpr (by nlinarith))
    have hden2_pos : (0 : ℝ) < ((q * (m + 1) + r : ℕ) : ℝ) *
        ((q * (m + 1 + 1 + d) + r : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by nlinarith)) (Nat.cast_pos.mpr (by nlinarith))
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) htpos.le
    refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hden1_pos ?_)
    have h1 : ((q * m + r : ℕ) : ℝ) ≤ ((q * (m + 1) + r : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by nlinarith)
    have h2 : ((q * (m + 1 + d) + r : ℕ) : ℝ) ≤ ((q * (m + 1 + 1 + d) + r : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Weyl differencing + Kusmin–Landau bound on an arithmetic progression `m ↦ (q * m + r)^{-it}`
when `32 ≤ t`, `t ^ (3/5) ≤ N₀ ≤ t`, and `N₀ < M₀ ≤ 2 * N₀`. -/
private lemma norm_sum_arithProg_medium_large {q r N₀ M₀ : ℕ} {t : ℝ}
    (hq : 1 ≤ q) (hr : r < q) (ht : 32 ≤ t)
    (hNlo : t ^ (3 / 5 : ℝ) ≤ N₀) (hNhi : (N₀ : ℝ) ≤ t) (hNM : N₀ < M₀) (hM2N : M₀ ≤ 2 * N₀) :
    ‖∑ m ∈ Finset.Icc (N₀ + 1) M₀, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      33 * (N₀ : ℝ) * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t) := by
  have htpos : 0 < t := by linarith
  have hNpos : (0 : ℝ) < N₀ := lt_of_lt_of_le (by positivity) hNlo
  have hN1 : (1 : ℝ) ≤ N₀ :=
    (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans hNlo
  have hN2t : 2 ≤ (N₀ : ℝ) ^ 2 / t := by
    have h1 : t ^ (1 / 5 : ℝ) ≤ (N₀ : ℝ) ^ 2 / t := by
      rw [le_div_iff₀ htpos, ← Real.rpow_add_one htpos.ne',
        show (1 / 5 : ℝ) + 1 = (3 / 5 : ℝ) * 2 by norm_num,
        Real.rpow_mul htpos.le, Real.rpow_two]
      exact pow_le_pow_left₀ (by positivity) hNlo 2
    have h2 : (2 : ℝ) ≤ t ^ (1 / 5 : ℝ) := by
      calc (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
            rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two]; norm_num
        _ ≤ t ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
    linarith
  set H : ℕ := ⌊(N₀ : ℝ) ^ 2 / t⌋₊
  have hH2 : 2 ≤ H := Nat.le_floor hN2t
  have hH_le : (H : ℝ) ≤ (N₀ : ℝ) ^ 2 / t := Nat.floor_le (by positivity)
  have hH_ge : (N₀ : ℝ) ^ 2 / (2 * t) ≤ H := by
    have h1 := Nat.lt_floor_add_one ((N₀ : ℝ) ^ 2 / t)
    have : (N₀ : ℝ) ^ 2 / t = 2 * ((N₀ : ℝ) ^ 2 / (2 * t)) := by ring
    linarith
  have hH_le_N : (H : ℝ) ≤ N₀ := hH_le.trans ((div_le_iff₀ htpos).mpr (by nlinarith))
  have hweyl := weyl_differencing_sq_le (a := N₀ + 1) (b := M₀) (by omega) (by omega : 1 ≤ H)
    (fun m ↦ ((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ)))) fun m hm ↦ by
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hqmr : 1 ≤ q * m + r := by nlinarith
      rw [cpow_neg_I_mul_eq_exp hqmr,
        show -(I * ((t * Real.log ((q * m + r : ℕ) : ℝ) : ℝ) : ℂ)) =
          ((-(t * Real.log ((q * m + r : ℕ) : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hinner : ∀ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ m ∈ Finset.Icc (N₀ + 1) (M₀ - d),
        ((q * (m + d) + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))) *
          conj (((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))))‖ ≤
        128 * (N₀ : ℝ) ^ 2 / (t * (d : ℝ)) := by
    intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hdH⟩
    have hdH' : (d : ℝ) ≤ H := by exact_mod_cast (by omega : d ≤ H)
    have hth : t * (H : ℝ) ≤ (N₀ : ℝ) ^ 2 := (le_div_iff₀' htpos).mp hH_le
    exact norm_sum_arithProg_diff_le hq hr htpos hN1 hM2N hd1 (hdH'.trans hH_le_N)
      ((mul_le_mul_of_nonneg_left hdH' htpos.le).trans hth)
  have hsum_d : ∑ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ m ∈ Finset.Icc (N₀ + 1) (M₀ - d),
        ((q * (m + d) + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))) *
          conj (((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))))‖ ≤
      128 * (N₀ : ℝ) ^ 2 / t * (1 + Real.log t) := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), 128 * (N₀ : ℝ) ^ 2 / (t * (d : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = 128 * (N₀ : ℝ) ^ 2 / t * ∑ d ∈ Finset.Icc 1 (H - 1), (1 / (d : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ 128 * (N₀ : ℝ) ^ 2 / t * (1 + Real.log (max ((H - 1 : ℕ) : ℝ) 1)) := by
          gcongr; exact sum_inv_Icc_le_one_add_log (H - 1)
      _ ≤ 128 * (N₀ : ℝ) ^ 2 / t * (1 + Real.log t) := by
          gcongr
          exact max_le
            ((by exact_mod_cast Nat.sub_le H 1 : ((H - 1 : ℕ) : ℝ) ≤ H).trans
              (hH_le_N.trans hNhi)) (by linarith)
  have hcard : ((Finset.Icc (N₀ + 1) M₀).card : ℝ) ≤ N₀ := by
    simp only [Nat.card_Icc]; exact_mod_cast (by omega : M₀ + 1 - (N₀ + 1) ≤ N₀)
  have hfrac : (((Finset.Icc (N₀ + 1) M₀).card : ℝ) + H) / H ≤ 4 * t / (N₀ : ℝ) := by
    have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hHpos hNpos]
    have h1 : (N₀ : ℝ) ^ 2 / (2 * t) * (4 * t) = 2 * (N₀ : ℝ) ^ 2 := by field_simp; ring
    have h2 : 2 * (N₀ : ℝ) ^ 2 ≤ (H : ℝ) * (4 * t) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hH_ge (by positivity)
    nlinarith
  have hmain : ‖∑ m ∈ Finset.Icc (N₀ + 1) M₀, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 ≤
      4 * t + 1024 * (N₀ : ℝ) * (1 + Real.log t) := by
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hinner2 : ((Finset.Icc (N₀ + 1) M₀).card : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ m ∈ Finset.Icc (N₀ + 1) (M₀ - d),
              ((q * (m + d) + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))) *
                conj (((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))))‖ ≤
        (N₀ : ℝ) + 2 * (128 * (N₀ : ℝ) ^ 2 / t * (1 + Real.log t)) := by linarith
    have hnn_inner : 0 ≤ ((Finset.Icc (N₀ + 1) M₀).card : ℝ) +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ m ∈ Finset.Icc (N₀ + 1) (M₀ - d),
              ((q * (m + d) + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))) *
                conj (((q * m + r : ℕ) : ℂ) ^ (-(I * (t : ℂ))))‖ :=
      add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    calc _ ≤ 4 * t / (N₀ : ℝ) * ((N₀ : ℝ) + 2 * (128 * (N₀ : ℝ) ^ 2 / t * (1 + Real.log t))) :=
          hweyl.trans (mul_le_mul hfrac hinner2 hnn_inner (by positivity))
      _ = 4 * t + 1024 * (N₀ : ℝ) * (1 + Real.log t) := by field_simp [hNpos.ne', htpos.ne']; ring
  exact weyl_alg_finish hNpos ht hNlo hmain

/-! ### Section 3: Residue-Class Weyl / Kusmin–Landau Bound -/

/-- **Residue-class Weyl/Kusmin–Landau bound** for `∑_{N < n ≤ M} χ(n) n^{-it}` (valid for any
modulus `q ≥ 1` and any character `χ : DirichletCharacter ℂ q`, including `q = 1`): whenever
`32 ≤ |t|`, `2 * q * |t| ^ (3/5) ≤ N`, and `N < M ≤ 2 * N`,
`‖∑_{N < n ≤ M} χ(n) n^{-it}‖ ≤ 6 * q + 34 * N * |t| ^ (-(1/10)) * (1 + log |t|)`. -/
theorem norm_sum_mul_cpow_neg_I_le_residue_weyl {q N M : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 32 ≤ |t|)
    (hNlo : 2 * (q : ℝ) * |t| ^ (3 / 5 : ℝ) ≤ (N : ℝ))
    (hNM : N < M) (hM2N : M ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      6 * (q : ℝ) + 34 * (N : ℝ) * |t| ^ (-(1 / 10 : ℝ)) * (1 + Real.log |t|) := by
  suffices hpos : ∀ {t' : ℝ} (χ' : DirichletCharacter ℂ q), 32 ≤ t' →
      2 * (q : ℝ) * t' ^ (3 / 5 : ℝ) ≤ (N : ℝ) →
      ‖∑ n ∈ Finset.Icc (N + 1) M, χ' n * (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        6 * (q : ℝ) + 34 * (N : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') by
    rcases le_or_gt 0 t with ht_nn | ht_neg
    · rw [abs_of_nonneg ht_nn] at ht hNlo ⊢; exact hpos χ ht hNlo
    · rw [abs_of_neg ht_neg] at ht hNlo ⊢
      have hconj : ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ =
          ‖∑ n ∈ Finset.Icc (N + 1) M, χ⁻¹ n * (n : ℂ) ^ (-(I * ((-t : ℝ) : ℂ)))‖ := by
        rw [← Complex.norm_conj, map_sum]
        congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
        rw [map_mul]
        have hχinv : starRingEnd ℂ (χ n) = χ⁻¹ n := by
          by_cases hu : IsUnit (n : ZMod q)
          · have hnorm1 : ‖χ n‖ = 1 := by
              have hle : ‖χ n‖ ≤ 1 := norm_dirichletChar_le_one χ n
              have hpow : (χ n) ^ Fintype.card (ZMod q)ˣ = 1 := by
                rw [← map_pow]
                have h1 := congrArg Units.val (pow_card_eq_one (x := hu.unit))
                simp only [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] at h1
                rw [h1, map_one]
              have hnp : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← norm_pow, hpow, norm_one]
              by_contra hne
              have hlt : ‖χ n‖ < 1 := lt_of_le_of_ne hle hne
              have := pow_lt_pow_left₀ hlt (norm_nonneg _) (Fintype.card_pos (α := (ZMod q)ˣ)).ne'
              rw [one_pow] at this; linarith
            have hmul : χ n * starRingEnd ℂ (χ n) = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; simp
            have hmul2 : χ n * χ⁻¹ n = 1 := by
              rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
            have hne : χ n ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
            exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)
          · rw [χ.map_nonunit hu, (χ⁻¹).map_nonunit hu, map_zero]
        rw [hχinv]; congr 1
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.exp_conj, ← Complex.ofReal_log hn_pos.le]
        congr 1; simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hconj]
      exact hpos χ⁻¹ ht hNlo
  intro t' χ' ht' hNlo'
  have hq_pos : 0 < q := NeZero.pos q
  have hq_r : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq_pos
  have ht'_pos : 0 < t' := by linarith
  -- Partition `Icc (N + 1) M` by residue `r = n % q` (`r ∈ range q`).
  have hpart : ∑ n ∈ Finset.Icc (N + 1) M, χ' n * (n : ℂ) ^ (-(I * (t' : ℂ))) =
      ∑ r ∈ Finset.range q, χ' r *
        ∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r),
          (n : ℂ) ^ (-(I * (t' : ℂ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range q) (g := fun n ↦ n % q)
      (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n hq_pos))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hmod : n % q = r := (Finset.mem_filter.mp hn).2
    have hcast : (n : ZMod q) = (r : ZMod q) := by rw [← hmod, ZMod.natCast_mod]
    rw [hcast]
  set N₀ : ℕ := N / q
  set M₀ : ℕ := M / q
  have hN_lt_qN₀ : N < q * (N₀ + 1) := by
    have hdiv := Nat.div_add_mod N q
    have hmod : N % q < q := Nat.mod_lt N hq_pos
    have hmul : q * (N₀ + 1) = q * N₀ + q := by ring
    dsimp only [N₀] at hmul ⊢; omega
  have hN₀_ge_t : t' ^ (3 / 5 : ℝ) ≤ (N₀ : ℝ) := by
    have h1 : 2 * t' ^ (3 / 5 : ℝ) ≤ (N : ℝ) / (q : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h2 : (N : ℝ) / (q : ℝ) < (N₀ : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (N : ℝ) < (q : ℝ) * ((N₀ : ℝ) + 1) := by exact_mod_cast hN_lt_qN₀
      linarith
    have h3 : (8 : ℝ) ≤ t' ^ (3 / 5 : ℝ) := by
      calc (8 : ℝ) = (32 : ℝ) ^ (3 / 5 : ℝ) := by
            rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two]; norm_num
        _ ≤ t' ^ (3 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) ht' (by norm_num)
    linarith
  have hN₀_pos : 1 ≤ N₀ := by
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) :=
      (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans hN₀_ge_t
    exact_mod_cast h1
  have hM₀_le : M₀ ≤ 2 * N₀ + 1 := by
    have h1 : q * M₀ ≤ M := Nat.mul_div_le M q
    have h3 : q * M₀ < q * (2 * N₀ + 2) := by
      have : q * (2 * N₀ + 2) = 2 * (q * (N₀ + 1)) := by ring
      omega
    have h4 : M₀ < 2 * N₀ + 2 := Nat.lt_of_mul_lt_mul_left h3
    omega
  have h1_le_term : (1 : ℝ) ≤ (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) := by
    have h1 : t' ^ (1 / 2 : ℝ) ≤ (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) := by
      calc t' ^ (1 / 2 : ℝ) = t' ^ (3 / 5 : ℝ) * t' ^ (-(1 / 10 : ℝ)) := by
            rw [← Real.rpow_add ht'_pos]; norm_num
        _ ≤ (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN₀_ge_t (by positivity)
    have h2 : (1 : ℝ) ≤ t' ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log t' := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t')]
  have hres_bd : ∀ r ∈ Finset.range q,
      ‖∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r),
          (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        6 + 34 * (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') := by
    intro r hr
    have hr_lt : r < q := Finset.mem_range.mp hr
    set F : Finset ℕ := (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r)
    set G : Finset ℕ := (Finset.Icc (N₀ + 1) M₀).image (fun m ↦ q * m + r)
    have hG_sub : G \ F ⊆ (Finset.Icc M₀ (M₀ + 1)).image (fun m ↦ q * m + r) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxF⟩
      rcases Finset.mem_image.mp hxG with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      have hmod : (q * m + r) % q = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      have hgt : M < q * m + r := by
        by_contra hle; push Not at hle
        apply hxF
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hle⟩, hmod⟩
        have hmul : q * (N₀ + 1) ≤ q * m := Nat.mul_le_mul_left q hm1
        omega
      have hm_eq : m = M₀ := by
        have hdiv : q * M₀ + M % q = M := Nat.div_add_mod M q
        by_contra hne
        have hle1 : m + 1 ≤ M₀ := by omega
        have hle2 : q * (m + 1) ≤ q * M₀ := Nat.mul_le_mul_left q hle1
        have hmul : q * (m + 1) = q * m + q := by ring
        omega
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hF_sub : F \ G ⊆ (Finset.Icc N₀ (N₀ + 1)).image (fun m ↦ q * m + r) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxF, hxG⟩
      rcases Finset.mem_filter.mp hxF with ⟨hxIcc, hmod⟩
      rcases Finset.mem_Icc.mp hxIcc with ⟨hx1, hx2⟩
      set m := x / q
      have hx_eq : q * m + r = x := by
        have hdiv : q * m + x % q = x := Nat.div_add_mod x q
        omega
      have hm_ge : N₀ ≤ m := Nat.div_le_div_right (by omega)
      have hm_le : m ≤ M₀ := Nat.div_le_div_right hx2
      have hm_eq : m = N₀ := by
        by_contra hne
        exact hxG (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, hx_eq⟩)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx_eq⟩
    have hFG_diff : ‖(∑ n ∈ F, (n : ℂ) ^ (-(I * (t' : ℂ)))) -
          (∑ n ∈ G, (n : ℂ) ^ (-(I * (t' : ℂ))))‖ ≤ 6 := by
      have hdecomp : (∑ n ∈ F, (n : ℂ) ^ (-(I * (t' : ℂ)))) -
            (∑ n ∈ G, (n : ℂ) ^ (-(I * (t' : ℂ)))) =
          (∑ n ∈ F \ G, (n : ℂ) ^ (-(I * (t' : ℂ)))) -
            (∑ n ∈ G \ F, (n : ℂ) ^ (-(I * (t' : ℂ)))) := by
        have h1 : (∑ n ∈ F \ G, (n : ℂ) ^ (-(I * (t' : ℂ)))) +
            (∑ n ∈ F ∩ G, (n : ℂ) ^ (-(I * (t' : ℂ)))) =
            ∑ n ∈ F, (n : ℂ) ^ (-(I * (t' : ℂ))) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F G), Finset.sdiff_union_inter]
        have h2 : (∑ n ∈ G \ F, (n : ℂ) ^ (-(I * (t' : ℂ)))) +
            (∑ n ∈ G ∩ F, (n : ℂ) ^ (-(I * (t' : ℂ)))) =
            ∑ n ∈ G, (n : ℂ) ^ (-(I * (t' : ℂ))) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter G F), Finset.sdiff_union_inter]
        rw [Finset.inter_comm] at h2; linear_combination h2 - h1
      have hterm1 : ∀ n : ℕ, ‖(n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤ 1 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · have ht0 : -(I * (t' : ℂ)) ≠ 0 := by
            intro h; have := congrArg Complex.im h
            simp only [neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
              zero_add, zero_im] at this; linarith
          simp only [Nat.cast_zero, Complex.zero_cpow ht0, norm_zero]; exact zero_le_one
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      have hc1 : (F \ G).card ≤ 2 :=
        (Finset.card_le_card hF_sub).trans
          (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
      have hc2 : (G \ F).card ≤ 2 :=
        (Finset.card_le_card hG_sub).trans
          (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
      rw [hdecomp]
      calc _ ≤ (∑ n ∈ F \ G, ‖(n : ℂ) ^ (-(I * (t' : ℂ)))‖) +
              (∑ n ∈ G \ F, ‖(n : ℂ) ^ (-(I * (t' : ℂ)))‖) :=
            (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
        _ ≤ ((F \ G).card : ℝ) + ((G \ F).card : ℝ) := by
            refine add_le_add ?_ ?_
            · exact (Finset.sum_le_sum fun n _ ↦ hterm1 n).trans (by simp)
            · exact (Finset.sum_le_sum fun n _ ↦ hterm1 n).trans (by simp)
        _ ≤ 2 + 2 := add_le_add (by exact_mod_cast hc1) (by exact_mod_cast hc2)
        _ ≤ 6 := by norm_num
    have hG_eq : ∑ n ∈ G, (n : ℂ) ^ (-(I * (t' : ℂ))) =
        ∑ m ∈ Finset.Icc (N₀ + 1) M₀, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t' : ℂ))) :=
      Finset.sum_image fun a _ b _ h ↦ by
        have hmul : q * a = q * b := by omega
        exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
    set M₁ : ℕ := min M₀ (2 * N₀)
    have hpeel : ‖∑ m ∈ Finset.Icc (N₀ + 1) M₀, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        1 + ‖∑ m ∈ Finset.Icc (N₀ + 1) M₁, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t' : ℂ)))‖ := by
      by_cases hM : M₀ ≤ 2 * N₀
      · have hM₁ : M₁ = M₀ := min_eq_left hM
        rw [hM₁]; linarith
      · have hM_eq : M₀ = 2 * N₀ + 1 := by omega
        have hM₁_eq : M₁ = 2 * N₀ := min_eq_right (by omega)
        rw [hM_eq, hM₁_eq]
        have hIcc : Finset.Icc (N₀ + 1) (2 * N₀ + 1) =
            insert (2 * N₀ + 1) (Finset.Icc (N₀ + 1) (2 * N₀)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        refine (norm_add_le _ _).trans ?_
        have hn1 : ‖((q * (2 * N₀ + 1) + r : ℕ) : ℂ) ^ (-(I * (t' : ℂ)))‖ = 1 := by
          rw [← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
        rw [hn1]
    have hM₁_bd : ‖∑ m ∈ Finset.Icc (N₀ + 1) M₁, ((q * m + r : ℕ) : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        33 * (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') := by
      by_cases hlt : N₀ < M₁
      · by_cases hNt : t' ≤ (N₀ : ℝ)
        · have hkl := norm_sum_arithProg_large (M₀ := M₁) hq_pos hr_lt (by linarith) hNt
            (min_le_right _ _)
          have htinv : (1 : ℝ) / t' ≤ t' ^ (-(1 / 10 : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one, Real.rpow_neg ht'_pos.le,
              Real.rpow_neg ht'_pos.le]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
          calc _ ≤ 32 * (N₀ : ℝ) / t' := hkl
            _ = 32 * (N₀ : ℝ) * (1 / t') := by ring
            _ ≤ 32 * (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) := by gcongr
            _ ≤ 33 * (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') := by
                have hnn : 0 ≤ (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) := by positivity
                nlinarith
        · push Not at hNt
          exact norm_sum_arithProg_medium_large hq_pos hr_lt ht' hN₀_ge_t hNt.le hlt
            (min_le_right _ _)
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
    have htriF := norm_add_le
      ((∑ n ∈ F, (n : ℂ) ^ (-(I * (t' : ℂ)))) - (∑ n ∈ G, (n : ℂ) ^ (-(I * (t' : ℂ)))))
      (∑ n ∈ G, (n : ℂ) ^ (-(I * (t' : ℂ))))
    rw [sub_add_cancel] at htriF
    have h1_le_prod : (1 : ℝ) ≤ (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') := by
      nlinarith [h1_le_term, hlog_ge1]
    rw [← hG_eq] at hpeel
    linarith [htriF, hFG_diff, hpeel, hM₁_bd, h1_le_prod]
  have hN₀_le : (q : ℝ) * (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N q
  rw [hpart]
  calc ‖∑ r ∈ Finset.range q, χ' r *
          ∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r),
            (n : ℂ) ^ (-(I * (t' : ℂ)))‖
      ≤ ∑ r ∈ Finset.range q, ‖χ' r‖ *
          ‖∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r),
            (n : ℂ) ^ (-(I * (t' : ℂ)))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [norm_mul])
    _ ≤ ∑ _r ∈ Finset.range q,
          (6 + 34 * (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t')) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have h1 : ‖χ' r‖ *
              ‖∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r),
                (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
            ‖∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ n % q = r),
                (n : ℂ) ^ (-(I * (t' : ℂ)))‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (norm_dirichletChar_le_one χ' r)
        exact h1.trans (hres_bd r hr)
    _ = (q : ℝ) * (6 + 34 * (N₀ : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t')) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 6 * (q : ℝ) +
          34 * ((q : ℝ) * (N₀ : ℝ)) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') := by ring
    _ ≤ 6 * (q : ℝ) +
          34 * (N : ℝ) * t' ^ (-(1 / 10 : ℝ)) * (1 + Real.log t') := by gcongr

end DirichletCharacter
