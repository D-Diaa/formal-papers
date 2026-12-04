module

public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Montgomery's Hybrid Mean Value Theorem for Dirichlet Polynomials

This module develops character-twisted Dirichlet polynomials `LargeSieve.dirichletCharPoly`,
establishes a continuous $\chi$-summed mean-value inequality valid on arbitrary vertical intervals
$[A, B]$ ($A \le B$, including short intervals $B - A < 1$) via Gaussian Fourier majorization,
deduces the discrete fixed-line mean-value inequality using Gallagher's 1D Sobolev bound, and proves
Montgomery's hybrid mean-value theorem (`LargeSieve.exists_sum_dirichletCharPoly_norm_sq_le`) for
arbitrary $\delta$-separated point sets in the half-plane $\mathrm{Re}(s) \ge \sigma_0$.

## Main declarations

- `LargeSieve.dirichletCharPoly`, `LargeSieve.dirichletCharPoly_def`,
  `LargeSieve.dirichletCharPoly_zero_left`, `LargeSieve.dirichletCharPoly_zero_coeff`,
  `LargeSieve.dirichletCharPoly_eq_dirichletPoly`,
  `LargeSieve.continuous_dirichletCharPoly_vertical`:
  character-twisted Dirichlet polynomials and their bridge to `LargeSieve.dirichletPoly`.
- `LargeSieve.integral_sum_dirichletCharPoly_norm_sq_le`: continuous $\chi$-summed mean-value
  bound over any interval $[A, B]$ with $A \le B$ and explicit constant $16$.
- `LargeSieve.sum_dirichletCharPoly_norm_sq_fixed_line_le`: fixed-line discrete $\chi$-summed
  mean-value bound with explicit constant $24$.
- `LargeSieve.exists_sum_dirichletCharPoly_norm_sq_le`: Montgomery's hybrid mean-value theorem for
  varying real parts $\mathrm{Re}(s) \ge \sigma_0$.
- `LargeSieve.montgomeryMeanValue_witness`: joint satisfiability witness ($q = 1$, $N = 2$) with
  strictly positive character-sum energy and varying real parts.

## Source correspondence

- Standard analytic number theory reference: H. L. Montgomery, *Topics in Multiplicative Number
  Theory*, Lecture Notes in Mathematics 227, Springer, 1971, Theorem 7.6, extending
  `PaperLib.NumberTheory.Sieve.ContinuousLargeSieve`.
-/

public section

open Finset MeasureTheory intervalIntegral DirichletCharacter
open scoped Real

namespace LargeSieve

/-! ### Character-twisted Dirichlet polynomials -/

/-- The Dirichlet polynomial twisted by a Dirichlet character $\chi \bmod q$,
$\sum_{n=1}^N a_n \chi(n) n^{-s}$. -/
noncomputable def dirichletCharPoly (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-s)

/-- Definitional equality for `LargeSieve.dirichletCharPoly`. -/
theorem dirichletCharPoly_def (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    dirichletCharPoly N a χ s =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-s) := by rfl

/-- At truncation length $N = 0$, `LargeSieve.dirichletCharPoly` vanishes. -/
@[simp, grind =]
theorem dirichletCharPoly_zero_left (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    dirichletCharPoly 0 a χ s = 0 := by simp [dirichletCharPoly_def]

/-- For the zero coefficient sequence, `LargeSieve.dirichletCharPoly` vanishes. -/
@[simp, grind =]
theorem dirichletCharPoly_zero_coeff (N : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    dirichletCharPoly N 0 χ s = 0 := by simp [dirichletCharPoly_def]

/-- Along any vertical line $s = \sigma + i t$, `LargeSieve.dirichletCharPoly` equals
`LargeSieve.dirichletPoly` with coefficients $a_n n^{-\sigma} \chi(n)$. -/
theorem dirichletCharPoly_eq_dirichletPoly (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) :
    dirichletCharPoly N a χ ((σ : ℂ) + (t : ℂ) * Complex.I) =
      dirichletPoly (Finset.Icc 1 N)
        (fun n ↦ a n * Complex.ofReal ((n : ℝ) ^ (-σ)) * χ (n : ZMod q)) t := by
  rw [dirichletCharPoly_def, dirichletPoly_eq_sum_cpow (fun _ hn ↦ (mem_Icc.mp hn).1)]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hn).1; omega)
  have hcpow : (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.ofReal ((n : ℝ) ^ (-σ)) * (n : ℂ) ^ (-Complex.I * (t : ℂ)) := by
    rw [show -((σ : ℂ) + (t : ℂ) * Complex.I) = ((-σ : ℝ) : ℂ) + -Complex.I * (t : ℂ) by
        push_cast; ring,
      Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
  rw [hcpow]; ring

private lemma dirichletCharPoly_zero_re_eq (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I) =
      dirichletPoly (Finset.Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) t := by
  rw [← Complex.ofReal_zero, dirichletCharPoly_eq_dirichletPoly]; simp [Real.rpow_zero]

/-- Continuity of `LargeSieve.dirichletCharPoly` along any vertical line
$\mathrm{Re}(s) = \sigma$. -/
@[fun_prop]
theorem continuous_dirichletCharPoly_vertical (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (σ : ℝ) :
    Continuous fun t : ℝ ↦ dirichletCharPoly N a χ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  simp_rw [dirichletCharPoly_eq_dirichletPoly]; exact continuous_dirichletPoly _ _

/-! ### Continuous $\chi$-summed mean-value theorem on arbitrary intervals -/

private lemma star_dirichletChar_eq_inv_of_isUnit {q : ℕ}
    (χ : DirichletCharacter ℂ q) {u : ZMod q} (hu : IsUnit u) :
    star (χ u) = χ u⁻¹ := by
  have hnorm : ‖χ u‖ = 1 := by simpa [hu.unit_spec] using χ.unit_norm_eq_one hu.unit
  have hne : χ u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ u) * χ u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  exact h1.trans (by rw [← map_mul, ZMod.inv_mul_of_unit u hu, map_one])

private lemma norm_sum_dirichletChar_mul_star_le {q : ℕ} [NeZero q] (m n : ℕ) :
    ‖∑ χ : DirichletCharacter ℂ q, χ (m : ZMod q) * star (χ (n : ZMod q))‖ ≤
      if m ≡ n [MOD q] then (q.totient : ℝ) else 0 := by
  by_cases hn : IsUnit (n : ZMod q)
  · have hterm : ∀ χ : DirichletCharacter ℂ q,
        χ (m : ZMod q) * star (χ (n : ZMod q)) = χ (n : ZMod q)⁻¹ * χ (m : ZMod q) := fun χ ↦ by
      rw [star_dirichletChar_eq_inv_of_isUnit χ hn, mul_comm]
    simp_rw [hterm, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn (m : ZMod q),
      ZMod.natCast_eq_natCast_iff]
    by_cases hmn : m ≡ n [MOD q]
    · simp [hmn, hmn.symm]
    · have hnm : ¬ (n ≡ m [MOD q]) := fun h ↦ hmn h.symm
      simp [hmn, hnm]
  · have hzero : ∑ χ : DirichletCharacter ℂ q, χ (m : ZMod q) * star (χ (n : ZMod q)) = 0 :=
      sum_eq_zero fun χ _ ↦ by rw [χ.map_nonunit hn, star_zero, mul_zero]
    rw [hzero, norm_zero]; split_ifs <;> positivity

private lemma log_sub_ge_div_of_le {m n N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnN : n ≤ N) :
    (n - m : ℝ) / N ≤ Real.log n - Real.log m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((hm.trans hmn).trans hnN)
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
  rw [Real.log_div hm_pos.ne' hn_pos.ne'] at hdiv
  have h1 : (n - m : ℝ) / n ≤ Real.log n - Real.log m := by
    rw [show (n - m : ℝ) / n = 1 - (m : ℝ) / n by field_simp [hn_pos.ne']]; linarith
  have h2 : (n - m : ℝ) / N ≤ (n - m : ℝ) / n := by
    gcongr; linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]
  exact h2.trans h1

private lemma sum_exp_neg_mul_sq_le_sqrt_pi_div {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / c) / 2 := by
  have hIcc : ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) =
      ∑ i ∈ range N, Real.exp (-c * ((i + 1 : ℕ) : ℝ) ^ 2) :=
    sum_nbij' (fun k ↦ k - 1) (fun i ↦ i + 1)
      (fun _ hk ↦ by rw [mem_range]; have := mem_Icc.mp hk; omega)
      (fun _ hi ↦ by rw [mem_Icc]; have := mem_range.mp hi; omega)
      (fun _ hk ↦ by have := mem_Icc.mp hk; omega) (fun _ _ ↦ by omega)
      fun _ hk ↦ by rw [Nat.sub_add_cancel (mem_Icc.mp hk).1]
  rw [hIcc]
  have hterm : ∀ i ∈ range N, Real.exp (-c * ((i + 1 : ℕ) : ℝ) ^ 2) ≤
      ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), Real.exp (-c * x ^ 2) := fun i _ ↦ by
    rw [show Real.exp (-c * ((i + 1 : ℕ) : ℝ) ^ 2) =
        ∫ _x in (i : ℝ)..((i + 1 : ℕ) : ℝ), Real.exp (-c * ((i + 1 : ℕ) : ℝ) ^ 2) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring]
    refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ Real.exp_le_exp.mpr (by
        have := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) i, hx.1]) hx.2; nlinarith)
  have hsum_le : ∑ i ∈ range N, Real.exp (-c * ((i + 1 : ℕ) : ℝ) ^ 2) ≤
      ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) := by
    calc _ ≤ ∑ i ∈ range N, ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), Real.exp (-c * x ^ 2) :=
          sum_le_sum hterm
      _ = ∫ x in ((0 : ℕ) : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) :=
          intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦
            Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by simp
  refine hsum_le.trans ?_
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N), ← integral_gaussian_Ioi c]
  exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ hx ↦ hx.1)

private lemma modEq_quot_mem_Icc {q N a b : ℕ} [NeZero q] (hab : a < b) (hb : b ≤ N)
    (hmod : a ≡ b [MOD q]) : (b - a) / q ∈ Icc 1 N := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hab.le).mp hmod
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h; · omega
    · exact h
  have hjN : j ≤ N := calc
    j = j * 1 := (mul_one j).symm
    _ ≤ j * q := Nat.mul_le_mul_left j (NeZero.pos q)
    _ = b - a := by rw [mul_comm, ← hj]
    _ ≤ N := by omega
  rw [mem_Icc, hj, mul_comm, Nat.mul_div_cancel _ (NeZero.pos q)]
  exact ⟨hj1, hjN⟩

private lemma exp_neg_log_diff_sq_le {q N a b : ℕ} [NeZero q] {T'' : ℝ} (hT'' : 0 < T'')
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) (hmod : a ≡ b [MOD q]) :
    Real.exp (-(T'' ^ 2 * (Real.log b - Real.log a) ^ 2)) ≤
      Real.exp (-((T'' * q / N) ^ 2) * (((b - a) / q : ℕ) : ℝ) ^ 2) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsub : ((b - a : ℕ) : ℝ) = (((b - a) / q : ℕ) : ℝ) * q := by
    exact_mod_cast (Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hab.le).mp hmod)).symm
  have hlog : (((b - a) / q : ℕ) : ℝ) * q / N ≤ Real.log b - Real.log a := by
    have h1 := log_sub_ge_div_of_le ha hab.le hb; rwa [← Nat.cast_sub hab.le, hsub] at h1
  have hnn : 0 ≤ (((b - a) / q : ℕ) : ℝ) * (T'' * q / N) := by positivity
  have h1 : (((b - a) / q : ℕ) : ℝ) * (T'' * q / N) ≤ T'' * (Real.log b - Real.log a) :=
    calc _ = T'' * ((((b - a) / q : ℕ) : ℝ) * q / N) := by ring
      _ ≤ T'' * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left hlog hT''.le
  have hsq : (T'' * q / N) ^ 2 * (((b - a) / q : ℕ) : ℝ) ^ 2 ≤
      T'' ^ 2 * (Real.log b - Real.log a) ^ 2 := by
    calc _ = ((((b - a) / q : ℕ) : ℝ) * (T'' * q / N)) ^ 2 := by ring
      _ ≤ (T'' * (Real.log b - Real.log a)) ^ 2 := sq_le_sq' (by linarith) h1
      _ = _ := by ring
  exact Real.exp_le_exp.mpr (by linarith)

private lemma sum_congr_modEq_exp_log_sq_le {q N : ℕ} [NeZero q] {T'' : ℝ} (hT'' : 0 < T'')
    (hN : 1 ≤ N) {m : ℕ} (hm : m ∈ Icc 1 N) :
    ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]),
        Real.exp (-(T'' ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      1 + Real.sqrt Real.pi * N / (T'' * q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_mem := mem_Icc.mp hm
  let c : ℝ := (T'' * q / N) ^ 2
  let S_gt := (Ioc m N).filter (fun n ↦ m ≡ n [MOD q])
  let S_lt := (Ico 1 m).filter (fun n ↦ n ≡ m [MOD q])
  have hpart : (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]) = insert m (S_gt ∪ S_lt) := by
    ext n; simp only [S_gt, S_lt, mem_filter, mem_Icc, mem_insert, mem_union, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨⟨h1, h2⟩, hmod⟩ ↦ by
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · right; right; exact ⟨⟨h1, hlt⟩, hmod.symm⟩
        · left; rfl
        · right; left; exact ⟨⟨hgt, h2⟩, hmod⟩,
      fun h ↦ by
        rcases h with rfl | ⟨⟨hgt, h2⟩, hmod⟩ | ⟨⟨h1, hlt⟩, hmod⟩
        · exact ⟨hm_mem, Nat.ModEq.refl _⟩
        · exact ⟨⟨by omega, h2⟩, hmod⟩
        · exact ⟨⟨h1, by omega⟩, hmod.symm⟩⟩
  have hdisj : Disjoint S_gt S_lt := disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [S_gt, S_lt, mem_filter, mem_Ioc, mem_Ico] at h1 h2; omega
  have hm_not : m ∉ S_gt ∪ S_lt := by
    simp only [S_gt, S_lt, mem_union, mem_filter, mem_Ioc, mem_Ico]; omega
  rw [hpart, sum_insert hm_not, sum_union hdisj]
  have hgt_sub : S_gt.image (fun n ↦ (n - m) / q) ⊆ Icc 1 N := fun _ hk ↦ by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk; simp only [S_gt, mem_filter, mem_Ioc] at hn
    exact modEq_quot_mem_Icc hn.1.1 hn.1.2 hn.2
  have hlt_sub : S_lt.image (fun n ↦ (m - n) / q) ⊆ Icc 1 N := fun _ hk ↦ by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk; simp only [S_lt, mem_filter, mem_Ico] at hn
    exact modEq_quot_mem_Icc hn.1.2 hm_mem.2 hn.2
  have hgt_le : ∑ n ∈ S_gt, Real.exp (-(T'' ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    calc _ ≤ ∑ n ∈ S_gt, Real.exp (-c * (((n - m) / q : ℕ) : ℝ) ^ 2) := sum_le_sum fun n hn ↦ by
          simp only [S_gt, mem_filter, mem_Ioc] at hn
          simpa [c, neg_mul] using exp_neg_log_diff_sq_le hT'' hm_mem.1 hn.1.1 hn.1.2 hn.2
      _ = ∑ k ∈ S_gt.image (fun n ↦ (n - m) / q), Real.exp (-c * (k : ℝ) ^ 2) := by
          refine (sum_image (f := fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2))
            fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).symm
          simp only [mem_coe, S_gt, mem_filter, mem_Ioc] at hn₁ hn₂
          have h1 := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hn₁.1.1.le).mp hn₁.2)
          have h2 := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hn₂.1.1.le).mp hn₂.2)
          calc n₁ = m + (n₁ - m) := (Nat.add_sub_of_le hn₁.1.1.le).symm
            _ = m + ((n₁ - m) / q) * q := by rw [h1]
            _ = m + ((n₂ - m) / q) * q := by rw [heq]
            _ = m + (n₂ - m) := by rw [h2]
            _ = n₂ := Nat.add_sub_of_le hn₂.1.1.le
      _ ≤ _ := by
          rw [← sum_sdiff hgt_sub]
          exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hlt_le : ∑ n ∈ S_lt, Real.exp (-(T'' ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      ∑ k ∈ Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    calc _ ≤ ∑ n ∈ S_lt, Real.exp (-c * (((m - n) / q : ℕ) : ℝ) ^ 2) := sum_le_sum fun n hn ↦ by
          simp only [S_lt, mem_filter, mem_Ico] at hn
          rw [show (Real.log n - Real.log m) ^ 2 = (Real.log m - Real.log n) ^ 2 by ring]
          simpa [c, neg_mul] using exp_neg_log_diff_sq_le hT'' hn.1.1 hn.1.2 hm_mem.2 hn.2
      _ = ∑ k ∈ S_lt.image (fun n ↦ (m - n) / q), Real.exp (-c * (k : ℝ) ^ 2) := by
          refine (sum_image (f := fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2))
            fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).symm
          simp only [mem_coe, S_lt, mem_filter, mem_Ico] at hn₁ hn₂
          have h1 := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hn₁.1.2.le).mp hn₁.2)
          have h2 := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hn₂.1.2.le).mp hn₂.2)
          have hsub : m - n₁ = m - n₂ := by rw [← h1, heq, h2]
          omega
      _ ≤ _ := by
          rw [← sum_sdiff hlt_sub]
          exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hint := sum_exp_neg_mul_sq_le_sqrt_pi_div (by positivity : 0 < c) N
  have hsqrt : Real.sqrt (Real.pi / c) = Real.sqrt Real.pi * N / (T'' * q) := by
    rw [show Real.pi / c = Real.pi * (N / (T'' * q)) ^ 2 by dsimp [c]; field_simp,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]; ring
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    Real.exp_zero]
  linarith

private lemma gaussian_weighted_integral_bound {q : ℕ} [NeZero q] {N : ℕ} (hN : 1 ≤ N)
    (a : ℕ → ℂ) {T'' : ℝ} (hT'' : 0 < T'') :
    (∫ u : ℝ, Real.exp (-(1 / (4 * T'' ^ 2)) * u ^ 2) *
        ∑ χ : DirichletCharacter ℂ q,
          ‖dirichletCharPoly N a χ ((0 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
      (2 * T'' * Real.sqrt Real.pi) * (q.totient : ℝ) *
        (1 + Real.sqrt Real.pi * N / (T'' * q)) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  set b : ℝ := 1 / (4 * T'' ^ 2)
  have hb : 0 < b := by positivity
  set G : ℝ → ℝ := fun u ↦ ∑ χ : DirichletCharacter ℂ q,
    ‖dirichletCharPoly N a χ ((0 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
  have h_int_nn : 0 ≤ ∫ u : ℝ, Real.exp (-b * u ^ 2) * G u :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ sq_nonneg _)
  let Cmn : ℕ → ℕ → ℂ := fun m n ↦
    a m * star (a n) * ∑ χ : DirichletCharacter ℂ q, χ (m : ZMod q) * star (χ (n : ZMod q))
  let E : ℕ → ℕ → ℝ → ℂ := fun m n u ↦
    Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (u : ℂ)) *
      Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2)
  have hF_int : ∀ m n, Integrable (fun u ↦ Cmn m n * E m n u) := fun m n ↦ by
    have hq := integrable_cexp_quadratic (b := (b : ℂ)) (by simpa using hb)
      (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ)) 0
    have hfn : (fun u : ℝ ↦ Cmn m n * E m n u) = fun u : ℝ ↦ Cmn m n *
        Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 +
          Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (u : ℂ) + 0) :=
      funext fun u ↦ by dsimp [E]; rw [← Complex.exp_add]; congr 2; ring
    rw [hfn]; exact hq.const_mul (Cmn m n)
  have hG_expand : ∀ u : ℝ,
      ((Real.exp (-b * u ^ 2) * G u : ℝ) : ℂ) =
        ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, Cmn m n * E m n u := fun u ↦ by
    have hsq : ∀ χ : DirichletCharacter ℂ q,
        ((‖dirichletCharPoly N a χ ((0 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (a m * star (a n)) *
            (χ (m : ZMod q) * star (χ (n : ZMod q))) *
            Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (u : ℂ)) := fun χ ↦ by
      have hpoly : dirichletCharPoly N a χ ((0 : ℂ) + (u : ℂ) * Complex.I) =
          ∑ n ∈ Icc 1 N, (a n * χ (n : ZMod q)) * Complex.exp (-Complex.I * Real.log n * u) := by
        rw [dirichletCharPoly_zero_re_eq, dirichletPoly_apply (fun _ hn ↦ (mem_Icc.mp hn).1)]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hpoly, star_sum, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
      have hstar_exp : star (Complex.exp (-Complex.I * (Real.log n : ℂ) * (u : ℂ))) =
          Complex.exp (Complex.I * (Real.log n : ℂ) * (u : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]; congr 1; ring
      rw [star_mul, star_mul, hstar_exp,
        show (a m * χ (m : ZMod q) * Complex.exp (-Complex.I * (Real.log m : ℂ) * (u : ℂ))) *
            (Complex.exp (Complex.I * (Real.log n : ℂ) * (u : ℂ)) *
              (star (χ (n : ZMod q)) * star (a n))) =
          (a m * star (a n)) * (χ (m : ZMod q) * star (χ (n : ZMod q))) *
            (Complex.exp (-Complex.I * (Real.log m : ℂ) * (u : ℂ)) *
              Complex.exp (Complex.I * (Real.log n : ℂ) * (u : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [G, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_sum, hsq]
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))) (t := Icc 1 N)]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))) (t := Icc 1 N)]
    refine sum_congr rfl fun n _ ↦ ?_
    dsimp [Cmn, E]; simp_rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  have h_int_real : Integrable fun u : ℝ ↦ Real.exp (-b * u ^ 2) * G u :=
    Complex.reCLM.integrable_comp
      ((integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hF_int m n).congr
        (Filter.Eventually.of_forall fun u ↦ (hG_expand u).symm))
  have hint_eq : ((∫ u : ℝ, Real.exp (-b * u ^ 2) * G u : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, Cmn m n *
        (((2 * T'' * Real.sqrt Real.pi : ℝ) : ℂ) *
          ((Real.exp (-(T'' ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)) := by
    change Complex.ofRealCLM (∫ u : ℝ, Real.exp (-b * u ^ 2) * G u) = _
    rw [← Complex.ofRealCLM.integral_comp_comm h_int_real]
    simp_rw [Complex.ofRealCLM_apply, hG_expand]
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hF_int m n]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ hF_int m n]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]; congr 1; dsimp [E]
    rw [fourierIntegral_gaussian (by simpa using hb) ((Real.log n - Real.log m : ℝ) : ℂ)]
    have hsqrt_b : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
        ((2 * T'' * Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos hb).le, ← Real.sqrt_eq_rpow]
      congr 1
      rw [show Real.pi / b = Real.pi * (2 * T'') ^ 2 by dsimp [b]; field_simp; norm_num,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by linarith)]; ring
    have hexp_b :
        Complex.exp (-((Real.log n - Real.log m : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ))) =
          ((Real.exp (-(T'' ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; dsimp [b]; push_cast; field_simp [hT''.ne']
    rw [hsqrt_b, hexp_b]
  let w : ℕ → ℕ → ℝ := fun m n ↦ Real.exp (-(T'' ^ 2 * (Real.log n - Real.log m) ^ 2))
  have hnorm_le : (∫ u : ℝ, Real.exp (-b * u ^ 2) * G u) ≤
      (2 * T'' * Real.sqrt Real.pi) * (q.totient : ℝ) *
        ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]),
          ‖a m‖ * ‖a n‖ * w m n := by
    rw [show (∫ u : ℝ, Real.exp (-b * u ^ 2) * G u) =
        ‖((∫ u : ℝ, Real.exp (-b * u ^ 2) * G u : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_of_nonneg h_int_nn], hint_eq]
    refine ((norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ norm_sum_le _ _)).trans ?_
    calc _ ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (2 * T'' * Real.sqrt Real.pi) *
            (if m ≡ n [MOD q] then (q.totient : ℝ) else 0) * (‖a m‖ * ‖a n‖ * w m n) := by
          refine sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦ ?_
          simp_rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * T'' * Real.sqrt Real.pi),
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have hCmn : ‖Cmn m n‖ ≤ ‖a m‖ * ‖a n‖ *
              (if m ≡ n [MOD q] then (q.totient : ℝ) else 0) := by
            dsimp [Cmn]; rw [norm_mul, norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_left (norm_sum_dirichletChar_mul_star_le m n) (by positivity)
          exact (mul_le_mul_of_nonneg_right hCmn (by positivity)).trans_eq (by ring)
      _ = _ := by
          rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum, sum_filter]; refine sum_congr rfl fun n _ ↦ ?_; split_ifs <;> ring
  have hsymm_sum :
      (∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), ‖a m‖ * ‖a n‖ * w m n) ≤
        ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 * ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), w m n := by
    have h_amgm :
        (∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), ‖a m‖ * ‖a n‖ * w m n) ≤
          ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]),
            ((1 / 2 : ℝ) * (‖a m‖ ^ 2 * w m n) + (1 / 2 : ℝ) * (‖a n‖ ^ 2 * w m n)) :=
      sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦ by
        have h2 : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
          linarith [sq_nonneg (‖a m‖ - ‖a n‖)]
        calc ‖a m‖ * ‖a n‖ * w m n ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * w m n :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = _ := by ring
    have h_swap :
        (∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), ‖a n‖ ^ 2 * w m n) =
          ∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), ‖a m‖ ^ 2 * w m n := by
      simp_rw [sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
      have hw : w n m = w m n := by dsimp [w]; ring_nf
      simp only [Nat.ModEq.comm, hw]
    have h_out :
        (∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), ‖a m‖ ^ 2 * w m n) =
          ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 * ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), w m n :=
      sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    refine h_amgm.trans_eq ?_
    simp_rw [sum_add_distrib, ← mul_sum]; rw [h_swap, h_out]; ring
  have h_final :
      (∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 * ∑ n ∈ (Icc 1 N).filter (fun n ↦ m ≡ n [MOD q]), w m n) ≤
        (1 + Real.sqrt Real.pi * N / (T'' * q)) * ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun m hm ↦ (mul_le_mul_of_nonneg_left
      (sum_congr_modEq_exp_log_sq_le hT'' hN hm) (sq_nonneg _)).trans_eq (mul_comm _ _)
  exact (hnorm_le.trans (mul_le_mul_of_nonneg_left (hsymm_sum.trans h_final)
    (by positivity))).trans_eq (by ring)

/-- **Continuous $\chi$-summed mean-value theorem for Dirichlet polynomials**: for $q \ge 1$,
$N \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, and any $A \le B$,
$$\int_A^B \sum_{\chi \bmod q} \Bigl\|\sum_{n=1}^N a_n \chi(n) n^{-i t}\Bigr\|^2 \, dt \le
  16 (q (B - A) + N) \sum_{n=1}^N \|a_n\|^2.$$
This holds uniformly for all interval lengths $B - A \ge 0$, including short intervals
$B - A < 1$. -/
theorem integral_sum_dirichletCharPoly_norm_sq_le {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ)
    {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B, ∑ χ : DirichletCharacter ℂ q,
        ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      16 * ((q : ℝ) * (B - A) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · rw [intervalIntegral.integral_same]; positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [dirichletCharPoly_zero_left]
  set M : ℝ := (A + B) / 2
  set T'' : ℝ := (B - A) / 2
  have hT''_pos : 0 < T'' := half_pos (sub_pos.mpr hlt)
  set a' : ℕ → ℂ := fun n ↦ a n * Complex.exp (-Complex.I * Real.log n * M)
  have ha'_norm : ∀ n, ‖a' n‖ = ‖a n‖ := fun n ↦ by
    dsimp [a']; rw [norm_mul, show -Complex.I * (Real.log n : ℂ) * (M : ℂ) =
      (((-Real.log n * M : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hshift : ∀ (χ : DirichletCharacter ℂ q) (u : ℝ),
      dirichletCharPoly N a χ ((0 : ℂ) + ((M + u : ℝ) : ℂ) * Complex.I) =
        dirichletCharPoly N a' χ ((0 : ℂ) + (u : ℂ) * Complex.I) := fun χ u ↦ by
    simp only [dirichletCharPoly_zero_re_eq, dirichletPoly_apply (fun _ hn ↦ (mem_Icc.mp hn).1)]
    refine sum_congr rfl fun n _ ↦ ?_; dsimp [a']
    rw [show -Complex.I * (Real.log n : ℂ) * ((M + u : ℝ) : ℂ) =
        (-Complex.I * (Real.log n : ℂ) * (M : ℂ)) +
          (-Complex.I * (Real.log n : ℂ) * (u : ℂ)) by push_cast; ring, Complex.exp_add]; ring
  have hint_shift :
      (∫ t in A..B, ∑ χ : DirichletCharacter ℂ q,
          ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ u in (-T'')..T'', ∑ χ : DirichletCharacter ℂ q,
          ‖dirichletCharPoly N a' χ ((0 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun t ↦ ∑ χ : DirichletCharacter ℂ q,
        ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) M (a := -T'') (b := T'')
    rw [show M + -T'' = A by dsimp [M, T'']; ring,
      show M + T'' = B by dsimp [M, T'']; ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ sum_congr rfl fun χ _ ↦ by rw [hshift χ u]
  set b : ℝ := 1 / (4 * T'' ^ 2)
  have hb : 0 < b := by positivity
  set G : ℝ → ℝ := fun u ↦ ∑ χ : DirichletCharacter ℂ q,
    ‖dirichletCharPoly N a' χ ((0 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
  have hG_cont : Continuous G := continuous_finsetSum _ fun χ _ ↦
    (continuous_pow 2).comp (continuous_dirichletCharPoly_vertical N a' χ 0).norm
  have h_pt_gauss : ∀ u ∈ Set.Icc (-T'') T'',
      G u ≤ Real.exp (1 / 4) * (Real.exp (-b * u ^ 2) * G u) := fun u hu ↦ by
    have hbu : b * u ^ 2 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (sq_le_sq' hu.1 hu.2) hb.le).trans_eq
      (by dsimp [b]; field_simp [hT''_pos.ne'])
    have hexp : 1 ≤ Real.exp (1 / 4) * Real.exp (-b * u ^ 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    exact ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hexp (sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (by ring)
  have hG_bdd : ∀ u : ℝ, G u ≤ (q.totient : ℝ) * (∑ n ∈ Icc 1 N, ‖a' n‖) ^ 2 := fun u ↦ by
    have h_one_χ : ∀ χ : DirichletCharacter ℂ q,
        ‖dirichletCharPoly N a' χ ((0 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          ∑ n ∈ Icc 1 N, ‖a' n‖ := fun χ ↦ by
      rw [dirichletCharPoly_def]; refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      have hnorm_cpow : ‖(n : ℂ) ^ (-((0 : ℂ) + (u : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((0 : ℂ) + (u : ℂ) * Complex.I) = -Complex.I * (u : ℂ) by ring,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      rw [norm_mul, norm_mul, hnorm_cpow, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    calc G u ≤ ∑ _χ : DirichletCharacter ℂ q, (∑ n ∈ Icc 1 N, ‖a' n‖) ^ 2 :=
          sum_le_sum fun χ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_one_χ χ) 2
      _ = (q.totient : ℝ) * (∑ n ∈ Icc 1 N, ‖a' n‖) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have h_gauss_int : Integrable fun u : ℝ ↦ Real.exp (-b * u ^ 2) * G u := by
    refine ((integrable_exp_neg_mul_sq hb).const_mul
      ((q.totient : ℝ) * (∑ n ∈ Icc 1 N, ‖a' n‖) ^ 2)).mono'
      (((Real.continuous_exp.comp (by fun_prop)).mul hG_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ sq_nonneg _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hG_bdd u) (Real.exp_pos _).le
  have h_int_le : (∫ u in (-T'')..T'', G u) ≤
      Real.exp (1 / 4) * ∫ u : ℝ, Real.exp (-b * u ^ 2) * G u := by
    have hG_ii : IntervalIntegrable G volume (-T'') T'' := hG_cont.intervalIntegrable (-T'') T''
    have hR_ii : IntervalIntegrable (fun u ↦ Real.exp (1 / 4) * (Real.exp (-b * u ^ 2) * G u))
        volume (-T'') T'' :=
      ((Real.continuous_exp.comp (by fun_prop)).mul hG_cont).const_mul _ |>.intervalIntegrable
        (-T'') T''
    have h1 := intervalIntegral.integral_mono_on (by linarith) hG_ii hR_ii h_pt_gauss
    have h2 : (∫ u in (-T'')..T'', Real.exp (1 / 4) * (Real.exp (-b * u ^ 2) * G u)) =
        Real.exp (1 / 4) * ∫ u in Set.Ioc (-T'') T'', Real.exp (-b * u ^ 2) * G u := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    have h3 : (∫ u in Set.Ioc (-T'') T'', Real.exp (-b * u ^ 2) * G u) ≤
        ∫ u : ℝ, Real.exp (-b * u ^ 2) * G u :=
      setIntegral_le_integral h_gauss_int
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le
          (sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hexp_quarter : Real.exp (1 / 4) ≤ 4 / 3 := by
    have h := Real.add_one_le_exp (-1 / 4 : ℝ)
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg] at h
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4)
      (by linarith : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹)
  have hsqrt_pi : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_le_four]⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h_const :
      Real.exp (1 / 4) * ((2 * T'' * Real.sqrt Real.pi) * (q.totient : ℝ) *
        (1 + Real.sqrt Real.pi * N / (T'' * q))) ≤ 16 * ((q : ℝ) * (B - A) + N) := by
    have htot_le : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have h1 : (2 * T'' * Real.sqrt Real.pi) * (q.totient : ℝ) *
          (1 + Real.sqrt Real.pi * N / (T'' * q)) ≤
        (2 * T'' * Real.sqrt Real.pi) * q * (1 + Real.sqrt Real.pi * N / (T'' * q)) := by gcongr
    have h2 : (2 * T'' * Real.sqrt Real.pi) * q * (1 + Real.sqrt Real.pi * N / (T'' * q)) =
        Real.sqrt Real.pi * (q : ℝ) * (B - A) + 2 * Real.pi * N := by
      calc _ = (2 * T'') * Real.sqrt Real.pi * q +
              2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * N * ((T'' * q) / (T'' * q)) := by ring
        _ = _ := by
            rw [Real.mul_self_sqrt Real.pi_pos.le, div_self (mul_pos hT''_pos hq_pos).ne',
              show 2 * T'' = B - A by dsimp [T'']; ring]; ring
    have h3 : Real.sqrt Real.pi * (q : ℝ) * (B - A) + 2 * Real.pi * N ≤
        2 * ((q : ℝ) * (B - A)) + 8 * N := by
      have hqBA : 0 ≤ (q : ℝ) * (B - A) := mul_nonneg hq_pos.le (sub_nonneg.mpr hAB)
      have hpi8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    calc _ ≤ (4 / 3 : ℝ) * (2 * ((q : ℝ) * (B - A)) + 8 * N) :=
          mul_le_mul hexp_quarter (h1.trans (h2.le.trans h3)) (by positivity) (by norm_num)
      _ ≤ 16 * ((q : ℝ) * (B - A) + N) := by
          linarith [mul_nonneg hq_pos.le (sub_nonneg.mpr hAB), Nat.cast_nonneg (α := ℝ) N]
  have ha_eq : ∑ n ∈ Icc 1 N, ‖a' n‖ ^ 2 = ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 :=
    sum_congr rfl fun n _ ↦ by rw [ha'_norm n]
  calc _ = ∫ u in (-T'')..T'', G u := hint_shift
    _ ≤ Real.exp (1 / 4) * ∫ u : ℝ, Real.exp (-b * u ^ 2) * G u := h_int_le
    _ ≤ Real.exp (1 / 4) * ((2 * T'' * Real.sqrt Real.pi) * (q.totient : ℝ) *
          (1 + Real.sqrt Real.pi * N / (T'' * q)) * ∑ n ∈ Icc 1 N, ‖a' n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (gaussian_weighted_integral_bound hN_pos a' hT''_pos)
          (Real.exp_pos _).le
    _ = _ := by rw [ha_eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_const (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### Fixed-line discrete $\chi$-summed mean-value theorem -/

/-- **Fixed-line discrete $\chi$-summed mean-value theorem**: for $q \ge 1$, $N \in \mathbb{N}$,
$a : \mathbb{N} \to \mathbb{C}$, $\delta > 0$, $T \ge 0$, and for each $\chi \bmod q$ a
$\delta$-separated finite set $S_\chi \subseteq [T_0 + \delta/2,\, T_0 + T - \delta/2]$,
$$\sum_{\chi \bmod q} \sum_{t \in S_\chi}
  \Bigl\|\sum_{n=1}^N a_n \chi(n) n^{-it}\Bigr\|^2 \le
  24 (q T + N) (\delta^{-1} + \log N) \sum_{n=1}^N \|a_n\|^2.$$ -/
theorem sum_dirichletCharPoly_norm_sq_fixed_line_le {q : ℕ} [NeZero q] (N : ℕ)
    (a : ℕ → ℂ) (S : DirichletCharacter ℂ q → Finset ℝ) {T₀ T δ : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T)
    (hsub : ∀ χ, ∀ t ∈ S χ, T₀ + δ / 2 ≤ t ∧ t ≤ T₀ + T - δ / 2)
    (hsep : ∀ χ, ∀ t ∈ S χ, ∀ t' ∈ S χ, t ≠ t' → δ ≤ |t - t'|) :
    ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
        ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      24 * ((q : ℝ) * T + (N : ℝ)) * (δ⁻¹ + Real.log N) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [dirichletCharPoly_zero_left]
  set lam : ℝ := if 2 ≤ N then Real.log N else δ⁻¹
  have hlam : 0 < lam := by
    dsimp [lam]; split_ifs with hN2
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    · exact inv_pos.mpr hδ
  have hAB : T₀ ≤ T₀ + T := le_add_of_nonneg_right hT
  have h_sobolev : ∀ χ : DirichletCharacter ℂ q,
      ∑ t ∈ S χ, ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (1 / δ + lam / 2) * (∫ t in T₀..(T₀ + T),
            ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
        (1 / (2 * lam)) * (∫ t in T₀..(T₀ + T),
            ‖dirichletCharPoly N (gallagherWindowCoeff 0 a) χ
              ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := fun χ ↦ by
    have hsob := sum_dirichletPoly_norm_sq_sobolev_le (S χ) (fun t : ℝ ↦ t) hδ hAB hlam
      (fun t ht ↦ ⟨by linarith [(hsub χ t ht).1], by linarith [(hsub χ t ht).2]⟩)
      (fun t ht t' ht' hne ↦ hsep χ t ht t' ht' hne)
      (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) 0
    simpa only [char_gallagherWindowCoeff_eq, dirichletCharPoly_zero_re_eq] using hsob
  have hint_comm : ∀ b : ℕ → ℂ,
      ∑ χ : DirichletCharacter ℂ q,
          (∫ t in T₀..(T₀ + T),
            ‖dirichletCharPoly N b χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in T₀..(T₀ + T), ∑ χ : DirichletCharacter ℂ q,
          ‖dirichletCharPoly N b χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun b ↦
    (intervalIntegral.integral_finsetSum fun χ _ ↦
      ((continuous_pow 2).comp
        (continuous_dirichletCharPoly_vertical N b χ 0).norm).intervalIntegrable _ _).symm
  have hsum_sob :
      ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
          ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (1 / δ + lam / 2) * (∫ t in T₀..(T₀ + T), ∑ χ : DirichletCharacter ℂ q,
            ‖dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
        (1 / (2 * lam)) * (∫ t in T₀..(T₀ + T), ∑ χ : DirichletCharacter ℂ q,
            ‖dirichletCharPoly N (gallagherWindowCoeff 0 a) χ
              ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
    refine (sum_le_sum fun χ _ ↦ h_sobolev χ).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hint_comm a, hint_comm (gallagherWindowCoeff 0 a)]
  have hI1 := integral_sum_dirichletCharPoly_norm_sq_le (q := q) N a hAB
  have hI2 :=
    (integral_sum_dirichletCharPoly_norm_sq_le (q := q) N (gallagherWindowCoeff 0 a) hAB).trans
      (mul_le_mul_of_nonneg_left (sum_norm_gallagherWindowCoeff_zero_sq_Icc_le N a) (by positivity))
  rw [show T₀ + T - T₀ = T by ring] at hI1 hI2
  have h_fac : (1 / δ + lam / 2) * 16 + (1 / (2 * lam)) * 16 * (Real.log N) ^ 2 ≤
      24 * (δ⁻¹ + Real.log N) := by
    by_cases hN2 : 2 ≤ N
    · have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [show lam = Real.log N by dsimp [lam]; simp [hN2]]
      rw [show (1 / δ + Real.log N / 2) * 16 + (1 / (2 * Real.log N)) * 16 * (Real.log N) ^ 2 =
          16 * (δ⁻¹ + Real.log N) by field_simp [hδ.ne', hlog_pos.ne']; ring]
      nlinarith [inv_pos.mpr hδ, hlog_pos]
    · have hN1 : N = 1 := by omega
      rw [show lam = δ⁻¹ by dsimp [lam]; simp [hN2], hN1]
      simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      rw [show (1 / δ + δ⁻¹ / 2) * 16 = 24 * δ⁻¹ by field_simp [hδ.ne']; ring]
  calc _ ≤ (1 / δ + lam / 2) * (16 * ((q : ℝ) * T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2) +
          (1 / (2 * lam)) * (16 * ((q : ℝ) * T + N) *
            ((Real.log N) ^ 2 * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2)) :=
        hsum_sob.trans (add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
          (mul_le_mul_of_nonneg_left hI2 (by positivity)))
    _ = ((1 / δ + lam / 2) * 16 + (1 / (2 * lam)) * 16 * (Real.log N) ^ 2) *
          (((q : ℝ) * T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2) := by ring
    _ ≤ (24 * (δ⁻¹ + Real.log N)) * (((q : ℝ) * T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h_fac
          (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = _ := by ring

/-! ### Montgomery's hybrid mean-value theorem for varying real parts -/

private lemma card_finset_separated_le (S : Finset ℂ) {T₀ T δ : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T)
    (hsub : ∀ s ∈ S, T₀ + δ / 2 ≤ s.im ∧ s.im ≤ T₀ + T - δ / 2)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ ≤ |s.im - s'.im|) :
    (S.card : ℝ) ≤ T * δ⁻¹ := by
  let I : ℂ → Set ℝ := fun s ↦ Set.Ioc (s.im - δ / 2) (s.im + δ / 2)
  have hI_disj : (S : Set ℂ).Pairwise (Function.onFun Disjoint I) := fun s hs s' hs' hne ↦
    Set.disjoint_left.mpr fun _ hts hts' ↦ by
      have hsp := hsep s hs s' hs' hne
      rcases le_total s.im s'.im with hle | hge
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [hts.2, hts'.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hsp; linarith [hts'.2, hts.1]
  have hI_sub : ∀ s ∈ S, I s ⊆ Set.Ioc T₀ (T₀ + T) := fun s hs _ ht ↦
    ⟨by linarith [(hsub s hs).1, ht.1], by linarith [(hsub s hs).2, ht.2]⟩
  have h_one_int : ∀ s ∈ S, IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (I s) volume := fun _ _ ↦
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hT_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc T₀ (T₀ + T)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h_sum_eq : ∑ s ∈ S, ∫ _t in I s, (1 : ℝ) = (S.card : ℝ) * δ := by
    have h_each : ∀ s ∈ S, ∫ _t in I s, (1 : ℝ) = δ := fun s _ ↦ by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
        smul_eq_mul]; ring
    rw [sum_congr rfl h_each, sum_const, nsmul_eq_mul]
  have h_union_le : (∫ _t in ⋃ s ∈ S, I s, (1 : ℝ)) ≤ T := by
    have hmono := setIntegral_mono_set hT_int (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (Filter.Eventually.of_forall fun _ ht ↦ by
        rcases Set.mem_iUnion₂.mp ht with ⟨s, hs, hts⟩; exact hI_sub s hs hts)
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
      smul_eq_mul] at hmono
    linarith
  have h_card_mul : (S.card : ℝ) * δ ≤ T := by
    rw [← h_sum_eq, ← integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) hI_disj h_one_int]
    exact h_union_le
  exact (le_mul_inv_iff₀ hδ).mpr h_card_mul

private lemma rpow_neg_sub_succ_le_log_log {k : ℕ} (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ (k : ℝ) ^ (-Δ) - ((k + 1 : ℕ) : ℝ) ^ (-Δ) ∧
      (k : ℝ) ^ (-Δ) - ((k + 1 : ℕ) : ℝ) ^ (-Δ) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hk_pos hk_lt.le (neg_nonpos.mpr hΔ)), ?_⟩
  let h : ℝ → ℝ := fun x ↦ x ^ (-Δ) + Real.log (Real.log x)
  let h' : ℝ → ℝ := fun x ↦ -Δ * x ^ (-Δ - 1) + (x * Real.log x)⁻¹
  have hx_info : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), 1 < x ∧ 0 < Real.log x := fun x hx ↦
    ⟨by linarith [show (2 : ℝ) ≤ x from le_trans (by exact_mod_cast hk) hx.1],
      Real.log_pos (by linarith [show (2 : ℝ) ≤ x from le_trans (by exact_mod_cast hk) hx.1])⟩
  have hcont : ContinuousOn h (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (zero_lt_one.trans (hx_info x hx).1).ne').add
      (Real.continuousOn_log.comp (Real.continuousOn_log.comp continuousOn_id fun x hx ↦
        (zero_lt_one.trans (hx_info x hx).1).ne') fun x hx ↦ (hx_info x hx).2.ne')
  have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt h (h' x) x := fun x hx ↦ by
    have hxIcc : x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := ⟨hx.1.le, hx.2.le⟩
    have hx0 : 0 < x := zero_lt_one.trans (hx_info x hxIcc).1
    have hlog0 : 0 < Real.log x := (hx_info x hxIcc).2
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t)) (x * Real.log x)⁻¹ x := by
      have hd := (Real.hasDerivAt_log hlog0.ne').comp x (Real.hasDerivAt_log hx0.ne')
      change HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x at hd
      rwa [← mul_inv_rev] at hd
    exact (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).add hd2
  obtain ⟨u, hu, hsl⟩ := exists_hasDerivAt_eq_slope h h' hk_lt hcont hderiv
  have huIcc : u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := ⟨hu.1.le, hu.2.le⟩
  have hu0 : 0 < u := zero_lt_one.trans (hx_info u huIcc).1
  have hlog_u : 0 < Real.log u := (hx_info u huIcc).2
  have h_deriv_nn : 0 ≤ h' u := by
    have h_exp : (Δ * Real.log u) * Real.exp (-(Δ * Real.log u)) ≤ 1 := by
      calc _ ≤ Real.exp (Δ * Real.log u) * Real.exp (-(Δ * Real.log u)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (Δ * Real.log u)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hurpow : u ^ (-Δ - 1) = Real.exp (-(Δ * Real.log u)) * u⁻¹ := by
      rw [Real.rpow_sub hu0, Real.rpow_one, Real.rpow_def_of_pos hu0, div_eq_mul_inv]; congr 2; ring
    have hcmp : Δ * u ^ (-Δ - 1) ≤ (u * Real.log u)⁻¹ := by
      rw [hurpow, inv_eq_one_div (u * Real.log u), le_div_iff₀ (mul_pos hu0 hlog_u)]
      calc _ = (Δ * Real.log u) * Real.exp (-(Δ * Real.log u)) * (u⁻¹ * u) := by ring
        _ = (Δ * Real.log u) * Real.exp (-(Δ * Real.log u)) := by
            rw [inv_mul_cancel₀ hu0.ne', mul_one]
        _ ≤ 1 := h_exp
    dsimp [h']; linarith
  have hslope_nn : 0 ≤ h ((k + 1 : ℕ) : ℝ) - h k := by
    rw [hsl] at h_deriv_nn
    exact (div_nonneg_iff.mp h_deriv_nn).elim (fun ⟨hn, _⟩ ↦ hn)
      (fun ⟨_, hd⟩ ↦ absurd hd (not_le_of_gt (sub_pos.mpr hk_lt)))
  dsimp [h] at hslope_nn; linarith

private lemma one_add_log_log_div_le {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    1 + Real.log (Real.log N / Real.log n) ≤
      2 * (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
  have h_nN : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog_N_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog_2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hlog_2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hlog_2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']; linarith [Real.log_le_log (by norm_num) hn2]
  have hratio_le : Real.log N / Real.log n ≤
      2 * (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))) := by
    calc Real.log N / Real.log n
        ≤ Real.log (2 * (N : ℝ)) / Real.log n :=
          div_le_div_of_nonneg_right (Real.log_le_log hN_pos (by linarith)) hlog_n_pos.le
      _ = (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))) *
            (Real.log (2 * (n : ℝ)) / Real.log n) := by
          field_simp [hlog_n_pos.ne', hlog_2n_pos.ne']
      _ ≤ (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))) * 2 := by
          gcongr; exact (div_le_iff₀ hlog_n_pos).mpr hlog_2n_le
      _ = _ := by ring
  have hlog_ratio_le : Real.log (Real.log N / Real.log n) ≤
      Real.log 2 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))) := by
    have h1 := Real.log_le_log (div_pos hlog_N_pos hlog_n_pos) hratio_le
    rwa [Real.log_mul (by norm_num) (div_pos hlog_2N_pos hlog_2n_pos).ne'] at h1
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
  have hlog_2ratio_nn : 0 ≤ Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))) :=
    Real.log_nonneg ((one_le_div hlog_2n_pos).mpr (Real.log_le_log (by linarith) (by linarith)))
  linarith

private lemma sum_Icc_mul_sum_Icc_comm {M : Type*} [CommSemiring M] (a b : ℕ) (f g : ℕ → M) :
    (∑ k ∈ Icc a b, f k * ∑ n ∈ Icc a k, g n) =
      ∑ n ∈ Icc a b, g n * ∑ k ∈ Icc n b, f k := by
  simp_rw [mul_sum, sum_sigma']
  refine sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ mul_comm _ _)
  · intro p hp; simp only [mem_sigma, mem_Icc] at hp ⊢
    exact ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
  · intro p hp; simp only [mem_sigma, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1.1, hp.2.1⟩⟩

private lemma sum_Icc_sub_succ_plus_top {n N : ℕ} (hnN : n ≤ N) (f : ℕ → ℝ) (c : ℝ) :
    (∑ k ∈ Icc n N, if k < N then f k - f (k + 1) else c) = (f n - f N) + c := by
  have hIcc : Icc n N = insert N (Ico n N) := by
    ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [hIcc, sum_insert right_notMem_Ico]
  have hIco : ∑ k ∈ Ico n N, (if k < N then f k - f (k + 1) else c) =
      ∑ k ∈ Ico n N, (f k - f (k + 1)) := sum_congr rfl fun k hk ↦ by simp [(mem_Ico.mp hk).2]
  have htel : ∑ k ∈ Ico n N, (f k - f (k + 1)) = f n - f N := by
    have hneg : ∑ k ∈ Ico n N, (f k - f (k + 1)) = -(∑ k ∈ Ico n N, (f (k + 1) - f k)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hneg, sum_Ico_sub f hnN]; ring
  simp [hIco, htel]; ring

private lemma abel_sum_dirichletCharPoly_tail {q N : ℕ} (hN : 2 ≤ N)
    (a : ℕ → ℂ) (ha_lt : ∀ n < 2, a n = 0) (χ : DirichletCharacter ℂ q) (s : ℂ) (σ₀ : ℝ) :
    let Δ := s.re - σ₀
    let b := fun n ↦ a n * Complex.ofReal ((n : ℝ) ^ (-σ₀))
    let α := fun k ↦ if k < N then (k : ℝ) ^ (-Δ) - ((k + 1 : ℕ) : ℝ) ^ (-Δ) else (N : ℝ) ^ (-Δ)
    dirichletCharPoly N a χ s =
      ∑ k ∈ Icc 2 N, Complex.ofReal (α k) *
        dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I) := by
  intro Δ b α
  have h_swap := sum_Icc_mul_sum_Icc_comm 2 N (fun k ↦ Complex.ofReal (α k))
    (fun n ↦ b n * χ (n : ZMod q) * (n : ℂ) ^ (-((0 : ℂ) + (s.im : ℂ) * Complex.I)))
  have h_rhs :
      (∑ k ∈ Icc 2 N, Complex.ofReal (α k) *
          dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)) =
        ∑ k ∈ Icc 2 N, Complex.ofReal (α k) *
          ∑ n ∈ Icc 2 k, b n * χ (n : ZMod q) *
            (n : ℂ) ^ (-((0 : ℂ) + (s.im : ℂ) * Complex.I)) :=
    sum_congr rfl fun k hk ↦ by
      congr 1; rw [dirichletCharPoly_def, show Icc 1 k = insert 1 (Icc 2 k) by
          ext n; simp only [mem_Icc, mem_insert]; have := (mem_Icc.mp hk).1; omega,
        sum_insert (by simp)]
      have hb1 : b 1 = 0 := by dsimp [b]; rw [ha_lt 1 (by omega), zero_mul]
      rw [hb1, zero_mul, zero_mul, zero_add]
  have h_lhs :
      dirichletCharPoly N a χ s = ∑ n ∈ Icc 2 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-s) := by
    rw [dirichletCharPoly_def,
      show Icc 1 N = insert 1 (Icc 2 N) by ext n; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp), ha_lt 1 (by omega), zero_mul, zero_mul, zero_add]
  rw [h_rhs, h_swap, h_lhs]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn_mem := mem_Icc.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_α : (∑ k ∈ Icc n N, Complex.ofReal (α k)) = Complex.ofReal ((n : ℝ) ^ (-Δ)) := by
    rw [← Complex.ofReal_sum]; congr 1
    exact (sum_Icc_sub_succ_plus_top hn_mem.2 (fun k ↦ (k : ℝ) ^ (-Δ))
      ((N : ℝ) ^ (-Δ))).trans (by ring)
  have hs_eq : -s = ((-σ₀ : ℝ) : ℂ) + ((-Δ : ℝ) : ℂ) +
      -((0 : ℂ) + (s.im : ℂ) * Complex.I) := by
    apply Complex.ext; · simp [Δ]; ring
    · simp
  have hcpow : (n : ℂ) ^ (-s) = Complex.ofReal ((n : ℝ) ^ (-σ₀)) *
      Complex.ofReal ((n : ℝ) ^ (-Δ)) * (n : ℂ) ^ (-((0 : ℂ) + (s.im : ℂ) * Complex.I)) := by
    rw [hs_eq, Complex.cpow_add _ _ hn_ne, Complex.cpow_add _ _ hn_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_cpow hn_pos.le]
  rw [hsum_α]; dsimp [b]; rw [hcpow]; ring

private lemma sum_dirichletCharPoly_tail_norm_sq_le {q : ℕ} [NeZero q] {N : ℕ} (hN : 2 ≤ N)
    (a : ℕ → ℂ) (ha_lt : ∀ n < 2, a n = 0)
    (A : DirichletCharacter ℂ q → Finset ℂ) (T₀ T σ₀ δ : ℝ) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hsub : ∀ χ, ∀ s ∈ A χ, T₀ + δ / 2 ≤ s.im ∧ s.im ≤ T₀ + T - δ / 2 ∧ σ₀ ≤ s.re)
    (hsep : ∀ χ, ∀ s ∈ A χ, ∀ s' ∈ A χ, s ≠ s' → δ ≤ |s.im - s'.im|) :
    ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ A χ, ‖dirichletCharPoly N a χ s‖ ^ 2 ≤
      48 * ((q : ℝ) * T + (N : ℝ)) * (δ⁻¹ + Real.log N) *
        ∑ n ∈ Icc 2 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) *
          (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ)))) := by
  let b : ℕ → ℂ := fun n ↦ a n * Complex.ofReal ((n : ℝ) ^ (-σ₀))
  have hb_lt : ∀ n < 2, b n = 0 := fun n hn ↦ by dsimp [b]; rw [ha_lt n hn, zero_mul]
  let α : ℝ → ℕ → ℝ := fun Δ k ↦
    if k < N then (k : ℝ) ^ (-Δ) - ((k + 1 : ℕ) : ℝ) ^ (-Δ) else (N : ℝ) ^ (-Δ)
  let β : ℕ → ℝ := fun k ↦
    if k < N then Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log k) else 1
  have hα_props : ∀ {Δ : ℝ}, 0 ≤ Δ → ∀ k ∈ Icc 2 N, 0 ≤ α Δ k ∧ α Δ k ≤ β k := by
    intro Δ hΔ k hk; rw [mem_Icc] at hk
    by_cases hkN : k < N
    · simpa [α, β, hkN] using rpow_neg_sub_succ_le_log_log hk.1 hΔ
    · have hk_eq : k = N := by omega
      simpa [α, β, hkN, hk_eq] using ⟨Real.rpow_nonneg (Nat.cast_nonneg N) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N))
          (neg_nonpos.mpr hΔ)⟩
  have h_pt_bound : ∀ (χ : DirichletCharacter ℂ q), ∀ s ∈ A χ,
      ‖dirichletCharPoly N a χ s‖ ^ 2 ≤
        ∑ k ∈ Icc 2 N, β k * ‖dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)‖ ^ 2 := by
    intro χ s hs; set Δ : ℝ := s.re - σ₀; have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hsub χ s hs).2.2
    have h_tri : ‖dirichletCharPoly N a χ s‖ ≤ ∑ k ∈ Icc 2 N,
        Real.sqrt (α Δ k) * (Real.sqrt (α Δ k) *
          ‖dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)‖) := by
      rw [abel_sum_dirichletCharPoly_tail hN a ha_lt χ s σ₀]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      have hα_nn := (hα_props hΔ k hk).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_nn, ← mul_assoc,
        Real.mul_self_sqrt hα_nn]
    have h_sq := (pow_le_pow_left₀ (norm_nonneg _) h_tri 2).trans (sum_mul_sq_le_sq_mul_sq (Icc 2 N)
      (fun k ↦ Real.sqrt (α Δ k))
      (fun k ↦ Real.sqrt (α Δ k) * ‖dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)‖))
    have hα_sum_le : ∑ k ∈ Icc 2 N, (Real.sqrt (α Δ k)) ^ 2 ≤ 1 := by
      rw [sum_congr rfl fun k hk ↦ Real.sq_sqrt (hα_props hΔ k hk).1,
        sum_Icc_sub_succ_plus_top hN (fun k ↦ (k : ℝ) ^ (-Δ)) ((N : ℝ) ^ (-Δ)),
        show (((2 : ℕ) : ℝ) ^ (-Δ) - (N : ℝ) ^ (-Δ)) + (N : ℝ) ^ (-Δ) = (2 : ℝ) ^ (-Δ) by
          push_cast; ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hΔ)
    have h_sq2 : ∑ k ∈ Icc 2 N, (Real.sqrt (α Δ k) *
          ‖dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)‖) ^ 2 ≤
        ∑ k ∈ Icc 2 N, β k * ‖dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)‖ ^ 2 :=
      sum_le_sum fun k hk ↦ by
        rw [mul_pow, Real.sq_sqrt (hα_props hΔ k hk).1]
        exact mul_le_mul_of_nonneg_right (hα_props hΔ k hk).2 (sq_nonneg _)
    exact h_sq.trans ((mul_le_mul hα_sum_le h_sq2 (sum_nonneg fun _ _ ↦ sq_nonneg _)
      zero_le_one).trans_eq (one_mul _))
  let S_im : DirichletCharacter ℂ q → Finset ℝ := fun χ ↦ (A χ).image Complex.im
  have him_inj : ∀ χ, ∀ s ∈ A χ, ∀ s' ∈ A χ, s.im = s'.im → s = s' := fun χ s hs s' hs' heq ↦ by
    by_contra hne; have hsp := hsep χ s hs s' hs' hne; rw [heq, sub_self, abs_zero] at hsp; linarith
  have hβ_nn : ∀ k ∈ Icc 2 N, 0 ≤ β k := fun k hk ↦
    (hα_props le_rfl k hk).1.trans (hα_props le_rfl k hk).2
  have h_swap_outer :
      ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ A χ, ‖dirichletCharPoly N a χ s‖ ^ 2 ≤
        ∑ k ∈ Icc 2 N, β k * ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S_im χ,
          ‖dirichletCharPoly k b χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    calc _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ A χ, ∑ k ∈ Icc 2 N,
            β k * ‖dirichletCharPoly k b χ ((0 : ℂ) + (s.im : ℂ) * Complex.I)‖ ^ 2 :=
          sum_le_sum fun χ _ ↦ sum_le_sum fun s hs ↦ h_pt_bound χ s hs
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S_im χ, ∑ k ∈ Icc 2 N,
            β k * ‖dirichletCharPoly k b χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
          sum_congr rfl fun χ _ ↦ (sum_image (f := fun t : ℝ ↦ ∑ k ∈ Icc 2 N,
            β k * ‖dirichletCharPoly k b χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
            (him_inj χ)).symm
      _ = _ := by
          simp_rw [sum_comm (s := S_im _), ← mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ by rw [← mul_sum]
  have h_fixed_each : ∀ k ∈ Icc 2 N,
      ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S_im χ,
          ‖dirichletCharPoly k b χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        24 * ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) * ∑ n ∈ Icc 2 k, ‖b n‖ ^ 2 := fun k hk ↦ by
    have hk_mem := mem_Icc.mp hk
    have hfl := sum_dirichletCharPoly_norm_sq_fixed_line_le (q := q) k b S_im hδ hT
      (fun χ t ht ↦ by
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact ⟨(hsub χ s hs).1, (hsub χ s hs).2.1⟩)
      (fun χ t ht t' ht' hne ↦ by
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; obtain ⟨s', hs', rfl⟩ := mem_image.mp ht'
        exact hsep χ s hs s' hs' fun hss' ↦ hne (congrArg Complex.im hss'))
    have hk_le : ((q : ℝ) * T + k) * (δ⁻¹ + Real.log k) ≤
        ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hlog_le : Real.log k ≤ Real.log N := Real.log_le_log hk_pos (Nat.cast_le.mpr hk_mem.2)
      exact mul_le_mul (by gcongr; exact_mod_cast hk_mem.2) (by gcongr)
        (by positivity) (by positivity)
    have hsum_Icc : ∑ n ∈ Icc 1 k, ‖b n‖ ^ 2 = ∑ n ∈ Icc 2 k, ‖b n‖ ^ 2 := by
      rw [show Icc 1 k = insert 1 (Icc 2 k) by ext n; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), hb_lt 1 (by omega), norm_zero, sq, mul_zero, zero_add]
    rw [hsum_Icc] at hfl
    have h24 : 24 * ((q : ℝ) * T + k) * (δ⁻¹ + Real.log k) ≤
        24 * ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) := by
      rw [mul_assoc (24 : ℝ), mul_assoc (24 : ℝ)]
      exact mul_le_mul_of_nonneg_left hk_le (by norm_num)
    exact hfl.trans (mul_le_mul_of_nonneg_right h24 (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h_sum_β :
      (∑ k ∈ Icc 2 N, β k * ∑ n ∈ Icc 2 k, ‖b n‖ ^ 2) ≤
        2 * ∑ n ∈ Icc 2 N, ‖b n‖ ^ 2 *
          (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ)))) := by
    rw [sum_Icc_mul_sum_Icc_comm 2 N β (fun n ↦ ‖b n‖ ^ 2), mul_sum]
    refine sum_le_sum fun n hn ↦ ?_; have hn_mem := mem_Icc.mp hn
    have htel_β : ∑ k ∈ Icc n N, β k = 1 + Real.log (Real.log N / Real.log n) := by
      have hβ_eq : ∑ k ∈ Icc n N, β k = ∑ k ∈ Icc n N,
          if k < N then (-Real.log (Real.log (k : ℝ))) - (-Real.log (Real.log ((k + 1 : ℕ) : ℝ)))
          else 1 := sum_congr rfl fun k _ ↦ by dsimp [β]; split_ifs <;> ring
      rw [hβ_eq, sum_Icc_sub_succ_plus_top hn_mem.2 (fun k ↦ -Real.log (Real.log (k : ℝ))) 1]
      have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_N_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [sub_neg_eq_add, neg_add_eq_sub, ← Real.log_div hlog_N_pos.ne' hlog_n_pos.ne', add_comm]
    rw [htel_β, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (one_add_log_log_div_le hn_mem.1 hn_mem.2) (sq_nonneg _)
  have hb_norm_sq : ∀ n ∈ Icc 2 N, ‖b n‖ ^ 2 = ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (mem_Icc.mp hn).1; omega)
    dsimp [b]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul hn_pos.le]; congr 2; ring
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc _ ≤ ∑ k ∈ Icc 2 N, β k *
          (24 * ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) * ∑ n ∈ Icc 2 k, ‖b n‖ ^ 2) :=
        h_swap_outer.trans (sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (h_fixed_each k hk) (hβ_nn k hk))
    _ = 24 * ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) *
          ∑ k ∈ Icc 2 N, β k * ∑ n ∈ Icc 2 k, ‖b n‖ ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 24 * ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) * (2 * ∑ n ∈ Icc 2 N, ‖b n‖ ^ 2 *
            (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))))) :=
        mul_le_mul_of_nonneg_left h_sum_β (by positivity)
    _ = _ := by rw [sum_congr rfl fun n hn ↦ by rw [hb_norm_sq n hn]]; ring

/-- **Montgomery's hybrid mean-value theorem for Dirichlet polynomials** (Montgomery 1971,
Theorem 7.6): there exists an absolute constant $C > 0$ such that for all $q \ge 1$,
$N \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, $T_0, \sigma_0 \in \mathbb{R}$,
$T \ge 0$, $\delta > 0$, and families $A(\chi) \subset \mathbb{C}$ whose elements satisfy
$T_0 + \delta/2 \le \mathrm{Im}(s) \le T_0 + T - \delta/2$, $\sigma_0 \le \mathrm{Re}(s)$, and
$\delta$-vertical separation within each $A(\chi)$,
$$\sum_{\chi \bmod q} \sum_{s \in A(\chi)} \Bigl\|\sum_{n=1}^N a_n \chi(n) n^{-s}\Bigr\|^2 \le
  C (q T + N) (\delta^{-1} + \log N) \sum_{n=1}^N \|a_n\|^2 n^{-2\sigma_0}
    \Bigl(1 + \log \frac{\log(2 N)}{\log(2 n)}\Bigr).$$ -/
theorem exists_sum_dirichletCharPoly_norm_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ)
        (A : DirichletCharacter ℂ q → Finset ℂ) (T₀ T σ₀ δ : ℝ),
        0 < δ → 0 ≤ T →
        (∀ χ, ∀ s ∈ A χ, T₀ + δ / 2 ≤ s.im ∧ s.im ≤ T₀ + T - δ / 2 ∧ σ₀ ≤ s.re) →
        (∀ χ, ∀ s ∈ A χ, ∀ s' ∈ A χ, s ≠ s' → δ ≤ |s.im - s'.im|) →
        ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ A χ, ‖dirichletCharPoly N a χ s‖ ^ 2 ≤
          C * ((q : ℝ) * T + (N : ℝ)) * (δ⁻¹ + Real.log N) *
            ∑ n ∈ Finset.Icc 1 N,
              ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) *
                (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ)))) := by
  refine ⟨96, by norm_num, ?_⟩
  intro q _ N a A T₀ T σ₀ δ hδ hT hsub hsep
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [dirichletCharPoly_zero_left]
  have h_card_tot : ∑ χ : DirichletCharacter ℂ q, ((A χ).card : ℝ) ≤ (q : ℝ) * T * δ⁻¹ := by
    calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, T * δ⁻¹ := sum_le_sum fun χ _ ↦
          card_finset_separated_le (A χ) hδ hT (fun s hs ↦ ⟨(hsub χ s hs).1, (hsub χ s hs).2.1⟩)
            (hsep χ)
      _ = (q.totient : ℝ) * (T * δ⁻¹) := by
          rw [sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
      _ ≤ (q : ℝ) * T * δ⁻¹ := by rw [mul_assoc (q : ℝ)]; gcongr; exact_mod_cast Nat.totient_le q
  have hlog2N : 1 ≤ 1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * ((1 : ℕ) : ℝ))) := by
    have hratio : 1 ≤ Real.log (2 * (N : ℝ)) / Real.log (2 * ((1 : ℕ) : ℝ)) := by
      simpa using (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
        (Real.log_le_log (by norm_num)
          (by linarith [show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN_pos]))
    linarith [Real.log_nonneg hratio]
  have h_n1_bound :
      (∑ χ : DirichletCharacter ℂ q, ∑ _s ∈ A χ, ‖a 1‖ ^ 2) ≤
        ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) * (‖a 1‖ ^ 2 * ((1 : ℕ) : ℝ) ^ (-2 * σ₀) *
          (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * ((1 : ℕ) : ℝ))))) := by
    have h_lhs : ∑ χ : DirichletCharacter ℂ q, ∑ _s ∈ A χ, ‖a 1‖ ^ 2 =
        (∑ χ : DirichletCharacter ℂ q, ((A χ).card : ℝ)) * ‖a 1‖ ^ 2 := by
      simp [sum_const, nsmul_eq_mul, sum_mul]
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN_pos)
    have hfac1 : (q : ℝ) * T * δ⁻¹ ≤ ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) :=
      mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg N))
        (le_add_of_nonneg_right hlogN_nn) (inv_pos.mpr hδ).le (by positivity)
    rw [h_lhs]
    exact mul_le_mul (h_card_tot.trans hfac1)
      (by simpa using mul_le_mul_of_nonneg_left hlog2N (sq_nonneg ‖a 1‖))
      (sq_nonneg _) (by positivity)
  have h_one_term : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
      a 1 * χ ((1 : ℕ) : ZMod q) * ((1 : ℕ) : ℂ) ^ (-s) = a 1 := fun _ _ ↦ by simp
  by_cases hN2 : 2 ≤ N
  · let a₂ : ℕ → ℂ := fun n ↦ if 2 ≤ n then a n else 0
    have hIcc1N : Icc 1 N = insert 1 (Icc 2 N) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    have h_split : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
        dirichletCharPoly N a χ s = a 1 + dirichletCharPoly N a₂ χ s := fun χ s ↦ by
      rw [dirichletCharPoly_def, dirichletCharPoly_def, hIcc1N, sum_insert (by simp),
        sum_insert (by simp), h_one_term, show a₂ 1 * χ ((1 : ℕ) : ZMod q) *
          ((1 : ℕ) : ℂ) ^ (-s) = 0 by simp [a₂], zero_add]
      congr 1; exact sum_congr rfl fun n hn ↦ by simp [a₂, (mem_Icc.mp hn).1]
    have h_norm_split : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
        ‖dirichletCharPoly N a χ s‖ ^ 2 ≤ 2 * ‖a 1‖ ^ 2 + 2 * ‖dirichletCharPoly N a₂ χ s‖ ^ 2 :=
      fun χ s ↦ by
        rw [h_split]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
          (by linarith [sq_nonneg (‖a 1‖ - ‖dirichletCharPoly N a₂ χ s‖)])
    have h_tail := sum_dirichletCharPoly_tail_norm_sq_le (q := q) hN2 a₂
      (fun n hn ↦ by simp [a₂, not_le.mpr hn]) A T₀ T σ₀ δ hδ hT hsub hsep
    have ha₂_eq :
        ∑ n ∈ Icc 2 N, ‖a₂ n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) *
            (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ)))) =
          ∑ n ∈ Icc 2 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) *
            (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ)))) :=
      sum_congr rfl fun n hn ↦ by simp [a₂, (mem_Icc.mp hn).1]
    rw [ha₂_eq] at h_tail
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN_pos)
    have hterm1_nn : 0 ≤ ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) * (‖a 1‖ ^ 2 *
        ((1 : ℕ) : ℝ) ^ (-2 * σ₀) *
        (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * ((1 : ℕ) : ℝ))))) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    calc _ ≤ 2 * (∑ χ : DirichletCharacter ℂ q, ∑ _s ∈ A χ, ‖a 1‖ ^ 2) +
          2 * (∑ χ : DirichletCharacter ℂ q, ∑ s ∈ A χ, ‖dirichletCharPoly N a₂ χ s‖ ^ 2) := by
          simp_rw [mul_sum, ← sum_add_distrib]
          exact sum_le_sum fun χ _ ↦ sum_le_sum fun s _ ↦ h_norm_split χ s
      _ ≤ 2 * (((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) * (‖a 1‖ ^ 2 *
              ((1 : ℕ) : ℝ) ^ (-2 * σ₀) *
              (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * ((1 : ℕ) : ℝ)))))) +
            2 * (48 * ((q : ℝ) * T + N) * (δ⁻¹ + Real.log N) *
              ∑ n ∈ Icc 2 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) *
                (1 + Real.log (Real.log (2 * (N : ℝ)) / Real.log (2 * (n : ℝ))))) :=
          add_le_add (mul_le_mul_of_nonneg_left h_n1_bound zero_le_two)
            (mul_le_mul_of_nonneg_left h_tail zero_le_two)
      _ ≤ _ := by rw [hIcc1N, sum_insert (by simp)]; linarith
  · have hN1 : N = 1 := by omega
    subst hN1
    have hIcc11 : (Icc 1 1 : Finset ℕ) = {1} := by ext n; simp
    have h_lhs : ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ A χ, ‖dirichletCharPoly 1 a χ s‖ ^ 2 =
        ∑ χ : DirichletCharacter ℂ q, ∑ _s ∈ A χ, ‖a 1‖ ^ 2 :=
      sum_congr rfl fun χ _ ↦ sum_congr rfl fun s _ ↦ by
        rw [dirichletCharPoly_def, hIcc11, sum_singleton, h_one_term]
    rw [h_lhs, hIcc11, sum_singleton]
    have h_nn : 0 ≤ ((q : ℝ) * T + (1 : ℕ)) * (δ⁻¹ + Real.log (1 : ℕ)) *
        (‖a 1‖ ^ 2 * ((1 : ℕ) : ℝ) ^ (-2 * σ₀) *
          (1 + Real.log (Real.log (2 * ((1 : ℕ) : ℝ)) / Real.log (2 * ((1 : ℕ) : ℝ))))) := by
      simp only [Nat.cast_one, Real.log_one, add_zero, neg_mul, Real.one_rpow, mul_one,
        Real.log_div_self]
      positivity
    exact h_n1_bound.trans (by linarith)

/-- Joint satisfiability witness ($q = 1$, $N = 2$) for
`LargeSieve.exists_sum_dirichletCharPoly_norm_sq_le` with varying real parts
$s.\mathrm{re} \in \{1, 2\}$ and strictly positive mean-square energy. -/
theorem montgomeryMeanValue_witness :
    let A : DirichletCharacter ℂ 1 → Finset ℂ :=
      fun _ ↦ {(1 : ℂ) + Complex.I, (2 : ℂ) + 2 * Complex.I}
    let a : ℕ → ℂ := fun _ ↦ 1
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 4 ∧
      (∀ χ, ∀ s ∈ A χ, (0 : ℝ) + 1 / 2 ≤ s.im ∧ s.im ≤ 0 + 4 - 1 / 2 ∧ (0 : ℝ) ≤ s.re) ∧
      (∀ χ, ∀ s ∈ A χ, ∀ s' ∈ A χ, s ≠ s' → (1 : ℝ) ≤ |s.im - s'.im|) ∧
      0 < ∑ χ : DirichletCharacter ℂ 1, ∑ s ∈ A χ, ‖dirichletCharPoly 2 a χ s‖ ^ 2 := by
  intro A a
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro _ s hs; simp only [A, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp <;> norm_num
  · intro _ s hs s' hs' hne; simp only [A, mem_insert, mem_singleton] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      first | exact absurd rfl hne | (simp; norm_num)
  · have h_one : ∀ s : ℂ, 1 ≤ s.re → 0 < ‖dirichletCharPoly 2 a (1 : DirichletCharacter ℂ 1) s‖ :=
      fun s hs ↦ by
        rw [dirichletCharPoly_def, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide,
          sum_pair (by decide),
          show a 1 * (1 : DirichletCharacter ℂ 1) ((1 : ℕ) : ZMod 1) * ((1 : ℕ) : ℂ) ^ (-s) = 1 by
            simp [a, MulChar.one_apply (isUnit_of_subsingleton _)],
          show a 2 * (1 : DirichletCharacter ℂ 1) ((2 : ℕ) : ZMod 1) * ((2 : ℕ) : ℂ) ^ (-s) =
            (2 : ℂ) ^ (-s) by simp [a, MulChar.one_apply (isUnit_of_subsingleton _)]]
        have hnorm2 : ‖(2 : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
          rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),
            Complex.neg_re]
          calc (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by norm_num
        linarith [norm_sub_le_norm_add (1 : ℂ) ((2 : ℂ) ^ (-s)), norm_one (α := ℂ)]
    have hs1 := pow_pos (h_one ((1 : ℂ) + Complex.I) (by simp)) 2
    have hnn := sq_nonneg ‖dirichletCharPoly 2 a (1 : DirichletCharacter ℂ 1)
      ((2 : ℂ) + 2 * Complex.I)‖
    have hne : ((1 : ℂ) + Complex.I) ≠ (2 : ℂ) + 2 * Complex.I := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hsum : ∑ χ : DirichletCharacter ℂ 1, ∑ s ∈ A χ, ‖dirichletCharPoly 2 a χ s‖ ^ 2 =
        ‖dirichletCharPoly 2 a (1 : DirichletCharacter ℂ 1) ((1 : ℂ) + Complex.I)‖ ^ 2 +
        ‖dirichletCharPoly 2 a (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + 2 * Complex.I)‖ ^ 2 := by
      simp [A, sum_pair hne, Subsingleton.elim (default : DirichletCharacter ℂ 1) 1]
    linarith

end LargeSieve
