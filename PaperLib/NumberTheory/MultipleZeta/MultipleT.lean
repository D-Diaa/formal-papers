module

public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic
public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Multiple $t$-Values, Odd Multiple Polylogarithms, and Iterated Integrals

This module extends Hoffman's multiple $t$-values (`PaperLib.MultipleTValue.multipleTValue`) and
multiple $t$-star values (`PaperLib.MultipleTValue.multipleTValueStar`) from
`PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic` with comparison inequalities, relation to
multiple zeta values (`MultipleTValue.multipleTValue_singleton_eq_mul_multipleZeta`,
`multipleTValue_two`), their complex odd multiple polylogarithms $\mathcal{L}_{s_1, \dots, s_r}(z)$
and $\mathcal{L}_{s_1, \dots, s_r}^\star(z)$, open-disk analyticity and differential recurrences,
and straight-line iterated path-integral representations over $0..z$ and $0..1$, following.

## Main declarations

- `MultipleTValue.multipleTValue_le_multipleTValueStar`,
  `MultipleTValue.multipleTValueStar_le_multipleZetaStar`,
  `MultipleTValue.multipleTValue_le_multipleZeta`,
  `MultipleTValue.multipleTValue_singleton_eq_mul_multipleZeta`,
  `MultipleTValue.multipleTValue_two`
- `MultipleZeta.multipleTPolylog`, `MultipleZeta.multipleTPolylogStar`,
  `MultipleZeta.oddFinHarmonic`, `MultipleZeta.oddFinHarmonicStar`,
  `MultipleZeta.multipleTPolylog_cons_eq_tsum`, `MultipleZeta.multipleTPolylogStar_cons_eq_tsum`,
  `MultipleZeta.continuousOn_multipleTPolylog_closedUnitBall`,
  `MultipleZeta.continuousOn_multipleTPolylogStar_closedUnitBall`,
  `MultipleZeta.tendsto_multipleTPolylog_one_left`,
  `MultipleZeta.tendsto_multipleTPolylogStar_one_left`,
  `MultipleZeta.analyticOnNhd_multipleTPolylog`, `MultipleZeta.analyticOnNhd_multipleTPolylogStar`
- `MultipleZeta.hasDerivAt_multipleTPolylog_singleton_one`,
  `MultipleZeta.hasDerivAt_multipleTPolylog_cons_one`,
  `MultipleZeta.hasDerivAt_multipleTPolylog_of_two_le`,
  `MultipleZeta.mul_deriv_multipleTPolylog_of_two_le`,
  `MultipleZeta.hasDerivAt_multipleTPolylogStar_singleton_one`,
  `MultipleZeta.hasDerivAt_multipleTPolylogStar_cons_one`,
  `MultipleZeta.mul_deriv_multipleTPolylogStar_cons_one`,
  `MultipleZeta.hasDerivAt_multipleTPolylogStar_of_two_le`,
  `MultipleZeta.mul_deriv_multipleTPolylogStar_of_two_le`
- `MultipleZeta.oddPolylogBaseForm`, `MultipleZeta.oddPolylogStrictForm`,
  `MultipleZeta.oddPolylogStarForm`, `MultipleZeta.tBlockForms`, `MultipleZeta.singleTForms`,
  `MultipleZeta.singleTStarForms`, `MultipleZeta.multipleTPolylog_eq_iteratedIntegral`,
  `MultipleZeta.multipleTPolylogStar_eq_iteratedIntegral`,
  `MultipleTValue.multipleTValue_eq_iteratedIntegral`,
  `MultipleTValue.multipleTValueStar_eq_iteratedIntegral`
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Multiple $t$-Value Comparisons and Zeta Specializations -/

namespace MultipleTValue

open MultipleZeta PaperLib.MultipleTValue

private lemma prod_odd_inv_pow_le_zeta (s : List ℕ) (n : Fin s.length → ℕ) :
    (∏ i : Fin s.length, 1 / ((2 * n i + 1 : ℝ) ^ s[i])) ≤
      ∏ i : Fin s.length, 1 / ((n i + 1 : ℝ) ^ s[i]) :=
  Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) (n i)]) s[i])

/-- For admissible $s$, $t(s) \le t^\star(s)$. -/
theorem multipleTValue_le_multipleTValueStar {s : List ℕ} (hs : IsAdmissible s) :
    multipleTValue s ≤ multipleTValueStar s := by
  rw [multipleTValue_def, multipleTValueStar_def]
  exact (summable_multipleTValue hs).tsum_le_tsum_of_inj
    (fun n ↦ ⟨n.1, n.2.antitone⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
    (summable_multipleTValueStar hs)

/-- For admissible $s$, $t^\star(s) \le \zeta^\star(s)$. -/
theorem multipleTValueStar_le_multipleZetaStar {s : List ℕ} (hs : IsAdmissible s) :
    multipleTValueStar s ≤ multipleZetaStar s := by
  rw [multipleTValueStar_def, multipleZetaStar_def]
  exact (summable_multipleTValueStar hs).tsum_le_tsum
    (fun n ↦ prod_odd_inv_pow_le_zeta s n.1) (summable_multipleZetaStar hs.1 hs.2)

/-- For admissible $s$, $t(s) \le \zeta(s)$. -/
theorem multipleTValue_le_multipleZeta {s : List ℕ} (hs : IsAdmissible s) :
    multipleTValue s ≤ multipleZeta s := by
  rw [multipleTValue_def, multipleZeta_def]
  exact (summable_multipleTValue hs).tsum_le_tsum
    (fun n ↦ prod_odd_inv_pow_le_zeta s n.1) (summable_multipleZeta hs.1 hs.2)

/-- For $k \ge 2$, $t(k) = (1 - 2^{-k})\,\zeta(k)$. -/
theorem multipleTValue_singleton_eq_mul_multipleZeta {k : ℕ} (hk : 2 ≤ k) :
    multipleTValue [k] = (1 - (2 : ℝ)⁻¹ ^ k) * multipleZeta [k] := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℝ) ^ k)
  have hf : Summable f := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (by omega : 1 < k))).congr fun m ↦ by simp [f, one_div]
  have hev : Summable (fun n : ℕ ↦ f (2 * n)) := hf.comp_injective fun _ _ h ↦ by omega
  have hod : Summable (fun n : ℕ ↦ f (2 * n + 1)) := hf.comp_injective fun _ _ h ↦ by omega
  have hsplit : multipleZeta [k] = multipleTValue [k] + (2 : ℝ)⁻¹ ^ k * multipleZeta [k] := by
    conv_lhs => rw [multipleZeta_singleton]
    rw [multipleTValue_singleton, show (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ k)) = f from rfl,
      ← tsum_even_add_odd hev hod]
    congr 1
    · exact tsum_congr fun n ↦ by dsimp only [f]; push_cast; rfl
    · rw [multipleZeta_singleton, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [f]
      have h2n : ((2 * n + 1 : ℕ) + 1 : ℝ) = 2 * ((n : ℝ) + 1) := by push_cast; ring
      rw [h2n, mul_pow, inv_pow, one_div, one_div, mul_inv]
  linarith

/-- Explicit evaluation $t(2) = \frac{\pi^2}{8}$. -/
theorem multipleTValue_two : multipleTValue [2] = Real.pi ^ 2 / 8 := by
  have h2 : multipleZeta [2] = Real.pi ^ 2 / 6 := by
    have h := multipleZeta_replicate_two 1
    simp only [List.replicate, Nat.mul_one, Nat.factorial] at h
    simpa [multipleZeta_singleton, one_div] using h
  rw [multipleTValue_singleton_eq_mul_multipleZeta (by decide), h2]; ring

end MultipleTValue

namespace MultipleZeta

open MultipleTValue PaperLib.MultipleTValue

/-! ### 2. Odd Multiple Polylogarithms, Boundary Continuity, and Differential Recurrences -/

section OddMultiplePolylog

/-- Complex odd multiple polylogarithm $\mathcal{L}_{s_1, \dots, s_r}(z)$, with
$\mathcal{L}_\varnothing(z) = 1$. -/
noncomputable def multipleTPolylog (s : List ℕ) (z : ℂ) : ℂ :=
  match s with
  | [] => 1
  | a :: rest => ∑' n : {n : Fin (a :: rest).length → ℕ // StrictAnti n},
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])

/-- Explicit series definition of `MultipleZeta.multipleTPolylog`. -/
theorem multipleTPolylog_def (s : List ℕ) (z : ℂ) :
    multipleTPolylog s z = match s with
      | [] => 1
      | a :: rest => ∑' n : {n : Fin (a :: rest).length → ℕ // StrictAnti n},
          z ^ (2 * n.1 0 + 1) *
            ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i]) := rfl

/-- Complex odd multiple star polylogarithm $\mathcal{L}_{s_1, \dots, s_r}^\star(z)$, with
$\mathcal{L}_\varnothing^\star(z) = 1$. -/
noncomputable def multipleTPolylogStar (s : List ℕ) (z : ℂ) : ℂ :=
  match s with
  | [] => 1
  | a :: rest => ∑' n : {n : Fin (a :: rest).length → ℕ // Antitone n},
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])

/-- Explicit series definition of `MultipleZeta.multipleTPolylogStar`. -/
theorem multipleTPolylogStar_def (s : List ℕ) (z : ℂ) :
    multipleTPolylogStar s z = match s with
      | [] => 1
      | a :: rest => ∑' n : {n : Fin (a :: rest).length → ℕ // Antitone n},
          z ^ (2 * n.1 0 + 1) *
            ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i]) := rfl

@[simp, grind =] theorem multipleTPolylog_nil (z : ℂ) : multipleTPolylog [] z = 1 := rfl

@[simp, grind =] theorem multipleTPolylogStar_nil (z : ℂ) : multipleTPolylogStar [] z = 1 := rfl

@[simp, grind =] theorem multipleTPolylog_zero (a : ℕ) (rest : List ℕ) :
    multipleTPolylog (a :: rest) 0 = 0 := by
  rw [multipleTPolylog_def]; simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]

@[simp, grind =] theorem multipleTPolylogStar_zero (a : ℕ) (rest : List ℕ) :
    multipleTPolylogStar (a :: rest) 0 = 0 := by
  rw [multipleTPolylogStar_def]; simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]

@[simp, grind =] theorem multipleTPolylog_one (s : List ℕ) :
    multipleTPolylog s 1 = (multipleTValue s : ℂ) := by
  cases s with
  | nil => simp
  | cons a rest =>
    rw [multipleTPolylog_def, multipleTValue_def, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by
      simp only [one_pow, one_mul, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]

@[simp, grind =] theorem multipleTPolylogStar_one (s : List ℕ) :
    multipleTPolylogStar s 1 = (multipleTValueStar s : ℂ) := by
  cases s with
  | nil => simp
  | cons a rest =>
    rw [multipleTPolylogStar_def, multipleTValueStar_def, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by
      simp only [one_pow, one_mul, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]

@[simp, grind =] theorem multipleTPolylog_singleton (a : ℕ) (z : ℂ) :
    multipleTPolylog [a] z = ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ a) := by
  rw [multipleTPolylog_def]; dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← strictAntiFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_; rw [Fin.prod_univ_one]
  simp only [strictAntiFinOneEquiv_apply, Fin.isValue, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, mul_one_div]

@[simp, grind =] theorem multipleTPolylogStar_singleton (a : ℕ) (z : ℂ) :
    multipleTPolylogStar [a] z = ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ a) := by
  rw [multipleTPolylogStar_def]; dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← antitoneFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_; rw [Fin.prod_univ_one]
  simp only [antitoneFinOneEquiv_apply, Fin.isValue, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, mul_one_div]

/-- In depth $1$, $\mathcal{L}_a^\star(z) = \mathcal{L}_a(z)$. -/
theorem multipleTPolylogStar_singleton_eq_multipleTPolylog_singleton (a : ℕ) (z : ℂ) :
    multipleTPolylogStar [a] z = multipleTPolylog [a] z := by
  rw [multipleTPolylogStar_singleton, multipleTPolylog_singleton]

/-- Series formula for `MultipleZeta.multipleTPolylog` on $a :: \mathrm{rest}$. -/
theorem multipleTPolylog_cons (a : ℕ) (rest : List ℕ) (z : ℂ) :
    multipleTPolylog (a :: rest) z = ∑' n : {n : Fin (a :: rest).length → ℕ // StrictAnti n},
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i]) := rfl

/-- Series formula for `MultipleZeta.multipleTPolylogStar` on $a :: \mathrm{rest}$. -/
theorem multipleTPolylogStar_cons (a : ℕ) (rest : List ℕ) (z : ℂ) :
    multipleTPolylogStar (a :: rest) z = ∑' n : {n : Fin (a :: rest).length → ℕ // Antitone n},
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i]) := rfl

@[simp] theorem multipleTPolylog_conj (s : List ℕ) (z : ℂ) :
    multipleTPolylog s (starRingEnd ℂ z) = starRingEnd ℂ (multipleTPolylog s z) := by
  cases s with
  | nil => simp
  | cons a rest =>
    rw [multipleTPolylog_cons, multipleTPolylog_cons, Complex.conj_tsum]
    exact tsum_congr fun n ↦ by
      simp only [map_mul, map_pow, map_prod, map_div₀, map_one, map_add, map_ofNat, map_natCast]

@[simp] theorem multipleTPolylogStar_conj (s : List ℕ) (z : ℂ) :
    multipleTPolylogStar s (starRingEnd ℂ z) = starRingEnd ℂ (multipleTPolylogStar s z) := by
  cases s with
  | nil => simp
  | cons a rest =>
    rw [multipleTPolylogStar_cons, multipleTPolylogStar_cons, Complex.conj_tsum]
    exact tsum_congr fun n ↦ by
      simp only [map_mul, map_pow, map_prod, map_div₀, map_one, map_add, map_ofNat, map_natCast]

private lemma norm_two_mul_natCast_add_one (N : ℕ) : ‖(2 * (N : ℂ) + 1)‖ = 2 * (N : ℝ) + 1 := by
  rw [show (2 * (N : ℂ) + 1) = ((2 * (N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_odd_prod_eq (s : List ℕ) (n : Fin s.length → ℕ) :
    ‖∏ i : Fin s.length, (1 : ℂ) / ((2 * (n i : ℂ) + 1) ^ s[i])‖ =
      ∏ i : Fin s.length, 1 / ((2 * n i + 1 : ℝ) ^ s[i]) := by
  rw [norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [norm_div, norm_one, norm_pow, norm_two_mul_natCast_add_one]

private lemma norm_odd_term_le_of_norm_le_one (s : List ℕ) (n : Fin s.length → ℕ) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z ^ k * ∏ i : Fin s.length, (1 : ℂ) / ((2 * (n i : ℂ) + 1) ^ s[i])‖ ≤
      ∏ i : Fin s.length, 1 / ((2 * n i + 1 : ℝ) ^ s[i]) := by
  rw [norm_mul, norm_pow, norm_odd_prod_eq]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (pow_le_one₀ (norm_nonneg z) hz)

private lemma norm_prod_odd_inv_pow_le_one (s : List ℕ) (k : Fin s.length → ℕ) :
    ‖∏ i : Fin s.length, 1 / ((2 * (k i : ℂ) + 1) ^ s[i])‖ ≤ 1 := by
  rw [norm_odd_prod_eq]
  exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦
    div_le_one_of_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k i)])) (by positivity)

/-- Truncated strict odd multiple harmonic tail sum over strictly decreasing tuples in
$\mathrm{Fin}\,N$:
$T_s(N) = \sum_{N > k_0 > \cdots > k_{r-1} \ge 0} \prod_{i=0}^{r-1} \frac{1}{(2 k_i + 1)^{s_i}}$. -/
noncomputable def oddFinHarmonic (s : List ℕ) (N : ℕ) : ℂ :=
  ∑ k : BoundedStrictAnti s.length N,
    ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℂ) + 1) ^ s[i])

/-- Explicit finite sum formula for `MultipleZeta.oddFinHarmonic`. -/
theorem oddFinHarmonic_def (s : List ℕ) (N : ℕ) :
    oddFinHarmonic s N =
      ∑ k : BoundedStrictAnti s.length N,
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℂ) + 1) ^ s[i]) := rfl

/-- Truncated non-strict odd multiple harmonic tail sum over antitone tuples in
$\mathrm{Fin}\,(N + 1)$:
$T_s^\star(N) = \sum_{N \ge k_0 \ge \cdots \ge k_{r-1} \ge 0}
\prod_{i=0}^{r-1} \frac{1}{(2 k_i + 1)^{s_i}}$. -/
noncomputable def oddFinHarmonicStar (s : List ℕ) (N : ℕ) : ℂ :=
  ∑ k : BoundedAntitone s.length N,
    ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℂ) + 1) ^ s[i])

/-- Explicit finite sum formula for `MultipleZeta.oddFinHarmonicStar`. -/
theorem oddFinHarmonicStar_def (s : List ℕ) (N : ℕ) :
    oddFinHarmonicStar s N =
      ∑ k : BoundedAntitone s.length N,
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℂ) + 1) ^ s[i]) := rfl

@[simp, grind =] theorem oddFinHarmonic_nil (N : ℕ) : oddFinHarmonic [] N = 1 := by
  rw [oddFinHarmonic_def]; dsimp only [List.length_nil]
  rw [← (boundedStrictAntiZeroEquiv N).symm.sum_comp]; simp

@[simp, grind =] theorem oddFinHarmonicStar_nil (N : ℕ) : oddFinHarmonicStar [] N = 1 := by
  rw [oddFinHarmonicStar_def]; dsimp only [List.length_nil]
  rw [← (boundedAntitoneZeroEquiv N).symm.sum_comp]; simp

@[simp, grind =] private lemma oddFinHarmonic_cons_zero (b : ℕ) (tl : List ℕ) :
    oddFinHarmonic (b :: tl) 0 = 0 := by
  rw [oddFinHarmonic_def]
  let _ : IsEmpty (BoundedStrictAnti (b :: tl).length 0) := ⟨fun k ↦ (k.1 0).elim0⟩
  exact Fintype.sum_empty _

private lemma oddFinHarmonic_cons_eq_sum_range (b : ℕ) (tl : List ℕ) (N : ℕ) :
    oddFinHarmonic (b :: tl) N =
      ∑ m ∈ range N, oddFinHarmonic tl m / ((2 * (m : ℂ) + 1) ^ b) := by
  rw [oddFinHarmonic_def]; dsimp only [List.length_cons]
  rw [← (boundedStrictAntiSuccEquiv tl.length N).symm.sum_comp, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [oddFinHarmonic_def, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [boundedStrictAntiSuccEquiv_symm_apply_zero, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, boundedStrictAntiSuccEquiv_symm_apply_succ, Fin.val_succ,
    List.getElem_cons_succ, div_eq_mul_inv]
  ring

private lemma oddFinHarmonicStar_cons_eq_sum_range (b : ℕ) (tl : List ℕ) (N : ℕ) :
    oddFinHarmonicStar (b :: tl) N =
      ∑ m ∈ range (N + 1), oddFinHarmonicStar tl m / ((2 * (m : ℂ) + 1) ^ b) := by
  rw [oddFinHarmonicStar_def]; dsimp only [List.length_cons]
  rw [← (boundedAntitoneSuccEquiv tl.length N).symm.sum_comp, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [oddFinHarmonicStar_def, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [boundedAntitoneSuccEquiv_symm_apply_zero, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, boundedAntitoneSuccEquiv_symm_apply_succ, Fin.val_succ,
    List.getElem_cons_succ, div_eq_mul_inv]
  ring

/-- Polynomial norm bound $\|T_s(N)\| \le N^{|s|}$ on `MultipleZeta.oddFinHarmonic`. -/
theorem norm_oddFinHarmonic_le (s : List ℕ) (N : ℕ) :
    ‖oddFinHarmonic s N‖ ≤ (N : ℝ) ^ s.length := by
  rw [oddFinHarmonic_def]
  have hcard : Fintype.card (BoundedStrictAnti s.length N) ≤ N ^ s.length :=
    (Fintype.card_subtype_le _).trans (by simp)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : BoundedStrictAnti s.length N,
        ‖∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℂ) + 1) ^ s[i])‖
      ≤ ∑ _ : BoundedStrictAnti s.length N, (1 : ℝ) :=
        sum_le_sum fun k _ ↦ norm_prod_odd_inv_pow_le_one s fun i ↦ (k.1 i : ℕ)
    _ ≤ (N : ℝ) ^ s.length := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast hcard

/-- Polynomial norm bound $\|T_s^\star(N)\| \le (N + 1)^{|s|}$ on
`MultipleZeta.oddFinHarmonicStar`. -/
theorem norm_oddFinHarmonicStar_le (s : List ℕ) (N : ℕ) :
    ‖oddFinHarmonicStar s N‖ ≤ (N + 1 : ℝ) ^ s.length := by
  rw [oddFinHarmonicStar_def]
  have hcard : Fintype.card (BoundedAntitone s.length N) ≤ (N + 1) ^ s.length :=
    (Fintype.card_subtype_le _).trans (by simp)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : BoundedAntitone s.length N,
        ‖∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℂ) + 1) ^ s[i])‖
      ≤ ∑ _ : BoundedAntitone s.length N, (1 : ℝ) :=
        sum_le_sum fun k _ ↦ norm_prod_odd_inv_pow_le_one s fun i ↦ (k.1 i : ℕ)
    _ ≤ (N + 1 : ℝ) ^ s.length := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      have hc : (Fintype.card (BoundedAntitone s.length N) : ℝ) ≤
          (((N + 1 : ℕ) ^ s.length : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa using hc

private lemma summable_succ_pow_mul_odd_geom (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun N : ℕ ↦ (N + 1 : ℝ) ^ d * r ^ (2 * N + 1) := by
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr0 hr1 (by decide)
  have hshift : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ d * (r ^ 2) ^ (N + 1) :=
    (summable_pow_mul_geometric_of_norm_lt_one d hr2).comp_injective (add_left_injective 1)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact (hasSum_ite_eq 0 (0 : ℝ)).summable.congr fun N ↦ by simp [zero_pow (Nat.succ_ne_zero _)]
  · refine (hshift.mul_left r⁻¹).congr fun N ↦ ?_; push_cast
    have hpow : r⁻¹ * (r ^ 2) ^ (N + 1) = r ^ (2 * N + 1) := by
      rw [← pow_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega, pow_succ',
        inv_mul_cancel_left₀ hr_pos.ne']
    rw [mul_left_comm, hpow]

/-- Absolute summability of `MultipleZeta.multipleTPolylogStar` on $\{|z| < 1\}$. -/
theorem summable_norm_multipleTPolylogStar_of_norm_lt_one (a : ℕ) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // Antitone n} ↦
      ‖z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])‖) := by
  dsimp only [List.length_cons]
  rw [← (antitoneSuccEquiv rest.length).symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (summable_succ_pow_mul_odd_geom rest.length (norm_nonneg z) hz)
  rw [tsum_fintype]
  have hcard : Fintype.card (BoundedAntitone rest.length N) ≤ (N + 1) ^ rest.length :=
    (Fintype.card_subtype_le _).trans (by simp)
  calc ∑ m : BoundedAntitone rest.length N,
        ‖z ^ (2 * ((antitoneSuccEquiv rest.length).symm ⟨N, m⟩).1 0 + 1) *
          ∏ i : Fin (rest.length + 1),
            1 / ((2 * (((antitoneSuccEquiv rest.length).symm ⟨N, m⟩).1 i : ℂ) + 1) ^
              (a :: rest)[i])‖
      ≤ ∑ _ : BoundedAntitone rest.length N, ‖z‖ ^ (2 * N + 1) := sum_le_sum fun m _ ↦ by
        rw [antitoneSuccEquiv_symm_apply_zero, norm_mul, norm_pow]
        exact mul_le_of_le_one_right (by positivity)
          (norm_prod_odd_inv_pow_le_one (a :: rest) ((antitoneSuccEquiv rest.length).symm ⟨N, m⟩).1)
    _ ≤ (N + 1 : ℝ) ^ rest.length * ‖z‖ ^ (2 * N + 1) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      have hc : (Fintype.card (BoundedAntitone rest.length N) : ℝ) ≤ (N + 1 : ℝ) ^ rest.length := by
        have hc' : (Fintype.card (BoundedAntitone rest.length N) : ℝ) ≤
            (((N + 1 : ℕ) ^ rest.length : ℕ) : ℝ) := by exact_mod_cast hcard
        simpa using hc'
      exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Summability of `MultipleZeta.multipleTPolylogStar` on $\{|z| < 1\}$. -/
theorem summable_multipleTPolylogStar_of_norm_lt_one (a : ℕ) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // Antitone n} ↦
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])) :=
  (summable_norm_multipleTPolylogStar_of_norm_lt_one a rest hz).of_norm

/-- Absolute summability of `MultipleZeta.multipleTPolylog` on $\{|z| < 1\}$. -/
theorem summable_norm_multipleTPolylog_of_norm_lt_one (a : ℕ) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // StrictAnti n} ↦
      ‖z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])‖) :=
  ((summable_norm_multipleTPolylogStar_of_norm_lt_one a rest hz).comp_injective
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) :
      Function.Injective fun n : {n : Fin (a :: rest).length → ℕ // StrictAnti n} ↦
        (⟨n.1, n.2.antitone⟩ : {n : Fin (a :: rest).length → ℕ // Antitone n}))).congr fun _ ↦ rfl

/-- Summability of `MultipleZeta.multipleTPolylog` on $\{|z| < 1\}$. -/
theorem summable_multipleTPolylog_of_norm_lt_one (a : ℕ) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // StrictAnti n} ↦
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])) :=
  (summable_norm_multipleTPolylog_of_norm_lt_one a rest hz).of_norm

/-- Absolute summability of `MultipleZeta.multipleTPolylogStar` on $\{|z| \le 1\}$ for admissible
$a :: \mathrm{rest}$. -/
theorem summable_norm_multipleTPolylogStar_of_norm_le_one {a : ℕ} {rest : List ℕ}
    (ha : 2 ≤ a) (hrest : ∀ c ∈ rest, 1 ≤ c) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // Antitone n} ↦
      ‖z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_odd_term_le_of_norm_le_one (a :: rest) n.1 (2 * n.1 0 + 1) hz)
    (summable_multipleTValueStar ((isAdmissible_cons a rest).mpr ⟨ha, hrest⟩))

/-- Summability of `MultipleZeta.multipleTPolylogStar` on $\{|z| \le 1\}$ for admissible
$a :: \mathrm{rest}$. -/
theorem summable_multipleTPolylogStar_of_norm_le_one {a : ℕ} {rest : List ℕ}
    (ha : 2 ≤ a) (hrest : ∀ c ∈ rest, 1 ≤ c) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // Antitone n} ↦
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])) :=
  (summable_norm_multipleTPolylogStar_of_norm_le_one ha hrest hz).of_norm

/-- Absolute summability of `MultipleZeta.multipleTPolylog` on $\{|z| \le 1\}$ for admissible
$a :: \mathrm{rest}$. -/
theorem summable_norm_multipleTPolylog_of_norm_le_one {a : ℕ} {rest : List ℕ}
    (ha : 2 ≤ a) (hrest : ∀ c ∈ rest, 1 ≤ c) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // StrictAnti n} ↦
      ‖z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])‖) :=
  ((summable_norm_multipleTPolylogStar_of_norm_le_one ha hrest hz).comp_injective
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) :
      Function.Injective fun n : {n : Fin (a :: rest).length → ℕ // StrictAnti n} ↦
        (⟨n.1, n.2.antitone⟩ : {n : Fin (a :: rest).length → ℕ // Antitone n}))).congr fun _ ↦ rfl

/-- Summability of `MultipleZeta.multipleTPolylog` on $\{|z| \le 1\}$ for admissible
$a :: \mathrm{rest}$. -/
theorem summable_multipleTPolylog_of_norm_le_one {a : ℕ} {rest : List ℕ}
    (ha : 2 ≤ a) (hrest : ∀ c ∈ rest, 1 ≤ c) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : {n : Fin (a :: rest).length → ℕ // StrictAnti n} ↦
      z ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])) :=
  (summable_norm_multipleTPolylog_of_norm_le_one ha hrest hz).of_norm

/-- Head-grouped single-sum expansion of `MultipleZeta.multipleTPolylog` on $\{|z| < 1\}$:
$\mathcal{L}_{a, \mathrm{rest}}(z) = \sum_{N=0}^\infty T_{\mathrm{rest}}(N)
\frac{z^{2N+1}}{(2N+1)^a}$. -/
theorem multipleTPolylog_cons_eq_tsum (a : ℕ) (rest : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    multipleTPolylog (a :: rest) z =
      ∑' N : ℕ, oddFinHarmonic rest N * z ^ (2 * N + 1) / ((2 * (N : ℂ) + 1) ^ a) := by
  let f : {n : Fin (rest.length + 1) → ℕ // StrictAnti n} → ℂ := fun n ↦
    z ^ (2 * n.1 0 + 1) * ∏ i, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])
  let g : (Σ N : ℕ, BoundedStrictAnti rest.length N) → ℂ := fun p ↦
    z ^ (2 * p.1 + 1) * ((1 / ((2 * (p.1 : ℂ) + 1) ^ a)) *
      ∏ i : Fin rest.length, 1 / ((2 * ((p.2.1 i : ℕ) : ℂ) + 1) ^ rest[i]))
  have hfg : ∀ p, f ((strictAntiSuccEquiv rest.length).symm p) = g p := fun p ↦ by
    dsimp only [f, g]; change z ^ (2 * p.1 + 1) * _ = _; rw [Fin.prod_univ_succ]
    simp only [strictAntiSuccEquiv_symm_apply_zero, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, strictAntiSuccEquiv_symm_apply_succ, Fin.val_succ,
      List.getElem_cons_succ]
  have hsum : Summable g := ((strictAntiSuccEquiv rest.length).symm.summable_iff.mpr
    (summable_multipleTPolylog_of_norm_lt_one a rest hz)).congr hfg
  rw [multipleTPolylog_cons]; dsimp only [List.length_cons]
  rw [← (strictAntiSuccEquiv rest.length).symm.tsum_eq,
    tsum_congr hfg, hsum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun N ↦ ?_
  rw [tsum_fintype, oddFinHarmonic_def]; dsimp only [g]
  rw [← mul_sum, ← mul_sum, div_eq_mul_inv]; ring

/-- Head-grouped single-sum expansion of `MultipleZeta.multipleTPolylogStar` on $\{|z| < 1\}$:
$\mathcal{L}_{a, \mathrm{rest}}^\star(z) = \sum_{N=0}^\infty T_{\mathrm{rest}}^\star(N)
\frac{z^{2N+1}}{(2N+1)^a}$. -/
theorem multipleTPolylogStar_cons_eq_tsum (a : ℕ) (rest : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    multipleTPolylogStar (a :: rest) z =
      ∑' N : ℕ, oddFinHarmonicStar rest N * z ^ (2 * N + 1) / ((2 * (N : ℂ) + 1) ^ a) := by
  let f : {n : Fin (rest.length + 1) → ℕ // Antitone n} → ℂ := fun n ↦
    z ^ (2 * n.1 0 + 1) * ∏ i, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])
  let g : (Σ N : ℕ, BoundedAntitone rest.length N) → ℂ := fun p ↦
    z ^ (2 * p.1 + 1) * ((1 / ((2 * (p.1 : ℂ) + 1) ^ a)) *
      ∏ i : Fin rest.length, 1 / ((2 * ((p.2.1 i : ℕ) : ℂ) + 1) ^ rest[i]))
  have hfg : ∀ p, f ((antitoneSuccEquiv rest.length).symm p) = g p := fun p ↦ by
    dsimp only [f, g]; change z ^ (2 * p.1 + 1) * _ = _; rw [Fin.prod_univ_succ]
    simp only [antitoneSuccEquiv_symm_apply_zero, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, antitoneSuccEquiv_symm_apply_succ, Fin.val_succ,
      List.getElem_cons_succ]
  have hsum : Summable g := ((antitoneSuccEquiv rest.length).symm.summable_iff.mpr
    (summable_multipleTPolylogStar_of_norm_lt_one a rest hz)).congr hfg
  rw [multipleTPolylogStar_cons]; dsimp only [List.length_cons]
  rw [← (antitoneSuccEquiv rest.length).symm.tsum_eq,
    tsum_congr hfg, hsum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun N ↦ ?_
  rw [tsum_fintype, oddFinHarmonicStar_def]; dsimp only [g]
  rw [← mul_sum, ← mul_sum, div_eq_mul_inv]; ring

/-- Continuity of `MultipleZeta.multipleTPolylog` on $\{z \in \mathbb{C} \mid \|z\| \le 1\}$ for
admissible $s$. -/
theorem continuousOn_multipleTPolylog_closedUnitBall {s : List ℕ} (hs : IsAdmissible s) :
    ContinuousOn (multipleTPolylog s) {z : ℂ | ‖z‖ ≤ 1} := by
  rcases s with _ | ⟨a, rest⟩
  · exact continuousOn_const
  · exact continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun z : ℂ ↦
        z ^ (2 * n.1 0 + 1) * ∏ i : Fin (a :: rest).length,
          1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])).continuousOn)
      (summable_multipleTValue hs) fun n z hz ↦
        norm_odd_term_le_of_norm_le_one (a :: rest) n.1 (2 * n.1 0 + 1) hz

/-- Continuity of `MultipleZeta.multipleTPolylogStar` on $\{z \in \mathbb{C} \mid \|z\| \le 1\}$
for admissible $s$. -/
theorem continuousOn_multipleTPolylogStar_closedUnitBall {s : List ℕ} (hs : IsAdmissible s) :
    ContinuousOn (multipleTPolylogStar s) {z : ℂ | ‖z‖ ≤ 1} := by
  rcases s with _ | ⟨a, rest⟩
  · exact continuousOn_const
  · exact continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun z : ℂ ↦
        z ^ (2 * n.1 0 + 1) * ∏ i : Fin (a :: rest).length,
          1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i])).continuousOn)
      (summable_multipleTValueStar hs) fun n z hz ↦
        norm_odd_term_le_of_norm_le_one (a :: rest) n.1 (2 * n.1 0 + 1) hz

private lemma tendsto_ofReal_nhdsLT_one_closedUnitBall :
    Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[<] 1) (𝓝[{z : ℂ | ‖z‖ ≤ 1}] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  simp only [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  exact hx.2.le

/-- Left radial boundary limit $\lim_{x \to 1^-} \mathcal{L}_s(x) = t(s)$ for admissible $s$. -/
theorem tendsto_multipleTPolylog_one_left {s : List ℕ} (hs : IsAdmissible s) :
    Tendsto (fun x : ℝ ↦ multipleTPolylog s (x : ℂ)) (𝓝[<] 1) (𝓝 (multipleTValue s : ℂ)) := by
  have hcont := (continuousOn_multipleTPolylog_closedUnitBall hs) (1 : ℂ) (by simp)
  simpa only [Function.comp_def, multipleTPolylog_one] using
    hcont.tendsto.comp tendsto_ofReal_nhdsLT_one_closedUnitBall

/-- Left radial boundary limit $\lim_{x \to 1^-} \mathcal{L}_s^\star(x) = t^\star(s)$ for
admissible $s$. -/
theorem tendsto_multipleTPolylogStar_one_left {s : List ℕ} (hs : IsAdmissible s) :
    Tendsto (fun x : ℝ ↦ multipleTPolylogStar s (x : ℂ)) (𝓝[<] 1)
      (𝓝 (multipleTValueStar s : ℂ)) := by
  have hcont := (continuousOn_multipleTPolylogStar_closedUnitBall hs) (1 : ℂ) (by simp)
  simpa only [Function.comp_def, multipleTPolylogStar_one] using
    hcont.tendsto.comp tendsto_ofReal_nhdsLT_one_closedUnitBall

private lemma norm_oddFinHarmonicStar_div_pow_le (s : List ℕ) (b N : ℕ) :
    ‖oddFinHarmonicStar s N / ((2 * (N : ℂ) + 1) ^ b)‖ ≤ (N + 1 : ℝ) ^ s.length := by
  rw [norm_div, norm_pow, norm_two_mul_natCast_add_one]
  exact (div_le_self (norm_nonneg _)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]))).trans
    (norm_oddFinHarmonicStar_le s N)

private lemma summable_succ_pow_mul_even_geom (d : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable fun N : ℕ ↦ (N + 1 : ℝ) ^ (d + 1) * R ^ (2 * N) := by
  have hR2 : ‖R ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg R)]; exact pow_lt_one₀ hR0 hR1 (by decide)
  have hbase := summable_pow_mul_geometric_of_norm_lt_one (d + 1) hR2
  have h1 : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (d + 1) * (R ^ 2) ^ N := by
    have hsum1 : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (d + 1) * (R ^ 2) ^ (N + 1) :=
      hbase.comp_injective (add_left_injective 1)
    rcases eq_or_lt_of_le hR0 with rfl | hR_pos
    · exact (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun N ↦ by
        cases N <;> simp [zero_pow (Nat.succ_ne_zero _)]
    · have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
      exact (hsum1.mul_left (R ^ 2)⁻¹).congr fun N ↦ by
        rw [pow_succ (R ^ 2) N, ← mul_assoc, mul_comm (R ^ 2)⁻¹ (((N + 1 : ℕ) : ℝ) ^ (d + 1)),
          mul_assoc, ← mul_assoc (R ^ 2)⁻¹ ((R ^ 2) ^ N), mul_comm (R ^ 2)⁻¹ ((R ^ 2) ^ N),
          mul_assoc ((R ^ 2) ^ N), inv_mul_cancel₀ hR2_pos.ne', mul_one]
  exact h1.congr fun N ↦ by push_cast; rw [← pow_mul, mul_comm 2 N]

private lemma hasDerivAt_odd_tsum_aux {a d : ℕ} (ha : 1 ≤ a) (c : ℕ → ℂ)
    (hc : ∀ N : ℕ, ‖c N‖ ≤ (N + 1 : ℝ) ^ d) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' N : ℕ, c N * w ^ (2 * N + 1) / ((2 * (N : ℂ) + 1) ^ a))
      (∑' N : ℕ, c N * z ^ (2 * N) / ((2 * (N : ℂ) + 1) ^ (a - 1))) z := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R)
    (g := fun N w ↦ c N * w ^ (2 * N + 1) / ((2 * (N : ℂ) + 1) ^ a))
    (g' := fun N w ↦ c N * w ^ (2 * N) / ((2 * (N : ℂ) + 1) ^ (a - 1)))
    ((summable_succ_pow_mul_even_geom d hR0.le hR1).mul_left (2 : ℝ))
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun N w _ ↦ ?_) (fun N w hw ↦ ?_) (Metric.mem_ball_self hR0) ?_
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith)
  · refine (((hasDerivAt_pow (2 * N + 1) w).const_mul (c N)).div_const
      ((2 * (N : ℂ) + 1) ^ a)).congr_deriv ?_
    have hn : (2 * (N : ℂ) + 1) ≠ 0 := by
      intro h0; have h0' := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re,
        Complex.zero_re] at h0'
      linarith [Nat.cast_nonneg (α := ℝ) N]
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    push_cast; field_simp [hn]
  · have hwR : ‖w‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_two_mul_natCast_add_one]
    have h1n : (1 : ℝ) ≤ (2 * (N : ℝ) + 1) ^ (a - 1) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hle1 : ‖c N‖ ≤ (N + 1 : ℝ) ^ (d + 1) :=
      (hc N).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (Nat.le_succ _))
    refine (div_le_self (mul_nonneg (norm_nonneg _) (by positivity)) h1n).trans ?_
    calc ‖c N‖ * ‖w‖ ^ (2 * N)
        ≤ (N + 1 : ℝ) ^ (d + 1) * R ^ (2 * N) :=
          mul_le_mul hle1 (pow_le_pow_left₀ (norm_nonneg w) hwR.le (2 * N)) (by positivity)
            (by positivity)
      _ ≤ 2 * ((N + 1 : ℝ) ^ (d + 1) * R ^ (2 * N)) :=
          le_mul_of_one_le_left (by positivity) one_le_two
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div]; exact summable_zero

private lemma hasDerivAt_multipleTPolylog_cons_tsum (a : ℕ) (ha : 1 ≤ a) (rest : List ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multipleTPolylog (a :: rest))
      (∑' N : ℕ, oddFinHarmonic rest N * z ^ (2 * N) / ((2 * (N : ℂ) + 1) ^ (a - 1))) z := by
  have heq : multipleTPolylog (a :: rest) =ᶠ[𝓝 z]
      fun w : ℂ ↦ ∑' N : ℕ, oddFinHarmonic rest N * w ^ (2 * N + 1) / ((2 * (N : ℂ) + 1) ^ a) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact multipleTPolylog_cons_eq_tsum a rest (mem_ball_zero_iff.mp hw)
  refine (hasDerivAt_odd_tsum_aux ha (oddFinHarmonic rest) (fun N ↦
    (norm_oddFinHarmonic_le rest N).trans (pow_le_pow_left₀ (Nat.cast_nonneg N)
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) rest.length)) hz).congr_of_eventuallyEq heq

private lemma hasDerivAt_multipleTPolylogStar_cons_tsum (a : ℕ) (ha : 1 ≤ a) (rest : List ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multipleTPolylogStar (a :: rest))
      (∑' N : ℕ, oddFinHarmonicStar rest N * z ^ (2 * N) / ((2 * (N : ℂ) + 1) ^ (a - 1))) z := by
  have heq : multipleTPolylogStar (a :: rest) =ᶠ[𝓝 z]
      fun w : ℂ ↦
        ∑' N : ℕ, oddFinHarmonicStar rest N * w ^ (2 * N + 1) / ((2 * (N : ℂ) + 1) ^ a) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact multipleTPolylogStar_cons_eq_tsum a rest (mem_ball_zero_iff.mp hw)
  refine (hasDerivAt_odd_tsum_aux ha (oddFinHarmonicStar rest)
    (norm_oddFinHarmonicStar_le rest) hz).congr_of_eventuallyEq heq

/-- Analyticity of `MultipleZeta.multipleTPolylog` on `Metric.ball 0 1` for $\forall c \in s,\,
1 \le c$. -/
theorem analyticOnNhd_multipleTPolylog {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c) :
    AnalyticOnNhd ℂ (multipleTPolylog s) (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
  rcases s with _ | ⟨a, rest⟩
  · exact (differentiableAt_const (1 : ℂ)).differentiableWithinAt
  · exact (hasDerivAt_multipleTPolylog_cons_tsum a (hs a List.mem_cons_self) rest
      (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

/-- Analyticity of `MultipleZeta.multipleTPolylogStar` on `Metric.ball 0 1` for
$\forall c \in s,\, 1 \le c$. -/
theorem analyticOnNhd_multipleTPolylogStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c) :
    AnalyticOnNhd ℂ (multipleTPolylogStar s) (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
  rcases s with _ | ⟨a, rest⟩
  · exact (differentiableAt_const (1 : ℂ)).differentiableWithinAt
  · exact (hasDerivAt_multipleTPolylogStar_cons_tsum a (hs a List.mem_cons_self) rest
      (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

private lemma one_sub_sq_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ^ 2 ≠ 0 := by
  intro h0
  have h1 : z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
  have hn : ‖z ^ 2‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow] at hn
  have hlt : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz (by decide)
  linarith

private lemma summable_odd_coeff_mul_even_pow {d : ℕ} (c : ℕ → ℂ)
    (hc : ∀ N : ℕ, ‖c N‖ ≤ (N + 1 : ℝ) ^ d) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun N : ℕ ↦ c N * z ^ (2 * N) := by
  refine Summable.of_norm_bounded (summable_succ_pow_mul_even_geom d (norm_nonneg z) hz) fun N ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right ((hc N).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (Nat.le_succ _))) (by positivity)

/-- Depth-$1$ derivative of $\mathcal{L}_1(z)$ on $\{|z| < 1\}$:
$\frac{d}{dz}\mathcal{L}_1(z) = \frac{1}{1 - z^2}$. -/
theorem hasDerivAt_multipleTPolylog_singleton_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multipleTPolylog [1]) (1 / (1 - z ^ 2)) z := by
  refine (hasDerivAt_multipleTPolylog_cons_tsum 1 le_rfl [] hz).congr_deriv ?_
  simp only [Nat.sub_self, pow_zero, div_one, oddFinHarmonic_nil, one_mul]
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  rw [show (fun N : ℕ ↦ z ^ (2 * N)) = fun N : ℕ ↦ (z ^ 2) ^ N from
    funext fun N ↦ by rw [← pow_mul, mul_comm 2 N], tsum_geometric_of_norm_lt_one hz2, one_div]

/-- Differential recurrence for `MultipleZeta.multipleTPolylog` at leading weight $1$ and depth
$\ge 2$ on $\{|z| < 1\}$. -/
theorem hasDerivAt_multipleTPolylog_cons_one (b : ℕ) (tl : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multipleTPolylog (1 :: b :: tl))
      (z / (1 - z ^ 2) * multipleTPolylog (b :: tl) z) z := by
  refine (hasDerivAt_multipleTPolylog_cons_tsum 1 le_rfl (b :: tl) hz).congr_deriv ?_
  simp only [Nat.sub_self, pow_zero, div_one]
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_norm_lt_one hz
  have hsum := summable_odd_coeff_mul_even_pow (oddFinHarmonic (b :: tl)) (fun N ↦
    (norm_oddFinHarmonic_le (b :: tl) N).trans (pow_le_pow_left₀ (Nat.cast_nonneg N)
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (b :: tl).length)) hz
  have hsum_z2 : Summable fun N : ℕ ↦ oddFinHarmonic (b :: tl) N * z ^ (2 * N) * z ^ 2 :=
    hsum.mul_right (z ^ 2)
  have hsum_shift :
      Summable fun N : ℕ ↦ oddFinHarmonic (b :: tl) (N + 1) * z ^ (2 * (N + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsplit : (1 - z ^ 2) * ∑' N : ℕ, oddFinHarmonic (b :: tl) N * z ^ (2 * N) =
      ∑' N : ℕ, (oddFinHarmonic (b :: tl) (N + 1) - oddFinHarmonic (b :: tl) N) *
        z ^ (2 * (N + 1)) := by
    rw [sub_mul, one_mul, mul_comm (z ^ 2), ← tsum_mul_right, hsum.tsum_eq_zero_add,
      oddFinHarmonic_cons_zero, zero_mul, zero_add, ← hsum_shift.tsum_sub hsum_z2]
    refine tsum_congr fun N ↦ ?_
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]; ring
  have hstep : ∀ N : ℕ, oddFinHarmonic (b :: tl) (N + 1) - oddFinHarmonic (b :: tl) N =
      oddFinHarmonic tl N / ((2 * (N : ℂ) + 1) ^ b) := fun N ↦ by
    rw [oddFinHarmonic_cons_eq_sum_range, oddFinHarmonic_cons_eq_sum_range, sum_range_succ,
      add_sub_cancel_left]
  simp_rw [hstep] at hsplit
  have hrhs : z * multipleTPolylog (b :: tl) z =
      ∑' N : ℕ, (oddFinHarmonic tl N / ((2 * (N : ℂ) + 1) ^ b)) * z ^ (2 * (N + 1)) := by
    rw [multipleTPolylog_cons_eq_tsum b tl hz, ← tsum_mul_left]
    refine tsum_congr fun N ↦ ?_
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add, pow_succ']; ring
  have heq : (1 - z ^ 2) * ∑' N : ℕ, oddFinHarmonic (b :: tl) N * z ^ (2 * N) =
      z * multipleTPolylog (b :: tl) z := hsplit.trans hrhs.symm
  calc ∑' N : ℕ, oddFinHarmonic (b :: tl) N * z ^ (2 * N)
      = ((1 - z ^ 2) * ∑' N : ℕ, oddFinHarmonic (b :: tl) N * z ^ (2 * N)) / (1 - z ^ 2) :=
        (mul_div_cancel_left₀ _ h1z2).symm
    _ = (z * multipleTPolylog (b :: tl) z) / (1 - z ^ 2) := by rw [heq]
    _ = z / (1 - z ^ 2) * multipleTPolylog (b :: tl) z := by rw [div_mul_eq_mul_div]

/-- Multiplication identity for the derivative of `MultipleZeta.multipleTPolylog` when $a \ge 2$,
valid at every $z$ with $\|z\| < 1$:
$z \cdot \frac{d}{dz}\mathcal{L}_{a, \mathrm{rest}}(z) = \mathcal{L}_{a-1, \mathrm{rest}}(z)$. -/
theorem mul_deriv_multipleTPolylog_of_two_le {a : ℕ} (ha : 2 ≤ a) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    z * deriv (multipleTPolylog (a :: rest)) z = multipleTPolylog ((a - 1) :: rest) z := by
  have hderiv := hasDerivAt_multipleTPolylog_cons_tsum a (by omega) rest hz
  rw [hderiv.deriv, ← tsum_mul_left, multipleTPolylog_cons_eq_tsum (a - 1) rest hz]
  refine tsum_congr fun N ↦ ?_; rw [pow_succ']; ring

/-- Differential recurrence for `MultipleZeta.multipleTPolylog` when $a \ge 2$ on $\{0 < |z| < 1\}$:
$\frac{d}{dz}\mathcal{L}_{a, \mathrm{rest}}(z) =
\frac{1}{z}\,\mathcal{L}_{a-1, \mathrm{rest}}(z)$. -/
theorem hasDerivAt_multipleTPolylog_of_two_le {a : ℕ} (ha : 2 ≤ a) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (multipleTPolylog (a :: rest))
      ((1 / z) * multipleTPolylog ((a - 1) :: rest) z) z := by
  have hderiv := hasDerivAt_multipleTPolylog_cons_tsum a (by omega) rest hz
  refine hderiv.congr_deriv ?_
  rw [← hderiv.deriv, ← mul_deriv_multipleTPolylog_of_two_le ha rest hz, one_div,
    inv_mul_cancel_left₀ hz0]

/-- Depth-$1$ derivative of $\mathcal{L}_1^\star(z)$ on $\{|z| < 1\}$:
$\frac{d}{dz}\mathcal{L}_1^\star(z) = \frac{1}{1 - z^2}$. -/
theorem hasDerivAt_multipleTPolylogStar_singleton_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multipleTPolylogStar [1]) (1 / (1 - z ^ 2)) z := by
  rw [show multipleTPolylogStar [1] = multipleTPolylog [1] from
    funext (multipleTPolylogStar_singleton_eq_multipleTPolylog_singleton 1)]
  exact hasDerivAt_multipleTPolylog_singleton_one hz

/-- Multiplication identity for the derivative of `MultipleZeta.multipleTPolylogStar` at leading
weight $1$ and depth $\ge 2$, valid at every $z$ with $\|z\| < 1$:
$z \cdot \frac{d}{dz}\mathcal{L}_{1, b, \mathrm{tl}}^\star(z) =
\frac{1}{1 - z^2}\,\mathcal{L}_{b, \mathrm{tl}}^\star(z)$. -/
theorem mul_deriv_multipleTPolylogStar_cons_one (b : ℕ) (tl : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (multipleTPolylogStar (1 :: b :: tl)) z =
      1 / (1 - z ^ 2) * multipleTPolylogStar (b :: tl) z := by
  have hderiv := hasDerivAt_multipleTPolylogStar_cons_tsum 1 le_rfl (b :: tl) hz
  rw [hderiv.deriv]; simp only [Nat.sub_self, pow_zero, div_one]
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_norm_lt_one hz
  have hsum := summable_odd_coeff_mul_even_pow (oddFinHarmonicStar (b :: tl))
    (norm_oddFinHarmonicStar_le (b :: tl)) hz
  have hsum_z2 : Summable fun N : ℕ ↦ oddFinHarmonicStar (b :: tl) N * z ^ (2 * N) * z ^ 2 :=
    hsum.mul_right (z ^ 2)
  have hsum_shift :
      Summable fun N : ℕ ↦ oddFinHarmonicStar (b :: tl) (N + 1) * z ^ (2 * (N + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hinner : (1 - z ^ 2) * ∑' N : ℕ, oddFinHarmonicStar (b :: tl) N * z ^ (2 * N) =
      oddFinHarmonicStar (b :: tl) 0 +
        ∑' N : ℕ, (oddFinHarmonicStar (b :: tl) (N + 1) - oddFinHarmonicStar (b :: tl) N) *
          z ^ (2 * (N + 1)) := by
    rw [sub_mul, one_mul, mul_comm (z ^ 2), ← tsum_mul_right, hsum.tsum_eq_zero_add, add_sub_assoc]
    simp only [mul_zero, pow_zero, mul_one]; congr 1; rw [← hsum_shift.tsum_sub hsum_z2]
    refine tsum_congr fun N ↦ ?_; rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]; ring
  have hzero : oddFinHarmonicStar (b :: tl) 0 =
      oddFinHarmonicStar tl 0 / ((2 * ((0 : ℕ) : ℂ) + 1) ^ b) := by
    rw [oddFinHarmonicStar_cons_eq_sum_range, Finset.range_one, sum_singleton]
  have hstep : ∀ N : ℕ, oddFinHarmonicStar (b :: tl) (N + 1) - oddFinHarmonicStar (b :: tl) N =
      oddFinHarmonicStar tl (N + 1) / ((2 * ((N + 1 : ℕ) : ℂ) + 1) ^ b) := fun N ↦ by
    rw [oddFinHarmonicStar_cons_eq_sum_range, oddFinHarmonicStar_cons_eq_sum_range,
      sum_range_succ, add_sub_cancel_left]
  simp_rw [hstep, hzero] at hinner
  have hsum_tl : Summable fun N : ℕ ↦
      (oddFinHarmonicStar tl N / ((2 * (N : ℂ) + 1) ^ b)) * z ^ (2 * N) :=
    summable_odd_coeff_mul_even_pow (fun N ↦ oddFinHarmonicStar tl N / ((2 * (N : ℂ) + 1) ^ b))
      (fun N ↦ norm_oddFinHarmonicStar_div_pow_le tl b N) hz
  have hcomb : (oddFinHarmonicStar tl 0 / ((2 * ((0 : ℕ) : ℂ) + 1) ^ b) +
      ∑' N : ℕ, (oddFinHarmonicStar tl (N + 1) / ((2 * ((N + 1 : ℕ) : ℂ) + 1) ^ b)) *
        z ^ (2 * (N + 1))) =
      ∑' N : ℕ, (oddFinHarmonicStar tl N / ((2 * (N : ℂ) + 1) ^ b)) * z ^ (2 * N) := by
    rw [hsum_tl.tsum_eq_zero_add]; simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one]
  rw [hcomb] at hinner
  have hrhs : z * ∑' N : ℕ, (oddFinHarmonicStar tl N / ((2 * (N : ℂ) + 1) ^ b)) * z ^ (2 * N) =
      multipleTPolylogStar (b :: tl) z := by
    rw [multipleTPolylogStar_cons_eq_tsum b tl hz, ← tsum_mul_left]
    refine tsum_congr fun N ↦ ?_; rw [pow_succ']; ring
  calc z * ∑' N : ℕ, oddFinHarmonicStar (b :: tl) N * z ^ (2 * N)
      = (z * ((1 - z ^ 2) * ∑' N : ℕ, oddFinHarmonicStar (b :: tl) N * z ^ (2 * N))) /
          (1 - z ^ 2) := by rw [mul_left_comm, mul_div_cancel_left₀ _ h1z2]
    _ = multipleTPolylogStar (b :: tl) z / (1 - z ^ 2) := by rw [hinner, hrhs]
    _ = 1 / (1 - z ^ 2) * multipleTPolylogStar (b :: tl) z := by rw [one_div_mul_eq_div]

/-- Differential recurrence for `MultipleZeta.multipleTPolylogStar` at leading weight $1$ and
depth $\ge 2$ on $\{0 < |z| < 1\}$:
$\frac{d}{dz}\mathcal{L}_{1, b, \mathrm{tl}}^\star(z) =
\frac{1}{z(1 - z^2)}\,\mathcal{L}_{b, \mathrm{tl}}^\star(z)$. -/
theorem hasDerivAt_multipleTPolylogStar_cons_one (b : ℕ) (tl : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (multipleTPolylogStar (1 :: b :: tl))
      (1 / (z * (1 - z ^ 2)) * multipleTPolylogStar (b :: tl) z) z := by
  have hderiv := hasDerivAt_multipleTPolylogStar_cons_tsum 1 le_rfl (b :: tl) hz
  refine hderiv.congr_deriv ?_; rw [← hderiv.deriv]
  calc deriv (multipleTPolylogStar (1 :: b :: tl)) z
      = (1 / z) * (z * deriv (multipleTPolylogStar (1 :: b :: tl)) z) := by
        rw [one_div, inv_mul_cancel_left₀ hz0]
    _ = (1 / z) * (1 / (1 - z ^ 2) * multipleTPolylogStar (b :: tl) z) := by
        rw [mul_deriv_multipleTPolylogStar_cons_one b tl hz]
    _ = 1 / (z * (1 - z ^ 2)) * multipleTPolylogStar (b :: tl) z := by
        rw [← mul_assoc, div_mul_div_comm, one_mul]

/-- Multiplication identity for the derivative of `MultipleZeta.multipleTPolylogStar` when
$a \ge 2$, valid at every $z$ with $\|z\| < 1$:
$z \cdot \frac{d}{dz}\mathcal{L}_{a, \mathrm{rest}}^\star(z) =
\mathcal{L}_{a-1, \mathrm{rest}}^\star(z)$. -/
theorem mul_deriv_multipleTPolylogStar_of_two_le {a : ℕ} (ha : 2 ≤ a) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    z * deriv (multipleTPolylogStar (a :: rest)) z =
      multipleTPolylogStar ((a - 1) :: rest) z := by
  have hderiv := hasDerivAt_multipleTPolylogStar_cons_tsum a (by omega) rest hz
  rw [hderiv.deriv, ← tsum_mul_left, multipleTPolylogStar_cons_eq_tsum (a - 1) rest hz]
  refine tsum_congr fun N ↦ ?_; rw [pow_succ']; ring

/-- Differential recurrence for `MultipleZeta.multipleTPolylogStar` when $a \ge 2$ on
$\{0 < |z| < 1\}$:
$\frac{d}{dz}\mathcal{L}_{a, \mathrm{rest}}^\star(z) =
\frac{1}{z}\,\mathcal{L}_{a-1, \mathrm{rest}}^\star(z)$. -/
theorem hasDerivAt_multipleTPolylogStar_of_two_le {a : ℕ} (ha : 2 ≤ a) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (multipleTPolylogStar (a :: rest))
      ((1 / z) * multipleTPolylogStar ((a - 1) :: rest) z) z := by
  have hderiv := hasDerivAt_multipleTPolylogStar_cons_tsum a (by omega) rest hz
  refine hderiv.congr_deriv ?_
  rw [← hderiv.deriv, ← mul_deriv_multipleTPolylogStar_of_two_le ha rest hz, one_div,
    inv_mul_cancel_left₀ hz0]

end OddMultiplePolylog

/-! ### 3. Iterated Integral Representations -/

section IteratedIntegrals

/-- Canonical base $1$-form $\frac{dt}{1 - t^2}$. -/
noncomputable def oddPolylogBaseForm : ℂ → ℂ := fun t ↦ 1 / (1 - t ^ 2)

/-- Explicit definition of `MultipleZeta.oddPolylogBaseForm`. -/
theorem oddPolylogBaseForm_def : oddPolylogBaseForm = fun t : ℂ ↦ 1 / (1 - t ^ 2) := rfl

@[simp, grind =] theorem oddPolylogBaseForm_apply (t : ℂ) :
    oddPolylogBaseForm t = 1 / (1 - t ^ 2) := rfl

/-- Canonical strict odd-polylogarithm $1$-form $\frac{t\,dt}{1 - t^2}$. -/
noncomputable def oddPolylogStrictForm : ℂ → ℂ := fun t ↦ t / (1 - t ^ 2)

/-- Explicit definition of `MultipleZeta.oddPolylogStrictForm`. -/
theorem oddPolylogStrictForm_def : oddPolylogStrictForm = fun t : ℂ ↦ t / (1 - t ^ 2) := rfl

@[simp, grind =] theorem oddPolylogStrictForm_apply (t : ℂ) :
    oddPolylogStrictForm t = t / (1 - t ^ 2) := rfl

/-- Canonical non-strict odd-polylogarithm $1$-form $\frac{dt}{t(1 - t^2)}$. -/
noncomputable def oddPolylogStarForm : ℂ → ℂ := fun t ↦ 1 / (t * (1 - t ^ 2))

/-- Explicit definition of `MultipleZeta.oddPolylogStarForm`. -/
theorem oddPolylogStarForm_def : oddPolylogStarForm = fun t : ℂ ↦ 1 / (t * (1 - t ^ 2)) := rfl

@[simp, grind =] theorem oddPolylogStarForm_apply (t : ℂ) :
    oddPolylogStarForm t = 1 / (t * (1 - t ^ 2)) := rfl

/-- Block of $k$ complex $1$-forms `[base, invForm, ..., invForm]`. -/
noncomputable def tBlockForms (k : ℕ) (base : ℂ → ℂ) : List (ℂ → ℂ) :=
  base :: List.replicate (k - 1) invForm

/-- Explicit definition of `MultipleZeta.tBlockForms`. -/
theorem tBlockForms_def (k : ℕ) (base : ℂ → ℂ) :
    tBlockForms k base = base :: List.replicate (k - 1) invForm := rfl

@[simp, grind =] theorem tBlockForms_one (base : ℂ → ℂ) : tBlockForms 1 base = [base] := rfl

/-- Block decomposition for `MultipleZeta.tBlockForms` when $2 \le k$. -/
theorem tBlockForms_of_two_le {k : ℕ} (hk : 2 ≤ k) (base : ℂ → ℂ) :
    tBlockForms k base = tBlockForms (k - 1) base ++ [invForm] := by
  rw [tBlockForms_def, tBlockForms_def]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  subst hm; simp [List.replicate_succ']

/-- Canonical $1$-form word for $\mathcal{L}_k(x)$ and $t(k)$. -/
noncomputable def singleTForms : List ℕ → List (ℂ → ℂ)
  | [] => []
  | [k] => tBlockForms k oddPolylogBaseForm
  | a :: b :: tl => singleTForms (b :: tl) ++ tBlockForms a oddPolylogStrictForm

/-- Explicit recursive definition of `MultipleZeta.singleTForms`. -/
theorem singleTForms_def (k : List ℕ) :
    singleTForms k = match k with
      | [] => []
      | [a] => tBlockForms a oddPolylogBaseForm
      | a :: b :: tl => singleTForms (b :: tl) ++ tBlockForms a oddPolylogStrictForm := by
  cases k with
  | nil => rfl
  | cons a rest => cases rest <;> rfl

@[simp, grind =] theorem singleTForms_nil : singleTForms [] = [] := rfl

@[simp, grind =] theorem singleTForms_singleton (a : ℕ) :
    singleTForms [a] = tBlockForms a oddPolylogBaseForm := rfl

@[simp] theorem singleTForms_cons_cons (a b : ℕ) (tl : List ℕ) :
    singleTForms (a :: b :: tl) = singleTForms (b :: tl) ++ tBlockForms a oddPolylogStrictForm :=
  rfl

/-- Appending rule on nonempty tails for `MultipleZeta.singleTForms`. -/
theorem singleTForms_cons (a : ℕ) {rest : List ℕ} (hrest : rest ≠ []) :
    singleTForms (a :: rest) = singleTForms rest ++ tBlockForms a oddPolylogStrictForm := by
  rcases rest with _ | ⟨b, tl⟩; exacts [(hrest rfl).elim, rfl]

/-- Outer `invForm` step for `MultipleZeta.singleTForms` when $2 \le a$. -/
theorem singleTForms_cons_of_two_le {a : ℕ} (ha : 2 ≤ a) (rest : List ℕ) :
    singleTForms (a :: rest) = singleTForms ((a - 1) :: rest) ++ [invForm] := by
  cases rest with
  | nil => rw [singleTForms_singleton, singleTForms_singleton, tBlockForms_of_two_le ha]
  | cons b tl =>
    rw [singleTForms_cons_cons, singleTForms_cons_cons, tBlockForms_of_two_le ha, List.append_assoc]

/-- Canonical $1$-form word for $\mathcal{L}_k^\star(x)$ and $t^\star(k)$. -/
noncomputable def singleTStarForms : List ℕ → List (ℂ → ℂ)
  | [] => []
  | [k] => tBlockForms k oddPolylogBaseForm
  | a :: b :: tl => singleTStarForms (b :: tl) ++ tBlockForms a oddPolylogStarForm

/-- Explicit recursive definition of `MultipleZeta.singleTStarForms`. -/
theorem singleTStarForms_def (k : List ℕ) :
    singleTStarForms k = match k with
      | [] => []
      | [a] => tBlockForms a oddPolylogBaseForm
      | a :: b :: tl => singleTStarForms (b :: tl) ++ tBlockForms a oddPolylogStarForm := by
  cases k with
  | nil => rfl
  | cons a rest => cases rest <;> rfl

@[simp, grind =] theorem singleTStarForms_nil : singleTStarForms [] = [] := rfl

@[simp, grind =] theorem singleTStarForms_singleton (a : ℕ) :
    singleTStarForms [a] = tBlockForms a oddPolylogBaseForm := rfl

@[simp] theorem singleTStarForms_cons_cons (a b : ℕ) (tl : List ℕ) :
    singleTStarForms (a :: b :: tl) =
      singleTStarForms (b :: tl) ++ tBlockForms a oddPolylogStarForm := rfl

/-- Appending rule on nonempty tails for `MultipleZeta.singleTStarForms`. -/
theorem singleTStarForms_cons (a : ℕ) {rest : List ℕ} (hrest : rest ≠ []) :
    singleTStarForms (a :: rest) = singleTStarForms rest ++ tBlockForms a oddPolylogStarForm := by
  rcases rest with _ | ⟨b, tl⟩; exacts [(hrest rfl).elim, rfl]

/-- Outer `invForm` step for `MultipleZeta.singleTStarForms` when $2 \le a$. -/
theorem singleTStarForms_cons_of_two_le {a : ℕ} (ha : 2 ≤ a) (rest : List ℕ) :
    singleTStarForms (a :: rest) = singleTStarForms ((a - 1) :: rest) ++ [invForm] := by
  cases rest with
  | nil => rw [singleTStarForms_singleton, singleTStarForms_singleton, tBlockForms_of_two_le ha]
  | cons b tl =>
    rw [singleTStarForms_cons_cons, singleTStarForms_cons_cons, tBlockForms_of_two_le ha,
      List.append_assoc]

private lemma norm_ofReal_mul_lt_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) : ‖(u : ℂ) * w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
  exact (mul_le_of_le_one_left (norm_nonneg w) hu1).trans_lt hw

private lemma intervalIntegrable_complex_of_continuousOn_Icc {g : ℂ → ℂ} {x : ℂ}
    (hg : ContinuousOn g (Metric.ball 0 1)) (hx : ‖x‖ < 1) :
    IntervalIntegrable (fun u : ℝ ↦ g ((u : ℂ) * x) * x) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
  exact ((hg.comp (by fun_prop) fun u (hu : u ∈ Set.Icc (0 : ℝ) 1) ↦
    mem_ball_zero_iff.mpr (norm_ofReal_mul_lt_one hu.1 hu.2 hx)).mul continuousOn_const)

private lemma pathIntStep_zero_eq_of_hasDerivAt {F g : ℂ → ℂ}
    (hF_cont : ContinuousOn F (Metric.ball 0 1)) (hF_zero : F 0 = 0)
    (hF_deriv : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → HasDerivAt F (g w) w)
    (hg_int : ∀ x : ℂ, ‖x‖ < 1 → IntervalIntegrable (fun u : ℝ ↦ g ((u : ℂ) * x) * x) volume 0 1)
    {x : ℂ} (hx : ‖x‖ < 1) : pathIntStep 0 g (fun _ ↦ 1) x = F x := by
  rw [pathIntStep_def]; simp only [zero_add, sub_zero, one_mul]
  by_cases hx0 : x = 0
  · subst hx0; simp [hF_zero]
  · let φ : ℝ → ℂ := fun u ↦ F ((u : ℂ) * x)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      hF_cont.comp (by fun_prop) fun u hu ↦
        mem_ball_zero_iff.mpr (norm_ofReal_mul_lt_one hu.1 hu.2 hx)
    have hφ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (g ((u : ℂ) * x) * x) u := fun u hu ↦
      (hF_deriv ((u : ℂ) * x) (norm_ofReal_mul_lt_one hu.1.le hu.2.le hx)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hx0)).comp u (by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const x)
    simpa only [φ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hF_zero, sub_zero]
      using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont
        hφ_deriv (hg_int x hx)

private lemma pathIntStep_congr_form_and_seed (f h₁ h₂ : ℂ → ℂ) {x : ℂ} (hx : ‖x‖ < 1)
    (hh : ∀ w : ℂ, ‖w‖ < 1 → h₁ w = h₂ w) :
    pathIntStep 0 f h₁ x = pathIntStep 0 (fun w ↦ f w * h₂ w) (fun _ ↦ 1) x := by
  rw [pathIntStep_def, pathIntStep_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  simp only [zero_add, sub_zero, one_mul]
  rw [hh ((u : ℂ) * x) (norm_ofReal_mul_lt_one hu.1.le hu.2.le hx)]; ring

private lemma continuousOn_oddPolylogBaseForm :
    ContinuousOn oddPolylogBaseForm (Metric.ball 0 1) := fun _ hz ↦
  ContinuousAt.continuousWithinAt (continuousAt_const.div (by fun_prop)
    (one_sub_sq_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)))

private lemma intervalIntegrable_deriv_mul_of_analytic {F : ℂ → ℂ} {x : ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (hx : ‖x‖ < 1)
    {g : ℂ → ℂ} (hg : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → deriv F w = g w) :
    IntervalIntegrable (fun u : ℝ ↦ g ((u : ℂ) * x) * x) volume 0 1 := by
  refine (intervalIntegrable_complex_of_continuousOn_Icc (hF.deriv).continuousOn hx).congr
    fun u hu ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hu
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [hg ((u : ℂ) * x) (norm_ofReal_mul_lt_one hu.1.le hu.2 hx)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hx0)]

private lemma odd_iteratedIntegral_ind (L : List ℕ → ℂ → ℂ) (forms : List ℕ → List (ℂ → ℂ))
    (stepForm : ℂ → ℂ)
    (hnil : ∀ x, L [] x = 1) (hfnil : forms [] = [])
    (hzero : ∀ a rest, L (a :: rest) 0 = 0)
    (han : ∀ {k}, (∀ c ∈ k, 1 ≤ c) → AnalyticOnNhd ℂ (L k) (Metric.ball 0 1))
    (hf1 : forms [1] = [oddPolylogBaseForm])
    (h1 : ∀ {w}, ‖w‖ < 1 → HasDerivAt (L [1]) (oddPolylogBaseForm w) w)
    (hf2 : ∀ {a}, 2 ≤ a → ∀ rest, forms (a :: rest) = forms ((a - 1) :: rest) ++ [invForm])
    (h2 : ∀ {a}, 2 ≤ a → ∀ rest {w}, ‖w‖ < 1 → w ≠ 0 →
      HasDerivAt (L (a :: rest)) (invForm w * L ((a - 1) :: rest) w) w)
    (hfcons : ∀ b tl, forms (1 :: b :: tl) = forms (b :: tl) ++ [stepForm])
    (hcons : ∀ b tl {w}, ‖w‖ < 1 → w ≠ 0 →
      HasDerivAt (L (1 :: b :: tl)) (stepForm w * L (b :: tl) w) w)
    {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) {x : ℂ} (hx : ‖x‖ < 1) :
    L k x = iteratedIntegral 0 x (forms k) := by
  induction hk_sum : k.sum + k.length using Nat.strong_induction_on generalizing k x with
  | ind n ih =>
    rcases k with _ | ⟨a, rest⟩
    · simp [hnil, hfnil]
    · have ha : 1 ≤ a := hk a List.mem_cons_self
      have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hk c (List.mem_cons_of_mem a hc)
      by_cases ha2 : 2 ≤ a
      · have hk_lt : ((a - 1) :: rest).sum + ((a - 1) :: rest).length < n := by
          subst hk_sum; simp only [List.sum_cons, List.length_cons]; omega
        have hk' : ∀ c ∈ (a - 1) :: rest, 1 ≤ c := fun c hc ↦
          (List.mem_cons.mp hc).elim (fun h ↦ h ▸ by omega) (hrest c)
        rw [hf2 ha2 rest, iteratedIntegral_concat,
          pathIntStep_congr_form_and_seed invForm _ (L ((a - 1) :: rest)) hx
            fun w hw ↦ (ih _ hk_lt hk' hw rfl).symm]
        exact (pathIntStep_zero_eq_of_hasDerivAt (han hk).continuousOn (hzero a rest)
          (fun w hw hw0 ↦ h2 ha2 rest hw hw0)
          (fun w hw ↦ intervalIntegrable_deriv_mul_of_analytic (han hk) hw
            fun z hz hz0 ↦ (h2 ha2 rest hz hz0).deriv) hx).symm
      · obtain rfl : a = 1 := by omega
        rcases rest with _ | ⟨b, tl⟩
        · rw [hf1, iteratedIntegral_singleton,
            show (∫ u in (0 : ℝ)..1, oddPolylogBaseForm (0 + (u : ℂ) * (x - 0)) * (x - 0)) =
              pathIntStep 0 oddPolylogBaseForm (fun _ ↦ 1) x by simp [pathIntStep_def]]
          exact (pathIntStep_zero_eq_of_hasDerivAt (han hk).continuousOn (hzero 1 [])
            (fun w hw _ ↦ h1 hw)
            (fun w hw ↦ intervalIntegrable_complex_of_continuousOn_Icc
              continuousOn_oddPolylogBaseForm hw) hx).symm
        · have hk_lt : (b :: tl).sum + (b :: tl).length < n := by
            subst hk_sum; simp only [List.sum_cons, List.length_cons]; omega
          rw [hfcons b tl, iteratedIntegral_concat,
            pathIntStep_congr_form_and_seed stepForm _ (L (b :: tl)) hx
              fun w hw ↦ (ih _ hk_lt hrest hw rfl).symm]
          exact (pathIntStep_zero_eq_of_hasDerivAt (han hk).continuousOn (hzero 1 (b :: tl))
            (fun w hw hw0 ↦ hcons b tl hw hw0)
            (fun w hw ↦ intervalIntegrable_deriv_mul_of_analytic (han hk) hw
              fun z hz hz0 ↦ (hcons b tl hz hz0).deriv) hx).symm

/-- Iterated-integral representation of `MultipleZeta.multipleTPolylog` on $\{|x| < 1\}$. -/
theorem multipleTPolylog_eq_iteratedIntegral {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    {x : ℂ} (hx : ‖x‖ < 1) : multipleTPolylog k x = iteratedIntegral 0 x (singleTForms k) :=
  odd_iteratedIntegral_ind multipleTPolylog singleTForms oddPolylogStrictForm
    multipleTPolylog_nil rfl multipleTPolylog_zero (fun h ↦ analyticOnNhd_multipleTPolylog h) rfl
    (fun hw ↦ hasDerivAt_multipleTPolylog_singleton_one hw)
    (fun ha rest ↦ singleTForms_cons_of_two_le ha rest)
    (fun ha rest _ hw hw0 ↦ hasDerivAt_multipleTPolylog_of_two_le ha rest hw hw0)
    (fun _ _ ↦ rfl) (fun b tl _ hw _ ↦ hasDerivAt_multipleTPolylog_cons_one b tl hw) hk hx

/-- Iterated-integral representation of `MultipleZeta.multipleTPolylogStar` on $\{|x| < 1\}$. -/
theorem multipleTPolylogStar_eq_iteratedIntegral {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    {x : ℂ} (hx : ‖x‖ < 1) :
    multipleTPolylogStar k x = iteratedIntegral 0 x (singleTStarForms k) :=
  odd_iteratedIntegral_ind multipleTPolylogStar singleTStarForms oddPolylogStarForm
    multipleTPolylogStar_nil rfl multipleTPolylogStar_zero
    (fun h ↦ analyticOnNhd_multipleTPolylogStar h) rfl
    (fun hw ↦ hasDerivAt_multipleTPolylogStar_singleton_one hw)
    (fun ha rest ↦ singleTStarForms_cons_of_two_le ha rest)
    (fun ha rest _ hw hw0 ↦ hasDerivAt_multipleTPolylogStar_of_two_le ha rest hw hw0)
    (fun _ _ ↦ rfl) (fun b tl _ hw hw0 ↦ hasDerivAt_multipleTPolylogStar_cons_one b tl hw hw0)
    hk hx

private lemma integral_zero_one_odd_pow_div_self (m : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (2 * m + 1) * (1 / (t : ℂ))) = 1 / ((2 * (m : ℂ) + 1)) := by
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * m + 1) * (1 / (t : ℂ)))
      (fun t : ℝ ↦ (t : ℂ) ^ (2 * m)) (Set.Ioo 0 1) := fun t ht ↦ by
    dsimp only; rw [pow_succ, mul_one_div,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (2 * m + 1) / (2 * (m : ℂ) + 1)) ((t : ℂ) ^ (2 * m)) t :=
    fun t _ ↦ by
      have hm1 : (2 * (m : ℂ) + 1) ≠ 0 := by
        intro h0; have h0' := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re,
          Complex.zero_re] at h0'
        linarith [Nat.cast_nonneg (α := ℝ) m]
      refine (((Complex.ofRealCLM.hasDerivAt (x := t)).pow (2 * m + 1)).div_const
        (2 * (m : ℂ) + 1)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Nat.add_sub_cancel]
      push_cast; field_simp [hm1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ (2 * m)).intervalIntegrable 0 1)]
  simp [zero_pow (Nat.succ_ne_zero (2 * m))]

private lemma prod_odd_cons_step {a : ℕ} (ha2 : 2 ≤ a) (rest : List ℕ)
    (m : Fin (rest.length + 1) → ℕ) :
    1 / (2 * (m 0 : ℝ) + 1) * ∏ i : Fin (rest.length + 1),
        1 / ((2 * (m i : ℝ) + 1) ^ ((a - 1) :: rest)[i]) =
      ∏ i : Fin (rest.length + 1), 1 / ((2 * (m i : ℝ) + 1) ^ (a :: rest)[i]) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
    List.getElem_cons_succ, one_div]
  rw [show a = (a - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ, mul_inv, ← mul_assoc,
    mul_comm (2 * (m 0 : ℝ) + 1)⁻¹ (((2 * (m 0 : ℝ) + 1) ^ (a - 1))⁻¹)]

private lemma integral_odd_series_eq_tsum (P : ∀ {r : ℕ}, (Fin r → ℕ) → Prop)
    {a : ℕ} (ha2 : 2 ≤ a) (rest : List ℕ)
    (hsum : Summable fun n : {n : Fin (a :: rest).length → ℕ // P n} ↦
      ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℝ) + 1) ^ (a :: rest)[i])) :
    (∫ t in (0 : ℝ)..1,
      (∑' n : {n : Fin ((a - 1) :: rest).length → ℕ // P n},
        (t : ℂ) ^ (2 * n.1 0 + 1) *
          ∏ i : Fin ((a - 1) :: rest).length,
            1 / ((2 * (n.1 i : ℂ) + 1) ^ ((a - 1) :: rest)[i])) * invForm (t : ℂ)) =
      ((∑' n : {n : Fin (a :: rest).length → ℕ // P n},
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℝ) + 1) ^ (a :: rest)[i]) : ℝ) : ℂ) := by
  let F : {n : Fin ((a - 1) :: rest).length → ℕ // P n} → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (2 * n.1 0 + 1) * (1 / (t : ℂ)) *
      ∏ i : Fin ((a - 1) :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ ((a - 1) :: rest)[i])
  have hcongr : EqOn (fun t : ℝ ↦
      (∑' n : {n : Fin ((a - 1) :: rest).length → ℕ // P n},
        (t : ℂ) ^ (2 * n.1 0 + 1) * ∏ i : Fin ((a - 1) :: rest).length,
          1 / ((2 * (n.1 i : ℂ) + 1) ^ ((a - 1) :: rest)[i])) * invForm (t : ℂ))
      (fun t : ℝ ↦ ∑' n, F n t) (Set.Ioo 0 1) := fun t _ ↦ by
    dsimp only [F]; rw [invForm_apply, ← tsum_mul_right]; exact tsum_congr fun n ↦ by ring
  have hF_int : ∀ n, IntegrableOn (F n) (Set.Ioo (0 : ℝ) 1) := fun n ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * n.1 0) *
        ∏ i : Fin ((a - 1) :: rest).length,
          1 / ((2 * (n.1 i : ℂ) + 1) ^ ((a - 1) :: rest)[i])) (Set.Icc 0 1) := by fun_prop
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [F]; rw [pow_succ, mul_one_div,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]
  have hF_norm : ∀ n, (∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) =
      ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℝ) + 1) ^ (a :: rest)[i]) := fun n ↦ by
    have hnorm_eq : EqOn (fun t : ℝ ↦ ‖F n t‖)
        (fun t : ℝ ↦ t ^ (2 * n.1 0) * ∏ i : Fin ((a - 1) :: rest).length,
          1 / ((2 * (n.1 i : ℝ) + 1) ^ ((a - 1) :: rest)[i])) (Set.Ioo 0 1) := fun t ht ↦ by
      dsimp only [F]; rw [pow_succ, mul_one_div,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_odd_prod_eq]
    rw [setIntegral_congr_fun measurableSet_Ioo hnorm_eq, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact prod_odd_cons_step ha2 rest n.1
  have hF_sum : Summable fun n ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ := by
    simp_rw [hF_norm]; exact hsum
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_zero_one_odd_pow_div_self]
  have h0 := congrArg Complex.ofReal (prod_odd_cons_step ha2 rest n.1)
  push_cast at h0 ⊢
  exact h0

private lemma multipleT_or_star_eq_iteratedIntegral (L : List ℕ → ℝ) (LP : List ℕ → ℂ → ℂ)
    (forms : List ℕ → List (ℂ → ℂ)) (P : ∀ {r : ℕ}, (Fin r → ℕ) → Prop)
    (hnil : L [] = 1) (hfnil : forms [] = [])
    (hforms : ∀ {a}, 2 ≤ a → ∀ rest, forms (a :: rest) = forms ((a - 1) :: rest) ++ [invForm])
    (hLP : ∀ {k}, (∀ c ∈ k, 1 ≤ c) → ∀ {x : ℂ}, ‖x‖ < 1 → LP k x = iteratedIntegral 0 x (forms k))
    (hLP_cons : ∀ a rest t, LP (a :: rest) t =
      ∑' n : {n : Fin (a :: rest).length → ℕ // P n}, t ^ (2 * n.1 0 + 1) *
        ∏ i : Fin (a :: rest).length, 1 / ((2 * (n.1 i : ℂ) + 1) ^ (a :: rest)[i]))
    (hL_sum : ∀ {k}, IsAdmissible k →
      Summable fun n : {n : Fin k.length → ℕ // P n} ↦
        ∏ i : Fin k.length, 1 / ((2 * (n.1 i : ℝ) + 1) ^ k[i]))
    (hL_def : ∀ k, L k = ∑' n : {n : Fin k.length → ℕ // P n},
      ∏ i : Fin k.length, 1 / ((2 * (n.1 i : ℝ) + 1) ^ k[i]))
    {k : List ℕ} (hk : IsAdmissible k) :
    (L k : ℂ) = iteratedIntegral 0 1 (forms k) := by
  rcases k with _ | ⟨a, rest⟩
  · simp [hnil, hfnil]
  · obtain ⟨ha2, hrest⟩ := (isAdmissible_cons a rest).mp hk
    have hk' : ∀ c ∈ (a - 1) :: rest, 1 ≤ c := fun c hc ↦
      (List.mem_cons.mp hc).elim (fun h ↦ h ▸ by omega) (hrest c)
    rw [hforms ha2 rest, show iteratedIntegral 0 1 (forms ((a - 1) :: rest) ++ [invForm]) =
        iteratedIntegral ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) (forms ((a - 1) :: rest) ++ [invForm]) from
        by rw [Complex.ofReal_zero, Complex.ofReal_one],
      iteratedIntegral_real_concat]
    have hcongr : EqOn (fun t : ℝ ↦ iteratedIntegral (0 : ℝ) (t : ℂ)
          (forms ((a - 1) :: rest)) * invForm (t : ℂ))
        (fun t : ℝ ↦ (∑' n : {n : Fin ((a - 1) :: rest).length → ℕ // P n},
          (t : ℂ) ^ (2 * n.1 0 + 1) * ∏ i : Fin ((a - 1) :: rest).length,
            1 / ((2 * (n.1 i : ℂ) + 1) ^ ((a - 1) :: rest)[i])) * invForm (t : ℂ))
        (Set.Ioo 0 1) := fun t ht ↦ by
      dsimp only
      have ht_norm : ‖(t : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
      rw [Complex.ofReal_zero, ← hLP hk' ht_norm, hLP_cons]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hL_def]
    exact (integral_odd_series_eq_tsum P ha2 rest (hL_sum hk)).symm

end IteratedIntegrals

end MultipleZeta

namespace MultipleTValue

open MultipleZeta PaperLib.MultipleTValue

/-- Iterated-integral representation of Hoffman's multiple $t$-value on $[0, 1]$ for admissible
$k$. -/
theorem multipleTValue_eq_iteratedIntegral {k : List ℕ} (hk : IsAdmissible k) :
    (multipleTValue k : ℂ) = iteratedIntegral 0 1 (singleTForms k) :=
  multipleT_or_star_eq_iteratedIntegral multipleTValue multipleTPolylog singleTForms
    (fun {r} ↦ StrictAnti (α := Fin r) (β := ℕ)) multipleTValue_nil rfl
    (fun ha rest ↦ singleTForms_cons_of_two_le ha rest)
    (fun hk' _ hx ↦ multipleTPolylog_eq_iteratedIntegral hk' hx)
    multipleTPolylog_cons (fun h ↦ summable_multipleTValue h) multipleTValue_def hk

/-- Iterated-integral representation of Hoffman's multiple $t$-star value on $[0, 1]$ for
admissible $k$. -/
theorem multipleTValueStar_eq_iteratedIntegral {k : List ℕ} (hk : IsAdmissible k) :
    (multipleTValueStar k : ℂ) = iteratedIntegral 0 1 (singleTStarForms k) :=
  multipleT_or_star_eq_iteratedIntegral multipleTValueStar multipleTPolylogStar singleTStarForms
    (fun {r} ↦ Antitone (α := Fin r) (β := ℕ)) multipleTValueStar_nil rfl
    (fun ha rest ↦ singleTStarForms_cons_of_two_le ha rest)
    (fun hk' _ hx ↦ multipleTPolylogStar_eq_iteratedIntegral hk' hx)
    multipleTPolylogStar_cons (fun h ↦ summable_multipleTValueStar h) multipleTValueStar_def hk

end MultipleTValue
