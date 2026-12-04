/-
Copyright (c) 2026 Formalized Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.FactorizationNormDuality
import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Grothendieck's Inequality via Krivine's Hyperplane Rounding

This file formalizes the real Grothendieck inequality with Krivine's explicit constant
`K = π / (2 log (1 + √2))` relating the dual factorization norm `PaperLib.Matrix.gamma2Dual`
(`γ₂*`), the `ℓ_∞ → ℓ_1` sign norm `PaperLib.Matrix.signBilinearNorm`, and the combinatorial
matrix cut norm `PaperLib.Matrix.cutNorm`. The proof combines Krivine's odd tensor-power realization
of `sin (c · ⟪x_i, y_j⟫)` (`sinh c = 1`) with Sheppard's Gaussian random-hyperplane identity from
`Cslib.Algorithms.Lean.MaxCut`.

## Main definitions

* `PaperLib.Matrix.signBilinearNorm`: the `ℓ_∞ → ℓ_1` sign bilinear norm
  `max_{s ∈ {±1}^m, t ∈ {±1}^n} |∑_{i, j} N_{i, j} s_i t_j|`.
* `PaperLib.Matrix.cutNorm`: the combinatorial cut norm
  `max_{A ⊆ m, B ⊆ n} |∑_{i ∈ A} ∑_{j ∈ B} N_{i, j}|`.
* `PaperLib.Matrix.krivineConst`: Krivine's constant `π / (2 log (1 + √2))`.

## Main results

* `PaperLib.Matrix.signBilinearNorm_le_four_mul_cutNorm`:
  `signBilinearNorm N ≤ 4 * cutNorm N`.
* `PaperLib.Matrix.cutNorm_le_signBilinearNorm`:
  `cutNorm N ≤ signBilinearNorm N`.
* `PaperLib.Matrix.gamma2Dual_le_krivineConst_mul_signBilinearNorm`: Grothendieck's inequality
  `gamma2Dual N ≤ krivineConst * signBilinearNorm N`.
* `PaperLib.Matrix.gamma2Dual_le_four_mul_krivineConst_mul_cutNorm`: cut-norm Grothendieck bound
  `gamma2Dual N ≤ 4 * krivineConst * cutNorm N`.
* `PaperLib.Matrix.sum_sq_le_four_mul_krivineConst_mul_cutNorm_mul_gamma2`:
  `∑_{i, j} N_{i, j}^2 ≤ 4 * krivineConst * cutNorm N * gamma2 N`.

## References

* A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*, Bol. Soc.
  Mat. São Paulo 8 (1953), 1–79.
* J.-L. Krivine, *Sur la constante de Grothendieck*, C. R. Acad. Sci. Paris Sér. A-B 284 (1977),
  A445–A446.
* N. Alon and A. Naor, *Approximating the cut-norm via Grothendieck's inequality*, SIAM J. Comput.
  35 (2006), no. 4, 787–803, DOI: `10.1137/S0097539704441629`.
-/

public section

open scoped BigOperators NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace PaperLib
namespace Matrix

variable {m n : Type*}

private def boolToSign (b : Bool) : ℝ := if b then 1 else -1

private theorem boolToSign_eq_one_or_neg_one (b : Bool) :
    boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp [boolToSign]

/-- The `ℓ_∞ → ℓ_1` sign bilinear norm of a finite real matrix `N`, defined as the maximum of
`|∑ i, ∑ j, N i j * s i * t j|` over all sign vectors `s : m → {±1}` and `t : n → {±1}`. -/
noncomputable def signBilinearNorm [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) : ℝ := by
  classical
  exact ((Finset.univ.sup (fun p : (m → Bool) × (n → Bool) ↦
    (⟨|∑ i : m, ∑ j : n, N i j * boolToSign (p.1 i) * boolToSign (p.2 j)|,
      abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- The combinatorial cut norm of a finite real matrix `N`, defined as the maximum of
`|∑ i ∈ A, ∑ j ∈ B, N i j|` over all subsets `A : Finset m` and `B : Finset n`. -/
noncomputable def cutNorm [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) : ℝ := by
  classical
  exact ((Finset.univ.sup (fun p : Finset m × Finset n ↦
    (⟨|∑ i ∈ p.1, ∑ j ∈ p.2, N i j|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Krivine's constant `π / (2 log (1 + √2)) ≈ 1.7822`, an explicit upper bound on the real
Grothendieck constant `K_G^ℝ`. -/
noncomputable def krivineConst : ℝ :=
  Real.pi / (2 * Real.log (1 + √2))

/-- Nonnegativity of `signBilinearNorm`. -/
theorem signBilinearNorm_nonneg [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    0 ≤ signBilinearNorm N := by
  classical exact NNReal.coe_nonneg _

/-- Nonnegativity of `cutNorm`. -/
theorem cutNorm_nonneg [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    0 ≤ cutNorm N := by
  classical exact NNReal.coe_nonneg _

/-- Any `{±1}` sign vectors `s` and `t` achieve bilinear form at most `signBilinearNorm N`. -/
theorem abs_sum_mul_sign_le_signBilinearNorm [Fintype m] [Fintype n]
    (N : _root_.Matrix m n ℝ) {s : m → ℝ} {t : n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    |∑ i, ∑ j, N i j * s i * t j| ≤ signBilinearNorm N := by
  classical
  let sb : m → Bool := fun i ↦ decide (s i = 1)
  let tb : n → Bool := fun j ↦ decide (t j = 1)
  have hsb : ∀ i, boolToSign (sb i) = s i := fun i ↦ by
    rcases hs i with h | h <;> simp [sb, boolToSign, h, show (-1 : ℝ) ≠ 1 by norm_num]
  have htb : ∀ j, boolToSign (tb j) = t j := fun j ↦ by
    rcases ht j with h | h <;> simp [tb, boolToSign, h, show (-1 : ℝ) ≠ 1 by norm_num]
  let f : (m → Bool) × (n → Bool) → ℝ≥0 := fun p ↦
    ⟨|∑ i, ∑ j, N i j * boolToSign (p.1 i) * boolToSign (p.2 j)|, abs_nonneg _⟩
  have hle : f (sb, tb) ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ (sb, tb))
  have hcoe : |∑ i, ∑ j, N i j * boolToSign (sb i) * boolToSign (tb j)| ≤ signBilinearNorm N := by
    change (f (sb, tb) : ℝ) ≤ signBilinearNorm N
    unfold signBilinearNorm; convert NNReal.coe_le_coe.mpr hle
  simpa only [hsb, htb] using hcoe

/-- Upper-bound characterization of `signBilinearNorm N` for nonnegative thresholds. -/
theorem signBilinearNorm_le_iff [Fintype m] [Fintype n] {N : _root_.Matrix m n ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    signBilinearNorm N ≤ c ↔
      ∀ (s : m → ℝ) (t : n → ℝ), (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        |∑ i, ∑ j, N i j * s i * t j| ≤ c := by
  classical
  refine ⟨fun h s t hs ht ↦ (abs_sum_mul_sign_le_signBilinearNorm N hs ht).trans h, fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  let f : (m → Bool) × (n → Bool) → ℝ≥0 := fun p ↦
    ⟨|∑ i, ∑ j, N i j * boolToSign (p.1 i) * boolToSign (p.2 j)|, abs_nonneg _⟩
  have hsup : Finset.univ.sup f ≤ c := Finset.sup_le fun p _ ↦ by
    exact_mod_cast h (fun i ↦ boolToSign (p.1 i)) (fun j ↦ boolToSign (p.2 j))
      (fun i ↦ boolToSign_eq_one_or_neg_one _) (fun j ↦ boolToSign_eq_one_or_neg_one _)
  unfold signBilinearNorm; convert NNReal.coe_le_coe.mpr hsup

/-- Every combinatorial rectangle `A × B` has sum magnitude at most `cutNorm N`. -/
theorem abs_sum_rect_le_cutNorm [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ)
    (A : Finset m) (B : Finset n) :
    |∑ i ∈ A, ∑ j ∈ B, N i j| ≤ cutNorm N := by
  classical
  let f : Finset m × Finset n → ℝ≥0 := fun p ↦ ⟨|∑ i ∈ p.1, ∑ j ∈ p.2, N i j|, abs_nonneg _⟩
  have hle : f (A, B) ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ (A, B))
  change (f (A, B) : ℝ) ≤ cutNorm N
  unfold cutNorm; convert NNReal.coe_le_coe.mpr hle

/-- Attainment of `cutNorm N` by some combinatorial rectangle `A × B`. -/
theorem exists_rect_eq_cutNorm [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    ∃ (A : Finset m) (B : Finset n), |∑ i ∈ A, ∑ j ∈ B, N i j| = cutNorm N := by
  classical
  let f : Finset m × Finset n → ℝ≥0 := fun p ↦ ⟨|∑ i ∈ p.1, ∑ j ∈ p.2, N i j|, abs_nonneg _⟩
  obtain ⟨⟨A, B⟩, _, hAB⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  refine ⟨A, B, ?_⟩
  have h1 : (f (A, B) : ℝ) = cutNorm N := by
    unfold cutNorm; convert congrArg ((↑) : ℝ≥0 → ℝ) hAB.symm
  exact h1

/-- Upper-bound characterization of `cutNorm N` for nonnegative thresholds. -/
theorem cutNorm_le_iff [Fintype m] [Fintype n] {N : _root_.Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    cutNorm N ≤ c ↔ ∀ (A : Finset m) (B : Finset n), |∑ i ∈ A, ∑ j ∈ B, N i j| ≤ c := by
  classical
  refine ⟨fun h A B ↦ (abs_sum_rect_le_cutNorm N A B).trans h, fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  let f : Finset m × Finset n → ℝ≥0 := fun p ↦ ⟨|∑ i ∈ p.1, ∑ j ∈ p.2, N i j|, abs_nonneg _⟩
  have hsup : Finset.univ.sup f ≤ c := Finset.sup_le fun p _ ↦ by exact_mod_cast h p.1 p.2
  unfold cutNorm; convert NNReal.coe_le_coe.mpr hsup

/-- The sign-bilinear norm of the zero matrix is `0`. -/
@[simp]
theorem signBilinearNorm_zero [Fintype m] [Fintype n] :
    signBilinearNorm (0 : _root_.Matrix m n ℝ) = 0 :=
  le_antisymm ((signBilinearNorm_le_iff le_rfl).mpr fun _ _ _ _ ↦ by simp)
    (signBilinearNorm_nonneg 0)

/-- The cut norm of the zero matrix is `0`. -/
@[simp]
theorem cutNorm_zero [Fintype m] [Fintype n] :
    cutNorm (0 : _root_.Matrix m n ℝ) = 0 :=
  le_antisymm ((cutNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (cutNorm_nonneg 0)

/-- Decomposing each sign vector into its `+1` and `-1` supports yields
`signBilinearNorm N ≤ 4 * cutNorm N`. -/
theorem signBilinearNorm_le_four_mul_cutNorm [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    signBilinearNorm N ≤ 4 * cutNorm N := by
  classical
  refine (signBilinearNorm_le_iff (by linarith [cutNorm_nonneg N])).mpr fun s t hs ht ↦ ?_
  let Ap : Finset m := Finset.univ.filter fun i ↦ s i = 1
  let Am : Finset m := Finset.univ.filter fun i ↦ s i = -1
  let Bp : Finset n := Finset.univ.filter fun j ↦ t j = 1
  let Bm : Finset n := Finset.univ.filter fun j ↦ t j = -1
  have hrect : ∀ (A : Finset m) (B : Finset n),
      (∑ i ∈ A, ∑ j ∈ B, N i j) =
        ∑ i : m, ∑ j : n, N i j * (if i ∈ A then 1 else 0) * (if j ∈ B then 1 else 0) := by
    intro A B
    have hA : (∑ i ∈ A, ∑ j ∈ B, N i j) =
        ∑ i : m, if i ∈ A then (∑ j ∈ B, N i j) else 0 := by simp
    rw [hA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, mul_one]
      calc ∑ j ∈ B, N i j = ∑ j : n, if j ∈ B then N i j else 0 := by simp
        _ = ∑ j : n, N i j * if j ∈ B then 1 else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ B <;> simp [hj]
    · simp [hi]
  have hsplit : (∑ i, ∑ j, N i j * s i * t j) =
      (∑ i ∈ Ap, ∑ j ∈ Bp, N i j) - (∑ i ∈ Ap, ∑ j ∈ Bm, N i j) -
        (∑ i ∈ Am, ∑ j ∈ Bp, N i j) + (∑ i ∈ Am, ∑ j ∈ Bm, N i j) := by
    simp only [hrect, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hs i with hsi | hsi <;> rcases ht j with htj | htj <;>
      simp [Ap, Am, Bp, Bm, hsi, htj, show (1 : ℝ) ≠ -1 by norm_num,
        show (-1 : ℝ) ≠ 1 by norm_num]
  rw [hsplit]
  have h1 := abs_sum_rect_le_cutNorm N Ap Bp
  have h2 := abs_sum_rect_le_cutNorm N Ap Bm
  have h3 := abs_sum_rect_le_cutNorm N Am Bp
  have h4 := abs_sum_rect_le_cutNorm N Am Bm
  rw [abs_le] at h1 h2 h3 h4 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Conversely, writing indicators as `1_A = (1 + s) / 2` gives `cutNorm N ≤ signBilinearNorm N`. -/
theorem cutNorm_le_signBilinearNorm [Fintype m] [Fintype n] (N : _root_.Matrix m n ℝ) :
    cutNorm N ≤ signBilinearNorm N := by
  classical
  refine (cutNorm_le_iff (signBilinearNorm_nonneg N)).mpr fun A B ↦ ?_
  let s : m → ℝ := fun i ↦ if i ∈ A then 1 else -1
  let t : n → ℝ := fun j ↦ if j ∈ B then 1 else -1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by by_cases hi : i ∈ A <;> simp [s, hi]
  have ht : ∀ j, t j = 1 ∨ t j = -1 := fun j ↦ by by_cases hj : j ∈ B <;> simp [t, hj]
  have h1 : ∀ i : m, (if i ∈ A then (1 : ℝ) else 0) = (1 + s i) / 2 := fun i ↦ by
    by_cases hi : i ∈ A <;> simp [s, hi]
  have h2 : ∀ j : n, (if j ∈ B then (1 : ℝ) else 0) = (1 + t j) / 2 := fun j ↦ by
    by_cases hj : j ∈ B <;> simp [t, hj]
  have hdecomp : (∑ i ∈ A, ∑ j ∈ B, N i j) =
      ((∑ i, ∑ j, N i j * 1 * 1) + (∑ i, ∑ j, N i j * s i * 1) +
        (∑ i, ∑ j, N i j * 1 * t j) + (∑ i, ∑ j, N i j * s i * t j)) / 4 := by
    have hlhs : (∑ i ∈ A, ∑ j ∈ B, N i j) =
        ∑ i : m, ∑ j : n, N i j * ((1 + s i) / 2) * ((1 + t j) / 2) := by
      calc ∑ i ∈ A, ∑ j ∈ B, N i j
          = ∑ i : m, if i ∈ A then (∑ j ∈ B, N i j) else 0 := by simp
        _ = ∑ i : m, ∑ j : n, N i j * (if i ∈ A then 1 else 0) * (if j ∈ B then 1 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases hi : i ∈ A
              · simp only [hi, ↓reduceIte, mul_one]
                rw [show (∑ j ∈ B, N i j) = ∑ j : n, if j ∈ B then N i j else 0 by simp]
                exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ B <;> simp [hj]
              · simp [hi]
        _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h1 i, h2 j]
    rw [hlhs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  have b1 := abs_sum_mul_sign_le_signBilinearNorm N (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
  have b2 := abs_sum_mul_sign_le_signBilinearNorm N hs (fun _ ↦ Or.inl rfl)
  have b3 := abs_sum_mul_sign_le_signBilinearNorm N (fun _ ↦ Or.inl rfl) ht
  have b4 := abs_sum_mul_sign_le_signBilinearNorm N hs ht
  rw [abs_le] at b1 b2 b3 b4 ⊢
  exact ⟨by linarith, by linarith⟩

private theorem log_one_add_sqrt_two_pos : 0 < Real.log (1 + √2) :=
  Real.log_pos (by linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)])

private theorem log_one_add_sqrt_two_lt_pi_div_two : Real.log (1 + √2) < Real.pi / 2 := by
  have hsqrt : √2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) =
      √(9 / 4) by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt1 : Real.log (1 + √2) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have he : (5 / 2 : ℝ) < Real.exp 1 := by
      have h2 := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    linarith
  linarith [Real.pi_gt_three]

private theorem sinh_log_one_add_sqrt_two : Real.sinh (Real.log (1 + √2)) = 1 := by
  have hp : 0 < 1 + √2 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp]
  have hinv : (1 + √2)⁻¹ = √2 - 1 :=
    inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)])
  rw [hinv]; ring

/-- Krivine's constant is strictly positive. -/
theorem krivineConst_pos : 0 < krivineConst :=
  div_pos Real.pi_pos (mul_pos two_pos log_one_add_sqrt_two_pos)

/-- Krivine's constant satisfies `krivineConst < 2`. -/
theorem krivineConst_lt_two : krivineConst < 2 := by
  unfold krivineConst
  have hlog_pos := log_one_add_sqrt_two_pos
  rw [div_lt_iff₀ (mul_pos two_pos hlog_pos)]
  have hsqrt : (7 / 5 : ℝ) < √2 := by
    rw [show (7 / 5 : ℝ) = √(49 / 25) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp : Real.exp (4 / 5) < 1 + √2 := by
    have h1 : Real.exp (4 / 5) = (Real.exp (-4 / 5))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h2 : (11 / 25 : ℝ) ≤ Real.exp (-4 / 5) := by
      have h10 : Real.exp (-4 / 5) = Real.exp (-1 / 20) ^ 16 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have h11 : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) := by
        linarith [Real.add_one_le_exp (-1 / 20 : ℝ)]
      have h11p : (19 / 20 : ℝ) ^ 16 ≤ Real.exp (-1 / 20) ^ 16 := by gcongr
      rw [← h10] at h11p
      linarith [show (11 / 25 : ℝ) ≤ (19 / 20) ^ 16 by norm_num]
    rw [h1]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 11 / 25) h2]
  have hlog : (4 / 5 : ℝ) < Real.log (1 + √2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp
  linarith [Real.pi_lt_d2]

private theorem one_sub_two_arccos_div_pi {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    1 - 2 * (Real.arccos t / Real.pi) = 2 / Real.pi * Real.arcsin t := by
  have heq : Real.pi / 2 - Real.arccos t = Real.arcsin t := by
    have h0 := Real.arccos_nonneg t
    have hpi := Real.arccos_le_pi t
    rw [← Real.arcsin_sin (x := Real.pi / 2 - Real.arccos t) (by linarith) (by linarith),
      Real.sin_pi_div_two_sub, Real.cos_arccos ht1 ht2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← heq]; field_simp [hpi]

/-- Sheppard's Gaussian hyperplane sign-correlation bound: for unit Euclidean vectors `u_i, w_j`,
`|(2 / π) * ∑ i, ∑ j, N i j * arcsin ⟪u i, w j⟫| ≤ signBilinearNorm N`. -/
private theorem abs_two_div_pi_sum_arcsin_le_signBilinearNorm [Fintype m] [Fintype n]
    {ι : Type*} [Fintype ι] (N : _root_.Matrix m n ℝ)
    {u : m → EuclideanSpace ℝ ι} {w : n → EuclideanSpace ℝ ι}
    (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ j, ‖w j‖ = 1) :
    |2 / Real.pi * ∑ i, ∑ j, N i j * Real.arcsin ⟪u i, w j⟫| ≤ signBilinearNorm N := by
  let F := EuclideanSpace ℝ ι
  let μ : Measure F := stdGaussian F
  let v : m ⊕ n → F := Sum.elim u w
  have hv : ∀ z, ‖v z‖ = 1 := fun z ↦ Sum.casesOn z hu hw
  let sgn : F → m ⊕ n → ℝ :=
    fun r z ↦ boolToSign (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r z)
  have hpair : ∀ (i : m) (j : n),
      Integrable (fun r : F ↦ N i j * sgn r (Sum.inl i) * sgn r (Sum.inr j)) μ ∧
      ∫ r : F, N i j * sgn r (Sum.inl i) * sgn r (Sum.inr j) ∂μ =
        N i j * (2 / Real.pi * Real.arcsin ⟪u i, w j⟫) := by
    intro i j
    let feq : F → ℝ := fun r ↦
      if Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r (Sum.inl i) =
        Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r (Sum.inr j) then 1 else 0
    let fne : F → ℝ := fun r ↦
      if Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r (Sum.inl i) ≠
        Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r (Sum.inr j) then 1 else 0
    have hprod : (fun r : F ↦ N i j * sgn r (Sum.inl i) * sgn r (Sum.inr j)) =
        fun r ↦ N i j * (feq r - fne r) := by
      ext r
      simp only [sgn, feq, fne, boolToSign]
      cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r (Sum.inl i) <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r (Sum.inr j) <;> simp
    have hieq : Integrable feq μ := Cslib.Algorithms.Lean.MaxCut.integrable_ite_const μ
      (Cslib.Algorithms.Lean.MaxCut.measurableSet_hyperplaneSide_eq v (Sum.inl i) (Sum.inr j)) 1
    have hine : Integrable fne μ := Cslib.Algorithms.Lean.MaxCut.integrable_ite_const μ
      (Cslib.Algorithms.Lean.MaxCut.measurableSet_hyperplaneSide_ne v (Sum.inl i) (Sum.inr j)) 1
    refine ⟨hprod ▸ (hieq.sub hine).const_mul (N i j), ?_⟩
    rw [hprod, integral_const_mul, integral_sub hieq hine,
      Cslib.Algorithms.Lean.MaxCut.integral_hyperplaneSide_eq hv (Sum.inl i) (Sum.inr j),
      Cslib.Algorithms.Lean.MaxCut.integral_hyperplaneSide_ne hv (Sum.inl i) (Sum.inr j)]
    have hcs : |⟪u i, w j⟫| ≤ 1 := by
      simpa [hu i, hw j] using abs_real_inner_le_norm (u i) (w j)
    have h12 := abs_le.mp hcs
    have harc := one_sub_two_arccos_div_pi h12.1 h12.2
    simp only [v, Sum.elim_inl, Sum.elim_inr]
    rw [show 1 - Real.arccos ⟪u i, w j⟫ / Real.pi - Real.arccos ⟪u i, w j⟫ / Real.pi =
      1 - 2 * (Real.arccos ⟪u i, w j⟫ / Real.pi) by ring, harc]
  let g : F → ℝ := fun r ↦ ∑ i, ∑ j, N i j * sgn r (Sum.inl i) * sgn r (Sum.inr j)
  have hint_g : Integrable g μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hpair i j).1
  have heval : ∫ r, g r ∂μ = 2 / Real.pi * ∑ i, ∑ j, N i j * Real.arcsin ⟪u i, w j⟫ := by
    simp only [g]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hpair i j).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hpair i j).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hpair i j).2]; ring
  have hpoint : ∀ r : F, ‖g r‖ ≤ signBilinearNorm N := fun r ↦ by
    rw [Real.norm_eq_abs]
    exact abs_sum_mul_sign_le_signBilinearNorm N
      (fun i ↦ boolToSign_eq_one_or_neg_one _) (fun j ↦ boolToSign_eq_one_or_neg_one _)
  rw [← heval, ← Real.norm_eq_abs]
  calc ‖∫ r, g r ∂μ‖ ≤ ∫ r, ‖g r‖ ∂μ := norm_integral_le_integral_norm g
    _ ≤ ∫ _r, signBilinearNorm N ∂μ :=
        integral_mono_ae hint_g.norm (integrable_const _) (Filter.Eventually.of_forall hpoint)
    _ = signBilinearNorm N := by simp [μ]

private theorem sum_pi_prod_mul {β : Type*} [Fintype β] (f g : β → ℝ) :
    ∀ q : ℕ, (∑ α : Fin q → β, (∏ s : Fin q, f (α s)) * (∏ s : Fin q, g (α s))) =
      (∑ b : β, f b * g b) ^ q
  | 0 => by simp
  | q + 1 => by
    let e : (Fin (q + 1) → β) ≃ β × (Fin q → β) :=
      (Fin.consEquiv (fun _ : Fin (q + 1) ↦ β)).symm
    rw [← e.symm.sum_comp]
    simp only [e, Equiv.symm_symm, Fintype.sum_prod_type, Fin.prod_univ_succ,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    calc ∑ b : β, ∑ α : Fin q → β,
          (f b * ∏ s, f (α s)) * (g b * ∏ s, g (α s))
        = ∑ b : β, f b * g b * ∑ α : Fin q → β, (∏ s, f (α s)) * (∏ s, g (α s)) :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ b : β, f b * g b) ^ (q + 1) := by
          simp only [sum_pi_prod_mul f g q, ← Finset.sum_mul, pow_succ']

private theorem odd_sinh_partial_le {c : ℝ} (hc : 0 ≤ c) (K : ℕ) :
    (∑ k ∈ Finset.range K, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) ≤ Real.sinh c := by
  have hexp1 : HasSum (fun n : ℕ ↦ c ^ n / (n.factorial : ℝ)) (Real.exp c) :=
    by simpa [NormedSpace.exp_eq_tsum_div] using
      (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) c)
  have hexp2 : HasSum (fun n : ℕ ↦ (-c) ^ n / (n.factorial : ℝ)) (Real.exp (-c)) :=
    by simpa [NormedSpace.exp_eq_tsum_div] using
      (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-c))
  have hsinh : HasSum (fun n : ℕ ↦ (c ^ n - (-c) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh c) := by
    rw [Real.sinh_eq]
    convert (hexp1.sub hexp2).div_const 2 using 1
    ext n; field_simp
  have hterm : ∀ k : ℕ,
      (c ^ (2 * k + 1) - (-c) ^ (2 * k + 1)) / (2 * ((2 * k + 1).factorial : ℝ)) =
        c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := fun k ↦ by
    have hodd : (-c) ^ (2 * k + 1) = -(c ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ c
    rw [hodd]; field_simp; ring
  have hnn : ∀ n : ℕ, 0 ≤ (c ^ n - (-c) ^ n) / (2 * (n.factorial : ℝ)) := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : (-c) ^ (k + k) = c ^ (k + k) := Even.neg_pow ⟨k, rfl⟩ c
      simp [hev]
    · rw [hterm]; positivity
  let S : Finset ℕ := (Finset.range K).image fun k ↦ 2 * k + 1
  have hsub : (∑ k ∈ Finset.range K, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
      ∑ n ∈ S, (c ^ n - (-c) ^ n) / (2 * (n.factorial : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
  rw [hsub]
  exact hsinh.summable.sum_le_tsum S (fun n _ ↦ hnn n) |>.trans_eq hsinh.tsum_eq

private theorem tendsto_finset_sum_real {α : Type*} (s : Finset α) (fn : α → ℕ → ℝ) (fl : α → ℝ)
    (h : ∀ a ∈ s, Filter.Tendsto (fn a) Filter.atTop (nhds (fl a))) :
    Filter.Tendsto (fun K ↦ ∑ a ∈ s, fn a K) Filter.atTop (nhds (∑ a ∈ s, fl a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- **Grothendieck's inequality** (with Krivine's constant `π / (2 log (1 + √2))`):
for every finite real matrix `N`, `gamma2Dual N ≤ krivineConst * signBilinearNorm N`. -/
theorem gamma2Dual_le_krivineConst_mul_signBilinearNorm [Fintype m] [Fintype n]
    (N : _root_.Matrix m n ℝ) :
    gamma2Dual N ≤ krivineConst * signBilinearNorm N := by
  refine (gamma2Dual_le_iff (mul_nonneg krivineConst_pos.le (signBilinearNorm_nonneg N))).mpr
    fun d xE yE hxE hyE ↦ ?_
  let x : m → Fin d → ℝ := fun i s ↦ xE i s
  let y : n → Fin d → ℝ := fun j s ↦ yE j s
  have hx : ∀ i, ∑ s : Fin d, x i s ^ 2 ≤ 1 := fun i ↦ by
    have h := hxE i
    rw [EuclideanSpace.norm_eq] at h
    have hsq : √(∑ s : Fin d, ‖xE i s‖ ^ 2) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    simpa [x, Real.norm_eq_abs, sq_abs] using hsq
  have hy : ∀ j, ∑ s : Fin d, y j s ^ 2 ≤ 1 := fun j ↦ by
    have h := hyE j
    rw [EuclideanSpace.norm_eq] at h
    have hsq : √(∑ s : Fin d, ‖yE j s‖ ^ 2) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    simpa [y, Real.norm_eq_abs, sq_abs] using hsq
  have hinner_eq : ∀ i j, ⟪xE i, yE j⟫ = ∑ r : Fin d, x i r * y j r := fun i j ↦ by
    simp [x, y, PiLp.inner_apply, mul_comm]
  simp_rw [hinner_eq]
  -- Step 1: Pad unit-ball vectors `x i, y j ∈ ℝ^d` to exact unit vectors `x' i, y' j ∈ ℝ^(d+2)`
  -- preserving all pairwise inner products `t i j = ∑ r, x i r * y j r`.
  let x' : m → Fin (d + 2) → ℝ := fun i r ↦
    if h : r.1 < d then x i ⟨r.1, h⟩
    else if r.1 = d then √(1 - ∑ s : Fin d, x i s ^ 2) else 0
  let y' : n → Fin (d + 2) → ℝ := fun j r ↦
    if h : r.1 < d then y j ⟨r.1, h⟩
    else if r.1 = d then 0 else √(1 - ∑ s : Fin d, y j s ^ 2)
  have hsum_d2 : ∀ f : Fin (d + 2) → ℝ,
      (∑ r : Fin (d + 2), f r) =
        (∑ s : Fin d, f (Fin.castAdd 2 s)) + f ⟨d, by omega⟩ + f ⟨d + 1, by omega⟩ := fun f ↦ by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  have hx' : ∀ i, ∑ r : Fin (d + 2), x' i r ^ 2 = 1 := fun i ↦ by
    rw [hsum_d2]
    have h1 : (∑ s : Fin d, x' i (Fin.castAdd 2 s) ^ 2) = ∑ s : Fin d, x i s ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by simp [x', s.isLt]
    have h2 : x' i ⟨d, by omega⟩ ^ 2 = 1 - ∑ s : Fin d, x i s ^ 2 := by
      simp [x', Real.sq_sqrt (sub_nonneg.mpr (hx i))]
    have h3 : x' i ⟨d + 1, by omega⟩ ^ 2 = 0 := by simp [x']
    linarith
  have hy' : ∀ j, ∑ r : Fin (d + 2), y' j r ^ 2 = 1 := fun j ↦ by
    rw [hsum_d2]
    have h1 : (∑ s : Fin d, y' j (Fin.castAdd 2 s) ^ 2) = ∑ s : Fin d, y j s ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by simp [y', s.isLt]
    have h2 : y' j ⟨d, by omega⟩ ^ 2 = 0 := by simp [y']
    have h3 : y' j ⟨d + 1, by omega⟩ ^ 2 = 1 - ∑ s : Fin d, y j s ^ 2 := by
      simp [y', Real.sq_sqrt (sub_nonneg.mpr (hy j))]
    linarith
  let t : m → n → ℝ := fun i j ↦ ∑ r : Fin d, x i r * y j r
  have hxy' : ∀ i j, ∑ r : Fin (d + 2), x' i r * y' j r = t i j := fun i j ↦ by
    rw [hsum_d2]
    have h1 : (∑ s : Fin d, x' i (Fin.castAdd 2 s) * y' j (Fin.castAdd 2 s)) = t i j :=
      Finset.sum_congr rfl fun s _ ↦ by simp [x', y', s.isLt]
    have h2 : x' i ⟨d, by omega⟩ * y' j ⟨d, by omega⟩ = 0 := by simp [y']
    have h3 : x' i ⟨d + 1, by omega⟩ * y' j ⟨d + 1, by omega⟩ = 0 := by simp [x']
    linarith
  have ht_abs : ∀ i j, |t i j| ≤ 1 := fun i j ↦ by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r ↦ |x i r|) (fun r ↦ |y j r|)
    calc |t i j| ≤ ∑ r, |x i r| * |y j r| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ √(∑ r, x i r ^ 2) * √(∑ r, y j r ^ 2) := by simpa [sq_abs] using hcs
      _ ≤ 1 * 1 := mul_le_mul (by simpa using Real.sqrt_le_sqrt (hx i))
          (by simpa using Real.sqrt_le_sqrt (hy j)) (Real.sqrt_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- Step 2: Krivine's truncated odd-tensor realization of `sin (c * t i j)` with `sinh c = 1`.
  let c : ℝ := Real.log (1 + √2)
  have hc_pos : 0 < c := log_one_add_sqrt_two_pos
  let T_odd : ℕ → ℝ → ℝ := fun K z ↦
    ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  have htrunc : ∀ K : ℕ,
      |2 / Real.pi * ∑ i, ∑ j, N i j * Real.arcsin (T_odd K (c * t i j))| ≤
        signBilinearNorm N := by
    intro K
    let rem : ℝ := 1 - ∑ k ∈ Finset.range K, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
    have hrem : 0 ≤ rem := sub_nonneg.mpr <|
      (odd_sinh_partial_le hc_pos.le K).trans_eq sinh_log_one_add_sqrt_two
    let ι := (Σ k : Fin K, (Fin (2 * k.1 + 1) → Fin (d + 2))) ⊕ Fin 2
    let u : m → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 fun idx ↦
      match idx with
      | Sum.inl ⟨k, α⟩ =>
          √(c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) * ∏ s, x' i (α s)
      | Sum.inr a => if a = 0 then √rem else 0
    let w : n → EuclideanSpace ℝ ι := fun j ↦ WithLp.toLp 2 fun idx ↦
      match idx with
      | Sum.inl ⟨k, α⟩ =>
          (-1 : ℝ) ^ k.1 * √(c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
            ∏ s, y' j (α s)
      | Sum.inr a => if a = 0 then 0 else √rem
    have hcoef_nn : ∀ k : ℕ, 0 ≤ c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
      fun k ↦ by positivity
    have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
      rw [EuclideanSpace.norm_eq]
      suffices h : (∑ idx : ι, (u i idx) ^ 2) = 1 by simp [Real.norm_eq_abs, sq_abs, h]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two]
      have hmain : (∑ k : Fin K, ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2),
          (u i (Sum.inl ⟨k, α⟩)) ^ 2) =
          ∑ k ∈ Finset.range K, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2),
              (√(c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) * ∏ s, x' i (α s)) ^ 2
            = (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
                ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2), (∏ s, x' i (α s)) * (∏ s, x' i (α s)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ ↦ by
                rw [mul_pow, Real.sq_sqrt (hcoef_nn k.1), sq]
          _ = c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ) := by
              rw [sum_pi_prod_mul, show (∑ b, x' i b * x' i b) = 1 by simpa [sq] using hx' i,
                one_pow, mul_one]
      rw [hmain]
      simp [u, Real.sq_sqrt hrem, rem]
    have hw_norm : ∀ j, ‖w j‖ = 1 := fun j ↦ by
      rw [EuclideanSpace.norm_eq]
      suffices h : (∑ idx : ι, (w j idx) ^ 2) = 1 by simp [Real.norm_eq_abs, sq_abs, h]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two]
      have hmain : (∑ k : Fin K, ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2),
          (w j (Sum.inl ⟨k, α⟩)) ^ 2) =
          ∑ k ∈ Finset.range K, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2),
              ((-1 : ℝ) ^ k.1 * √(c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
                ∏ s, y' j (α s)) ^ 2
            = (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
                ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2), (∏ s, y' j (α s)) * (∏ s, y' j (α s)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ ↦ by
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm k.1 2, pow_mul, neg_one_sq, one_pow,
                  one_mul, Real.sq_sqrt (hcoef_nn k.1), sq]
          _ = c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ) := by
              rw [sum_pi_prod_mul, show (∑ b, y' j b * y' j b) = 1 by simpa [sq] using hy' j,
                one_pow, mul_one]
      rw [hmain]
      simp [w, Real.sq_sqrt hrem, rem]
    have hinner : ∀ i j, ⟪u i, w j⟫ = T_odd K (c * t i j) := fun i j ↦ by
      rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two]
      have hpad : inner ℝ (u i (Sum.inr 0)) (w j (Sum.inr 0)) +
          inner ℝ (u i (Sum.inr 1)) (w j (Sum.inr 1)) = 0 := by simp [u, w]
      rw [hpad, add_zero]
      simp only [T_odd, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2),
            inner ℝ (u i (Sum.inl ⟨k, α⟩)) (w j (Sum.inl ⟨k, α⟩))
          = (-1 : ℝ) ^ k.1 * (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
              ∑ α : Fin (2 * k.1 + 1) → Fin (d + 2), (∏ s, x' i (α s)) * (∏ s, y' j (α s)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp only [u, w, RCLike.inner_apply, conj_trivial]
            have hsq := Real.mul_self_sqrt (hcoef_nn k.1)
            linear_combination
              ((-1 : ℝ) ^ k.1 * (∏ s, x' i (α s)) * (∏ s, y' j (α s))) * hsq
        _ = (-1 : ℝ) ^ k.1 * (c * t i j) ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ) := by
            rw [sum_pi_prod_mul, hxy' i j, mul_pow]; ring
    simpa only [hinner] using abs_two_div_pi_sum_arcsin_le_signBilinearNorm N hu_norm hw_norm
  -- Step 3: Pass to the limit `K → ∞` using `T_odd K z → sin z` and `arcsin (sin (c * t i j)) = c *
  -- t i j`.
  have hsin_lim : ∀ z : ℝ, Filter.Tendsto (fun K ↦ T_odd K z) Filter.atTop (nhds (Real.sin z)) := by
    intro z
    have hhs := (Real.hasSum_sin z).tendsto_sum_nat
    exact hhs.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hbig_lim : Filter.Tendsto
      (fun K ↦ |2 / Real.pi * ∑ i, ∑ j, N i j * Real.arcsin (T_odd K (c * t i j))|)
      Filter.atTop
      (nhds |2 / Real.pi * ∑ i, ∑ j, N i j * Real.arcsin (Real.sin (c * t i j))|) :=
    Filter.Tendsto.abs <| (tendsto_const_nhds (x := 2 / Real.pi)).mul <|
      tendsto_finset_sum_real Finset.univ _ _ fun i _ ↦
        tendsto_finset_sum_real Finset.univ _ _ fun j _ ↦
          (tendsto_const_nhds (x := N i j)).mul
            (Real.continuous_arcsin.continuousAt.tendsto.comp (hsin_lim (c * t i j)))
  have hlim_le :
      |2 / Real.pi * ∑ i, ∑ j, N i j * Real.arcsin (Real.sin (c * t i j))| ≤
        signBilinearNorm N :=
    le_of_tendsto hbig_lim (Filter.Eventually.of_forall htrunc)
  have harcsin_eq : ∀ i j, Real.arcsin (Real.sin (c * t i j)) = c * t i j := fun i j ↦ by
    have hct : |c * t i j| ≤ c := by
      rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_of_le_one_right hc_pos.le (ht_abs i j)
    have hlt := log_one_add_sqrt_two_lt_pi_div_two
    have h12 := abs_le.mp hct
    exact Real.arcsin_sin (by linarith) (by linarith)
  simp only [harcsin_eq] at hlim_le
  have hpull : (2 / Real.pi * ∑ i, ∑ j, N i j * (c * t i j)) =
      (2 * c / Real.pi) * ∑ i, ∑ j, N i j * t i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull, abs_mul, abs_of_pos (div_pos (mul_pos two_pos hc_pos) Real.pi_pos)] at hlim_le
  have hkc : krivineConst = (2 * c / Real.pi)⁻¹ := by unfold krivineConst; simp only [c]; field_simp
  rw [hkc, inv_mul_eq_div, le_div_iff₀' (div_pos (mul_pos two_pos hc_pos) Real.pi_pos)]
  exact hlim_le

/-- Cut-norm form of Grothendieck's inequality:
`gamma2Dual N ≤ 4 * krivineConst * cutNorm N`. -/
theorem gamma2Dual_le_four_mul_krivineConst_mul_cutNorm [Fintype m] [Fintype n]
    (N : _root_.Matrix m n ℝ) :
    gamma2Dual N ≤ 4 * krivineConst * cutNorm N :=
  (gamma2Dual_le_krivineConst_mul_signBilinearNorm N).trans <| by
    have h := mul_le_mul_of_nonneg_left (signBilinearNorm_le_four_mul_cutNorm N) krivineConst_pos.le
    linarith

/-- Bilinear pairing bound combining `γ₂`--`γ₂*` duality with the cut-norm Grothendieck inequality:
`|∑ i, ∑ j, N i j * M i j| ≤ 4 * krivineConst * cutNorm N * gamma2 M`. -/
theorem abs_sum_mul_le_four_mul_krivineConst_mul_cutNorm_mul_gamma2 [Fintype m] [Fintype n]
    (N M : _root_.Matrix m n ℝ) :
    |∑ i, ∑ j, N i j * M i j| ≤ 4 * krivineConst * cutNorm N * gamma2 M :=
  (abs_sum_mul_le_gamma2Dual_mul_gamma2 N M).trans
    (mul_le_mul_of_nonneg_right (gamma2Dual_le_four_mul_krivineConst_mul_cutNorm N)
      (gamma2_nonneg M))

/-- Self-pairing (`ℓ₂²`) corollary of Grothendieck's inequality:
`∑ i, ∑ j, N i j ^ 2 ≤ 4 * krivineConst * cutNorm N * gamma2 N`. -/
theorem sum_sq_le_four_mul_krivineConst_mul_cutNorm_mul_gamma2 [Fintype m] [Fintype n]
    (N : _root_.Matrix m n ℝ) :
    ∑ i, ∑ j, N i j ^ 2 ≤ 4 * krivineConst * cutNorm N * gamma2 N :=
  (sum_sq_le_gamma2Dual_mul_gamma2 N).trans
    (mul_le_mul_of_nonneg_right (gamma2Dual_le_four_mul_krivineConst_mul_cutNorm N)
      (gamma2_nonneg N))

-- Non-vacuity witness on the 2 × 2 Walsh--Hadamard matrix `H = [[1, 1], [1, -1]]`:
-- `signBilinearNorm H = 2`, while `gamma2Dual H ≥ 2 * √2 > 2`, exhibiting a strict Grothendieck
-- gap.
example :
    let H : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    signBilinearNorm H = 2 ∧ 2 * √2 ≤ gamma2Dual H ∧
      gamma2Dual H ≤ krivineConst * signBilinearNorm H := by
  intro H
  have hsign : signBilinearNorm H = 2 := by
    refine le_antisymm ((signBilinearNorm_le_iff zero_le_two).mpr fun s t hs ht ↦ ?_) ?_
    · rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
        rcases ht 0 with k0 | k0 <;> rcases ht 1 with k1 | k1 <;>
        simp [H, Fin.sum_univ_two, h0, h1, k0, k1] <;> norm_num
    · have h := abs_sum_mul_sign_le_signBilinearNorm H
        (s := fun _ ↦ 1) (t := fun _ ↦ 1) (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
      simp only [H, Fin.sum_univ_two] at h; norm_num at h; exact h
  have hdual : 2 * √2 ≤ gamma2Dual H := by
    have hH2 : ∑ i : Fin 2, ∑ j : Fin 2, H i j ^ 2 = 4 := by
      simp [H]; norm_num
    have hγ : gamma2 H ≤ √2 :=
      (gamma2_le_rowL2Norm H).trans ((rowL2Norm_le_iff (Real.sqrt_nonneg 2)).mpr fun i ↦ by
        fin_cases i <;> exact Real.sqrt_le_sqrt (by simp [H]))
    have hpair := sum_sq_le_gamma2Dual_mul_gamma2 H
    rw [hH2] at hpair
    have hmul : 4 ≤ gamma2Dual H * √2 :=
      hpair.trans (mul_le_mul_of_nonneg_left hγ (gamma2Dual_nonneg H))
    have h4 : 2 * √2 * √2 = 4 := by
      rw [mul_assoc, Real.mul_self_sqrt zero_le_two]; norm_num
    exact le_of_mul_le_mul_right (by linarith) (Real.sqrt_pos.mpr zero_lt_two)
  exact ⟨hsign, hdual, gamma2Dual_le_krivineConst_mul_signBilinearNorm H⟩

end Matrix
end PaperLib
