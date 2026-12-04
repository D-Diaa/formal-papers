module

public import PaperLib.NumberTheory.ContinuedFractions.MinkowskiQuestionMark.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Continuant Spectral Growth and the Dushistova–Moshchevitin Derivative Criterion

Establishes the Euclidean step-matrix spectral bound for simple continued-fraction continuants, a
general cylinder-ratio criterion ensuring `HasDerivAt PaperLib.Real.minkowskiQuestion 0 x`, and
Theorem 2 of Dushistova and Moshchevitin (2010):

1. **Euclidean spectral norm bound (`PaperLib.Real.perronEigenvalue`,
   `PaperLib.GenContFract.continuant_le_prod_perronEigenvalue`)**: bounds the Euclidean norm of
   `[[j, 1], [1, 0]] * (u, v)^T` by the Perron eigenvalue `λ_j = (j + √(j^2 + 4)) / 2` and deduces
   `K(a) ≤ √(K(a)^2 + K(a.tail)^2) ≤ ∏_{d ∈ a} λ_d` for nonempty positive integer lists `a`.
2. **General cylinder-ratio criterion**
   **(`PaperLib.Real.hasDerivAt_minkowskiQuestion_zero_of_tendsto`)**:
   proves the uniform origin secant bound `?(u) / u ≤ 2` (`0 < u ≤ 1`), the local jump bound
   `|?(η) - ?(θ)| / |η - θ| ≤ 6` across a first-digit cylinder `(1 / (m + 1), 1 / m)`, cylinder
   localization around irrational points `x ∈ (0, 1)`, and
   `HasDerivAt PaperLib.Real.minkowskiQuestion 0 x` whenever
   `q_t(x)^2 / 2^(a_1(x) + ⋯ + a_t(x)) → 0`.
3. **Dushistova–Moshchevitin criterion**
   **(`PaperLib.Real.hasDerivAt_minkowskiQuestion_zero_of_kappa_lt_liminf`)**:
   proves strict concavity of `f(x) = log λ_x - (x / 2) log 2` on `[0, ∞)`, establishes rigorous
   bounds `0.057339 < L_4 < 0.057345`, `-0.085638 < L_5 < -0.085635`, and
   `κ_2 = (4 L_5 - 5 L_4) / (L_5 - L_4) ∈ (4.401, 4.402)`, bounds `L_j` by the secant line through
   `(4, L_4)` and `(5, L_5)` for all `j ≥ 1`, deduces
   `HasDerivAt PaperLib.Real.minkowskiQuestion 0 x` whenever
   `κ_2 < liminf_{t → ∞} (a_1(x) + ⋯ + a_t(x)) / t`, and verifies the quadratic irrational witness
   `[0; 4, 5, 4, 5, …] = (√30 - 5) / 2`.

## Main declarations

- `PaperLib.Real.perronEigenvalue`, `PaperLib.Real.perronEigenvalue_def`,
  `PaperLib.Real.perronEigenvalue_zero`, `PaperLib.Real.one_le_perronEigenvalue`,
  `PaperLib.Real.perronEigenvalue_pos`, `PaperLib.Real.perronEigenvalue_sq`,
  `PaperLib.Real.simpStepMatrix_euclid_sq`, `PaperLib.Real.sqrt_simpStepMatrix_euclid_le`:
  Perron eigenvalue and Euclidean step-matrix norm bound.
- `PaperLib.GenContFract.sqrt_continuant_sq_add_tail_sq_le`,
  `PaperLib.GenContFract.continuant_le_prod_perronEigenvalue`: Euclidean and scalar spectral upper
  bounds for continuants of positive integer lists.
- `PaperLib.Real.minkowskiQuestion_div_le_two`,
  `PaperLib.Real.abs_minkowskiQuestion_sub_div_le_six`,
  `PaperLib.Real.abs_minkowskiQuestion_sub_div_le_of_mem_closedCylinder`,
  `PaperLib.Real.hasDerivAt_minkowskiQuestion_zero_of_tendsto`: origin secant bound, first-digit
  jump bound, cylinder localization ratio bound, and general zero-derivative criterion.
- `PaperLib.Real.dmLogGrowth`, `PaperLib.Real.dmLogGrowth_zero`, `PaperLib.Real.dmL`,
  `PaperLib.Real.dmL_zero`, `PaperLib.Real.dushistovaMoshchevitinKappa`,
  `PaperLib.Real.hasDerivAt_dmLogGrowth`, `PaperLib.Real.strictConcaveOn_dmLogGrowth`,
  `PaperLib.Real.dmL_four_bounds`, `PaperLib.Real.dmL_five_bounds`,
  `PaperLib.Real.dushistovaMoshchevitinKappa_bounds`, `PaperLib.Real.dmL_le_secant`,
  `PaperLib.Real.hasDerivAt_minkowskiQuestion_zero_of_kappa_lt_liminf`,
  `PaperLib.Real.hasDerivAt_minkowskiQuestion_zero_sqrt_thirty_sub_five_div_two`:
  Dushistova–Moshchevitin concave logarithmic potential, threshold constant `κ_2`, derivative
  criterion, and `[4, 5, …]` quadratic irrational witness.

## References

* R. Salem, *On Some Singular Monotonic Functions Which Are Strictly Increasing*, Trans. Amer.
  Math. Soc. **53** (1943), 427–439, `doi:10.1090/s0002-9947-1943-0007929-6`.
* M. Kesseböhmer and B. O. Stratmann, *Fractal analysis for sets of non-differentiability of
  Minkowski's question mark function*, J. Number Theory **128** (2008), 2663–2686,
  `doi:10.1016/j.jnt.2007.12.010`.
* A. A. Dushistova, I. D. Kan, and N. G. Moshchevitin, *Differentiability of the Minkowski
  question mark function*, J. Math. Anal. Appl. **401** (2013), 774–794,
  `doi:10.1016/j.jmaa.2012.12.058`.
-/

public section

open Filter GenContFract Set Topology

namespace PaperLib.Real

open _root_.Real

/-! ### Perron Eigenvalue and Euclidean Step-Matrix Norm Bound -/

/-- Dominant (Perron) eigenvalue `λ_j = (j + √(j^2 + 4)) / 2` of the step matrix
`[[j, 1], [1, 0]]`. -/
@[expose] noncomputable def perronEigenvalue (j : ℝ) : ℝ :=
  (j + _root_.Real.sqrt (j ^ 2 + 4)) / 2

/-- Definitional expansion of `PaperLib.Real.perronEigenvalue`. -/
theorem perronEigenvalue_def (j : ℝ) :
    perronEigenvalue j = (j + _root_.Real.sqrt (j ^ 2 + 4)) / 2 := rfl

/-- Evaluation `PaperLib.Real.perronEigenvalue 0 = 1`. -/
@[simp]
theorem perronEigenvalue_zero : perronEigenvalue 0 = 1 := by
  rw [perronEigenvalue_def, zero_pow two_ne_zero, zero_add, zero_add,
    show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq zero_le_two]
  norm_num

/-- Positivity of `PaperLib.Real.perronEigenvalue j` for every `j : ℝ`. -/
theorem perronEigenvalue_pos (j : ℝ) : 0 < perronEigenvalue j := by
  have habs : |j| < _root_.Real.sqrt (j ^ 2 + 4) := by
    rw [← _root_.Real.sqrt_sq_eq_abs]
    exact _root_.Real.sqrt_lt_sqrt (sq_nonneg j) (by linarith)
  have hneg : -|j| ≤ j := neg_abs_le j
  rw [perronEigenvalue_def]
  linarith

/-- For `0 ≤ j`, `1 ≤ PaperLib.Real.perronEigenvalue j`. -/
theorem one_le_perronEigenvalue {j : ℝ} (hj : 0 ≤ j) : 1 ≤ perronEigenvalue j := by
  have h2 : (2 : ℝ) ≤ _root_.Real.sqrt (j ^ 2 + 4) := by
    rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact _root_.Real.sqrt_le_sqrt (by nlinarith)
  rw [perronEigenvalue_def]
  linarith

/-- Characteristic quadratic identity `(perronEigenvalue j)^2 = j * perronEigenvalue j + 1`. -/
theorem perronEigenvalue_sq (j : ℝ) :
    (perronEigenvalue j) ^ 2 = j * perronEigenvalue j + 1 := by
  have hsq : _root_.Real.sqrt (j ^ 2 + 4) ^ 2 = j ^ 2 + 4 := _root_.Real.sq_sqrt (by positivity)
  rw [perronEigenvalue_def]
  linear_combination hsq / 4

/-- Exact Euclidean norm identity for the step matrix `[[j, 1], [1, 0]]` acting on `(u, v)^T`. -/
theorem simpStepMatrix_euclid_sq {j : ℝ} (hj : 0 ≤ j) (u v : ℝ) :
    (j * u + v) ^ 2 + u ^ 2 + (j / perronEigenvalue j) * (u - perronEigenvalue j * v) ^ 2 =
      (perronEigenvalue j) ^ 2 * (u ^ 2 + v ^ 2) := by
  have _ := hj
  set lam := perronEigenvalue j
  have hpos : 0 < lam := perronEigenvalue_pos j
  have hsq : lam ^ 2 = j * lam + 1 := perronEigenvalue_sq j
  field_simp [hpos.ne']
  linear_combination (-(lam + j) * u ^ 2 - lam * v ^ 2) * hsq

/-- Euclidean operator norm bound `√((j * u + v)^2 + u^2) ≤ perronEigenvalue j * √(u^2 + v^2)`
for `0 ≤ j`. -/
theorem sqrt_simpStepMatrix_euclid_le {j : ℝ} (hj : 0 ≤ j) (u v : ℝ) :
    _root_.Real.sqrt ((j * u + v) ^ 2 + u ^ 2) ≤
      perronEigenvalue j * _root_.Real.sqrt (u ^ 2 + v ^ 2) := by
  have hpos : 0 < perronEigenvalue j := perronEigenvalue_pos j
  have hid := simpStepMatrix_euclid_sq hj u v
  have hrem : 0 ≤ (j / perronEigenvalue j) * (u - perronEigenvalue j * v) ^ 2 := by positivity
  have hle : (j * u + v) ^ 2 + u ^ 2 ≤ (perronEigenvalue j) ^ 2 * (u ^ 2 + v ^ 2) := by linarith
  calc
    _root_.Real.sqrt ((j * u + v) ^ 2 + u ^ 2)
      ≤ _root_.Real.sqrt ((perronEigenvalue j) ^ 2 * (u ^ 2 + v ^ 2)) :=
          _root_.Real.sqrt_le_sqrt hle
    _ = _root_.Real.sqrt ((perronEigenvalue j) ^ 2) * _root_.Real.sqrt (u ^ 2 + v ^ 2) :=
        _root_.Real.sqrt_mul (sq_nonneg _) _
    _ = perronEigenvalue j * _root_.Real.sqrt (u ^ 2 + v ^ 2) := by
        rw [_root_.Real.sqrt_sq hpos.le]

end PaperLib.Real

namespace PaperLib.GenContFract

open _root_.GenContFract
open PaperLib.Real

/-- Euclidean norm bound `√(K(a)^2 + K(a.tail)^2) ≤ ∏_{d ∈ a} PaperLib.Real.perronEigenvalue d`
for any nonempty list `a : List ℕ` with entries `≥ 1`. -/
theorem sqrt_continuant_sq_add_tail_sq_le :
    ∀ {a : List ℕ}, a ≠ [] → (∀ d ∈ a, 1 ≤ d) →
      _root_.Real.sqrt (((continuant a : ℕ) : ℝ) ^ 2 + ((continuant a.tail : ℕ) : ℝ) ^ 2) ≤
        (a.map fun d : ℕ ↦ perronEigenvalue d).prod
  | [], hne, _ => absurd rfl hne
  | [d], _, _ => by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hstep := sqrt_simpStepMatrix_euclid_le hd 1 0
    simp only [mul_one, add_zero, one_pow] at hstep
    simpa [continuant_singleton, continuant_nil] using hstep
  | d :: c :: rest, _, ha => by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hcr_ne : c :: rest ≠ [] := List.cons_ne_nil c rest
    have hcr_pos : ∀ b ∈ c :: rest, 1 ≤ b := fun b hb ↦ ha b (List.mem_cons_of_mem d hb)
    have ih := sqrt_continuant_sq_add_tail_sq_le hcr_ne hcr_pos
    have hstep := sqrt_simpStepMatrix_euclid_le hd
      ((continuant (c :: rest) : ℕ) : ℝ) ((continuant rest : ℕ) : ℝ)
    simp only [List.tail_cons] at ih hstep ⊢
    rw [continuant_cons_cons, Nat.cast_add, Nat.cast_mul, List.map_cons, List.prod_cons]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (perronEigenvalue_pos d).le)

/-- Scalar spectral upper bound `K(a) ≤ ∏_{d ∈ a} PaperLib.Real.perronEigenvalue d` for any list
`a : List ℕ` with entries `≥ 1`. -/
theorem continuant_le_prod_perronEigenvalue {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    ((continuant a : ℕ) : ℝ) ≤ (a.map fun d : ℕ ↦ perronEigenvalue d).prod := by
  cases a with
  | nil => simp
  | cons d rest =>
    have h1 : ((continuant (d :: rest) : ℕ) : ℝ) ≤
        _root_.Real.sqrt (((continuant (d :: rest) : ℕ) : ℝ) ^ 2 +
          ((continuant (d :: rest).tail : ℕ) : ℝ) ^ 2) := by
      conv_lhs => rw [← _root_.Real.sqrt_sq (Nat.cast_nonneg (continuant (d :: rest)))]
      exact _root_.Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact h1.trans (sqrt_continuant_sq_add_tail_sq_le (List.cons_ne_nil d rest) ha)

end PaperLib.GenContFract

namespace PaperLib.Real

open _root_.Real
open PaperLib.GenContFract

/-! ### General Cylinder-Ratio Criterion for Zero Derivative -/

private lemma nat_add_one_le_two_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k
  | 0 => le_rfl
  | k + 1 => by have ih := nat_add_one_le_two_pow k; rw [pow_succ']; omega

private lemma nat_mul_add_one_le_three_mul_two_pow_pred {m : ℕ} (hm : 1 ≤ m) :
    m * (m + 1) ≤ 3 * 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hgt
    · norm_num
    · rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ (2 : ℕ) (k - 1)]; nlinarith

private lemma nat_sq_le_six_mul_two_pow_sub_two {m : ℕ} (hm : 2 ≤ m) :
    m ^ 2 ≤ 6 * 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hgt
    · norm_num
    · have hpow2 : 2 ≤ 2 ^ (k - 2) := Nat.le_self_pow (by omega) 2
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.pow_succ (2 : ℕ) (k - 2)]
      nlinarith

private lemma gauss_first_digit_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let k := cfDigit u 1
    1 ≤ k ∧ u = 1 / ((k : ℝ) + gaussMap u) ∧
      1 / ((k : ℝ) + 1) < u ∧ u ≤ 1 / (k : ℝ) ∧
      minkowskiQuestion u ≤ 1 / (2 : ℝ) ^ (k - 1) := by
  have huIco : u ∈ Ico (0 : ℝ) 1 := ⟨hu0.le, hu1⟩
  let k := cfDigit u 1
  have hk1 : 1 ≤ k := (one_le_cfDigit_succ_iff huIco 0).mpr hu0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hgm := gaussMap_mem_Ico u
  have hu_eq : u = 1 / ((k : ℝ) + gaussMap u) := by
    have hrec := gaussBranch_gaussDigit_gaussMap u
    have hdig : (k : ℝ) = (gaussDigit u : ℝ) := by
      simpa [k] using cfDigit_succ_cast_real huIco 0
    rw [gaussBranch_eq_inv, ← one_div, ← hdig] at hrec
    exact hrec.symm
  have hq_gm : 0 ≤ minkowskiQuestion (gaussMap u) := by
    rw [← minkowskiQuestion_zero]; exact monotone_minkowskiQuestion hgm.1
  have hq_le : minkowskiQuestion u ≤ 1 / (2 : ℝ) ^ (k - 1) := by
    rw [hu_eq, minkowskiQuestion_one_div_natCast_add hk1 hgm.1 hgm.2.le]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have h2k : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    rw [hpow]
    calc
      (2 - minkowskiQuestion (gaussMap u)) / ((2 : ℝ) ^ (k - 1) * 2)
        ≤ 2 / ((2 : ℝ) ^ (k - 1) * 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (2 : ℝ) ^ (k - 1) := by field_simp [h2k.ne']
  have h_gt : 1 / ((k : ℝ) + 1) < u := by
    have h : 1 / ((k : ℝ) + 1) < 1 / ((k : ℝ) + gaussMap u) :=
      one_div_lt_one_div_of_lt (by linarith [hk_pos, hgm.1]) (by linarith [hgm.2])
    rwa [← hu_eq] at h
  have h_le : u ≤ 1 / (k : ℝ) := by
    have h : 1 / ((k : ℝ) + gaussMap u) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith [hgm.1])
    rwa [← hu_eq] at h
  exact ⟨hk1, hu_eq, h_gt, h_le, hq_le⟩

/-- Origin secant bound on `(0, 1]`: `?(u) / u ≤ 2`. -/
theorem minkowskiQuestion_div_le_two {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    minkowskiQuestion u / u ≤ 2 := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · simp
  · obtain ⟨hk1, _, hu_gt, _, hq_le⟩ := gauss_first_digit_bounds hu0 hu_lt
    let k := cfDigit u 1
    have hk_pow : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_add_one_le_two_pow k
    have hpow2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    calc
      minkowskiQuestion u / u
        ≤ (1 / (2 : ℝ) ^ (k - 1)) / (1 / ((k : ℝ) + 1)) :=
          div_le_div₀ (by positivity) hq_le (by positivity) hu_gt.le
      _ = ((k : ℝ) + 1) / (2 : ℝ) ^ (k - 1) := by field_simp
      _ ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ (k - 1) := div_le_div_of_nonneg_right hk_pow (by positivity)
      _ = 2 := by rw [hpow2]; field_simp

private lemma minkowskiQuestion_one_div_natCast {m : ℕ} (hm : 1 ≤ m) :
    minkowskiQuestion (1 / (m : ℝ)) = 1 / (2 : ℝ) ^ (m - 1) := by
  have h := minkowskiQuestion_one_div_natCast_add hm (t := 0) le_rfl zero_le_one
  rw [add_zero, minkowskiQuestion_zero, sub_zero] at h
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  rw [h, hpow]; field_simp [h2m.ne']

private lemma minkowskiQuestion_one_div_natCast_add_one {m : ℕ} (hm : 1 ≤ m) :
    minkowskiQuestion (1 / ((m : ℝ) + 1)) = 1 / (2 : ℝ) ^ m := by
  have h := minkowskiQuestion_one_div_natCast_add hm (t := 1) zero_le_one le_rfl
  rw [minkowskiQuestion_one, show (2 : ℝ) - 1 = 1 by norm_num] at h
  exact h

private lemma inner_cylinder_endpoint_bounds {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) :
    minkowskiQuestion (1 / (m : ℝ)) - minkowskiQuestion θ ≤ 6 * (1 / (m : ℝ) - θ) ∧
      minkowskiQuestion θ - minkowskiQuestion (1 / ((m : ℝ) + 1)) ≤
        6 * (θ - 1 / ((m : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hθ_pos : 0 < θ := lt_trans (by positivity) hθ.1
  have hinv_lo : (m : ℝ) < θ⁻¹ := (lt_inv_comm₀ hθ_pos hm_pos).mp (by simpa [one_div] using hθ.2)
  have hinv_hi : θ⁻¹ < (m : ℝ) + 1 :=
    (inv_lt_comm₀ (by positivity) hθ_pos).mp (by simpa [one_div] using hθ.1)
  let u : ℝ := θ⁻¹ - (m : ℝ)
  have hu0 : 0 < u := sub_pos.mpr hinv_lo
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hθ_eq : θ = 1 / ((m : ℝ) + u) := by dsimp only [u]; rw [add_sub_cancel, one_div, inv_inv]
  have hqθ : minkowskiQuestion θ = (2 - minkowskiQuestion u) / (2 : ℝ) ^ m := by
    rw [hθ_eq]; exact minkowskiQuestion_one_div_natCast_add hm hu0.le hu1.le
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  refine ⟨?_, ?_⟩
  · have hnum : minkowskiQuestion (1 / (m : ℝ)) - minkowskiQuestion θ =
        minkowskiQuestion u / (2 : ℝ) ^ m := by
      rw [minkowskiQuestion_one_div_natCast hm, hqθ, hpow]; field_simp [h2m1.ne']; ring
    have hden : 1 / (m : ℝ) - θ = u / ((m : ℝ) * ((m : ℝ) + u)) := by
      rw [hθ_eq]; field_simp [hm_pos.ne', (by linarith : (m : ℝ) + u ≠ 0)]; ring
    have hqu' : minkowskiQuestion u ≤ 2 * u :=
      (div_le_iff₀ hu0).mp (minkowskiQuestion_div_le_two hu0 hu1.le)
    have hnat : (m : ℝ) * ((m : ℝ) + 1) ≤ 3 * (2 : ℝ) ^ (m - 1) := by
      exact_mod_cast nat_mul_add_one_le_three_mul_two_pow_pred hm
    have hden_pos : 0 < (m : ℝ) * ((m : ℝ) + u) := by positivity
    rw [hnum, hden, hpow]
    calc
      minkowskiQuestion u / ((2 : ℝ) ^ (m - 1) * 2)
        ≤ (2 * u) / ((2 : ℝ) ^ (m - 1) * 2) := div_le_div_of_nonneg_right hqu' (by positivity)
      _ = u / (2 : ℝ) ^ (m - 1) := by field_simp [h2m1.ne']
      _ ≤ 6 * (u / ((m : ℝ) * ((m : ℝ) + u))) := by
          rw [div_le_iff₀ h2m1, mul_div_assoc']
          have h1 : (m : ℝ) * ((m : ℝ) + u) ≤ 3 * (2 : ℝ) ^ (m - 1) := by nlinarith
          have hmul : 6 * u / ((m : ℝ) * ((m : ℝ) + u)) * ((m : ℝ) * ((m : ℝ) + u)) = 6 * u :=
            div_mul_cancel₀ _ hden_pos.ne'
          nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hu0.le) hden_pos.le]
  · have hnum : minkowskiQuestion θ - minkowskiQuestion (1 / ((m : ℝ) + 1)) =
        minkowskiQuestion (1 - u) / (2 : ℝ) ^ m := by
      rw [hqθ, minkowskiQuestion_one_div_natCast_add_one hm, minkowskiQuestion_one_sub]; ring
    have hden : θ - 1 / ((m : ℝ) + 1) = (1 - u) / (((m : ℝ) + 1) * ((m : ℝ) + u)) := by
      rw [hθ_eq]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by linarith : (m : ℝ) + u ≠ 0)]
      ring
    have hq1u' : minkowskiQuestion (1 - u) ≤ 2 * (1 - u) :=
      (div_le_iff₀ (by linarith : 0 < 1 - u)).mp
        (minkowskiQuestion_div_le_two (by linarith : 0 < 1 - u) (by linarith))
    have hnat : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 3 * (2 : ℝ) ^ m := by
      have h := nat_mul_add_one_le_three_mul_two_pow_pred (m := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hden_pos : 0 < ((m : ℝ) + 1) * ((m : ℝ) + u) := by positivity
    rw [hnum, hden]
    calc
      minkowskiQuestion (1 - u) / (2 : ℝ) ^ m
        ≤ (2 * (1 - u)) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hq1u' (by positivity)
      _ ≤ 6 * ((1 - u) / (((m : ℝ) + 1) * ((m : ℝ) + u))) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hden_pos]
          have h1 : 2 * (((m : ℝ) + 1) * ((m : ℝ) + u)) ≤ 6 * (2 : ℝ) ^ m := by nlinarith
          have h2 : 2 * (1 - u) * (((m : ℝ) + 1) * ((m : ℝ) + u)) ≤ 6 * (1 - u) * (2 : ℝ) ^ m := by
            have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - u); linarith
          linarith

private lemma jump_above_cylinder_le {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη1 : η ≤ 1) (hgt : 1 / (m : ℝ) < η) :
    minkowskiQuestion η - minkowskiQuestion (1 / (m : ℝ)) ≤ 6 * (η - 1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2 : 2 ≤ m := by
    by_contra hlt; have hm1 : m = 1 := by omega
    rw [hm1, Nat.cast_one, div_one] at hgt; linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : m - 1 + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
    linarith
  by_cases hmid : η ≤ 1 / ((m - 1 : ℕ) : ℝ)
  · have hη_pos : 0 < η := lt_trans (by positivity) hgt
    have hinv_lt : η⁻¹ < (m : ℝ) := (inv_lt_comm₀ hm_pos hη_pos).mp (by simpa [one_div] using hgt)
    have hinv_ge : ((m - 1 : ℕ) : ℝ) ≤ η⁻¹ :=
      (le_inv_comm₀ hη_pos hm1_pos).mp (by simpa [one_div] using hmid)
    let w : ℝ := (m : ℝ) - η⁻¹
    have hw0 : 0 < w := sub_pos.mpr hinv_lt
    have hw1 : w ≤ 1 := by dsimp only [w]; linarith
    have hη_eq : η = 1 / (((m - 1 : ℕ) : ℝ) + (1 - w)) := by
      dsimp only [w]; rw [hm1_cast]; ring_nf; rw [inv_inv]
    have hnum : minkowskiQuestion η - minkowskiQuestion (1 / (m : ℝ)) =
        minkowskiQuestion w / (2 : ℝ) ^ (m - 1) := by
      rw [hη_eq, minkowskiQuestion_one_div_natCast_add (by omega) (by linarith) (by linarith),
        minkowskiQuestion_one_sub, minkowskiQuestion_one_div_natCast hm]
      ring
    have hden : η - 1 / (m : ℝ) = w / ((m : ℝ) * ((m : ℝ) - w)) := by
      have hmw : (m : ℝ) - w = η⁻¹ := by dsimp only [w]; ring
      rw [one_div (m : ℝ), show η = (η⁻¹)⁻¹ from (inv_inv η).symm, ← hmw]
      field_simp [hm_pos.ne', (by linarith : (m : ℝ) - w ≠ 0)]; ring
    have hqw' : minkowskiQuestion w ≤ 2 * w :=
      (div_le_iff₀ hw0).mp (minkowskiQuestion_div_le_two hw0 hw1)
    have hnat : (m : ℝ) ^ 2 ≤ 6 * (2 : ℝ) ^ (m - 2) := by
      exact_mod_cast nat_sq_le_six_mul_two_pow_sub_two hm2
    have hpow2 : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hmw_pos : 0 < (m : ℝ) - w := by linarith
    rw [hnum, hden]
    calc
      minkowskiQuestion w / (2 : ℝ) ^ (m - 1)
        ≤ (2 * w) / (2 : ℝ) ^ (m - 1) := div_le_div_of_nonneg_right hqw' (by positivity)
      _ ≤ 6 * (w / ((m : ℝ) * ((m : ℝ) - w))) := by
          rw [div_le_iff₀ (by positivity), mul_div_assoc', hpow2]
          have h1 : (m : ℝ) * ((m : ℝ) - w) ≤ (m : ℝ) ^ 2 := by nlinarith
          have hmul : 6 * w / ((m : ℝ) * ((m : ℝ) - w)) * ((m : ℝ) * ((m : ℝ) - w)) = 6 * w :=
            div_mul_cancel₀ _ (mul_ne_zero hm_pos.ne' hmw_pos.ne')
          nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hw0.le)
            (mul_nonneg hm_pos.le hmw_pos.le)]
  · push Not at hmid
    have hm3 : 3 ≤ m := by
      by_contra hlt; have hm_eq : m = 2 := by omega
      rw [hm_eq] at hmid; norm_num at hmid; linarith
    rcases eq_or_lt_of_le hη1 with rfl | hη_lt
    · rw [minkowskiQuestion_one, minkowskiQuestion_one_div_natCast hm]
      have hdiv_le : 1 / (m : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
      linarith [(by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m - 1))]
    · obtain ⟨hr1, _, _, hη_le_r, hqη_le⟩ :=
        gauss_first_digit_bounds (lt_trans (by positivity) hgt) hη_lt
      let r := cfDigit η 1
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hr_lt : r < m - 1 := by
        have hlt_inv : (r : ℝ) < ((m - 1 : ℕ) : ℝ) :=
          (one_div_lt_one_div hm1_pos hr_pos).mp (hmid.trans_le hη_le_r)
        exact_mod_cast hlt_inv
      have hm_le : 1 / (m : ℝ) ≤ 1 / ((r : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : r + 2 ≤ m))
      have hgap : 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ η - 1 / (m : ℝ) := by
        have hdiff : 1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2) =
            1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
          field_simp [(by positivity : (r : ℝ) + 1 ≠ 0), (by positivity : (r : ℝ) + 2 ≠ 0)]; ring
        have _hη_gt_r1 : 1 / ((r : ℝ) + 1) < η :=
          (gauss_first_digit_bounds (lt_trans (by positivity) hgt) hη_lt).2.2.1
        linarith
      have hnat : ((r : ℝ) + 1) * ((r : ℝ) + 2) ≤ 6 * (2 : ℝ) ^ (r - 1) := by
        have h := nat_mul_add_one_le_three_mul_two_pow_pred (m := r + 1) (by omega)
        rw [Nat.add_sub_cancel] at h
        have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
          rw [← pow_succ', show r - 1 + 1 = r by omega]
        have h' : ((r : ℝ) + 1) * ((r : ℝ) + 2) ≤ 3 * (2 : ℝ) ^ r := by exact_mod_cast h
        linarith
      rw [minkowskiQuestion_one_div_natCast hm]
      have h2r1 : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      calc
        minkowskiQuestion η - 1 / (2 : ℝ) ^ (m - 1)
          ≤ 1 / (2 : ℝ) ^ (r - 1) := by
              linarith [(by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m - 1))]
        _ ≤ 6 * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))) := by
            rw [div_le_iff₀ h2r1, mul_div_assoc', mul_one]
            have hden_pos : 0 < ((r : ℝ) + 1) * ((r : ℝ) + 2) := by positivity
            have hmul : 6 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) *
                (((r : ℝ) + 1) * ((r : ℝ) + 2)) = 6 := div_mul_cancel₀ 6 hden_pos.ne'
            nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hden_pos.le]
        _ ≤ 6 * (η - 1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hgap (by norm_num)

private lemma jump_below_cylinder_le {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη0 : 0 ≤ η) (hlt : η < 1 / ((m : ℝ) + 1)) :
    minkowskiQuestion (1 / ((m : ℝ) + 1)) - minkowskiQuestion η ≤
      6 * (1 / ((m : ℝ) + 1) - η) := by
  rw [minkowskiQuestion_one_div_natCast_add_one hm]
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · rw [minkowskiQuestion_zero, sub_zero, sub_zero]
    have hnat : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_add_one_le_two_pow m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ h2m, mul_div_assoc', mul_one]
    have hmul : 6 / ((m : ℝ) + 1) * ((m : ℝ) + 1) = 6 :=
      div_mul_cancel₀ 6 (by positivity : (m : ℝ) + 1 ≠ 0)
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  · have hη_lt1 : η < 1 := hlt.trans_le ((div_le_one (by positivity)).mpr (by linarith))
    obtain ⟨_, hη_eq, hη_gt_r1, hη_le_r, _⟩ := gauss_first_digit_bounds hη_pos hη_lt1
    have hgm := gaussMap_mem_Ico η
    have hm1_le_r : m + 1 ≤ cfDigit η 1 := by
      have hlt_inv : (m : ℝ) + 1 < (cfDigit η 1 : ℝ) + 1 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp (hη_gt_r1.trans hlt)
      have hlt_nat : m + 1 < cfDigit η 1 + 1 := by exact_mod_cast hlt_inv
      omega
    have hnat : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 6 * (2 : ℝ) ^ m := by
      have h := nat_mul_add_one_le_three_mul_two_pow_pred (m := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      have h' : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 3 * (2 : ℝ) ^ m := by exact_mod_cast h
      nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    rcases eq_or_lt_of_le hm1_le_r with hreq | hr_gt
    · have hη_eq' : η = 1 / (((m + 1 : ℕ) : ℝ) + gaussMap η) := by rwa [hreq]
      have hqη : minkowskiQuestion η =
          (2 - minkowskiQuestion (gaussMap η)) / (2 : ℝ) ^ (m + 1) := by
        conv_lhs => rw [hη_eq']
        exact minkowskiQuestion_one_div_natCast_add (by omega) hgm.1 hgm.2.le
      have hnum : 1 / (2 : ℝ) ^ m - minkowskiQuestion η =
          minkowskiQuestion (gaussMap η) / (2 : ℝ) ^ (m + 1) := by
        rw [hqη, pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring
      have hden : 1 / ((m : ℝ) + 1) - η =
          gaussMap η / (((m : ℝ) + 1) * ((m : ℝ) + 1 + gaussMap η)) := by
        conv_lhs => rw [hη_eq']
        push_cast
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0),
          (by linarith [hgm.1] : (m : ℝ) + 1 + gaussMap η ≠ 0)]
        ring
      have hgm_pos : 0 < gaussMap η := by
        by_contra h0
        have hgm0 : gaussMap η = 0 := le_antisymm (not_lt.mp h0) hgm.1
        rw [hη_eq', hgm0, add_zero] at hlt
        push_cast at hlt
        exact lt_irrefl _ hlt
      have hqgm' : minkowskiQuestion (gaussMap η) ≤ 2 * gaussMap η :=
        (div_le_iff₀ hgm_pos).mp (minkowskiQuestion_div_le_two hgm_pos hgm.2.le)
      have hden_pos : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 1 + gaussMap η) := by
        have := hgm.1; positivity
      rw [hnum, hden, pow_succ]
      calc
        minkowskiQuestion (gaussMap η) / ((2 : ℝ) ^ m * 2)
          ≤ (2 * gaussMap η) / ((2 : ℝ) ^ m * 2) :=
            div_le_div_of_nonneg_right hqgm' (by positivity)
        _ = gaussMap η / (2 : ℝ) ^ m := by field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
        _ ≤ 6 * (gaussMap η / (((m : ℝ) + 1) * ((m : ℝ) + 1 + gaussMap η))) := by
            rw [div_le_iff₀ (by positivity), mul_div_assoc']
            have h1 : ((m : ℝ) + 1) * ((m : ℝ) + 1 + gaussMap η) ≤
                ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith [hgm.2]
            have hmul : 6 * gaussMap η / (((m : ℝ) + 1) * ((m : ℝ) + 1 + gaussMap η)) *
                (((m : ℝ) + 1) * ((m : ℝ) + 1 + gaussMap η)) = 6 * gaussMap η :=
              div_mul_cancel₀ _ hden_pos.ne'
            nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hgm.1) hden_pos.le]
    · have hη_le_m2 : η ≤ 1 / ((m : ℝ) + 2) :=
        hη_le_r.trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : m + 2 ≤ cfDigit η 1)))
      have hgap : 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 1 / ((m : ℝ) + 1) - η := by
        have hdiff : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) =
            1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]; ring
        linarith
      have hqη_nonneg : 0 ≤ minkowskiQuestion η := by
        rw [← minkowskiQuestion_zero]; exact monotone_minkowskiQuestion hη0
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc
        1 / (2 : ℝ) ^ m - minkowskiQuestion η
          ≤ 1 / (2 : ℝ) ^ m := by linarith
        _ ≤ 6 * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
            rw [div_le_iff₀ h2m, mul_div_assoc', mul_one]
            have hden_pos : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
            have hmul : 6 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
                (((m : ℝ) + 1) * ((m : ℝ) + 2)) = 6 := div_mul_cancel₀ 6 hden_pos.ne'
            nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hden_pos.le]
        _ ≤ 6 * (1 / ((m : ℝ) + 1) - η) := mul_le_mul_of_nonneg_left hgap (by norm_num)

/-- First-digit cylinder jump bound: for `1 ≤ m`, `θ ∈ (1 / (m + 1), 1 / m)`, and
`η ∈ [0, 1] \ [1 / (m + 1), 1 / m]`, `|?(η) - ?(θ)| / |η - θ| ≤ 6`. -/
theorem abs_minkowskiQuestion_sub_div_le_six {m : ℕ} (hm : 1 ≤ m) {θ η : ℝ}
    (hθ : θ ∈ Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)))
    (hη0 : η ∈ Icc (0 : ℝ) 1) (hη : η ∉ Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) :
    |minkowskiQuestion η - minkowskiQuestion θ| / |η - θ| ≤ 6 := by
  obtain ⟨hinner_r, hinner_l⟩ := inner_cylinder_endpoint_bounds hm hθ
  rw [mem_Icc, not_and_or, not_le, not_le] at hη
  rcases hη with hlt | hgt
  · have hjump := jump_below_cylinder_le hm hη0.1 hlt
    have hηθ : η < θ := hlt.trans hθ.1
    rw [abs_of_nonpos (sub_nonpos.mpr (monotone_minkowskiQuestion hηθ.le)),
      abs_of_neg (sub_neg.mpr hηθ), div_le_iff₀ (by linarith)]
    linarith
  · have hjump := jump_above_cylinder_le hm hη0.2 hgt
    have hθη : θ < η := hθ.2.trans hgt
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone_minkowskiQuestion hθη.le)),
      abs_of_pos (sub_pos.mpr hθη), div_le_iff₀ (by linarith)]
    linarith

private lemma minkowskiQuestion_cylinderParamEval {a : ℕ → ℕ} :
    ∀ (n : ℕ), (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) → ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      minkowskiQuestion (cylinderParamEval a n s) =
        minkowskiQuestion (cylinderParamEval a n 0) +
          (-1 : ℝ) ^ n * minkowskiQuestion s / (2 : ℝ) ^ (∑ i ∈ Finset.range n, a (i + 1))
  | 0, _, s, _ => by simp [minkowskiQuestion_zero]
  | n + 1, ha, s, hs => by
    have hs0 : 0 ≤ s := hs.1
    have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have ha1 : 1 ≤ a (n + 1) := ha (n + 1) (by omega) le_rfl
    have ha1_real : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha1
    have ha1_pos : (0 : ℝ) < a (n + 1) := by linarith
    let u : ℝ := gaussBranch (a (n + 1) : ℝ) s
    have hu_eq : u = 1 / ((a (n + 1) : ℝ) + s) := by
      dsimp only [u]; rw [gaussBranch_eq_inv, one_div]
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
      rw [hu_eq]
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    let u0 : ℝ := gaussBranch (a (n + 1) : ℝ) 0
    have hu0_eq : u0 = 1 / ((a (n + 1) : ℝ) + 0) := by
      dsimp only [u0]; rw [gaussBranch_eq_inv, one_div]
    have hu0_mem : u0 ∈ Icc (0 : ℝ) 1 := by
      rw [hu0_eq, add_zero]
      exact ⟨by positivity, (div_le_one ha1_pos).mpr ha1_real⟩
    have hstep_s : cylinderParamEval a (n + 1) s = cylinderParamEval a n u :=
      cylinderParamEval_succ a n (by linarith)
    have hstep_0 : cylinderParamEval a (n + 1) 0 = cylinderParamEval a n u0 :=
      cylinderParamEval_succ a n (by linarith)
    have ih_s := minkowskiQuestion_cylinderParamEval n han hu_mem
    have ih_0 := minkowskiQuestion_cylinderParamEval n han hu0_mem
    have hqu : minkowskiQuestion u = (2 - minkowskiQuestion s) / (2 : ℝ) ^ (a (n + 1)) := by
      rw [hu_eq]; exact minkowskiQuestion_one_div_natCast_add ha1 hs0 hs.2
    have hqu0 : minkowskiQuestion u0 = 2 / (2 : ℝ) ^ (a (n + 1)) := by
      rw [hu0_eq, minkowskiQuestion_one_div_natCast_add ha1 le_rfl zero_le_one,
        minkowskiQuestion_zero, sub_zero]
    rw [hstep_s, hstep_0, ih_s, ih_0, hqu, hqu0, Finset.sum_range_succ, pow_add (2 : ℝ), pow_succ']
    have h2S : (2 : ℝ) ^ (∑ i ∈ Finset.range n, a (i + 1)) ≠ 0 := by positivity
    have h2a : (2 : ℝ) ^ (a (n + 1)) ≠ 0 := by positivity
    field_simp [h2S, h2a]
    ring

/-- Cylinder localization difference-quotient bound: if `x ∈ (0, 1)` is irrational and
`y ≠ x` lies in `closedCylinder (cfDigit x) t` but not in `closedCylinder (cfDigit x) (t + 1)`,
then `|?(y) - ?(x)| / |y - x| ≤ 24 * q_t(x)^2 / 2^(a_1(x) + ⋯ + a_t(x))`. -/
theorem abs_minkowskiQuestion_sub_div_le_of_mem_closedCylinder {x y : ℝ}
    (hx01 : x ∈ Ioo (0 : ℝ) 1) (hx : Irrational x) (hyx : y ≠ x)
    {t : ℕ} (ht : y ∈ closedCylinder (cfDigit x) t)
    (ht1 : y ∉ closedCylinder (cfDigit x) (t + 1)) :
    |minkowskiQuestion y - minkowskiQuestion x| / |y - x| ≤
      24 * (cfDenSeq (cfDigit x) t : ℝ) ^ 2 /
        (2 : ℝ) ^ (∑ i ∈ Finset.range t, cfDigit x (i + 1)) := by
  let a := cfDigit x
  have hxIco : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx01
  have ha : ∀ k, 1 ≤ k → 1 ≤ a k := (irrational_iff_forall_one_le_cfDigit hxIco).mp hx
  have hat : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ a j := fun j hj _ ↦ ha j hj
  have hx_inf : x = infEvalInt 0 a := eq_infEvalInt_of_one_le_cfDigit hxIco ha
  let θ : ℝ := gaussMap^[t] x
  have hθ_inf : θ = infEvalInt 0 (fun i ↦ a (t + i)) := by
    dsimp only [θ]; rw [hx_inf]; exact iterate_gaussMap_infEvalInt_zero ha t
  have ha_shift : ∀ i, 1 ≤ i → 1 ≤ a (t + i) := fun i hi ↦ ha (t + i) (by omega)
  have hm : 1 ≤ a (t + 1) := ha (t + 1) (by omega)
  have hθ_mem : θ ∈ Ioo (1 / ((a (t + 1) : ℝ) + 1)) (1 / (a (t + 1) : ℝ)) := by
    rw [hθ_inf, one_div, one_div]
    exact ⟨by simpa using inv_add_one_lt_infEvalInt_zero ha_shift,
      by simpa using infEvalInt_zero_lt_inv ha_shift⟩
  have hθ01 : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨(lt_trans (by positivity) hθ_mem.1).le,
      hθ_mem.2.le.trans ((div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hm))⟩
  have hx_mob : x = cylinderParamEval a t θ := by
    rw [cylinderParamEval_eq_foldr hat hθ01.1]
    exact eq_foldr_gaussBranch_cfDigit hxIco t
  rw [closedCylinder_eq_image hat] at ht
  obtain ⟨η, hη01, hy_mob⟩ := ht
  have hη_not : η ∉ Icc (1 / ((a (t + 1) : ℝ) + 1)) (1 / (a (t + 1) : ℝ)) := by
    intro hmem
    have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hmem.1
    have hm_pos : (0 : ℝ) < a (t + 1) := Nat.cast_pos.mpr hm
    let u : ℝ := η⁻¹ - (a (t + 1) : ℝ)
    have hmem2 : η ≤ (a (t + 1) : ℝ)⁻¹ := by rw [← one_div]; exact hmem.2
    have hmem1 : ((a (t + 1) : ℝ) + 1)⁻¹ ≤ η := by rw [← one_div]; exact hmem.1
    have hu0 : 0 ≤ u := sub_nonneg.mpr ((le_inv_comm₀ hη_pos hm_pos).mp hmem2)
    have hu1 : u ≤ 1 := by
      have hinv := (inv_le_comm₀ (by positivity) hη_pos).mp hmem1
      dsimp only [u]; linarith
    have hη_gb : η = gaussBranch (a (t + 1) : ℝ) u := by
      dsimp only [u]; rw [gaussBranch_eq_inv, add_sub_cancel, inv_inv]
    have hy_in : y ∈ closedCylinder a (t + 1) := by
      rw [closedCylinder_eq_image fun j hj _ ↦ ha j hj]
      refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
      rw [cylinderParamEval_succ a t (by linarith), ← hη_gb, hy_mob]
    exact ht1 hy_in
  have h2S : (0 : ℝ) < (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) := by positivity
  have hq_diff : |minkowskiQuestion y - minkowskiQuestion x| =
      |minkowskiQuestion η - minkowskiQuestion θ| /
        (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) := by
    rw [← hy_mob, hx_mob, minkowskiQuestion_cylinderParamEval t hat hη01,
      minkowskiQuestion_cylinderParamEval t hat hθ01]
    have hsub : minkowskiQuestion (cylinderParamEval a t 0) +
        (-1 : ℝ) ^ t * minkowskiQuestion η / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) -
        (minkowskiQuestion (cylinderParamEval a t 0) +
          (-1 : ℝ) ^ t * minkowskiQuestion θ / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))) =
        (-1 : ℝ) ^ t * (minkowskiQuestion η - minkowskiQuestion θ) /
          (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) := by ring
    rw [hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos h2S]
  have hx_diff : y - x = (-1 : ℝ) ^ t * (η - θ) /
      (((cfDenSeq a t : ℝ) + η * (cfDenPrev a t : ℝ)) *
        ((cfDenSeq a t : ℝ) + θ * (cfDenPrev a t : ℝ))) := by
    rw [← hy_mob, hx_mob]; exact cylinderParamEval_sub hat hθ01.1 hη01.1
  have hq_pos : (0 : ℝ) < cfDenSeq a t := Nat.cast_pos.mpr (cfDenSeq_pos hat)
  have hqp_le : (cfDenPrev a t : ℝ) ≤ cfDenSeq a t := by exact_mod_cast cfDenPrev_le_cfDenSeq hat
  have _hqp_nonneg : (0 : ℝ) ≤ cfDenPrev a t := Nat.cast_nonneg _
  have hp1 : 0 < (cfDenSeq a t : ℝ) + η * (cfDenPrev a t : ℝ) := by nlinarith [hη01.1]
  have hp2 : 0 < (cfDenSeq a t : ℝ) + θ * (cfDenPrev a t : ℝ) := by nlinarith [hθ01.1]
  have hD1 : (cfDenSeq a t : ℝ) + η * (cfDenPrev a t : ℝ) ≤ 2 * (cfDenSeq a t : ℝ) := by
    nlinarith [hη01.2]
  have hD2 : (cfDenSeq a t : ℝ) + θ * (cfDenPrev a t : ℝ) ≤ 2 * (cfDenSeq a t : ℝ) := by
    nlinarith [hθ01.2]
  have hD_prod : ((cfDenSeq a t : ℝ) + η * (cfDenPrev a t : ℝ)) *
      ((cfDenSeq a t : ℝ) + θ * (cfDenPrev a t : ℝ)) ≤ 4 * (cfDenSeq a t : ℝ) ^ 2 := by nlinarith
  have hD_pos : 0 < ((cfDenSeq a t : ℝ) + η * (cfDenPrev a t : ℝ)) *
      ((cfDenSeq a t : ℝ) + θ * (cfDenPrev a t : ℝ)) := mul_pos hp1 hp2
  have hxy_ge : |η - θ| / (4 * (cfDenSeq a t : ℝ) ^ 2) ≤ |y - x| := by
    rw [hx_diff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hD_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hD_pos hD_prod
  have hjump := abs_minkowskiQuestion_sub_div_le_six hm hθ_mem hη01 hη_not
  have hηθ_ne : η ≠ θ := fun h ↦ hyx (hy_mob.symm.trans (h ▸ hx_mob.symm))
  have hηθ_pos : 0 < |η - θ| := abs_pos.mpr (sub_ne_zero.mpr hηθ_ne)
  calc
    |minkowskiQuestion y - minkowskiQuestion x| / |y - x|
      ≤ (|minkowskiQuestion η - minkowskiQuestion θ| /
          (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))) /
          (|η - θ| / (4 * (cfDenSeq a t : ℝ) ^ 2)) := by
          rw [hq_diff]
          exact div_le_div_of_nonneg_left (div_nonneg (abs_nonneg _) h2S.le)
            (div_pos hηθ_pos (by positivity)) hxy_ge
    _ = (4 * (cfDenSeq a t : ℝ) ^ 2 / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))) *
          (|minkowskiQuestion η - minkowskiQuestion θ| / |η - θ|) := by
          field_simp [h2S.ne', hηθ_pos.ne', hq_pos.ne']
    _ ≤ (4 * (cfDenSeq a t : ℝ) ^ 2 / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))) * 6 :=
          mul_le_mul_of_nonneg_left hjump (by positivity)
    _ = 24 * (cfDenSeq a t : ℝ) ^ 2 / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) := by ring

private lemma hasDerivAt_minkowskiQuestion_zero_of_mem_Ioo {x : ℝ} (hx01 : x ∈ Ioo (0 : ℝ) 1)
    (hx : Irrational x)
    (hlim : Tendsto (fun t ↦ (cfDenSeq (cfDigit x) t : ℝ) ^ 2 /
      (2 : ℝ) ^ (∑ i ∈ Finset.range t, cfDigit x (i + 1))) atTop (𝓝 0)) :
    HasDerivAt minkowskiQuestion 0 x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let a := cfDigit x
  have hxIco : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx01
  have ha : ∀ k, 1 ≤ k → 1 ≤ a k := (irrational_iff_forall_one_le_cfDigit hxIco).mp hx
  have hx_inf : x = infEvalInt 0 a := eq_infEvalInt_of_one_le_cfDigit hxIco ha
  have hlim24 : Tendsto (fun t ↦ 24 * (cfDenSeq a t : ℝ) ^ 2 /
      (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))) atTop (𝓝 0) := by
    have h := hlim.const_mul (24 : ℝ); simp only [mul_zero] at h
    convert h using 1; ext t; ring
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim24 ε hε
  have hx_open : x ∈ openCylinder a T := by
    rw [hx_inf]; exact infEvalInt_zero_mem_openCylinder ha T
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_openCylinder a T).mem_nhds hx_open)
  refine ⟨δ, hδ, fun {z} hz_ne hz_dist ↦ ?_⟩
  let y : ℝ := x + z
  have hyx : y ≠ x := by dsimp only [y]; simpa using hz_ne
  have hy_open : y ∈ openCylinder a T := hball (by simpa [y, dist_eq_norm] using hz_dist)
  have hy01 : y ∈ Ioo (0 : ℝ) 1 :=
    openCylinder_subset_Ioo_zero_one (fun j hj _ ↦ ha j hj) hy_open
  have hy_clT : y ∈ closedCylinder a T := openCylinder_subset_closedCylinder a T hy_open
  have hex : ∃ n : ℕ, y ∉ closedCylinder a n := by
    by_contra hall; push Not at hall
    have hmem : y ∈ ⋂ n : ℕ, closedCylinder a n := mem_iInter.mpr hall
    rw [iInter_closedCylinder_eq_singleton ha, mem_singleton_iff, ← hx_inf] at hmem
    exact hyx hmem
  classical
  let N : ℕ := Nat.find hex
  have hN_spec : y ∉ closedCylinder a N := Nat.find_spec hex
  have hN_pos : 1 ≤ N := by
    by_contra h0; have hN0 : N = 0 := by omega
    rw [hN0, closedCylinder_zero] at hN_spec
    exact hN_spec (Ioo_subset_Icc_self hy01)
  let t : ℕ := N - 1
  have ht_mem : y ∈ closedCylinder a t := by
    by_contra hnot; exact Nat.find_min hex (show t < N by omega) hnot
  have ht1_not : y ∉ closedCylinder a (t + 1) := by
    rwa [show t + 1 = N by omega]
  have hTt : T ≤ t := by
    by_contra hlt
    exact ht1_not
      (closedCylinder_mono_subset (show t + 1 ≤ T by omega) (fun j hj _ ↦ ha j hj) hy_clT)
  have hbound :=
    abs_minkowskiQuestion_sub_div_le_of_mem_closedCylinder hx01 hx hyx ht_mem ht1_not
  have hT_bound := hT t hTt
  rw [_root_.Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT_bound
  have hxy : x + z = y := rfl
  have hyz : y - x = z := add_sub_cancel_left x z
  rw [_root_.Real.dist_eq, sub_zero, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div, hxy, ← hyz]
  exact hbound.trans_lt hT_bound

/-- **General cylinder-ratio criterion for zero derivative**: if `x` is irrational and
`q_t({x})^2 / 2^(a_1({x}) + ⋯ + a_t({x})) → 0` as `t → ∞`, then `?(x)` is differentiable at `x`
with `?'(x) = 0`. -/
theorem hasDerivAt_minkowskiQuestion_zero_of_tendsto {x : ℝ} (hx : Irrational x)
    (hlim : Tendsto (fun t ↦ (cfDenSeq (cfDigit (Int.fract x)) t : ℝ) ^ 2 /
      (2 : ℝ) ^ (∑ i ∈ Finset.range t, cfDigit (Int.fract x) (i + 1))) atTop (𝓝 0)) :
    HasDerivAt minkowskiQuestion 0 x := by
  let u : ℝ := Int.fract x
  let m : ℤ := ⌊x⌋
  have hu_irr : Irrational u := hx.sub_intCast m
  have hu_pos : 0 < u :=
    lt_of_le_of_ne (Int.fract_nonneg x) fun h0 ↦ hu_irr ⟨0, by exact_mod_cast h0⟩
  have hdu := hasDerivAt_minkowskiQuestion_zero_of_mem_Ioo ⟨hu_pos, Int.fract_lt_one x⟩ hu_irr hlim
  have hsub : HasDerivAt (fun y : ℝ ↦ y - (m : ℝ)) 1 x := (hasDerivAt_id x).sub_const (m : ℝ)
  have hcomp : HasDerivAt (fun y : ℝ ↦ minkowskiQuestion (y - (m : ℝ)) + (m : ℝ)) 0 x := by
    simpa using (hdu.comp x hsub).add_const (m : ℝ)
  have heq : (fun y : ℝ ↦ minkowskiQuestion (y - (m : ℝ)) + (m : ℝ)) = minkowskiQuestion := by
    ext y; simpa [sub_add_cancel] using (minkowskiQuestion_add_intCast (y - (m : ℝ)) m).symm
  rwa [heq] at hcomp

/-! ### Dushistova–Moshchevitin Concave Potential and Derivative Theorem -/

/-- Logarithmic growth potential `f(x) = log λ_x - (x / 2) log 2` of Dushistova and
Moshchevitin. -/
@[expose] noncomputable def dmLogGrowth (x : ℝ) : ℝ :=
  _root_.Real.log (perronEigenvalue x) - x / 2 * _root_.Real.log 2

/-- Definitional expansion of `PaperLib.Real.dmLogGrowth`. -/
theorem dmLogGrowth_def (x : ℝ) :
    dmLogGrowth x = _root_.Real.log (perronEigenvalue x) - x / 2 * _root_.Real.log 2 := rfl

/-- Evaluation `PaperLib.Real.dmLogGrowth 0 = 0`. -/
@[simp]
theorem dmLogGrowth_zero : dmLogGrowth 0 = 0 := by
  simp [dmLogGrowth_def]

/-- Discrete logarithmic growth weight `L_j = dmLogGrowth j` at integer partial quotient `j`. -/
@[expose] noncomputable def dmL (j : ℕ) : ℝ :=
  dmLogGrowth j

/-- Definitional expansion of `PaperLib.Real.dmL`. -/
theorem dmL_def (j : ℕ) : dmL j = dmLogGrowth j := rfl

/-- Evaluation `PaperLib.Real.dmL 0 = 0`. -/
@[simp]
theorem dmL_zero : dmL 0 = 0 := by
  simp [dmL_def]

/-- Dushistova–Moshchevitin critical average partial-quotient threshold
`κ_2 = (4 L_5 - 5 L_4) / (L_5 - L_4)`. -/
@[expose] noncomputable def dushistovaMoshchevitinKappa : ℝ :=
  (4 * dmL 5 - 5 * dmL 4) / (dmL 5 - dmL 4)

/-- Definitional expansion of `PaperLib.Real.dushistovaMoshchevitinKappa`. -/
theorem dushistovaMoshchevitinKappa_def :
    dushistovaMoshchevitinKappa = (4 * dmL 5 - 5 * dmL 4) / (dmL 5 - dmL 4) := rfl

/-- Derivative of `PaperLib.Real.dmLogGrowth`: `f'(x) = (√(x ^ 2 + 4))⁻¹ - Real.log 2 / 2`. -/
theorem hasDerivAt_dmLogGrowth (x : ℝ) :
    HasDerivAt dmLogGrowth ((_root_.Real.sqrt (x ^ 2 + 4))⁻¹ - _root_.Real.log 2 / 2) x := by
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 4) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (4 : ℝ))
  have hsqrt_pos : 0 < _root_.Real.sqrt (x ^ 2 + 4) := _root_.Real.sqrt_pos.mpr (by positivity)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ _root_.Real.sqrt (t ^ 2 + 4))
      ((2 * x) / (2 * _root_.Real.sqrt (x ^ 2 + 4))) x :=
    hquad.sqrt (by positivity)
  have hlam : HasDerivAt perronEigenvalue
      ((1 + (2 * x) / (2 * _root_.Real.sqrt (x ^ 2 + 4))) / 2) x := by
    have hfun : (fun t : ℝ ↦ (t + _root_.Real.sqrt (t ^ 2 + 4)) / 2) = perronEigenvalue :=
      funext fun t ↦ (perronEigenvalue_def t).symm
    rw [← hfun]
    exact ((hasDerivAt_id x).add hsqrt).div_const (2 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ ↦ _root_.Real.log (perronEigenvalue t))
      (((1 + (2 * x) / (2 * _root_.Real.sqrt (x ^ 2 + 4))) / 2) / perronEigenvalue x) x :=
    hlam.log (perronEigenvalue_pos x).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ t / 2 * _root_.Real.log 2) (_root_.Real.log 2 / 2) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      ((hasDerivAt_id x).div_const (2 : ℝ)).mul_const (_root_.Real.log 2)
  refine (hlog.sub hlin).congr_deriv ?_
  rw [perronEigenvalue_def]
  have hne : x + _root_.Real.sqrt (x ^ 2 + 4) ≠ 0 := by
    have hpos := perronEigenvalue_pos x; rw [perronEigenvalue_def] at hpos; linarith
  field_simp [hsqrt_pos.ne', hne]; ring

/-- Strict concavity of `PaperLib.Real.dmLogGrowth` on `[0, ∞)`. -/
theorem strictConcaveOn_dmLogGrowth : StrictConcaveOn ℝ (Ici (0 : ℝ)) dmLogGrowth := by
  have hcont : ContinuousOn dmLogGrowth (Ici (0 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_dmLogGrowth x).continuousAt).continuousOn
  have hanti : StrictAntiOn (deriv dmLogGrowth) (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx y _hy hxy
    rw [(hasDerivAt_dmLogGrowth x).deriv, (hasDerivAt_dmLogGrowth y).deriv]
    have hx_mem : 0 < x := hx
    have hlt_sqrt : _root_.Real.sqrt (x ^ 2 + 4) < _root_.Real.sqrt (y ^ 2 + 4) :=
      _root_.Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hinv := inv_strictAnti₀ (_root_.Real.sqrt_pos.mpr (by positivity)) hlt_sqrt
    linarith
  exact hanti.strictConcaveOn_of_deriv (convex_Ici (0 : ℝ)) hcont

private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) - t ^ (n + 1) / (1 - t) ≤
        _root_.Real.log (1 - t) ∧
      _root_.Real.log (1 - t) ≤ -(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) := by
  have habs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have h1 := _root_.Real.abs_log_sub_add_sum_range_le habs n
  rw [abs_of_pos ht0] at h1
  refine ⟨by linarith [(abs_le.mp h1).1], ?_⟩
  have hmon : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, t ^ (i + 1) / (i + 1)) + _root_.Real.log (1 - t) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact _root_.Real.log_nonpos (by linarith) (by linarith)
    | succ k _ =>
      by_contra hpos; push Not at hpos
      let c : ℝ := (∑ i ∈ Finset.range (k + 1), t ^ (i + 1) / (i + 1)) + _root_.Real.log (1 - t)
      have hc : 0 < c := hpos
      have ht_tend : Tendsto (fun m : ℕ ↦ |t| ^ (m + 1) / (1 - |t|)) atTop (𝓝 0) := by
        have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t) habs).const_mul
          (|t| / (1 - |t|))
        simp only [mul_zero] at hp
        convert hp using 1; ext m; rw [pow_succ']; ring
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht_tend (c / 2) (by linarith)
      let N := max M (k + 1)
      have hM1 := hM N (le_max_left _ _)
      rw [_root_.Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM1
      have hM2 := (abs_le.mp (_root_.Real.abs_log_sub_add_sum_range_le habs N)).2
      have hsub : ∑ i ∈ Finset.range (k + 1), t ^ (i + 1) / (i + 1) ≤
          ∑ i ∈ Finset.range N, t ^ (i + 1) / (i + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right M (k + 1)))
          fun i _ _ ↦ by positivity
      dsimp only [c] at hc hM1; linarith
  linarith [hmon n]

/-- Rigorous numerical enclosure `0.057339 < dmL 4 < 0.057345`. -/
theorem dmL_four_bounds : 0.057339 < dmL 4 ∧ dmL 4 < 0.057345 := by
  have hs5_lo : (2.2360679 : ℝ) < _root_.Real.sqrt 5 := by
    rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360679)]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : _root_.Real.sqrt 5 < 2.2360680 := by
    rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360680)]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h20 : _root_.Real.sqrt 20 = 2 * _root_.Real.sqrt 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, _root_.Real.sqrt_mul (by norm_num),
      _root_.Real.sqrt_sq (by norm_num)]
  have hL4_eq : dmL 4 = _root_.Real.log ((2 + _root_.Real.sqrt 5) / 4) := by
    rw [dmL_def, dmLogGrowth_def, perronEigenvalue_def]
    norm_num [h20]
    have hlog4 : _root_.Real.log 4 = 2 * _root_.Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, _root_.Real.log_pow]; norm_num
    have hdiv4 : _root_.Real.log ((2 + _root_.Real.sqrt 5) / 4) =
        _root_.Real.log (2 + _root_.Real.sqrt 5) - _root_.Real.log 4 :=
      _root_.Real.log_div (by linarith) (by norm_num)
    have hdiv2 : _root_.Real.log ((4 + 2 * _root_.Real.sqrt 5) / 2) =
        _root_.Real.log (4 + 2 * _root_.Real.sqrt 5) - _root_.Real.log 2 :=
      _root_.Real.log_div (by linarith) (by norm_num)
    have h2eq : 4 + 2 * _root_.Real.sqrt 5 = 2 * (2 + _root_.Real.sqrt 5) := by ring
    have hmul2 : _root_.Real.log (2 * (2 + _root_.Real.sqrt 5)) =
        _root_.Real.log 2 + _root_.Real.log (2 + _root_.Real.sqrt 5) :=
      _root_.Real.log_mul (by norm_num) (by linarith)
    rw [hdiv2, h2eq, hmul2, hdiv4, hlog4]; ring
  let u : ℝ := (_root_.Real.sqrt 5 - 2) / 4
  have hu_lo : 0.05901697 < u := by dsimp only [u]; linarith
  have hu_hi : u < 0.05901701 := by dsimp only [u]; linarith
  have habs : |-u| < 1 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have htay := _root_.Real.abs_log_sub_add_sum_range_le habs 4
  simp only [abs_neg, abs_of_pos (show 0 < u by linarith), Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty] at htay
  norm_num at htay
  have h1pu : 1 + u = (2 + _root_.Real.sqrt 5) / 4 := by dsimp only [u]; ring
  rw [h1pu, ← hL4_eq] at htay
  have herr : u ^ 5 / (1 - u) < 0.000001 := by
    have hu5 : u ^ 5 < (0.06 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hu2_lo : (0.05901697 : ℝ) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_lo (by norm_num) (by decide)
  have hu2_hi : u ^ 2 < (0.05901701 : ℝ) ^ 2 := pow_lt_pow_left₀ hu_hi (by linarith) (by decide)
  have hu3_lo : (0.05901697 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu_lo (by norm_num) (by decide)
  have hu3_hi : u ^ 3 < (0.05901701 : ℝ) ^ 3 := pow_lt_pow_left₀ hu_hi (by linarith) (by decide)
  have hu4_lo : (0.05901697 : ℝ) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hu_lo (by norm_num) (by decide)
  have hu4_hi : u ^ 4 < (0.05901701 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_hi (by linarith) (by decide)
  have hpoly_simp : -u + u ^ 2 / 2 + (-u) ^ 3 / 3 + (-u) ^ 4 / 4 =
      -(u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) := by ring
  rw [hpoly_simp] at htay
  obtain ⟨hlo, hhi⟩ := abs_le.mp htay
  exact ⟨by linarith, by linarith⟩

/-- Rigorous numerical enclosure `-0.085638 < dmL 5 < -0.085635`. -/
theorem dmL_five_bounds : -0.085638 < dmL 5 ∧ dmL 5 < -0.085635 := by
  have hs29_lo : (5.3851648 : ℝ) < _root_.Real.sqrt 29 := by
    rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.3851648)]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs29_hi : _root_.Real.sqrt 29 < 5.3851649 := by
    rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.3851649)]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq29 : _root_.Real.sqrt 29 ^ 2 = 29 := _root_.Real.sq_sqrt (by norm_num)
  have hL5_eq : 2 * dmL 5 = _root_.Real.log ((27 + 5 * _root_.Real.sqrt 29) / 64) := by
    rw [dmL_def, dmLogGrowth_def, perronEigenvalue_def]
    norm_num
    have _hlam_pos : 0 < (5 + _root_.Real.sqrt 29) / 2 := by linarith
    have hsq_eq : ((5 + _root_.Real.sqrt 29) / 2) ^ 2 = (27 + 5 * _root_.Real.sqrt 29) / 2 := by
      linear_combination hsq29 / 4
    have hlog_pow : 2 * _root_.Real.log ((5 + _root_.Real.sqrt 29) / 2) =
        _root_.Real.log ((27 + 5 * _root_.Real.sqrt 29) / 2) := by
      rw [← hsq_eq, _root_.Real.log_pow]; norm_num
    have hlog32 : _root_.Real.log 32 = 5 * _root_.Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, _root_.Real.log_pow]; norm_num
    have hdiv64 : _root_.Real.log ((27 + 5 * _root_.Real.sqrt 29) / 64) =
        _root_.Real.log ((27 + 5 * _root_.Real.sqrt 29) / 2) - _root_.Real.log 32 := by
      rw [show (27 + 5 * _root_.Real.sqrt 29) / 64 =
        ((27 + 5 * _root_.Real.sqrt 29) / 2) / 32 by ring]
      exact _root_.Real.log_div (by linarith) (by norm_num)
    have _hdiv2 : _root_.Real.log ((5 + _root_.Real.sqrt 29) / 2) =
        _root_.Real.log (5 + _root_.Real.sqrt 29) - _root_.Real.log 2 :=
      _root_.Real.log_div (by linarith) (by norm_num)
    linarith
  let v : ℝ := (37 - 5 * _root_.Real.sqrt 29) / 64
  have hv_lo : 0.15740899 < v := by dsimp only [v]; linarith
  have hv_hi : v < 0.15740901 := by dsimp only [v]; linarith
  have h1mv : 1 - v = (27 + 5 * _root_.Real.sqrt 29) / 64 := by dsimp only [v]; ring
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_sub_bounds (by linarith : 0 < v) (by linarith) 7
  rw [h1mv, ← hL5_eq] at hlog_hi
  conv_rhs at hlog_lo => rw [h1mv, ← hL5_eq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlog_lo hlog_hi
  norm_num at hlog_lo hlog_hi
  have herr : v ^ 8 / (1 - v) < 0.0000006 := by
    have hv8 : v ^ 8 < (0.16 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    norm_num at hv8
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hv2_lo : (0.15740899 : ℝ) ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv_lo (by norm_num) (by decide)
  have hv2_hi : v ^ 2 < (0.15740901 : ℝ) ^ 2 := pow_lt_pow_left₀ hv_hi (by linarith) (by decide)
  have hv3_lo : (0.15740899 : ℝ) ^ 3 < v ^ 3 := pow_lt_pow_left₀ hv_lo (by norm_num) (by decide)
  have hv3_hi : v ^ 3 < (0.15740901 : ℝ) ^ 3 := pow_lt_pow_left₀ hv_hi (by linarith) (by decide)
  have hv4_lo : (0.15740899 : ℝ) ^ 4 < v ^ 4 := pow_lt_pow_left₀ hv_lo (by norm_num) (by decide)
  have hv4_hi : v ^ 4 < (0.15740901 : ℝ) ^ 4 := pow_lt_pow_left₀ hv_hi (by linarith) (by decide)
  have hv5_lo : (0.15740899 : ℝ) ^ 5 < v ^ 5 := pow_lt_pow_left₀ hv_lo (by norm_num) (by decide)
  have hv5_hi : v ^ 5 < (0.15740901 : ℝ) ^ 5 := pow_lt_pow_left₀ hv_hi (by linarith) (by decide)
  have hv6_lo : (0.15740899 : ℝ) ^ 6 < v ^ 6 := pow_lt_pow_left₀ hv_lo (by norm_num) (by decide)
  have hv6_hi : v ^ 6 < (0.15740901 : ℝ) ^ 6 := pow_lt_pow_left₀ hv_hi (by linarith) (by decide)
  have hv7_lo : (0.15740899 : ℝ) ^ 7 < v ^ 7 := pow_lt_pow_left₀ hv_lo (by norm_num) (by decide)
  have hv7_hi : v ^ 7 < (0.15740901 : ℝ) ^ 7 := pow_lt_pow_left₀ hv_hi (by linarith) (by decide)
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosure `4.401 < dushistovaMoshchevitinKappa < 4.402`. -/
theorem dushistovaMoshchevitinKappa_bounds :
    4.401 < dushistovaMoshchevitinKappa ∧ dushistovaMoshchevitinKappa < 4.402 := by
  obtain ⟨h4_lo, h4_hi⟩ := dmL_four_bounds
  obtain ⟨h5_lo, h5_hi⟩ := dmL_five_bounds
  have hden : dmL 5 - dmL 4 < 0 := by linarith
  rw [dushistovaMoshchevitinKappa_def, lt_div_iff_of_neg hden, div_lt_iff_of_neg hden]
  exact ⟨by linarith, by linarith⟩

/-- Secant upper bound `dmL j ≤ (dmL 5 - dmL 4) * (j - κ_2)` for every integer `j ≥ 1`. -/
theorem dmL_le_secant {j : ℕ} (hj : 1 ≤ j) :
    dmL j ≤ (dmL 5 - dmL 4) * ((j : ℝ) - dushistovaMoshchevitinKappa) := by
  obtain ⟨_, _h4_hi⟩ := dmL_four_bounds
  obtain ⟨h5_lo, _⟩ := dmL_five_bounds
  have h54_ne : dmL 5 - dmL 4 ≠ 0 := by linarith
  have hsec_eq : ∀ u : ℝ,
      (dmL 5 - dmL 4) * (u - dushistovaMoshchevitinKappa) =
        dmL 4 + (dmL 5 - dmL 4) * (u - 4) := by
    intro u; rw [dushistovaMoshchevitinKappa_def]; field_simp [h54_ne]; ring
  rw [hsec_eq, dmL_def]
  have hconc := strictConcaveOn_dmLogGrowth.concaveOn.2
  have hu_mem : (j : ℝ) ∈ Ici (0 : ℝ) := Nat.cast_nonneg j
  have h4_mem : (4 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  have h5_mem : (5 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  rcases lt_trichotomy j 4 with hlt4 | rfl | hgt4
  · let u : ℝ := (j : ℝ)
    have hu4 : u < 4 := by dsimp only [u]; exact_mod_cast hlt4
    have h5mu : 0 < 5 - u := by linarith
    have hc := hconc hu_mem h5_mem (a := 1 / (5 - u)) (b := (4 - u) / (5 - u))
      (by positivity) (by positivity) (by field_simp [h5mu.ne']; ring)
    have hcomb : (1 / (5 - u)) • u + ((4 - u) / (5 - u)) • (5 : ℝ) = 4 := by
      rw [smul_eq_mul, smul_eq_mul]; field_simp [h5mu.ne']; ring
    change (1 / (5 - u)) • dmLogGrowth u + ((4 - u) / (5 - u)) • dmLogGrowth 5 ≤
      dmLogGrowth ((1 / (5 - u)) • u + ((4 - u) / (5 - u)) • (5 : ℝ)) at hc
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    change 1 / (5 - u) * dmLogGrowth u + (4 - u) / (5 - u) * dmL 5 ≤ dmL 4 at hc
    have hmul := mul_le_mul_of_nonneg_left hc h5mu.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel h5mu.ne', one_mul,
      ← mul_assoc, mul_div_cancel₀ _ h5mu.ne'] at hmul
    dsimp only [u] at hmul; linarith
  · simp [dmL_def]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt4) with rfl | hgt5
    · norm_num [dmL_def]
    · let u : ℝ := (j : ℝ)
      have hu5 : 5 < u := by dsimp only [u]; exact_mod_cast hgt5
      have hum4 : 0 < u - 4 := by linarith
      have hc := hconc h4_mem hu_mem (a := (u - 5) / (u - 4)) (b := 1 / (u - 4))
        (by positivity) (by positivity) (by field_simp [hum4.ne']; ring)
      have hcomb : ((u - 5) / (u - 4)) • (4 : ℝ) + (1 / (u - 4)) • u = 5 := by
        rw [smul_eq_mul, smul_eq_mul]; field_simp [hum4.ne']; ring
      change ((u - 5) / (u - 4)) • dmLogGrowth 4 + (1 / (u - 4)) • dmLogGrowth u ≤
        dmLogGrowth (((u - 5) / (u - 4)) • (4 : ℝ) + (1 / (u - 4)) • u) at hc
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
      change (u - 5) / (u - 4) * dmL 4 + 1 / (u - 4) * dmLogGrowth u ≤ dmL 5 at hc
      have hmul := mul_le_mul_of_nonneg_left hc hum4.le
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hum4.ne',
        ← mul_assoc, mul_one_div_cancel hum4.ne', one_mul] at hmul
      dsimp only [u] at hmul; linarith

/-- **Dushistova–Moshchevitin Theorem 2**: if `x` is irrational and the lower asymptotic average of
the partial quotients of `Int.fract x` strictly exceeds `dushistovaMoshchevitinKappa`, then
`?(x)` is differentiable at `x` with `?'(x) = 0`. -/
theorem hasDerivAt_minkowskiQuestion_zero_of_kappa_lt_liminf {x : ℝ} (hx : Irrational x)
    (hlim : (dushistovaMoshchevitinKappa : EReal) < Filter.liminf
      (fun t ↦ (((∑ i ∈ Finset.range t,
        cfDigit (Int.fract x) (i + 1) : ℕ) : ℝ) / t : EReal))
      Filter.atTop) :
    HasDerivAt minkowskiQuestion 0 x := by
  let u : ℝ := Int.fract x
  let a := cfDigit u
  have hu_irr : Irrational u := hx.sub_intCast ⌊x⌋
  have hu_pos : 0 < u :=
    lt_of_le_of_ne (Int.fract_nonneg x) fun h0 ↦ hu_irr ⟨0, by exact_mod_cast h0⟩
  have ha : ∀ k, 1 ≤ k → 1 ≤ a k :=
    (irrational_iff_forall_one_le_cfDigit ⟨hu_pos.le, Int.fract_lt_one x⟩).mp hu_irr
  let s : ℕ → ℝ := fun t ↦ ((∑ i ∈ Finset.range t, a (i + 1) : ℕ) : ℝ) / t
  obtain ⟨m, hm_lo, hm_hi⟩ := EReal.exists_between_coe_real hlim
  have hm_lo' : dushistovaMoshchevitinKappa < m := EReal.coe_lt_coe_iff.mp hm_lo
  let ε : ℝ := m - dushistovaMoshchevitinKappa
  have _hε : 0 < ε := sub_pos.mpr hm_lo'
  have hev_m_e : ∀ᶠ t in atTop, (m : EReal) < (s t : EReal) :=
    Filter.eventually_lt_of_lt_liminf hm_hi
  have hev_m : ∀ᶠ t in atTop, m < s t := hev_m_e.mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  obtain ⟨_, _h4_hi⟩ := dmL_four_bounds
  obtain ⟨h5_lo, _⟩ := dmL_five_bounds
  have hslope_neg : dmL 5 - dmL 4 < 0 := by linarith
  let c : ℝ := 2 * (dmL 4 - dmL 5) * ε
  have hc : 0 < c := by dsimp only [c]; nlinarith
  have hpow_lim : Tendsto (fun t : ℕ ↦ (_root_.Real.exp (-c)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (_root_.Real.exp_nonneg _)
      (_root_.Real.exp_lt_one_iff.mpr (by linarith))
  refine hasDerivAt_minkowskiQuestion_zero_of_tendsto hx ?_
  have hnonneg : ∀ t : ℕ,
      (0 : ℝ) ≤ (cfDenSeq a t : ℝ) ^ 2 / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) :=
    fun t ↦ div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  refine squeeze_zero' (Eventually.of_forall hnonneg) ?_ hpow_lim
  filter_upwards [eventually_ge_atTop 1, hev_m] with t ht1 hst
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsum_ge : t * (dushistovaMoshchevitinKappa + ε) ≤
      ∑ i ∈ Finset.range t, (a (i + 1) : ℝ) := by
    have hmul := (lt_div_iff₀ ht_pos).mp hst
    have hcast : ((∑ i ∈ Finset.range t, a (i + 1) : ℕ) : ℝ) =
        ∑ i ∈ Finset.range t, (a (i + 1) : ℝ) := by push_cast; rfl
    dsimp only [ε]; linarith
  have hdiff_ge : (t : ℝ) * ε ≤
      ∑ i ∈ Finset.range t, ((a (i + 1) : ℝ) - dushistovaMoshchevitinKappa) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
  have hL_sum : ∑ i ∈ Finset.range t, dmL (a (i + 1)) ≤ -(dmL 4 - dmL 5) * ε * t := by
    calc
      ∑ i ∈ Finset.range t, dmL (a (i + 1))
        ≤ ∑ i ∈ Finset.range t, (dmL 5 - dmL 4) * ((a (i + 1) : ℝ) - dushistovaMoshchevitinKappa) :=
          Finset.sum_le_sum fun i _ ↦ dmL_le_secant (ha (i + 1) (Nat.succ_pos i))
      _ = (dmL 5 - dmL 4) *
            ∑ i ∈ Finset.range t, ((a (i + 1) : ℝ) - dushistovaMoshchevitinKappa) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (dmL 5 - dmL 4) * ((t : ℝ) * ε) :=
          mul_le_mul_of_nonpos_left hdiff_ge hslope_neg.le
      _ = -(dmL 4 - dmL 5) * ε * t := by ring
  let l : List ℕ := (List.range t).map fun i ↦ a (i + 1)
  have hl_pos : ∀ d ∈ l, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_map.mp hd with ⟨i, _, rfl⟩; exact ha (i + 1) (Nat.succ_pos i)
  have hprod_eq : (l.map fun d : ℕ ↦ perronEigenvalue d).prod =
      ∏ i ∈ Finset.range t, perronEigenvalue (a (i + 1)) := by
    dsimp only [l]
    suffices hgen : ∀ n : ℕ,
        (((List.range n).map fun i ↦ a (i + 1)).map fun d : ℕ ↦ perronEigenvalue d).prod =
          ∏ i ∈ Finset.range n, perronEigenvalue (a (i + 1)) from hgen t
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append,
        Finset.prod_range_succ, ih]
      simp
  have hq_le : (cfDenSeq a t : ℝ) ≤ ∏ i ∈ Finset.range t, perronEigenvalue (a (i + 1)) := by
    rw [cfDenSeq_eq_continuant, ← hprod_eq]
    exact continuant_le_prod_perronEigenvalue hl_pos
  have hq_pos : (0 : ℝ) < cfDenSeq a t := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hlog_q : _root_.Real.log (cfDenSeq a t : ℝ) ≤
      ∑ i ∈ Finset.range t, _root_.Real.log (perronEigenvalue (a (i + 1))) := by
    calc
      _root_.Real.log (cfDenSeq a t : ℝ)
        ≤ _root_.Real.log (∏ i ∈ Finset.range t, perronEigenvalue (a (i + 1))) :=
          _root_.Real.log_le_log hq_pos hq_le
      _ = ∑ i ∈ Finset.range t, _root_.Real.log (perronEigenvalue (a (i + 1))) :=
          _root_.Real.log_prod (s := Finset.range t) (f := fun i ↦ perronEigenvalue (a (i + 1)))
            fun i _ ↦ (perronEigenvalue_pos _).ne'
  have hratio_pos : 0 < (cfDenSeq a t : ℝ) ^ 2 /
      (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)) := by positivity
  have hlog_ratio : _root_.Real.log ((cfDenSeq a t : ℝ) ^ 2 /
      (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))) ≤ -c * t := by
    rw [_root_.Real.log_div (by positivity) (by positivity), _root_.Real.log_pow,
      _root_.Real.log_pow]
    push_cast
    have hL_expand : 2 * ∑ i ∈ Finset.range t, dmL (a (i + 1)) =
        2 * (∑ i ∈ Finset.range t, _root_.Real.log (perronEigenvalue (a (i + 1)))) -
          (∑ i ∈ Finset.range t, (a (i + 1) : ℝ)) * _root_.Real.log 2 := by
      simp only [dmL_def, dmLogGrowth_def, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.sum_mul]
      ring
    dsimp only [c]; linarith
  calc
    (cfDenSeq a t : ℝ) ^ 2 / (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1))
      = _root_.Real.exp (_root_.Real.log ((cfDenSeq a t : ℝ) ^ 2 /
          (2 : ℝ) ^ (∑ i ∈ Finset.range t, a (i + 1)))) :=
          (_root_.Real.exp_log hratio_pos).symm
    _ ≤ _root_.Real.exp (-c * t) := _root_.Real.exp_le_exp.mpr hlog_ratio
    _ = (_root_.Real.exp (-c)) ^ t := by rw [← _root_.Real.exp_nat_mul]; ring_nf

/-! ### Quadratic Irrational Witness -/

private def altFourFive : ℕ → ℕ := fun n ↦ if Even n then 5 else 4

private lemma altFourFive_pos (i : ℕ) : 1 ≤ altFourFive i := by
  dsimp only [altFourFive]; split_ifs <;> omega

private lemma altFourFive_sum_bound :
    ∀ t : ℕ, 9 * t - 1 ≤ 2 * ∑ i ∈ Finset.range t, altFourFive (i + 1)
  | 0 => by simp
  | 1 => by simp [altFourFive]
  | t + 2 => by
    have ih := altFourFive_sum_bound t
    rw [Finset.sum_range_succ, Finset.sum_range_succ, show t + 1 + 1 = t + 2 by omega]
    have hpair : altFourFive (t + 1) + altFourFive (t + 2) = 9 := by
      dsimp only [altFourFive]
      rcases Nat.even_or_odd (t + 1) with he | ho
      · have ho2 : ¬ Even (t + 2) := Nat.not_even_iff_odd.mpr (he.add_odd odd_one)
        simp [he, ho2]
      · have he2 : Even (t + 2) := ho.add_odd odd_one
        simp [Nat.not_even_iff_odd.mpr ho, he2]
    omega

/-- Concrete quadratic irrational witness: `x_0 = [0; 4, 5, 4, 5, …] = (√30 - 5) / 2` is irrational
and satisfies `HasDerivAt PaperLib.Real.minkowskiQuestion 0 ((√30 - 5) / 2)`. -/
theorem hasDerivAt_minkowskiQuestion_zero_sqrt_thirty_sub_five_div_two :
    Irrational ((_root_.Real.sqrt 30 - 5) / 2) ∧
      HasDerivAt minkowskiQuestion 0 ((_root_.Real.sqrt 30 - 5) / 2) := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ altFourFive i := fun i _ ↦ altFourFive_pos i
  set y : ℝ := infEvalInt 0 altFourFive
  have hy_pos : 0 < y := infEvalInt_zero_pos ha
  have hy_lt1 : y < 1 := infEvalInt_zero_lt_one ha
  have hshift2 : (fun i ↦ altFourFive (2 + i)) = altFourFive := by
    ext i; dsimp only [altFourFive]; simp [Nat.even_add]
  have hy_rec : y = gaussBranch 4 (gaussBranch 5 y) := by
    have hfold := infEvalInt_zero_eq_foldr ha 2
    rw [List.range_succ, List.range_one, List.map_append, List.map_singleton,
      List.map_singleton, List.foldr_append, List.foldr_cons, List.foldr_nil,
      List.foldr_cons, List.foldr_nil, hshift2] at hfold
    have ha1 : (altFourFive 1 : ℝ) = 4 := by simp [altFourFive]
    have ha2 : (altFourFive 2 : ℝ) = 5 := by simp [altFourFive]
    rw [ha1, ha2] at hfold; exact hfold
  have hy_quad : (2 * y + 5) ^ 2 = 30 := by
    rw [gaussBranch_eq_inv, gaussBranch_eq_inv] at hy_rec
    have h1 : (5 : ℝ) + y ≠ 0 := by linarith
    have h2 : (4 : ℝ) + ((5 : ℝ) + y)⁻¹ ≠ 0 := by positivity
    field_simp [h1, h2] at hy_rec
    linear_combination hy_rec
  have hsqrt30 : 2 * y + 5 = _root_.Real.sqrt 30 := by
    rw [← _root_.Real.sqrt_sq (by linarith : 0 ≤ 2 * y + 5), hy_quad]
  have hy_eq : y = (_root_.Real.sqrt 30 - 5) / 2 := by linarith
  have hx_irr : Irrational ((_root_.Real.sqrt 30 - 5) / 2) := hy_eq ▸ irrational_infEvalInt 0 ha
  have hx_fract : Int.fract ((_root_.Real.sqrt 30 - 5) / 2) = y := by
    rw [← hy_eq]; exact Int.fract_eq_self.mpr ⟨hy_pos.le, hy_lt1⟩
  let s : ℕ → ℝ := fun t ↦
    ((∑ i ∈ Finset.range t,
      cfDigit (Int.fract ((_root_.Real.sqrt 30 - 5) / 2)) (i + 1) : ℕ) : ℝ) / t
  have hlim_ge : ((4.475 : ℝ) : EReal) ≤ Filter.liminf (fun t ↦ (s t : EReal)) atTop := by
    have hfor : ∀ᶠ t : ℕ in atTop, ((4.475 : ℝ) : EReal) ≤ (s t : EReal) := by
      filter_upwards [eventually_ge_atTop 20] with t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hdig_sum : ∑ i ∈ Finset.range t,
          cfDigit (Int.fract ((_root_.Real.sqrt 30 - 5) / 2)) (i + 1) =
          ∑ i ∈ Finset.range t, altFourFive (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hx_fract, cfDigit_infEvalInt_zero ha (Nat.succ_pos i)]
      have hnat : 9 * t - 1 ≤ 2 * ∑ i ∈ Finset.range t, altFourFive (i + 1) :=
        altFourFive_sum_bound t
      have hnat' : 9 * t ≤ 2 * (∑ i ∈ Finset.range t, altFourFive (i + 1)) + 1 := by omega
      have hreal :
          (9 * (t : ℝ)) ≤ 2 * ((∑ i ∈ Finset.range t, altFourFive (i + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat'
      rw [EReal.coe_le_coe_iff]
      dsimp only [s]
      rw [hdig_sum, le_div_iff₀ ht_pos]
      have ht20 : (20 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    exact Filter.le_liminf_of_le (hf := Filter.isCobounded_ge_of_top) hfor
  have hkappa_lt : (dushistovaMoshchevitinKappa : EReal) <
      Filter.liminf (fun t ↦ (s t : EReal)) atTop :=
    lt_of_lt_of_le
      (EReal.coe_lt_coe_iff.mpr (lt_trans dushistovaMoshchevitinKappa_bounds.2 (by norm_num)))
      hlim_ge
  exact ⟨hx_irr, hasDerivAt_minkowskiQuestion_zero_of_kappa_lt_liminf hx_irr hkappa_lt⟩

end PaperLib.Real
