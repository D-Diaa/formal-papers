module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Algebra and Duality of Generalized Complex Power Sums

This module develops the algebraic, matrix-theoretic, and polynomial-duality foundations for
generalized complex power sums
`turanPowerSum z b ν = ∑ j : Fin n, b j * (z j) ^ ν`
restricted to consecutive integer exponent windows `powerSumWindow m n = Finset.Icc (m + 1) (m + n)`
of length `n`.

In Turán's power-sum method, quantitative lower bounds for `max_{m + 1 ≤ ν ≤ m + n} |s_ν|` are
obtained by pairing the sequence `(s_ν)` against the coefficients of an auxiliary complex polynomial
`P(w) = ∑_{ν = m + 1}^{m + n} c_ν w^ν` normalized to satisfy `P(z_j) = 1` at every node `z_j`.
Interchanging summation turns the spectral evaluation `∑_j b_j P(z_j) = ∑_j b_j` into the filter
pairing `∑_ν c_ν s_ν`, reducing localized oscillation lower bounds for exponential sums to `ℓ¹`
control of the coefficients `c_ν`. On the algebraic side, packaging the `n` consecutive power sums
on `[m + 1, m + n]` as a linear map on the weight vector `b` yields the shifted Vandermonde matrix
`shiftedVandermonde z m`, whose determinant factors into `(∏_j z_j^{m + 1}) det(V(z)ᵀ)`, giving an
exact non-singularity criterion, moment-interpolation bijectivity, and qualitative non-vanishing on
every window of length `n` whenever the nodes are pairwise distinct and nonzero.

## Main declarations

* `TuranFirst.turanPowerSum`, `TuranFirst.powerSumWindow`, `TuranFirst.maxWindowPowerSum`:
  generalized complex power sums, consecutive exponent windows `[m + 1, m + n]`, and the window
  maximum modulus functional.
* `TuranFirst.powerSumWindow_card`, `TuranFirst.powerSumWindow_nonempty`,
  `TuranFirst.le_maxWindowPowerSum`, `TuranFirst.maxWindowPowerSum_nonneg`,
  `TuranFirst.exists_mem_Icc_eq_maxWindowPowerSum`, `TuranFirst.maxWindowPowerSum_le_iff`,
  `TuranFirst.le_maxWindowPowerSum_iff`: cardinality, nonemptiness, attainment, and order bounds
  for window maxima.
* `TuranFirst.turanPowerSum_zero_coeff`, `TuranFirst.turanPowerSum_zero_nodes`,
  `TuranFirst.turanPowerSum_zero_exp`, `TuranFirst.turanPowerSum_one_exp`,
  `TuranFirst.turanPowerSum_add`, `TuranFirst.turanPowerSum_sub`, `TuranFirst.turanPowerSum_neg`,
  `TuranFirst.turanPowerSum_smul`, `TuranFirst.turanPowerSum_scale_nodes`,
  `TuranFirst.turanPowerSum_shift_exp`, `TuranFirst.turanPowerSum_conj`,
  `TuranFirst.turanPowerSum_perm`, `TuranFirst.norm_turanPowerSum_le`,
  `TuranFirst.norm_turanPowerSum_unit_le`: linearity in weights, node-scaling homogeneity,
  exponent-shift absorption, conjugation and permutation symmetries, and triangle-inequality bounds.
* `TuranFirst.poly_support_pairing`, `TuranFirst.poly_filter_pairing`,
  `TuranFirst.norm_sum_le_coeff_l1_mul_bound`, `TuranFirst.norm_sum_le_coeff_l1_mul_maxWindow`,
  `TuranFirst.exists_mem_Icc_coeff_l1_mul_norm_ge_sum`: polynomial filter pairing identity and `ℓ¹`
  duality inequalities bounding `‖∑ j, b j‖` by `(∑ ν ∈ P.support, ‖P.coeff ν‖)` times the window
  maximum.
* `TuranFirst.shiftedVandermonde`, `TuranFirst.shiftedVandermonde_mulVec_apply`,
  `TuranFirst.det_shiftedVandermonde`, `TuranFirst.det_shiftedVandermonde_eq_prod`,
  `TuranFirst.det_shiftedVandermonde_ne_zero`, `TuranFirst.turanPowerSum_window_injective`,
  `TuranFirst.turanPowerSum_window_bijective`, `TuranFirst.exists_poly_filter_of_injective`,
  `TuranFirst.exists_mem_Icc_turanPowerSum_ne_zero`: shifted Vandermonde matrix factorization,
  invertibility, moment-interpolation bijectivity, filter existence, and qualitative non-vanishing.
* `TuranFirst.turanPowerSum_fin_one`, `TuranFirst.turanPowerSum_antipodal_even`,
  `TuranFirst.turanPowerSum_antipodal_odd`, `TuranFirst.maxWindowPowerSum_antipodal_eq_two`,
  `TuranFirst.turanPowerSum_imag_pair_even`, `TuranFirst.turanPowerSum_imag_pair_odd`,
  `TuranFirst.maxWindowPowerSum_imag_pair_eq_two`, `TuranFirst.cubeRootOmega`,
  `TuranFirst.maxWindowPowerSum_cube_roots_eq_three`,
  `TuranFirst.turanPowerSum_roots_of_unity_eq_zero`,
  `TuranFirst.turanPowerSum_roots_of_unity_short_window_zero`,
  `TuranFirst.turanPowerSum_zero_node_witness`,
  `TuranFirst.turanPowerSum_dup_node_witness`: classical low-rank witnesses, `n`-th roots of
  unity orthogonality and window-length optimality, and sharpness witnesses.

## References

* P. Turán, *On a New Method of Analysis and Its Applications*, Pure and Applied Mathematics,
  Wiley-Interscience, New York, 1984, Chapters 6–7.
* H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*, CBMS Regional Conference Series in Mathematics, Vol. 84, American Mathematical
  Society, Providence, RI, 1994, Chapter 5.
-/

@[expose] public section

namespace TuranFirst

/-! ### Generalized complex power sums and exponent window maxima -/

/-- Generalized complex power sum `s_ν = ∑_{j = 0}^{n - 1} b_j z_j^ν` associated to node vector
`z : Fin n → ℂ`, complex weight vector `b : Fin n → ℂ`, and natural exponent `ν : ℕ`
(`\ref{def:tps-power-sum}`). -/
noncomputable def turanPowerSum {n : ℕ} (z b : Fin n → ℂ) (ν : ℕ) : ℂ :=
  ∑ j : Fin n, b j * (z j) ^ ν

/-- Explicit sum representation of `turanPowerSum` (`\ref{def:tps-power-sum}`). -/
theorem turanPowerSum_eq {n : ℕ} (z b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum z b ν = ∑ j : Fin n, b j * (z j) ^ ν :=
  rfl

/-- Consecutive integer exponent window `{m + 1, m + 2, ..., m + n}` of length `n` starting after
shift `m : ℕ` (`\ref{def:tps-power-sum}`). -/
def powerSumWindow (m n : ℕ) : Finset ℕ :=
  Finset.Icc (m + 1) (m + n)

/-- Definitional unfolding of `powerSumWindow` as `Finset.Icc (m + 1) (m + n)`
(`\ref{def:tps-power-sum}`). -/
theorem powerSumWindow_eq (m n : ℕ) :
    powerSumWindow m n = Finset.Icc (m + 1) (m + n) :=
  rfl

/-- For `n = 0`, the exponent window `powerSumWindow m 0` is empty
(`\ref{lem:tps-window-properties}`). -/
@[simp]
theorem powerSumWindow_zero (m : ℕ) :
    powerSumWindow m 0 = ∅ := by
  rw [powerSumWindow, Finset.Icc_eq_empty]
  omega

/-- Membership characterization for `powerSumWindow m n` (`\ref{lem:tps-window-properties}`). -/
theorem mem_powerSumWindow {m n ν : ℕ} :
    ν ∈ powerSumWindow m n ↔ m + 1 ≤ ν ∧ ν ≤ m + n := by
  rw [powerSumWindow, Finset.mem_Icc]

/-- The consecutive exponent window `powerSumWindow m n` has exact cardinality `n`
(`\ref{lem:tps-window-properties}`). -/
theorem powerSumWindow_card (m n : ℕ) :
    (powerSumWindow m n).card = n := by
  rw [powerSumWindow, Nat.card_Icc]
  omega

/-- When `0 < n`, the exponent window `powerSumWindow m n` is nonempty
(`\ref{lem:tps-window-properties}`). -/
theorem powerSumWindow_nonempty {m n : ℕ} (hn : 0 < n) :
    (powerSumWindow m n).Nonempty := by
  rw [powerSumWindow, Finset.nonempty_Icc]
  omega

/-- The left endpoint `m + 1` belongs to `powerSumWindow m n` whenever `0 < n`
(`\ref{lem:tps-window-properties}`). -/
theorem left_mem_powerSumWindow {m n : ℕ} (hn : 0 < n) :
    m + 1 ∈ powerSumWindow m n := by
  rw [mem_powerSumWindow]
  omega

/-- The right endpoint `m + n` belongs to `powerSumWindow m n` whenever `0 < n`
(`\ref{lem:tps-window-properties}`). -/
theorem right_mem_powerSumWindow {m n : ℕ} (hn : 0 < n) :
    m + n ∈ powerSumWindow m n := by
  rw [mem_powerSumWindow]
  omega

/-- Maximum modulus `max_{m + 1 ≤ ν ≤ m + n} ‖turanPowerSum z b ν‖` of the generalized power sum
over the `n`-element exponent window `[m + 1, m + n]` (`\ref{def:tps-power-sum}`). -/
noncomputable def maxWindowPowerSum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) : ℝ :=
  (Finset.Icc (m + 1) (m + n)).sup'
    (Finset.nonempty_Icc.mpr (by omega))
    (fun ν => ‖turanPowerSum z b ν‖)

/-- Expression of `maxWindowPowerSum` via `powerSumWindow m n`
(`\ref{lem:tps-window-properties}`). -/
theorem maxWindowPowerSum_eq_sup' {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn z b m =
      (powerSumWindow m n).sup' (powerSumWindow_nonempty hn)
        (fun ν => ‖turanPowerSum z b ν‖) :=
  rfl

/-- Every exponent `ν` in the window `[m + 1, m + n]` has power-sum norm bounded above by
`maxWindowPowerSum hn z b m` (`\ref{lem:tps-window-properties}`). -/
theorem le_maxWindowPowerSum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    {ν : ℕ} (hν : ν ∈ Finset.Icc (m + 1) (m + n)) :
    ‖turanPowerSum z b ν‖ ≤ maxWindowPowerSum hn z b m := by
  dsimp only [maxWindowPowerSum]
  exact Finset.le_sup' (fun k => ‖turanPowerSum z b k‖) hν

/-- The window maximum `maxWindowPowerSum hn z b m` is nonnegative
(`\ref{lem:tps-window-properties}`). -/
theorem maxWindowPowerSum_nonneg {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    0 ≤ maxWindowPowerSum hn z b m := by
  have hmem : m + 1 ∈ Finset.Icc (m + 1) (m + n) := by
    rw [Finset.mem_Icc]
    omega
  exact (norm_nonneg (turanPowerSum z b (m + 1))).trans (le_maxWindowPowerSum hn z b m hmem)

/-- Attainment of the window maximum: some integer exponent `ν ∈ [m + 1, m + n]` achieves
`‖turanPowerSum z b ν‖ = maxWindowPowerSum hn z b m` (`\ref{lem:tps-window-properties}`). -/
theorem exists_mem_Icc_eq_maxWindowPowerSum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      ‖turanPowerSum z b ν‖ = maxWindowPowerSum hn z b m := by
  have hne : (Finset.Icc (m + 1) (m + n)).Nonempty :=
    Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨ν, hν, heq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun k => ‖turanPowerSum z b k‖)
  exact ⟨ν, hν, heq.symm⟩

/-- Upper-bound characterization of `maxWindowPowerSum`: the window maximum is at most `M` if and
only if every exponent in `[m + 1, m + n]` satisfies `‖turanPowerSum z b ν‖ ≤ M`
(`\ref{lem:tps-window-properties}`). -/
theorem maxWindowPowerSum_le_iff {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) {M : ℝ} :
    maxWindowPowerSum hn z b m ≤ M ↔
      ∀ ν ∈ Finset.Icc (m + 1) (m + n), ‖turanPowerSum z b ν‖ ≤ M := by
  dsimp only [maxWindowPowerSum]
  exact Finset.sup'_le_iff (Finset.nonempty_Icc.mpr (by omega)) (fun k => ‖turanPowerSum z b k‖)

/-- Lower-bound characterization of `maxWindowPowerSum`: a real bound `M` lies below the window
maximum if and only if some `ν ∈ [m + 1, m + n]` satisfies `M ≤ ‖turanPowerSum z b ν‖`
(`\ref{lem:tps-window-properties}`). -/
theorem le_maxWindowPowerSum_iff {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) {M : ℝ} :
    M ≤ maxWindowPowerSum hn z b m ↔
      ∃ ν ∈ Finset.Icc (m + 1) (m + n), M ≤ ‖turanPowerSum z b ν‖ := by
  dsimp only [maxWindowPowerSum]
  exact Finset.le_sup'_iff (Finset.nonempty_Icc.mpr (by omega))

/-! ### Algebraic, symmetry, and scaling identities -/

/-- Over the empty index type `Fin 0`, every generalized power sum vanishes
(`\ref{prop:tps-algebraic-identities}`). -/
@[simp]
theorem turanPowerSum_fin_zero (z b : Fin 0 → ℂ) (ν : ℕ) :
    turanPowerSum z b ν = 0 := by
  simp [turanPowerSum]

/-- With zero weight vector `b = 0`, every generalized power sum vanishes
(`\ref{prop:tps-algebraic-identities}`). -/
@[simp]
theorem turanPowerSum_zero_coeff {n : ℕ} (z : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum z 0 ν = 0 := by
  simp [turanPowerSum]

/-- With identically zero nodes `z = 0`, the generalized power sum vanishes at every nonzero
exponent `ν ≠ 0` (`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_zero_nodes {n : ℕ} (b : Fin n → ℂ) {ν : ℕ} (hν : ν ≠ 0) :
    turanPowerSum 0 b ν = 0 := by
  rw [turanPowerSum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Pi.zero_apply, zero_pow hν, mul_zero]

/-- At exponent `ν = 0`, the generalized power sum equals the total weight `∑ j, b j`
(`\ref{prop:tps-algebraic-identities}`). -/
@[simp]
theorem turanPowerSum_zero_exp {n : ℕ} (z b : Fin n → ℂ) :
    turanPowerSum z b 0 = ∑ j : Fin n, b j := by
  simp [turanPowerSum]

/-- At exponent `ν = 1`, the generalized power sum equals the first moment `∑ j, b j * z j`
(`\ref{prop:tps-algebraic-identities}`). -/
@[simp]
theorem turanPowerSum_one_exp {n : ℕ} (z b : Fin n → ℂ) :
    turanPowerSum z b 1 = ∑ j : Fin n, b j * z j := by
  simp [turanPowerSum]

/-- For a single-coordinate weight `Pi.single j₀ c`, the generalized power sum isolates the
`j₀`-th node (`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_single {n : ℕ} (z : Fin n → ℂ) (j₀ : Fin n) (c : ℂ) (ν : ℕ) :
    turanPowerSum z (Pi.single j₀ c) ν = c * (z j₀) ^ ν := by
  rw [turanPowerSum]
  rw [Finset.sum_eq_single j₀]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · intro hj₀
    exact False.elim (hj₀ (Finset.mem_univ j₀))

/-- When all nodes coincide with a constant `w : ℂ`, the generalized power sum factors as
`(∑ j, b j) * w ^ ν` (`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_const_nodes {n : ℕ} (w : ℂ) (b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum (fun _ => w) b ν = (∑ j : Fin n, b j) * w ^ ν := by
  rw [turanPowerSum, Finset.sum_mul]

/-- Additivity of `turanPowerSum` in the weight vector `b`
(`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_add {n : ℕ} (z b₁ b₂ : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum z (b₁ + b₂) ν = turanPowerSum z b₁ ν + turanPowerSum z b₂ ν := by
  rw [turanPowerSum, turanPowerSum, turanPowerSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, add_mul]

/-- Subtractivity of `turanPowerSum` in the weight vector `b`
(`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_sub {n : ℕ} (z b₁ b₂ : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum z (b₁ - b₂) ν = turanPowerSum z b₁ ν - turanPowerSum z b₂ ν := by
  rw [turanPowerSum, turanPowerSum, turanPowerSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply, sub_mul]

/-- Negation equivariance of `turanPowerSum` in the weight vector `b`
(`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_neg {n : ℕ} (z b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum z (-b) ν = -turanPowerSum z b ν := by
  rw [turanPowerSum, turanPowerSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, neg_mul]

/-- Scalar homogeneity of `turanPowerSum` in the weight vector `b`
(`\ref{prop:tps-algebraic-identities}`). -/
theorem turanPowerSum_smul {n : ℕ} (c : ℂ) (z b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum z (c • b) ν = c * turanPowerSum z b ν := by
  rw [turanPowerSum, turanPowerSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Homogeneous scaling of nodes: dilating every node `z j` by `c : ℂ` scales the `ν`-th power sum
by `c ^ ν` (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem turanPowerSum_scale_nodes {n : ℕ} (c : ℂ) (z b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum (fun j => c * z j) b ν = c ^ ν * turanPowerSum z b ν := by
  rw [turanPowerSum, turanPowerSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

/-- Exponent-shift absorption: multiplying each weight `b j` by `(z j) ^ k` shifts the exponent of
`turanPowerSum` from `ν` to `k + ν` (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem turanPowerSum_shift_exp {n : ℕ} (z b : Fin n → ℂ) (k ν : ℕ) :
    turanPowerSum z (fun j => b j * (z j) ^ k) ν = turanPowerSum z b (k + ν) := by
  rw [turanPowerSum, turanPowerSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← pow_add]

/-- Compatibility of `turanPowerSum` with complex conjugation `starRingEnd ℂ` applied simultaneously
to nodes and weights (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem turanPowerSum_conj {n : ℕ} (z b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum (fun j => starRingEnd ℂ (z j)) (fun j => starRingEnd ℂ (b j)) ν =
      starRingEnd ℂ (turanPowerSum z b ν) := by
  rw [turanPowerSum, turanPowerSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow]

/-- Invariance of `turanPowerSum` under simultaneous permutation `e : Equiv.Perm (Fin n)` of nodes
and weights (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem turanPowerSum_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (z b : Fin n → ℂ) (ν : ℕ) :
    turanPowerSum (z ∘ e) (b ∘ e) ν = turanPowerSum z b ν := by
  rw [turanPowerSum, turanPowerSum]
  exact Equiv.sum_comp e (fun j => b j * (z j) ^ ν)

/-- Triangle inequality for generalized complex power sums
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem norm_turanPowerSum_le {n : ℕ} (z b : Fin n → ℂ) (ν : ℕ) :
    ‖turanPowerSum z b ν‖ ≤ ∑ j : Fin n, ‖b j‖ * ‖z j‖ ^ ν := by
  rw [turanPowerSum]
  calc
    ‖∑ j : Fin n, b j * (z j) ^ ν‖ ≤ ∑ j : Fin n, ‖b j * (z j) ^ ν‖ :=
      norm_sum_le Finset.univ (fun j => b j * (z j) ^ ν)
    _ = ∑ j : Fin n, ‖b j‖ * ‖z j‖ ^ ν := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, norm_pow]

/-- Uniform `ℓ¹` upper bound on `turanPowerSum` whenever all nodes lie in the closed unit disk
`‖z j‖ ≤ 1` (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem norm_turanPowerSum_unit_le {n : ℕ} (z b : Fin n → ℂ)
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1) (ν : ℕ) :
    ‖turanPowerSum z b ν‖ ≤ ∑ j : Fin n, ‖b j‖ := by
  calc
    ‖turanPowerSum z b ν‖ ≤ ∑ j : Fin n, ‖b j‖ * ‖z j‖ ^ ν :=
      norm_turanPowerSum_le z b ν
    _ ≤ ∑ j : Fin n, ‖b j‖ * 1 := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg (z j)) (hz j)) (norm_nonneg (b j))
    _ = ∑ j : Fin n, ‖b j‖ := by
      simp only [mul_one]

/-- Window maximum at zero weights vanishes (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
@[simp]
theorem maxWindowPowerSum_zero_coeff {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn z 0 m = 0 := by
  dsimp only [maxWindowPowerSum]
  simp only [turanPowerSum_zero_coeff, norm_zero, Finset.sup'_const]

/-- Negating the weight vector leaves `maxWindowPowerSum` unchanged
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_neg {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn z (-b) m = maxWindowPowerSum hn z b m := by
  dsimp only [maxWindowPowerSum]
  refine Finset.sup'_congr (Finset.nonempty_Icc.mpr (by omega)) rfl fun ν _ => ?_
  rw [turanPowerSum_neg, norm_neg]

/-- Absolute homogeneity of `maxWindowPowerSum` with respect to scalar weight multiplication
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_smul {n : ℕ} (hn : 0 < n) (c : ℂ) (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn z (c • b) m = ‖c‖ * maxWindowPowerSum hn z b m := by
  apply le_antisymm
  · rw [maxWindowPowerSum_le_iff]
    intro ν hν
    rw [turanPowerSum_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_maxWindowPowerSum hn z b m hν) (norm_nonneg c)
  · obtain ⟨ν, hν, hmax⟩ := exists_mem_Icc_eq_maxWindowPowerSum hn z b m
    rw [← hmax, ← norm_mul, ← turanPowerSum_smul]
    exact le_maxWindowPowerSum hn z (c • b) m hν

/-- Subadditivity (seminorm triangle inequality) of `maxWindowPowerSum` in the weight vector `b`
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_add_le {n : ℕ} (hn : 0 < n) (z b₁ b₂ : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn z (b₁ + b₂) m ≤
      maxWindowPowerSum hn z b₁ m + maxWindowPowerSum hn z b₂ m := by
  rw [maxWindowPowerSum_le_iff]
  intro ν hν
  rw [turanPowerSum_add]
  calc
    ‖turanPowerSum z b₁ ν + turanPowerSum z b₂ ν‖ ≤
        ‖turanPowerSum z b₁ ν‖ + ‖turanPowerSum z b₂ ν‖ :=
      norm_add_le _ _
    _ ≤ maxWindowPowerSum hn z b₁ m + maxWindowPowerSum hn z b₂ m :=
      add_le_add (le_maxWindowPowerSum hn z b₁ m hν) (le_maxWindowPowerSum hn z b₂ m hν)

/-- Invariance of `maxWindowPowerSum` under simultaneous complex conjugation of nodes and weights
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_conj {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn (fun j => starRingEnd ℂ (z j)) (fun j => starRingEnd ℂ (b j)) m =
      maxWindowPowerSum hn z b m := by
  dsimp only [maxWindowPowerSum]
  refine Finset.sup'_congr (Finset.nonempty_Icc.mpr (by omega)) rfl fun ν _ => ?_
  rw [turanPowerSum_conj, RingHomIsometric.norm_map]

/-- Invariance of `maxWindowPowerSum` under simultaneous index permutation `e : Equiv.Perm (Fin n)`
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_perm {n : ℕ} (hn : 0 < n) (e : Equiv.Perm (Fin n))
    (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn (z ∘ e) (b ∘ e) m = maxWindowPowerSum hn z b m := by
  dsimp only [maxWindowPowerSum]
  refine Finset.sup'_congr (Finset.nonempty_Icc.mpr (by omega)) rfl fun ν _ => ?_
  rw [turanPowerSum_perm]

/-- Unimodular rotation invariance: scaling all nodes by `u : ℂ` with `‖u‖ = 1` leaves
`maxWindowPowerSum` unchanged (`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_scale_nodes_unit {n : ℕ} (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1)
    (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn (fun j => u * z j) b m = maxWindowPowerSum hn z b m := by
  dsimp only [maxWindowPowerSum]
  refine Finset.sup'_congr (Finset.nonempty_Icc.mpr (by omega)) rfl fun ν _ => ?_
  rw [turanPowerSum_scale_nodes, norm_mul, norm_pow, hu, one_pow, one_mul]

/-- Turán's shift-reduction identity: absorbing `(z j) ^ m` into the weights reduces the shifted
window maximum over `[m + 1, m + n]` to the unshifted window `[1, n]` (`m = 0`)
(`\ref{prop:tps-symmetry-scaling-bounds}`). -/
theorem maxWindowPowerSum_shift_zero {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ) :
    maxWindowPowerSum hn z (fun j => b j * (z j) ^ m) 0 = maxWindowPowerSum hn z b m := by
  apply le_antisymm
  · rw [maxWindowPowerSum_le_iff]
    intro ν hν
    rw [Finset.mem_Icc] at hν
    rw [turanPowerSum_shift_exp]
    have hmem : m + ν ∈ Finset.Icc (m + 1) (m + n) := by
      rw [Finset.mem_Icc]
      omega
    exact le_maxWindowPowerSum hn z b m hmem
  · rw [maxWindowPowerSum_le_iff]
    intro μ hμ
    rw [Finset.mem_Icc] at hμ
    have hsplit : μ = m + (μ - m) := by omega
    have hmem : μ - m ∈ Finset.Icc (0 + 1) (0 + n) := by
      rw [Finset.mem_Icc]
      omega
    rw [hsplit, ← turanPowerSum_shift_exp]
    exact le_maxWindowPowerSum hn z (fun j => b j * (z j) ^ m) 0 hmem

/-! ### Polynomial filter pairing duality -/

/-- General polynomial support pairing: for every complex polynomial `P : Polynomial ℂ`, pairing its
coefficients over `P.support` against `(turanPowerSum z b ν)` equals `∑ j, b j * P.eval (z j)`
(`\ref{thm:tps-poly-filter-pairing}`). -/
theorem poly_support_pairing {n : ℕ} (z b : Fin n → ℂ) (P : Polynomial ℂ) :
    ∑ ν ∈ P.support, P.coeff ν * turanPowerSum z b ν =
      ∑ j : Fin n, b j * P.eval (z j) := by
  have heval_sum : ∀ j : Fin n, P.eval (z j) = ∑ ν ∈ P.support, P.coeff ν * (z j) ^ ν := by
    intro j
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    ∑ ν ∈ P.support, P.coeff ν * turanPowerSum z b ν =
        ∑ ν ∈ P.support, ∑ j : Fin n, P.coeff ν * (b j * (z j) ^ ν) := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [turanPowerSum, Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ ν ∈ P.support, b j * (P.coeff ν * (z j) ^ ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun ν _ => ?_
      ring
    _ = ∑ j : Fin n, b j * P.eval (z j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← heval_sum j]

/-- **Polynomial Filter Pairing Identity** (`\ref{thm:tps-poly-filter-pairing}`).
Whenever `P : Polynomial ℂ` is supported inside the exponent window `Finset.Icc (m + 1) (m + n)`,
pairing `P.coeff ν` against `turanPowerSum z b ν` over `[m + 1, m + n]` equals the weighted node
evaluation `∑ j, b j * P.eval (z j)`. -/
theorem poly_filter_pairing {n : ℕ} (z b : Fin n → ℂ) (m : ℕ) (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n)) :
    ∑ ν ∈ Finset.Icc (m + 1) (m + n), P.coeff ν * turanPowerSum z b ν =
      ∑ j : Fin n, b j * P.eval (z j) := by
  rw [← poly_support_pairing z b P]
  symm
  refine Finset.sum_subset hsupp fun ν _ hnotmem => ?_
  rw [Polynomial.notMem_support_iff.mp hnotmem, zero_mul]

/-- General `ℓ¹` coefficient duality inequality for arbitrary node evaluations `P.eval (z j)` when
`P` is supported inside `[m + 1, m + n]` (`\ref{thm:tps-coeff-l1-duality-bound}`). -/
theorem norm_weighted_eval_le_coeff_l1_mul_bound {n : ℕ} (z b : Fin n → ℂ) (m : ℕ)
    (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ‖turanPowerSum z b ν‖ ≤ M) :
    ‖∑ j : Fin n, b j * P.eval (z j)‖ ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M := by
  rw [← poly_filter_pairing z b m P hsupp]
  have hwindow_eq :
      ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff ν‖ = ∑ ν ∈ P.support, ‖P.coeff ν‖ := by
    symm
    refine Finset.sum_subset hsupp fun ν _ hnotmem => ?_
    rw [Polynomial.notMem_support_iff.mp hnotmem, norm_zero]
  calc
    ‖∑ ν ∈ Finset.Icc (m + 1) (m + n), P.coeff ν * turanPowerSum z b ν‖ ≤
        ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff ν * turanPowerSum z b ν‖ :=
      norm_sum_le _ _
    _ = ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff ν‖ * ‖turanPowerSum z b ν‖ := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [norm_mul]
    _ ≤ ∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff ν‖ * M := by
      refine Finset.sum_le_sum fun ν hν => ?_
      exact mul_le_mul_of_nonneg_left (hbound ν hν) (norm_nonneg (P.coeff ν))
    _ = (∑ ν ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff ν‖) * M := by
      rw [← Finset.sum_mul]
    _ ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M :=
      mul_le_mul_of_nonneg_right hwindow_eq.le hM

/-- **Turán Polynomial Filter `ℓ¹` Duality Bound** (`\ref{thm:tps-coeff-l1-duality-bound}`).
If `P : Polynomial ℂ` is supported in `[m + 1, m + n]` and satisfies `P.eval (z j) = 1` for every
`j : Fin n`, then any upper bound `M ≥ 0` on `‖turanPowerSum z b ν‖` across `[m + 1, m + n]` yields
`‖∑ j, b j‖ ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M`. -/
theorem norm_sum_le_coeff_l1_mul_bound {n : ℕ} (z b : Fin n → ℂ) (m : ℕ)
    (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, P.eval (z j) = 1) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ‖turanPowerSum z b ν‖ ≤ M) :
    ‖∑ j : Fin n, b j‖ ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * M := by
  have hsum_eq : (∑ j : Fin n, b j) = ∑ j : Fin n, b j * P.eval (z j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heval j, mul_one]
  rw [hsum_eq]
  exact norm_weighted_eval_le_coeff_l1_mul_bound z b m P hsupp M hM hbound

/-- Window-maximum specialization of `norm_sum_le_coeff_l1_mul_bound`: for `0 < n` and any
normalizing polynomial filter `P` supported in `[m + 1, m + n]` with `P.eval (z j) = 1`, one has
`‖∑ j, b j‖ ≤ (∑ ν ∈ P.support, ‖P.coeff ν‖) * maxWindowPowerSum hn z b m`
(`\ref{thm:tps-coeff-l1-duality-bound}`). -/
theorem norm_sum_le_coeff_l1_mul_maxWindow {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, P.eval (z j) = 1) :
    ‖∑ j : Fin n, b j‖ ≤
      (∑ ν ∈ P.support, ‖P.coeff ν‖) * maxWindowPowerSum hn z b m := by
  refine norm_sum_le_coeff_l1_mul_bound z b m P hsupp heval
    (maxWindowPowerSum hn z b m) (maxWindowPowerSum_nonneg hn z b m) ?_
  intro ν hν
  exact le_maxWindowPowerSum hn z b m hν

/-- Existential localized-oscillation form of polynomial filter duality: for `0 < n` and any
polynomial `P` supported in `[m + 1, m + n]` with `P.eval (z j) = 1`, there exists an exponent
`ν ∈ Finset.Icc (m + 1) (m + n)` satisfying
`‖∑ j, b j‖ ≤ (∑ k ∈ P.support, ‖P.coeff k‖) * ‖turanPowerSum z b ν‖`
(`\ref{thm:tps-coeff-l1-duality-bound}`). -/
theorem exists_mem_Icc_coeff_l1_mul_norm_ge_sum {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, P.eval (z j) = 1) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n),
      ‖∑ j : Fin n, b j‖ ≤ (∑ k ∈ P.support, ‖P.coeff k‖) * ‖turanPowerSum z b ν‖ := by
  obtain ⟨ν, hν, hmax⟩ := exists_mem_Icc_eq_maxWindowPowerSum hn z b m
  refine ⟨ν, hν, ?_⟩
  rw [hmax]
  exact norm_sum_le_coeff_l1_mul_maxWindow hn z b m P hsupp heval

/-! ### Shifted Vandermonde invertibility and qualitative non-vanishing -/

/-- The `n × n` shifted Vandermonde matrix with `(i, j)`-entry `(z j) ^ (m + 1 + i)`, representing
the linear map sending weights `b` to the consecutive power sums on `[m + 1, m + n]`
(`\ref{def:tps-shifted-vandermonde}`). -/
noncomputable def shiftedVandermonde {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (z j) ^ (m + 1 + (i : ℕ))

/-- Entrywise evaluation of `shiftedVandermonde` (`\ref{def:tps-shifted-vandermonde}`). -/
@[simp]
theorem shiftedVandermonde_apply {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (i j : Fin n) :
    shiftedVandermonde z m i j = (z j) ^ (m + 1 + (i : ℕ)) :=
  rfl

/-- Coordinatewise identity expressing `(shiftedVandermonde z m).mulVec b i` as the generalized
power sum at exponent `m + 1 + i` (`\ref{def:tps-shifted-vandermonde}`). -/
theorem shiftedVandermonde_mulVec_apply {n : ℕ} (z b : Fin n → ℂ) (m : ℕ) (i : Fin n) :
    (shiftedVandermonde z m).mulVec b i = turanPowerSum z b (m + 1 + (i : ℕ)) := by
  rw [Matrix.mulVec, dotProduct, turanPowerSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftedVandermonde_apply, mul_comm]

/-- Vector identity equating `(shiftedVandermonde z m).mulVec b` with the window power-sum vector
`i ↦ turanPowerSum z b (m + 1 + i)` (`\ref{def:tps-shifted-vandermonde}`). -/
theorem shiftedVandermonde_mulVec {n : ℕ} (z b : Fin n → ℂ) (m : ℕ) :
    (shiftedVandermonde z m).mulVec b =
      fun i : Fin n => turanPowerSum z b (m + 1 + (i : ℕ)) := by
  funext i
  exact shiftedVandermonde_mulVec_apply z b m i

/-- Matrix factorization `shiftedVandermonde z m = (Matrix.vandermonde z)ᵀ * diagonal (z^{m + 1})`
separating the Vandermonde node differences from the uniform exponent shift `m + 1`
(`\ref{thm:tps-shifted-vandermonde-det}`). -/
theorem shiftedVandermonde_eq_vandermonde_transpose_mul_diagonal
    {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    shiftedVandermonde z m =
      (Matrix.vandermonde z).transpose *
        Matrix.diagonal (fun j : Fin n => (z j) ^ (m + 1)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
    shiftedVandermonde_apply, add_comm (m + 1) (i : ℕ), pow_add]

/-- Determinant factorization of `shiftedVandermonde z m` into `(∏ j, (z j) ^ (m + 1))` times
`Matrix.det (Matrix.vandermonde z).transpose` (`\ref{thm:tps-shifted-vandermonde-det}`). -/
theorem det_shiftedVandermonde {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    Matrix.det (shiftedVandermonde z m) =
      (∏ j : Fin n, (z j) ^ (m + 1)) * Matrix.det (Matrix.vandermonde z).transpose := by
  rw [shiftedVandermonde_eq_vandermonde_transpose_mul_diagonal, Matrix.det_mul,
    Matrix.det_diagonal, mul_comm]

/-- Closed-form product formula for `Matrix.det (shiftedVandermonde z m)`
(`\ref{thm:tps-shifted-vandermonde-det}`). -/
theorem det_shiftedVandermonde_eq_prod {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    Matrix.det (shiftedVandermonde z m) =
      (∏ j : Fin n, (z j) ^ (m + 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
  rw [det_shiftedVandermonde, Matrix.det_transpose, Matrix.det_vandermonde]

/-- Non-vanishing of `Matrix.det (shiftedVandermonde z m)` whenever the nodes `z` are pairwise
distinct and nonzero (`\ref{thm:tps-shifted-vandermonde-det}`). -/
theorem det_shiftedVandermonde_ne_zero {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) :
    Matrix.det (shiftedVandermonde z m) ≠ 0 := by
  rw [det_shiftedVandermonde, Matrix.det_transpose]
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact pow_ne_zero (m + 1) (hz j)

/-- Exact characterization of non-vanishing of `Matrix.det (shiftedVandermonde z m)`
(`\ref{thm:tps-shifted-vandermonde-det}`). -/
theorem det_shiftedVandermonde_ne_zero_iff {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    Matrix.det (shiftedVandermonde z m) ≠ 0 ↔
      (∀ j : Fin n, z j ≠ 0) ∧ Function.Injective z := by
  rw [det_shiftedVandermonde, Matrix.det_transpose, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff]
  refine and_congr_left' ⟨fun h j => ?_, fun h j _ => pow_ne_zero (m + 1) (h j)⟩
  intro hzj
  apply h j (Finset.mem_univ j)
  rw [hzj, zero_pow (Nat.succ_ne_zero m)]

/-- Invertibility of `shiftedVandermonde z m` in `Matrix (Fin n) (Fin n) ℂ` for distinct nonzero
nodes (`\ref{thm:tps-shifted-vandermonde-det}`). -/
theorem isUnit_shiftedVandermonde {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) :
    IsUnit (shiftedVandermonde z m) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit (det_shiftedVandermonde_ne_zero z m hinj hz)

/-- Injectivity of the window moment map `b ↦ (fun i => turanPowerSum z b (m + 1 + i))` whenever `z`
is injective and every node is nonzero (`\ref{thm:tps-qualitative-nonvanishing}`). -/
theorem turanPowerSum_window_injective {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) :
    Function.Injective
      (fun (b : Fin n → ℂ) (i : Fin n) => turanPowerSum z b (m + 1 + (i : ℕ))) := by
  intro b₁ b₂ h_eq
  have hunit : IsUnit (shiftedVandermonde z m).det :=
    Ne.isUnit (det_shiftedVandermonde_ne_zero z m hinj hz)
  have hmul : (shiftedVandermonde z m).mulVec b₁ = (shiftedVandermonde z m).mulVec b₂ := by
    rw [shiftedVandermonde_mulVec, shiftedVandermonde_mulVec]
    exact h_eq
  calc
    b₁ = ((shiftedVandermonde z m)⁻¹ * shiftedVandermonde z m).mulVec b₁ := by
      rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ = (shiftedVandermonde z m)⁻¹.mulVec ((shiftedVandermonde z m).mulVec b₁) := by
      rw [Matrix.mulVec_mulVec]
    _ = (shiftedVandermonde z m)⁻¹.mulVec ((shiftedVandermonde z m).mulVec b₂) := by
      rw [hmul]
    _ = ((shiftedVandermonde z m)⁻¹ * shiftedVandermonde z m).mulVec b₂ := by
      rw [Matrix.mulVec_mulVec]
    _ = b₂ := by
      rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Bijectivity (moment interpolation) of `b ↦ (fun i => turanPowerSum z b (m + 1 + i))` for
distinct nonzero nodes: every `n`-tuple of complex moments on `[m + 1, m + n]` is uniquely realized
by a weight vector `b : Fin n → ℂ` (`\ref{thm:tps-qualitative-nonvanishing}`). -/
theorem turanPowerSum_window_bijective {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) :
    Function.Bijective
      (fun (b : Fin n → ℂ) (i : Fin n) => turanPowerSum z b (m + 1 + (i : ℕ))) := by
  refine ⟨turanPowerSum_window_injective z m hinj hz, fun s => ?_⟩
  have hunit : IsUnit (shiftedVandermonde z m).det :=
    Ne.isUnit (det_shiftedVandermonde_ne_zero z m hinj hz)
  refine ⟨(shiftedVandermonde z m)⁻¹.mulVec s, ?_⟩
  dsimp only
  rw [← shiftedVandermonde_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Existence of an interpolating polynomial filter supported in `[m + 1, m + n]` for distinct
nonzero nodes: for any target values `y : Fin n → ℂ`, there exists `P : Polynomial ℂ` supported in
`Finset.Icc (m + 1) (m + n)` satisfying `P.eval (z j) = y j` for all `j : Fin n`
(`\ref{thm:tps-qualitative-nonvanishing}`). -/
theorem exists_poly_filter_of_injective {n : ℕ} (z : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (y : Fin n → ℂ) :
    ∃ P : Polynomial ℂ,
      (∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n)) ∧
        ∀ j : Fin n, P.eval (z j) = y j := by
  have hdet_tr : IsUnit (shiftedVandermonde z m).transpose.det := by
    rw [Matrix.det_transpose]
    exact Ne.isUnit (det_shiftedVandermonde_ne_zero z m hinj hz)
  let c : Fin n → ℂ := ((shiftedVandermonde z m).transpose)⁻¹.mulVec y
  have hc_mul : (shiftedVandermonde z m).transpose.mulVec c = y := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_tr, Matrix.one_mulVec]
  refine ⟨∑ i : Fin n, Polynomial.monomial (m + 1 + (i : ℕ)) (c i), ?_, ?_⟩
  · intro k hk
    by_contra hk_not
    have hcoeff_zero :
        (∑ i : Fin n, Polynomial.monomial (m + 1 + (i : ℕ)) (c i)).coeff k = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_monomial]
      have hne : m + 1 + (i : ℕ) ≠ k := by
        intro heq
        apply hk_not
        rw [← heq, Finset.mem_Icc]
        have hi_lt : (i : ℕ) < n := i.isLt
        omega
      simp [hne]
    exact Polynomial.mem_support_iff.mp hk hcoeff_zero
  · intro j
    rw [Polynomial.eval_finsetSum]
    calc
      ∑ i : Fin n, (Polynomial.monomial (m + 1 + (i : ℕ)) (c i)).eval (z j) =
          ∑ i : Fin n, (shiftedVandermonde z m).transpose j i * c i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_monomial, Matrix.transpose_apply, shiftedVandermonde_apply, mul_comm]
      _ = ((shiftedVandermonde z m).transpose.mulVec c) j := rfl
      _ = y j := congr_fun hc_mul j

/-- **Qualitative Non-Vanishing on Consecutive Windows** (`\ref{thm:tps-qualitative-nonvanishing}`).
If the nodes `z : Fin n → ℂ` are pairwise distinct and nonzero, and the weight vector `b` is
nonzero, then at least one exponent `ν ∈ Finset.Icc (m + 1) (m + n)` satisfies
`turanPowerSum z b ν ≠ 0`. -/
theorem exists_mem_Icc_turanPowerSum_ne_zero {n : ℕ} (z b : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (hb : b ≠ 0) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + n), turanPowerSum z b ν ≠ 0 := by
  by_contra h_all
  apply hb
  apply turanPowerSum_window_injective z m hinj hz
  funext i
  dsimp only
  rw [turanPowerSum_zero_coeff]
  by_contra hne
  apply h_all
  refine ⟨m + 1 + (i : ℕ), ?_, hne⟩
  rw [Finset.mem_Icc]
  have hi_lt : (i : ℕ) < n := i.isLt
  omega

/-- Strict positivity of `maxWindowPowerSum` for distinct nonzero nodes and a nonzero weight vector
(`\ref{thm:tps-qualitative-nonvanishing}`). -/
theorem maxWindowPowerSum_pos {n : ℕ} (hn : 0 < n) (z b : Fin n → ℂ) (m : ℕ)
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (hb : b ≠ 0) :
    0 < maxWindowPowerSum hn z b m := by
  obtain ⟨ν, hν, hne⟩ := exists_mem_Icc_turanPowerSum_ne_zero z b m hinj hz hb
  exact (norm_pos_iff.mpr hne).trans_le (le_maxWindowPowerSum hn z b m hν)

/-! ### Classical witnesses, roots-of-unity orthogonality, and sharpness counterexamples -/

/-- Explicit evaluation of `turanPowerSum` for a single node (`n = 1`)
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_fin_one (z b : Fin 1 → ℂ) (ν : ℕ) :
    turanPowerSum z b ν = b 0 * (z 0) ^ ν := by
  simp [turanPowerSum]

/-- For `n = 1` and a unimodular node `‖z 0‖ = 1`, the window maximum over `[m + 1, m + 1]` equals
`‖b 0‖` for every shift `m : ℕ` (`\ref{prop:tps-low-rank-witnesses}`). -/
theorem maxWindowPowerSum_fin_one_unit (z b : Fin 1 → ℂ) (hz : ‖z 0‖ = 1) (m : ℕ) :
    maxWindowPowerSum Nat.zero_lt_one z b m = ‖b 0‖ := by
  have hIcc : Finset.Icc (m + 1) (m + 1) = {m + 1} := Finset.Icc_self (m + 1)
  dsimp only [maxWindowPowerSum]
  simp only [hIcc, Finset.sup'_singleton, turanPowerSum_fin_one, norm_mul, norm_pow, hz,
    one_pow, mul_one]

/-- Explicit two-term expansion of `turanPowerSum` for `n = 2`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_fin_two (z b : Fin 2 → ℂ) (ν : ℕ) :
    turanPowerSum z b ν = b 0 * (z 0) ^ ν + b 1 * (z 1) ^ ν := by
  rw [turanPowerSum, Fin.sum_univ_two]

/-- Explicit three-term expansion of `turanPowerSum` for `n = 3`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_fin_three (z b : Fin 3 → ℂ) (ν : ℕ) :
    turanPowerSum z b ν = b 0 * (z 0) ^ ν + b 1 * (z 1) ^ ν + b 2 * (z 2) ^ ν := by
  rw [turanPowerSum, Fin.sum_univ_three]

/-- Antipodal real witness (`z = ![1, -1]`, `b = ![1, 1]`): at every even exponent `2 * k`,
constructive interference gives `turanPowerSum ![1, -1] ![1, 1] (2 * k) = 2`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_antipodal_even (k : ℕ) :
    turanPowerSum ![1, -1] ![1, 1] (2 * k) = 2 := by
  rw [turanPowerSum_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, one_pow]
  rw [pow_mul, neg_one_sq, one_pow]
  norm_num

/-- Antipodal real witness (`z = ![1, -1]`, `b = ![1, 1]`): at every odd exponent `2 * k + 1`,
complete phase cancellation gives `turanPowerSum ![1, -1] ![1, 1] (2 * k + 1) = 0`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_antipodal_odd (k : ℕ) :
    turanPowerSum ![1, -1] ![1, 1] (2 * k + 1) = 0 := by
  rw [turanPowerSum_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, one_pow]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, add_neg_cancel]

/-- On every two-element window `[m + 1, m + 2]`, the antipodal pair `z = ![1, -1]` with unit
weights `b = ![1, 1]` attains window maximum `2` (`\ref{prop:tps-low-rank-witnesses}`). -/
theorem maxWindowPowerSum_antipodal_eq_two (m : ℕ) :
    maxWindowPowerSum (by decide : 0 < 2) ![1, -1] ![1, 1] m = 2 := by
  apply le_antisymm
  · rw [maxWindowPowerSum_le_iff]
    intro ν _
    have hle := norm_turanPowerSum_unit_le (![1, -1] : Fin 2 → ℂ) ![1, 1] ?_ ν
    · rw [Fin.sum_univ_two] at hle
      norm_num at hle
      exact hle
    · intro j
      fin_cases j
      · simp
      · simp
  · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmem : 2 * k ∈ Finset.Icc (m + 1) (m + 2) := by
        rw [Finset.mem_Icc]
        omega
      have hval : ‖turanPowerSum ![1, -1] ![1, 1] (2 * k)‖ = 2 := by
        rw [turanPowerSum_antipodal_even]
        norm_num
      rw [← hval]
      exact le_maxWindowPowerSum (by decide : 0 < 2) ![1, -1] ![1, 1] m hmem
    · have hmem : 2 * (k + 1) ∈ Finset.Icc (m + 1) (m + 2) := by
        rw [Finset.mem_Icc]
        omega
      have hval : ‖turanPowerSum ![1, -1] ![1, 1] (2 * (k + 1))‖ = 2 := by
        rw [turanPowerSum_antipodal_even]
        norm_num
      rw [← hval]
      exact le_maxWindowPowerSum (by decide : 0 < 2) ![1, -1] ![1, 1] m hmem

/-- Imaginary conjugate pair (`z = ![Complex.I, -Complex.I]`, `b = ![1, 1]`): at every even
exponent `2 * k`, `turanPowerSum` evaluates to `2 * (-1) ^ k`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_imag_pair_even (k : ℕ) :
    turanPowerSum ![Complex.I, -Complex.I] ![1, 1] (2 * k) = 2 * (-1 : ℂ) ^ k := by
  rw [turanPowerSum_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  rw [pow_mul, pow_mul, neg_sq, Complex.I_sq]
  ring

/-- Imaginary conjugate pair (`z = ![Complex.I, -Complex.I]`, `b = ![1, 1]`): at every odd
exponent `2 * k + 1`, `turanPowerSum` vanishes (`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_imag_pair_odd (k : ℕ) :
    turanPowerSum ![Complex.I, -Complex.I] ![1, 1] (2 * k + 1) = 0 := by
  rw [turanPowerSum_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  rw [pow_add, pow_add, pow_mul, pow_mul, neg_sq, Complex.I_sq, pow_one, pow_one]
  ring

/-- On every two-element window `[m + 1, m + 2]`, the imaginary pair
`z = ![Complex.I, -Complex.I]` with weights `b = ![1, 1]` attains window maximum `2`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem maxWindowPowerSum_imag_pair_eq_two (m : ℕ) :
    maxWindowPowerSum (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m = 2 := by
  apply le_antisymm
  · rw [maxWindowPowerSum_le_iff]
    intro ν _
    have hle := norm_turanPowerSum_unit_le (![Complex.I, -Complex.I] : Fin 2 → ℂ) ![1, 1] ?_ ν
    · rw [Fin.sum_univ_two] at hle
      norm_num at hle
      exact hle
    · intro j
      fin_cases j
      · simp
      · simp
  · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmem : 2 * k ∈ Finset.Icc (m + 1) (m + 2) := by
        rw [Finset.mem_Icc]
        omega
      have hval : ‖turanPowerSum ![Complex.I, -Complex.I] ![1, 1] (2 * k)‖ = 2 := by
        rw [turanPowerSum_imag_pair_even, norm_mul, norm_pow]
        norm_num
      rw [← hval]
      exact le_maxWindowPowerSum (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m hmem
    · have hmem : 2 * (k + 1) ∈ Finset.Icc (m + 1) (m + 2) := by
        rw [Finset.mem_Icc]
        omega
      have hval : ‖turanPowerSum ![Complex.I, -Complex.I] ![1, 1] (2 * (k + 1))‖ = 2 := by
        rw [turanPowerSum_imag_pair_even, norm_mul, norm_pow]
        norm_num
      rw [← hval]
      exact le_maxWindowPowerSum (by decide : 0 < 2) ![Complex.I, -Complex.I] ![1, 1] m hmem

/-- Explicit primitive cube root of unity `ω = -1 / 2 + (√3 / 2) i ∈ ℂ`
(`\ref{prop:tps-low-rank-witnesses}`). -/
noncomputable def cubeRootOmega : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- `cubeRootOmega` satisfies the cyclotomic relation `1 + ω + ω ^ 2 = 0`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem cubeRootOmega_cyclotomic :
    1 + cubeRootOmega + cubeRootOmega ^ 2 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [cubeRootOmega, sq, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.zero_re]
    nlinarith [hsq]
  · simp only [cubeRootOmega, sq, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.zero_im]
    ring

/-- `cubeRootOmega` is a cube root of unity: `cubeRootOmega ^ 3 = 1`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem cubeRootOmega_pow_three :
    cubeRootOmega ^ 3 = 1 := by
  have hcyc := cubeRootOmega_cyclotomic
  calc
    cubeRootOmega ^ 3 =
        (cubeRootOmega - 1) * (1 + cubeRootOmega + cubeRootOmega ^ 2) + 1 := by ring
    _ = (cubeRootOmega - 1) * 0 + 1 := by rw [hcyc]
    _ = 1 := by ring

/-- `cubeRootOmega` is distinct from `1` (`\ref{prop:tps-low-rank-witnesses}`). -/
theorem cubeRootOmega_ne_one :
    cubeRootOmega ≠ 1 := by
  intro h
  have hre : cubeRootOmega.re = (1 : ℂ).re := congr_arg Complex.re h
  simp only [cubeRootOmega, Complex.one_re] at hre
  norm_num at hre

/-- `cubeRootOmega` has unit modulus `‖cubeRootOmega‖ = 1`
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem norm_cubeRootOmega :
    ‖cubeRootOmega‖ = 1 := by
  have hpow : ‖cubeRootOmega‖ ^ 3 = 1 := by
    rw [← norm_pow, cubeRootOmega_pow_three, norm_one]
  have hnn : 0 ≤ ‖cubeRootOmega‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖cubeRootOmega‖ - 1)]

/-- Three-node cube-roots-of-unity witness (`n = 3`, `z = ![1, ω, ω ^ 2]`, `b = ![1, 1, 1]`):
at multiples `3 * k`, the power sum equals `3`, whereas at `3 * k + 1` and `3 * k + 2` it vanishes
(`\ref{prop:tps-low-rank-witnesses}`). -/
theorem turanPowerSum_cube_roots_mod_three (k : ℕ) :
    turanPowerSum ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] (3 * k) = 3 ∧
      turanPowerSum ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] (3 * k + 1) = 0 ∧
      turanPowerSum ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] (3 * k + 2) = 0 := by
  have h3 := cubeRootOmega_pow_three
  have hcyc := cubeRootOmega_cyclotomic
  have hω3k : cubeRootOmega ^ (3 * k) = 1 := by
    rw [pow_mul, h3, one_pow]
  have hω6k : (cubeRootOmega ^ 2) ^ (3 * k) = 1 := by
    calc
      (cubeRootOmega ^ 2) ^ (3 * k) = (cubeRootOmega ^ 3) ^ (2 * k) := by ring
      _ = 1 := by rw [h3, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [turanPowerSum_fin_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, one_pow]
    rw [hω3k, hω6k]
    norm_num
  · rw [turanPowerSum_fin_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, one_pow]
    rw [pow_add, pow_add, hω3k, hω6k, one_mul, one_mul, pow_one, pow_one]
    exact hcyc
  · rw [turanPowerSum_fin_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, one_pow]
    rw [pow_add, pow_add, hω3k, hω6k, one_mul, one_mul]
    calc
      1 + cubeRootOmega ^ 2 + (cubeRootOmega ^ 2) ^ 2 =
          1 + cubeRootOmega ^ 2 + cubeRootOmega ^ 3 * cubeRootOmega := by ring
      _ = 1 + cubeRootOmega + cubeRootOmega ^ 2 := by
        rw [h3]
        ring
      _ = 0 := hcyc

/-- On every three-element window `[m + 1, m + 3]`, the cube roots of unity `![1, ω, ω ^ 2]` with
weights `![1, 1, 1]` attain window maximum `3` (`\ref{prop:tps-low-rank-witnesses}`). -/
theorem maxWindowPowerSum_cube_roots_eq_three (m : ℕ) :
    maxWindowPowerSum (by decide : 0 < 3)
      ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m = 3 := by
  apply le_antisymm
  · rw [maxWindowPowerSum_le_iff]
    intro ν _
    have hle := norm_turanPowerSum_unit_le
      (![1, cubeRootOmega, cubeRootOmega ^ 2] : Fin 3 → ℂ) ![1, 1, 1] ?_ ν
    · rw [Fin.sum_univ_three] at hle
      norm_num at hle
      exact hle
    · intro j
      fin_cases j
      · simp
      · simp [norm_cubeRootOmega]
      · simp [norm_pow, norm_cubeRootOmega]
  · let k : ℕ := (m + 3) / 3
    have hmem : 3 * k ∈ Finset.Icc (m + 1) (m + 3) := by
      rw [Finset.mem_Icc]
      omega
    have hval :
        ‖turanPowerSum ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] (3 * k)‖ = 3 := by
      rw [(turanPowerSum_cube_roots_mod_three k).1]
      norm_num
    rw [← hval]
    exact le_maxWindowPowerSum (by decide : 0 < 3)
      ![1, cubeRootOmega, cubeRootOmega ^ 2] ![1, 1, 1] m hmem

/-- Finite geometric-sum orthogonality on `Fin n`: if `w ^ n = 1` and `w ≠ 1`, then
`∑ j : Fin n, w ^ (j : ℕ) = 0` (`\ref{prop:tps-roots-of-unity}`). -/
theorem sum_geom_fin_eq_zero {n : ℕ} (w : ℂ) (hwn : w ^ n = 1) (hw1 : w ≠ 1) :
    ∑ j : Fin n, w ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k) n]
  have hmul : (∑ k ∈ Finset.range n, w ^ k) * (w - 1) = 0 := by
    rw [geom_sum_mul, hwn, sub_self]
  rcases mul_eq_zero.mp hmul with hsum | hsub
  · exact hsum
  · exact False.elim (hw1 (sub_eq_zero.mp hsub))

/-- `n`-th roots of unity evaluation at aligned exponents: if `ζ ^ ν = 1`, then
`turanPowerSum (fun j => ζ ^ j) 1 ν = n` (`\ref{prop:tps-roots-of-unity}`). -/
theorem turanPowerSum_roots_of_unity_eq_natCast {n : ℕ} (ζ : ℂ) {ν : ℕ} (hζν : ζ ^ ν = 1) :
    turanPowerSum (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) ν = (n : ℂ) := by
  rw [turanPowerSum]
  calc
    ∑ j : Fin n, (1 : ℂ) * (ζ ^ (j : ℕ)) ^ ν = ∑ j : Fin n, (ζ ^ ν) ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mul, ← pow_mul, mul_comm, pow_mul]
    _ = ∑ _j : Fin n, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hζν, one_pow]
    _ = (n : ℂ) := by
      simp

/-- **`n`-th Roots of Unity Orthogonality** (`\ref{prop:tps-roots-of-unity}`).
If `ζ ^ n = 1` and `ζ ^ ν ≠ 1`, then the unweighted `ν`-th power sum of `(ζ ^ j)_{j ∈ Fin n}`
vanishes: `turanPowerSum (fun j => ζ ^ j) 1 ν = 0`. -/
theorem turanPowerSum_roots_of_unity_eq_zero {n : ℕ} (ζ : ℂ) (hζn : ζ ^ n = 1)
    {ν : ℕ} (hζν : ζ ^ ν ≠ 1) :
    turanPowerSum (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) ν = 0 := by
  rw [turanPowerSum]
  have hrewrite :
      (∑ j : Fin n, (1 : ℂ) * (ζ ^ (j : ℕ)) ^ ν) = ∑ j : Fin n, (ζ ^ ν) ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_mul, ← pow_mul, mul_comm, pow_mul]
  rw [hrewrite]
  refine sum_geom_fin_eq_zero (ζ ^ ν) ?_ hζν
  rw [← pow_mul, mul_comm, pow_mul, hζn, one_pow]

/-- Fundamental `ν = 1` roots-of-unity cancellation: if `ζ ^ n = 1` and `ζ ≠ 1`, then
`turanPowerSum (fun j => ζ ^ j) 1 1 = 0` (`\ref{prop:tps-roots-of-unity}`). -/
theorem turanPowerSum_roots_of_unity_one_eq_zero {n : ℕ} (ζ : ℂ) (hζn : ζ ^ n = 1)
    (hζ1 : ζ ≠ 1) :
    turanPowerSum (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) 1 = 0 := by
  refine turanPowerSum_roots_of_unity_eq_zero ζ hζn ?_
  rwa [pow_one]

/-- **Window-Length Optimality via Primitive Roots of Unity** (`\ref{prop:tps-roots-of-unity}`).
If `ζ` has exact multiplicative order `n` (`ζ ^ n = 1` and `ζ ^ r ≠ 1` for `1 ≤ r ≤ n - 1`), then on
every `(n - 1)`-element block `Finset.Icc (k * n + 1) (k * n + (n - 1))`, the unweighted power sum
`turanPowerSum (fun j => ζ ^ j) 1 ν` vanishes identically, proving that the window length `n` in
Turán's theorem cannot be shortened to `n - 1`. -/
theorem turanPowerSum_roots_of_unity_short_window_zero {n : ℕ} (ζ : ℂ) (hζn : ζ ^ n = 1)
    (hprim : ∀ r ∈ Finset.Icc 1 (n - 1), ζ ^ r ≠ 1) (k : ℕ)
    {ν : ℕ} (hν : ν ∈ Finset.Icc (k * n + 1) (k * n + (n - 1))) :
    turanPowerSum (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) ν = 0 := by
  rw [Finset.mem_Icc] at hν
  let r : ℕ := ν - k * n
  have hr_mem : r ∈ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hν_eq : ν = k * n + r := by omega
  refine turanPowerSum_roots_of_unity_eq_zero ζ hζn ?_
  rw [hν_eq, mul_comm k n, pow_add, pow_mul, hζn, one_pow, one_mul]
  exact hprim r hr_mem

/-- On every full `n`-element window `[m + 1, m + n]` (`0 < n`), any `n`-th root of unity
(`ζ ^ n = 1`) with unit weights attains `maxWindowPowerSum = n`
(`\ref{prop:tps-roots-of-unity}`). -/
theorem maxWindowPowerSum_roots_of_unity_eq_natCast {n : ℕ} (hn : 0 < n) (ζ : ℂ)
    (hζn : ζ ^ n = 1) (m : ℕ) :
    maxWindowPowerSum hn (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) m = (n : ℝ) := by
  have hnorm_ζ : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ n = 1 := by
      rw [← norm_pow, hζn, norm_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn.ne' |>.mp hpow
  apply le_antisymm
  · rw [maxWindowPowerSum_le_iff]
    intro ν _
    have hle := norm_turanPowerSum_unit_le
      (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) ?_ ν
    · simpa using hle
    · intro j
      rw [norm_pow, hnorm_ζ, one_pow]
  · let q : ℕ := (m + n) / n
    have hmem : n * q ∈ Finset.Icc (m + 1) (m + n) := by
      have hmod : (m + n) % n < n := Nat.mod_lt (m + n) hn
      have hdiv : n * q + (m + n) % n = m + n := Nat.div_add_mod (m + n) n
      rw [Finset.mem_Icc]
      omega
    have hval :
        ‖turanPowerSum (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) (n * q)‖ = (n : ℝ) := by
      have hpow : ζ ^ (n * q) = 1 := by
        rw [pow_mul, hζn, one_pow]
      rw [turanPowerSum_roots_of_unity_eq_natCast ζ hpow, Complex.norm_natCast]
    rw [← hval]
    exact le_maxWindowPowerSum hn (fun j : Fin n => ζ ^ (j : ℕ)) (fun _ => 1) m hmem

/-- **Zero-Node Sharpness Witness** (`\ref{prop:tps-sharpness-witnesses}`).
For `z = ![0, 1]` and `b = ![1, 0]`, the nodes are pairwise distinct (`Function.Injective z`), the
weight vector is nonzero (`b ≠ 0`, with `∑ j, b j = 1`), yet `turanPowerSum ![0, 1] ![1, 0] ν = 0`
for every `ν ∈ Finset.Icc (m + 1) (m + 2)` and every shift `m : ℕ`, showing that `∀ j, z j ≠ 0` is
indispensable in `exists_mem_Icc_turanPowerSum_ne_zero`. -/
theorem turanPowerSum_zero_node_witness (m : ℕ) :
    Function.Injective (![0, 1] : Fin 2 → ℂ) ∧
      (![1, 0] : Fin 2 → ℂ) ≠ 0 ∧
      (∀ ν ∈ Finset.Icc (m + 1) (m + 2), turanPowerSum ![0, 1] ![1, 0] ν = 0) ∧
      maxWindowPowerSum (by decide : 0 < 2) ![0, 1] ![1, 0] m = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i
    · fin_cases j
      · rfl
      · simp at hij
    · fin_cases j
      · simp at hij
      · rfl
  · intro h0
    have hval : (![1, 0] : Fin 2 → ℂ) 0 = 0 := congr_fun h0 0
    simp at hval
  · intro ν hν
    rw [Finset.mem_Icc] at hν
    have hν0 : ν ≠ 0 := by omega
    rw [turanPowerSum_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_pow hν0, mul_zero, zero_mul, add_zero]
  · apply le_antisymm
    · rw [maxWindowPowerSum_le_iff]
      intro ν hν
      rw [Finset.mem_Icc] at hν
      have hν0 : ν ≠ 0 := by omega
      rw [turanPowerSum_fin_two]
      simp [zero_pow hν0]
    · exact maxWindowPowerSum_nonneg (by decide : 0 < 2) ![0, 1] ![1, 0] m

/-- **Duplicate-Node Sharpness Witness** (`\ref{prop:tps-sharpness-witnesses}`).
For `z = ![1, 1]` and `b = ![1, -1]`, every node is nonzero (`‖z j‖ = 1`) and the weight vector is
nonzero (`b ≠ 0`), yet `turanPowerSum ![1, 1] ![1, -1] ν = 0` for all `ν : ℕ` (in particular on
every window `Finset.Icc (m + 1) (m + 2)`), showing that `Function.Injective z` is indispensable in
`exists_mem_Icc_turanPowerSum_ne_zero`. -/
theorem turanPowerSum_dup_node_witness (m : ℕ) :
    (∀ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j ≠ 0) ∧
      (![1, -1] : Fin 2 → ℂ) ≠ 0 ∧
      (∀ ν ∈ Finset.Icc (m + 1) (m + 2), turanPowerSum ![1, 1] ![1, -1] ν = 0) ∧
      maxWindowPowerSum (by decide : 0 < 2) ![1, 1] ![1, -1] m = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp
    · simp
  · intro h0
    have hval : (![1, -1] : Fin 2 → ℂ) 0 = 0 := congr_fun h0 0
    simp at hval
  · intro ν _
    rw [turanPowerSum_fin_two]
    simp
  · apply le_antisymm
    · rw [maxWindowPowerSum_le_iff]
      intro ν _
      rw [turanPowerSum_fin_two]
      simp
    · exact maxWindowPowerSum_nonneg (by decide : 0 < 2) ![1, 1] ![1, -1] m

end TuranFirst

end
