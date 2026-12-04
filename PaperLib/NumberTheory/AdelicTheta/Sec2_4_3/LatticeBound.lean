module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.LocalRing
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.SchwartzBruhat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Lattice-Point Shell Counting and `S`-Integer Schwartz-Sum Bounds

This module provides elementary `ℤ^d` shell-counting and telescoping tail bounds and applies them
to bounded `S`-integer subsets in `NumberField.mixedEmbedding.mixedSpace K` of a number field `K`.

## Main declarations

- **Integer sup-norm, cubes, shells, and telescoping tail bounds on `ℤ^d`**:
  `intSupNorm`, `intSupNorm_eq_zero_iff`, `intCube`, `mem_intCube_iff`, `card_intCube`,
  `card_intSupNorm_le`, `intShell`, `mem_intShell_iff`, `intShell_eq_sdiff`, `card_intShell_eq`,
  `card_intShell_le`, `card_intShell_le_real`, `summable_intLattice_iff_shells`,
  `tsum_intLattice_eq_tsum_shells`, `tsum_inv_sq_tail_le`, `summable_intSupNorm_inv_pow`,
  `tsum_intSupNorm_inv_pow_le`, `tsum_intLattice_scaled_le`.
- **Bounded `S`-integer sets as bi-Lipschitz sublattices of `ℤ^[K : ℚ]`**:
  `SIntegers`, `sIntegerBoundedSet`, `mem_sIntegerBoundedSet_iff`,
  `mem_sIntegerBoundedSet_iff_mem_sLocalCompactBall`, `exists_den_mul_mem_ringOfIntegers`,
  `sIntegerToIntVec`, `sIntegerToIntVec_injective`, `sIntegerToIntVec_eq_zero_iff`,
  `exists_sIntegerToIntVec_norm_bounds`, `exists_sIntegerBoundedSet_intVec_embedding`,
  `exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne`.
- **Master Schwartz-sum bounds over `S`-integers**:
  `exists_sInteger_schwartz_small_t_bound`, `exists_sInteger_schwartz_large_t_bound`,
  `exists_sInteger_schwartz_weierstrass_majorant`.
- **Non-vacuity check**:
  `rat_empty_latticeBound_nonvacuity`.

## Source correspondence

Reusable lattice-point counting and archimedean Schwartz summation bounds supporting convergence,
small-`t` growth, rapid decay as `t → ∞`, and uniform Weierstrass majorants for `S`-local adelic
theta series.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NNReal SchwartzMap

namespace NumberField.AdelicTheta.Sec243

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Elementary `ℤ^d` shell counting and telescoping tail bounds -/

section IntLatticeCounting

/-- The integer `ℓ^∞` sup-norm `maxᵢ |mᵢ|` of an integer lattice vector `m : Fin d → ℤ`. -/
def intSupNorm {d : ℕ} (m : Fin d → ℤ) : ℕ := Finset.univ.sup fun i ↦ (m i).natAbs

/-- Each coordinate's absolute value is bounded by `intSupNorm`. -/
theorem natAbs_le_intSupNorm {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    (m i).natAbs ≤ intSupNorm m :=
  Finset.le_sup (f := fun j ↦ (m j).natAbs) (Finset.mem_univ i)

/-- `intSupNorm m ≤ R` if and only if every coordinate has `natAbs ≤ R`. -/
theorem intSupNorm_le_iff {d : ℕ} {m : Fin d → ℤ} {R : ℕ} :
    intSupNorm m ≤ R ↔ ∀ i, (m i).natAbs ≤ R := by simp [intSupNorm]

@[simp]
theorem intSupNorm_zero (d : ℕ) : intSupNorm (0 : Fin d → ℤ) = 0 := by simp [intSupNorm]

@[simp]
theorem intSupNorm_eq_zero_iff {d : ℕ} {m : Fin d → ℤ} : intSupNorm m = 0 ↔ m = 0 := by
  rw [← Nat.le_zero, intSupNorm_le_iff]; simp [funext_iff]

/-- Every nonzero integer vector has strictly positive `intSupNorm`. -/
theorem intSupNorm_pos_of_ne_zero {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) : 0 < intSupNorm m :=
  Nat.pos_of_ne_zero (mt intSupNorm_eq_zero_iff.mp hm)

/-- The closed integer cube `[-R, R]^d ⊆ ℤ^d` of sup-norm radius `R`. -/
def intCube (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

@[simp]
theorem mem_intCube_iff {d R : ℕ} {m : Fin d → ℤ} : m ∈ intCube d R ↔ intSupNorm m ≤ R := by
  rw [intCube, Fintype.mem_piFinset, intSupNorm_le_iff]
  exact forall_congr' fun i ↦ by rw [Finset.mem_Icc]; omega

/-- The integer cube `[-R, R]^d` has exact cardinality `(2 * R + 1) ^ d`. -/
theorem card_intCube (d R : ℕ) : (intCube d R).card = (2 * R + 1) ^ d := by
  rw [intCube, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  simp [hcard]

/-- The integer cubes `intCube d R` are monotone in the radius `R`. -/
theorem intCube_mono {d : ℕ} : Monotone (intCube d) := fun _ _ hR _ hm ↦
  mem_intCube_iff.mpr ((mem_intCube_iff.mp hm).trans hR)

/-- The number of integer vectors in `ℤ^d` with `intSupNorm m ≤ R` is at most `(2 * R + 1) ^ d`. -/
theorem card_intSupNorm_le (d R : ℕ) :
    Nat.card {m : Fin d → ℤ // intSupNorm m ≤ R} ≤ (2 * R + 1) ^ d := by
  have heq : {m : Fin d → ℤ // intSupNorm m ≤ R} ≃ (intCube d R) :=
    Equiv.subtypeEquivRight fun _ ↦ mem_intCube_iff.symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, card_intCube]

/-- The integer shell of vectors in `ℤ^d` with exact sup-norm `r`. -/
def intShell (d r : ℕ) : Finset (Fin d → ℤ) := (intCube d r).filter fun m ↦ intSupNorm m = r

@[simp]
theorem mem_intShell_iff {d r : ℕ} {m : Fin d → ℤ} : m ∈ intShell d r ↔ intSupNorm m = r := by
  rw [intShell, Finset.mem_filter, mem_intCube_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- For `r ≥ 1`, `intShell d r` equals the set difference `intCube d r \ intCube d (r - 1)`. -/
theorem intShell_eq_sdiff {d r : ℕ} (hr : 1 ≤ r) :
    intShell d r = intCube d r \ intCube d (r - 1) := by
  ext m; simp only [mem_intShell_iff, Finset.mem_sdiff, mem_intCube_iff]; omega

/-- Exact cardinality of the shell `intShell d r` for `r ≥ 1`. -/
theorem card_intShell_eq {d r : ℕ} (hr : 1 ≤ r) :
    (intShell d r).card = (2 * r + 1) ^ d - (2 * (r - 1) + 1) ^ d := by
  rw [intShell_eq_sdiff hr, Finset.card_sdiff_of_subset (intCube_mono (Nat.sub_le r 1)),
    card_intCube, card_intCube]

private lemma nat_pow_le_add_sub_mul_pow {a b : ℕ} (hba : b ≤ a) (n : ℕ) :
    a ^ (n + 1) ≤ b ^ (n + 1) + (a - b) * (n + 1) * a ^ n := by
  induction n with
  | zero => simp only [zero_add, pow_one, mul_one, pow_zero]; omega
  | succ n ih =>
    have hpow : b ^ (n + 1) ≤ a ^ (n + 1) := Nat.pow_le_pow_left hba (n + 1)
    have hba_eq : b ^ (n + 1) * a = b ^ (n + 2) + b ^ (n + 1) * (a - b) := by
      calc b ^ (n + 1) * a = b ^ (n + 1) * (b + (a - b)) := by rw [Nat.add_sub_of_le hba]
        _ = b ^ (n + 2) + b ^ (n + 1) * (a - b) := by rw [mul_add]; ring
    calc a ^ (n + 2) = a ^ (n + 1) * a := pow_succ a (n + 1)
      _ ≤ (b ^ (n + 1) + (a - b) * (n + 1) * a ^ n) * a := Nat.mul_le_mul_right a ih
      _ = b ^ (n + 1) * a + (a - b) * (n + 1) * a ^ (n + 1) := by ring
      _ = b ^ (n + 2) + b ^ (n + 1) * (a - b) + (a - b) * (n + 1) * a ^ (n + 1) := by rw [hba_eq]
      _ ≤ b ^ (n + 2) + a ^ (n + 1) * (a - b) + (a - b) * (n + 1) * a ^ (n + 1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpow) _) _
      _ = b ^ (n + 2) + (a - b) * (n + 2) * a ^ (n + 1) := by ring

/-- Upper bound on the shell cardinality: `(intShell d r).card ≤ 2 * d * (2 * r + 1) ^ (d - 1)`
for `d ≥ 1` and `r ≥ 1`. -/
theorem card_intShell_le {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r) :
    (intShell d r).card ≤ 2 * d * (2 * r + 1) ^ (d - 1) := by
  rw [card_intShell_eq hr]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hle := nat_pow_le_add_sub_mul_pow (a := 2 * r + 1) (b := 2 * (r - 1) + 1) (by omega) n
  rw [show (2 * r + 1) - (2 * (r - 1) + 1) = 2 by omega] at hle
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    Nat.sub_le_of_le_add (hle.trans_eq (Nat.add_comm _ _))

/-- Real-valued shell cardinality bound: `((intShell d r).card : ℝ) ≤ 2 * d * 3^(d - 1) * r^(d - 1)`
for `d ≥ 1` and `r ≥ 1`. -/
theorem card_intShell_le_real {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r) :
    ((intShell d r).card : ℝ) ≤ 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (r : ℝ) ^ (d - 1) := by
  have hnat : (intShell d r).card ≤ 2 * d * 3 ^ (d - 1) * r ^ (d - 1) :=
    (card_intShell_le hd hr).trans <|
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 * r + 1 ≤ 3 * r by omega) _)).trans_eq
        (by rw [mul_pow]; ring)
  exact_mod_cast hnat

private def nonzeroIntLatticeShellEquiv (d : ℕ) :
    {m : Fin d → ℤ // m ≠ 0} ≃ Σ n : ℕ, {m : Fin d → ℤ // m ∈ intShell d (n + 1)} where
  toFun m := ⟨intSupNorm m.1 - 1, ⟨m.1, by
    rw [mem_intShell_iff, Nat.sub_add_cancel (intSupNorm_pos_of_ne_zero m.2)]⟩⟩
  invFun p := ⟨p.2.1, fun h0 ↦ by
    have hm := mem_intShell_iff.mp p.2.2; rw [h0, intSupNorm_zero] at hm; omega⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨n, ⟨m, hm⟩⟩
    have hmr : intSupNorm m = n + 1 := mem_intShell_iff.mp hm
    refine Sigma.ext (by simp [hmr]) (heq_of_eqRec_eq (by simp [hmr]) (Subtype.ext ?_))
    have hEq : intSupNorm m - 1 = n := by omega
    cases hEq; rfl

/-- A nonnegative function on `ℤ^d \ {0}` is summable if and only if its shell sums over
`intShell d (n + 1)` are summable over `n : ℕ`. -/
theorem summable_intLattice_iff_shells {d : ℕ} {g : (Fin d → ℤ) → ℝ} (hg : ∀ m, 0 ≤ g m) :
    Summable (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ g m.1) ↔
      Summable (fun n : ℕ ↦ ∑ m ∈ intShell d (n + 1), g m) := by
  rw [← (nonzeroIntLatticeShellEquiv d).symm.summable_iff]
  change Summable (fun p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ intShell d (n + 1)} ↦ g p.2.1) ↔ _
  rw [summable_sigma_of_nonneg
    (f := fun p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ intShell d (n + 1)} ↦ g p.2.1)
    fun p ↦ hg p.2.1]
  have hfin : ∀ n : ℕ, Summable fun m : {m : Fin d → ℤ // m ∈ intShell d (n + 1)} ↦ g m.1 :=
    fun _ ↦ (hasSum_fintype _).summable
  simp only [hfin, forall_const, true_and]
  rw [show (fun n : ℕ ↦ ∑' m : {m : Fin d → ℤ // m ∈ intShell d (n + 1)}, g m.1) =
      fun n : ℕ ↦ ∑ m ∈ intShell d (n + 1), g m from funext fun n ↦ by
    rw [tsum_fintype, Finset.sum_coe_sort (intShell d (n + 1)) g]]

/-- Grouping the sum of a nonnegative function on `ℤ^d \ {0}` into concentric sup-norm shells. -/
theorem tsum_intLattice_eq_tsum_shells {d : ℕ} {g : (Fin d → ℤ) → ℝ} (hg : ∀ m, 0 ≤ g m) :
    ∑' m : {m : Fin d → ℤ // m ≠ 0}, g m.1 = ∑' n : ℕ, ∑ m ∈ intShell d (n + 1), g m := by
  by_cases hsum : Summable (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ g m.1)
  · rw [← (nonzeroIntLatticeShellEquiv d).symm.tsum_eq]
    have hsig : Summable (fun p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ intShell d (n + 1)} ↦
        g p.2.1) := (nonzeroIntLatticeShellEquiv d).symm.summable_iff.mpr hsum
    change ∑' p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ intShell d (n + 1)}, g p.2.1 = _
    rw [hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    exact tsum_congr fun n ↦ by rw [tsum_fintype, Finset.sum_coe_sort (intShell d (n + 1)) g]
  · rw [tsum_eq_zero_of_not_summable hsum,
      tsum_eq_zero_of_not_summable (mt (summable_intLattice_iff_shells hg).mpr hsum)]

private lemma inv_sq_le_inv_sub_inv {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) ^ 2)⁻¹ ≤ ((r - 1 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹ := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmul : ((r - 1 : ℕ) : ℝ) * (r : ℝ) ≤ (r : ℝ) ^ 2 := by rw [hcast, sq]; nlinarith
  have h2 : (((r - 1 : ℕ) : ℝ) * (r : ℝ))⁻¹ = ((r - 1 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹ := by
    rw [hcast]
    have hne0 : (r : ℝ) ≠ 0 := hr0.ne'
    have hne1 : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  exact (inv_anti₀ (mul_pos hr1 hr0) hmul).trans_eq h2

private lemma tsum_inv_sq_shift_le {M : ℕ} (hM : 2 ≤ M) :
    ∑' n : ℕ, (((M + n : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / (M : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have hsum_le : ∑ n ∈ Finset.range N, (((M + n : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.range N, (((M - 1 + n : ℕ) : ℝ)⁻¹ - ((M - 1 + (n + 1) : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hle := inv_sq_le_inv_sub_inv (r := M - 1 + (n + 1)) (by omega)
    rw [show M - 1 + (n + 1) - 1 = M - 1 + n by omega] at hle
    exact (by congr 3; omega : (((M + n : ℕ) : ℝ) ^ 2)⁻¹ =
      (((M - 1 + (n + 1) : ℕ) : ℝ) ^ 2)⁻¹).trans_le hle
  have htele : ∑ n ∈ Finset.range N, (((M - 1 + n : ℕ) : ℝ)⁻¹ - ((M - 1 + (n + 1) : ℕ) : ℝ)⁻¹) =
      ((M - 1 : ℕ) : ℝ)⁻¹ - ((M - 1 + N : ℕ) : ℝ)⁻¹ := by
    simpa [Nat.add_zero] using Finset.sum_range_sub' (fun n : ℕ ↦ ((M - 1 + n : ℕ) : ℝ)⁻¹) N
  have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf : ((M - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / (M : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hM1 (by positivity)]
    have hreal : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show M ≤ 2 * (M - 1) by omega)
    linarith
  exact (hsum_le.trans_eq htele).trans ((sub_le_self _ (by positivity)).trans hhalf)

/-- **Telescoping tail bound for `∑ r⁻²`**: for `M ≥ 2`, `∑_{r ≥ M} r⁻² ≤ 2 / M`. -/
theorem tsum_inv_sq_tail_le (M : ℕ) (hM : 2 ≤ M) :
    ∑' r : {r : ℕ // M ≤ r}, ((r.1 : ℝ) ^ 2)⁻¹ ≤ 2 / (M : ℝ) := by
  let e : ℕ ≃ {r : ℕ // M ≤ r} :=
    ⟨fun n ↦ ⟨M + n, Nat.le_add_right M n⟩, fun r ↦ r.1 - M,
      fun n ↦ by dsimp; omega, fun r ↦ Subtype.ext (Nat.add_sub_of_le r.2)⟩
  rw [← e.tsum_eq]; exact tsum_inv_sq_shift_le hM

private lemma summable_inv_sq_shift (M : ℕ) : Summable fun n : ℕ ↦ (((M + n : ℕ) : ℝ) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
  simpa only [Nat.add_comm] using (summable_nat_add_iff M).mpr h

private lemma tsum_inv_sq_succ_le_two : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsum : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    simpa only [Nat.add_comm] using summable_inv_sq_shift 1
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have htail : ∑' i : ℕ, (((i + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / (2 : ℝ) := by
    rw [show (fun i : ℕ ↦ (((i + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        fun i : ℕ ↦ (((2 + i : ℕ) : ℝ) ^ 2)⁻¹ from funext fun i ↦ by congr 3; omega]
    exact tsum_inv_sq_shift_le (M := 2) le_rfl
  norm_num at htail ⊢; linarith

private lemma shell_inv_pow_sum_le {d k : ℕ} (hd : 0 < d) (hk : d + 1 ≤ k) (n : ℕ) :
    ∑ m ∈ intShell d (n + 1), ((intSupNorm m : ℝ) ^ k)⁻¹ ≤
      (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [Finset.sum_congr rfl fun m hm ↦ by rw [mem_intShell_iff.mp hm], Finset.sum_const,
    nsmul_eq_mul]
  have hr1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hrpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hinv_le : (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ (((n + 1 : ℕ) : ℝ) ^ (d - 1 + 2))⁻¹ :=
    inv_anti₀ (pow_pos hrpos _) (pow_le_pow_right₀ hr1 (by omega))
  refine (mul_le_mul (card_intShell_le_real hd (Nat.succ_le_succ (Nat.zero_le n))) hinv_le
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add, mul_inv]; have hne : ((n + 1 : ℕ) : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hrpos _).ne'
  field_simp

/-- For `d ≥ 1` and `k ≥ d + 1`, the inverse-power lattice series `∑_{m ∈ ℤ^d \ {0}} ‖m‖_∞⁻ᵏ` is
summable. -/
theorem summable_intSupNorm_inv_pow {d k : ℕ} (hd : 0 < d) (hk : d + 1 ≤ k) :
    Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦ ((intSupNorm m.1 : ℝ) ^ k)⁻¹ := by
  rw [summable_intLattice_iff_shells (g := fun m : Fin d → ℤ ↦ ((intSupNorm m : ℝ) ^ k)⁻¹)
    fun _ ↦ by positivity]
  have hsum : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    simpa only [Nat.add_comm] using summable_inv_sq_shift 1
  exact Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (shell_inv_pow_sum_le hd hk) (hsum.mul_left _)

/-- Explicit upper bound on the inverse-power lattice series on `ℤ^d \ {0}` for `k ≥ d + 1`. -/
theorem tsum_intSupNorm_inv_pow_le {d k : ℕ} (hd : 0 < d) (hk : d + 1 ≤ k) :
    ∑' m : {m : Fin d → ℤ // m ≠ 0}, ((intSupNorm m.1 : ℝ) ^ k)⁻¹ ≤
      4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) := by
  rw [tsum_intLattice_eq_tsum_shells (g := fun m : Fin d → ℤ ↦ ((intSupNorm m : ℝ) ^ k)⁻¹)
    fun _ ↦ by positivity]
  have hsum_shell : Summable fun n : ℕ ↦ ∑ m ∈ intShell d (n + 1), ((intSupNorm m : ℝ) ^ k)⁻¹ :=
    (summable_intLattice_iff_shells (g := fun m : Fin d → ℤ ↦ ((intSupNorm m : ℝ) ^ k)⁻¹)
      fun _ ↦ by positivity).mp (summable_intSupNorm_inv_pow hd hk)
  have hsum_sq : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    simpa only [Nat.add_comm] using summable_inv_sq_shift 1
  calc ∑' n : ℕ, ∑ m ∈ intShell d (n + 1), ((intSupNorm m : ℝ) ^ k)⁻¹
      ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        (hsum_shell.tsum_le_tsum (shell_inv_pow_sum_le hd hk) (hsum_sq.mul_left _)).trans_eq
          tsum_mul_left
    _ ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * 2 :=
        mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le_two (by positivity)
    _ = 4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) := by ring

private lemma sum_range_intShell_le {d K : ℕ} {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {g : (Fin d → ℤ) → ℝ} (hg₀ : ∀ m, m ≠ 0 → g m ≤ A₀) :
    ∑ n ∈ Finset.range K, ∑ m ∈ intShell d (n + 1), g m ≤ ((2 * K + 1 : ℕ) : ℝ) ^ d * A₀ := by
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) fun n ↦ intShell d (n + 1) := by
    intro i _ j _ hij
    change Disjoint (intShell d (i + 1)) (intShell d (j + 1))
    rw [Finset.disjoint_left]
    intro m hmi hmj
    exact hij (by have := mem_intShell_iff.mp hmi; have := mem_intShell_iff.mp hmj; omega)
  have hsub : (Finset.range K).biUnion (fun n ↦ intShell d (n + 1)) ⊆ intCube d K := by
    intro m hm; obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm
    rw [mem_intCube_iff, mem_intShell_iff.mp hmn]; exact Finset.mem_range.mp hn
  have hcard : ∑ n ∈ Finset.range K, ((intShell d (n + 1)).card : ℝ) ≤
      ((2 * K + 1 : ℕ) : ℝ) ^ d := by
    have hnat : ∑ n ∈ Finset.range K, (intShell d (n + 1)).card ≤ (2 * K + 1) ^ d := by
      rw [← Finset.card_biUnion hdisj, ← card_intCube d K]; exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hsum : ∑ n ∈ Finset.range K, ∑ m ∈ intShell d (n + 1), g m ≤
      (∑ n ∈ Finset.range K, ((intShell d (n + 1)).card : ℝ)) * A₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun m hm ↦ hg₀ m fun h0 ↦ by
      have := mem_intShell_iff.mp hm; rw [h0, intSupNorm_zero] at this; omega
  exact hsum.trans (mul_le_mul_of_nonneg_right hcard hA₀)

private lemma shell_scaled_tail_term_le {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {c₀ A₁ R : ℝ} (hc₀ : 0 < c₀) (hA₁ : 0 ≤ A₁) (hR : 0 < R) {g : (Fin d → ℤ) → ℝ}
    (hg₁ : ∀ m, m ≠ 0 → g m ≤ A₁ / (R⁻¹ * c₀ * (intSupNorm m : ℝ)) ^ (d + 1)) :
    ∑ m ∈ intShell d r, g m ≤
      (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * A₁ * R ^ (d + 1) / c₀ ^ (d + 1)) * ((r : ℝ) ^ 2)⁻¹ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hpt : ∀ m ∈ intShell d r,
      g m ≤ (A₁ * R ^ (d + 1) / c₀ ^ (d + 1)) * ((r : ℝ) ^ (d + 1))⁻¹ := by
    intro m hm
    have hmr : intSupNorm m = r := mem_intShell_iff.mp hm
    have h1 := hg₁ m fun h0 ↦ by rw [h0, intSupNorm_zero] at hmr; omega
    rw [hmr, mul_pow, mul_pow, inv_pow] at h1
    refine h1.trans_eq ?_
    have hRne : R ^ (d + 1) ≠ 0 := (pow_pos hR _).ne'
    have hcne : c₀ ^ (d + 1) ≠ 0 := (pow_pos hc₀ _).ne'
    have hrne : (r : ℝ) ^ (d + 1) ≠ 0 := (pow_pos hr_pos _).ne'
    field_simp
  have hsum_m : ∑ m ∈ intShell d r, g m ≤
      ((intShell d r).card : ℝ) * ((A₁ * R ^ (d + 1) / c₀ ^ (d + 1)) * ((r : ℝ) ^ (d + 1))⁻¹) :=
    (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hpow_eq : (r : ℝ) ^ (d + 1) = (r : ℝ) ^ (d - 1) * (r : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  refine (hsum_m.trans (mul_le_mul_of_nonneg_right (card_intShell_le_real hd hr)
    (by positivity))).trans_eq ?_
  rw [hpow_eq, mul_inv]
  have hne : (r : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hr_pos _).ne'
  field_simp

/-- **Scaled lattice-point counting bound on `ℤ^d`**: for `0 < t ≤ 1`, if a nonnegative function
`g` on `ℤ^d` satisfies both `g m ≤ A₀` and `g m ≤ A₁ / (t^(1/d) * c₀ * ‖m‖_∞)^(d + 1)` on
`ℤ^d \ {0}`, then `g` is summable on `ℤ^d \ {0}` and
`t * ∑_{m ≠ 0} g m ≤ 3^d * A₀ + (4 * d * 3^(d - 1) / c₀^(d + 1)) * A₁`. -/
theorem tsum_intLattice_scaled_le {d : ℕ} (hd : 0 < d) {c₀ A₀ A₁ t : ℝ}
    (hc₀ : 0 < c₀) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (ht0 : 0 < t) (ht1 : t ≤ 1)
    {g : (Fin d → ℤ) → ℝ} (hg_nonneg : ∀ m, 0 ≤ g m)
    (hg₀ : ∀ m, m ≠ 0 → g m ≤ A₀)
    (hg₁ : ∀ m, m ≠ 0 → g m ≤ A₁ / (t ^ (d : ℝ)⁻¹ * c₀ * (intSupNorm m : ℝ)) ^ (d + 1)) :
    Summable (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ g m.1) ∧
      t * ∑' m : {m : Fin d → ℤ // m ≠ 0}, g m.1 ≤
        (3 : ℝ) ^ d * A₀ + (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) / c₀ ^ (d + 1)) * A₁ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have htd_pos : 0 < t ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos ht0 _
  have hg_sum : Summable (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ g m.1) :=
    Summable.of_nonneg_of_le (fun m ↦ hg_nonneg m.1) (fun m ↦ by
      have h := hg₁ m.1 m.2; rwa [mul_pow, div_mul_eq_div_div, div_eq_mul_inv] at h)
      ((summable_intSupNorm_inv_pow hd le_rfl).mul_left (A₁ / (t ^ (d : ℝ)⁻¹ * c₀) ^ (d + 1)))
  refine ⟨hg_sum, ?_⟩
  set R : ℝ := t ^ (-(d : ℝ)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht0 _
  have hR_eq : R = (t ^ (d : ℝ)⁻¹)⁻¹ := Real.rpow_neg ht0.le _
  have hR_inv : R⁻¹ = t ^ (d : ℝ)⁻¹ := by rw [hR_eq, inv_inv]
  have hR_ge_one : 1 ≤ R :=
    hR_eq ▸ (one_le_inv₀ htd_pos).mpr (Real.rpow_le_one ht0.le ht1 (by positivity))
  have hR_pow_d : R ^ d = t⁻¹ := by
    calc R ^ d = (t ^ (-(d : ℝ)⁻¹)) ^ (d : ℝ) := (Real.rpow_natCast R d).symm
      _ = t ^ (-(d : ℝ)⁻¹ * (d : ℝ)) := (Real.rpow_mul ht0.le _ _).symm
      _ = t ^ (-1 : ℝ) := by congr 1; field_simp
      _ = t⁻¹ := Real.rpow_neg_one t
  set K : ℕ := Nat.floor R
  set M : ℕ := K + 1
  have hK_ge_one : 1 ≤ K := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ R by simpa using hR_ge_one)
  have hK_le_R : (K : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_lt_M : R < (M : ℝ) := by
    simpa only [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one R
  have hsum_shells : Summable fun n : ℕ ↦ ∑ m ∈ intShell d (n + 1), g m :=
    (summable_intLattice_iff_shells hg_nonneg).mp hg_sum
  rw [tsum_intLattice_eq_tsum_shells hg_nonneg, ← hsum_shells.sum_add_tsum_nat_add K]
  have hinner : ∑ n ∈ Finset.range K, ∑ m ∈ intShell d (n + 1), g m ≤ (3 : ℝ) ^ d * t⁻¹ * A₀ := by
    have hcube : ((2 * K + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * t⁻¹ :=
      (pow_le_pow_left₀ (by positivity) (show ((2 * K + 1 : ℕ) : ℝ) ≤ 3 * R by push_cast; linarith)
        d).trans_eq (by rw [mul_pow, hR_pow_d])
    exact (sum_range_intShell_le hA₀ hg₀).trans (mul_le_mul_of_nonneg_right hcube hA₀)
  have houter : ∑' n : ℕ, ∑ m ∈ intShell d (n + K + 1), g m ≤
      (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) / c₀ ^ (d + 1)) * A₁ * t⁻¹ := by
    let Ctail : ℝ := 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * A₁ * R ^ (d + 1) / c₀ ^ (d + 1)
    have hterm : ∀ n : ℕ, ∑ m ∈ intShell d (n + K + 1), g m ≤
        Ctail * (((M + n : ℕ) : ℝ) ^ 2)⁻¹ := fun n ↦ by
      rw [show n + K + 1 = M + n by omega]
      exact shell_scaled_tail_term_le hd (by omega) hc₀ hA₁ hR_pos
        fun m hm ↦ by simpa only [hR_inv] using hg₁ m hm
    have hsum_tail : Summable fun n : ℕ ↦ ∑ m ∈ intShell d (n + K + 1), g m := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff K).mpr hsum_shells
    have hRM : R ^ (d + 1) / (M : ℝ) ≤ t⁻¹ := by
      rw [pow_succ, mul_div_assoc, hR_pow_d]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hR_lt_M.le)
    calc ∑' n : ℕ, ∑ m ∈ intShell d (n + K + 1), g m
        ≤ ∑' n : ℕ, Ctail * (((M + n : ℕ) : ℝ) ^ 2)⁻¹ :=
          hsum_tail.tsum_le_tsum hterm ((summable_inv_sq_shift M).mul_left Ctail)
      _ = Ctail * ∑' n : ℕ, (((M + n : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ Ctail * (2 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le (by omega)) (by positivity)
      _ = (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) / c₀ ^ (d + 1)) * A₁ * (R ^ (d + 1) / (M : ℝ)) := by
          dsimp only [Ctail]; ring
      _ ≤ (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) / c₀ ^ (d + 1)) * A₁ * t⁻¹ :=
          mul_le_mul_of_nonneg_left hRM (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hinner houter) ht0.le).trans_eq ?_
  have htne : t ≠ 0 := ht0.ne'; field_simp

end IntLatticeCounting

/-! ### Section 2: `S`-integer bounded subsets as bi-Lipschitz sublattices of `ℤ^[K : ℚ]` -/

section SIntegerLattice

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The `𝓞 K`-subalgebra of `S`-integers of a number field `K`. -/
abbrev SIntegers : Subalgebra (𝓞 K) K :=
  (S : Set (HeightOneSpectrum (𝓞 K))).integer K

/-- The subset of `S`-integers of `K` whose `v`-adic valuation is at most `WithZero.exp M` at
every place `v ∈ S`. -/
def sIntegerBoundedSet (M : ℕ) : Set K :=
  {α : K | α ∈ SIntegers K S ∧
    ∀ v : S, Valued.v (algebraMap K (v.1.adicCompletion K) α) ≤ WithZero.exp (M : ℤ)}

section

variable {K S}

@[simp]
theorem mem_sIntegerBoundedSet_iff {M : ℕ} {α : K} :
    α ∈ sIntegerBoundedSet K S M ↔
      α ∈ SIntegers K S ∧
      ∀ v : S, Valued.v (algebraMap K (v.1.adicCompletion K) α) ≤ WithZero.exp (M : ℤ) :=
  Iff.rfl

/-- Membership in `sIntegerBoundedSet K S M` expressed via `sLocalCompactBall K S M`. -/
theorem mem_sIntegerBoundedSet_iff_mem_sLocalCompactBall {M : ℕ} {α : K} :
    α ∈ sIntegerBoundedSet K S M ↔
      α ∈ SIntegers K S ∧
      (fun v : S ↦ algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S M :=
  Iff.rfl

end

/-- Zero belongs to `sIntegerBoundedSet K S M` for every `M`. -/
theorem zero_mem_sIntegerBoundedSet (M : ℕ) : (0 : K) ∈ sIntegerBoundedSet K S M :=
  ⟨(SIntegers K S).zero_mem, fun _ ↦ by simp⟩

/-- Every algebraic integer of `K` belongs to `sIntegerBoundedSet K S M` for every `M`. -/
theorem algebraMap_mem_sIntegerBoundedSet (M : ℕ) (a : 𝓞 K) :
    algebraMap (𝓞 K) K a ∈ sIntegerBoundedSet K S M := by
  refine ⟨(SIntegers K S).algebraMap_mem a, fun v ↦ ?_⟩
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (v.1.valuation_le_one a).trans
    (by simpa only [WithZero.exp_zero] using WithZero.exp_le_exp.mpr (Int.natCast_nonneg M))

/-- The sets `sIntegerBoundedSet K S M` are monotone in `M`. -/
theorem sIntegerBoundedSet_mono : Monotone (sIntegerBoundedSet K S) := fun _ _ hM _ hα ↦
  ⟨hα.1, fun v ↦ (hα.2 v).trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr hM))⟩

private lemma withZero_exp_neg_one_pow (M : ℕ) :
    (WithZero.exp (-1 : ℤ)) ^ M = WithZero.exp (-(M : ℤ)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ, ih, ← WithZero.exp_add]; congr 1; omega

/-- **Common denominator lemma**: for every `M : ℕ`, there exists a nonzero algebraic integer
`D : 𝓞 K` clearing all denominators in `sIntegerBoundedSet K S M` simultaneously. -/
theorem exists_den_mul_mem_ringOfIntegers (M : ℕ) :
    ∃ D : 𝓞 K, D ≠ 0 ∧ ∀ α ∈ sIntegerBoundedSet K S M,
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K D * α := by
  classical
  choose π hπ using fun v : HeightOneSpectrum (𝓞 K) ↦ v.intValuation_exists_uniformizer
  have hπ_ne : ∀ v : HeightOneSpectrum (𝓞 K), π v ≠ 0 := fun v h0 ↦ by
    have hv := hπ v; rw [h0, Valuation.map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  let D : 𝓞 K := ∏ v ∈ S, (π v) ^ M
  refine ⟨D, Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero M (hπ_ne v), fun α hα ↦ ?_⟩
  refine RingHom.mem_range.mp <|
    HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (algebraMap (𝓞 K) K D * α)
      fun w ↦ ?_
  rw [map_mul]
  by_cases hw : w ∈ S
  · have hD_split : D = (π w) ^ M * ∏ v ∈ S.erase w, (π v) ^ M :=
      (Finset.mul_prod_erase S (fun v ↦ (π v) ^ M) hw).symm
    have hval_D : w.valuation K (algebraMap (𝓞 K) K D) ≤ WithZero.exp (-(M : ℤ)) := by
      rw [hD_split, map_mul, map_pow, map_mul, map_pow, w.valuation_of_algebraMap, hπ w,
        withZero_exp_neg_one_pow M]
      exact mul_le_of_le_one_right' (w.valuation_le_one _)
    have hval_α : w.valuation K α ≤ WithZero.exp (M : ℤ) := by
      have h := hα.2 ⟨w, hw⟩
      rwa [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h
    exact (mul_le_mul' hval_D hval_α).trans_eq
      (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
  · exact mul_le_one' (w.valuation_le_one D) (hα.1 w hw)

private def sIntegerCommonDen (M : ℕ) : 𝓞 K := (exists_den_mul_mem_ringOfIntegers K S M).choose

private lemma sIntegerCommonDen_ne_zero (M : ℕ) : sIntegerCommonDen K S M ≠ 0 :=
  (exists_den_mul_mem_ringOfIntegers K S M).choose_spec.1

private def sIntegerClearedInt (M : ℕ) (α : {α : K // α ∈ sIntegerBoundedSet K S M}) : 𝓞 K :=
  ((exists_den_mul_mem_ringOfIntegers K S M).choose_spec.2 α.1 α.2).choose

private lemma algebraMap_sIntegerClearedInt (M : ℕ)
    (α : {α : K // α ∈ sIntegerBoundedSet K S M}) :
    algebraMap (𝓞 K) K (sIntegerClearedInt K S M α) =
      algebraMap (𝓞 K) K (sIntegerCommonDen K S M) * α.1 :=
  ((exists_den_mul_mem_ringOfIntegers K S M).choose_spec.2 α.1 α.2).choose_spec

private def latticeIndexEquivFin :
    Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin (Module.finrank ℚ K) :=
  Fintype.equivFinOfCardEq <| by rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]

/-- Explicit coordinate injection from `sIntegerBoundedSet K S M` into `ℤ^[K : ℚ]`, obtained by
clearing denominators with a fixed nonzero common denominator `D : 𝓞 K` and expanding in the
integral basis of `𝓞 K`. -/
def sIntegerToIntVec (M : ℕ) (α : {α : K // α ∈ sIntegerBoundedSet K S M}) :
    Fin (Module.finrank ℚ K) → ℤ :=
  fun j ↦ (RingOfIntegers.basis K).repr (sIntegerClearedInt K S M α)
    ((latticeIndexEquivFin K).symm j)

/-- `sIntegerToIntVec K S M` is injective. -/
theorem sIntegerToIntVec_injective (M : ℕ) : Function.Injective (sIntegerToIntVec K S M) := by
  intro α β hαβ
  have hrepr : (RingOfIntegers.basis K).repr (sIntegerClearedInt K S M α) =
      (RingOfIntegers.basis K).repr (sIntegerClearedInt K S M β) := by
    ext i; simpa only [sIntegerToIntVec, Equiv.symm_apply_apply] using
      congrFun hαβ (latticeIndexEquivFin K i)
  have hint := (RingOfIntegers.basis K).repr.injective hrepr
  have hmul : algebraMap (𝓞 K) K (sIntegerCommonDen K S M) * α.1 =
      algebraMap (𝓞 K) K (sIntegerCommonDen K S M) * β.1 := by
    rw [← algebraMap_sIntegerClearedInt K S M α, ← algebraMap_sIntegerClearedInt K S M β, hint]
  have hDne : algebraMap (𝓞 K) K (sIntegerCommonDen K S M) ≠ 0 :=
    mt RingOfIntegers.coe_eq_zero_iff.mp (sIntegerCommonDen_ne_zero K S M)
  exact Subtype.ext (mul_left_cancel₀ hDne hmul)

/-- `sIntegerToIntVec K S M` maps an element to `0` if and only if the element is `0`. -/
theorem sIntegerToIntVec_eq_zero_iff (M : ℕ) (α : {α : K // α ∈ sIntegerBoundedSet K S M}) :
    sIntegerToIntVec K S M α = 0 ↔ α.1 = 0 := by
  have hDne : algebraMap (𝓞 K) K (sIntegerCommonDen K S M) ≠ 0 :=
    mt RingOfIntegers.coe_eq_zero_iff.mp (sIntegerCommonDen_ne_zero K S M)
  constructor
  · intro h0
    have hrepr : (RingOfIntegers.basis K).repr (sIntegerClearedInt K S M α) = 0 := by
      ext i; have h := congrFun h0 (latticeIndexEquivFin K i)
      simp only [sIntegerToIntVec, Equiv.symm_apply_apply, Pi.zero_apply] at h; simpa using h
    have hint : sIntegerClearedInt K S M α = 0 :=
      (RingOfIntegers.basis K).repr.injective (by simpa using hrepr)
    have hmul := algebraMap_sIntegerClearedInt K S M α; rw [hint, map_zero] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left hDne
  · intro hα
    have hmul := algebraMap_sIntegerClearedInt K S M α; rw [hα, mul_zero] at hmul
    have hint : sIntegerClearedInt K S M α = 0 := RingOfIntegers.coe_eq_zero_iff.mp hmul
    funext j; simp [sIntegerToIntVec, hint]

variable {K} in
private lemma norm_mul_le_mixedSpace (x y : mixedSpace K) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace, mixedEmbedding.norm_eq_sup'_normAtPlace,
    mixedEmbedding.norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
  intro w hw; rw [map_mul]
  exact mul_le_mul (Finset.le_sup' (f := fun v : InfinitePlace K ↦ normAtPlace v x) hw)
    (Finset.le_sup' (f := fun v : InfinitePlace K ↦ normAtPlace v y) hw) (normAtPlace_nonneg w y)
    ((normAtPlace_nonneg w x).trans
      (Finset.le_sup' (f := fun v : InfinitePlace K ↦ normAtPlace v x) hw))

private lemma finset_sup_natCast_nnreal {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (s.sup fun i ↦ (f i : ℝ≥0)) = ((s.sup f : ℕ) : ℝ≥0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sup_insert, ih, Nat.cast_max]

private lemma norm_intVec_coe_eq_intSupNorm {d : ℕ} (m : Fin d → ℤ) :
    ‖(fun j : Fin d ↦ (m j : ℝ))‖ = (intSupNorm m : ℝ) := by
  rw [Pi.norm_def, intSupNorm]
  have hcoord : ∀ j : Fin d, ‖(m j : ℝ)‖₊ = ((m j).natAbs : ℝ≥0) := fun j ↦ by
    apply NNReal.eq
    rw [coe_nnNorm, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      NNReal.coe_natCast]
  simp_rw [hcoord, finset_sup_natCast_nnreal, NNReal.coe_natCast]

/-- Bi-Lipschitz equivalence between the Minkowski mixed-space norm `‖mixedEmbedding K α‖` and
`intSupNorm (sIntegerToIntVec K S M α)` on `sIntegerBoundedSet K S M`. -/
theorem exists_sIntegerToIntVec_norm_bounds (M : ℕ) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M},
        c₁ * (intSupNorm (sIntegerToIntVec K S M α) : ℝ) ≤ ‖mixedEmbedding K α.1‖ ∧
        ‖mixedEmbedding K α.1‖ ≤ C₁ * (intSupNorm (sIntegerToIntVec K S M α) : ℝ) := by
  let eIdx := latticeIndexEquivFin K
  let Φ : mixedSpace K ≃L[ℝ] (Fin (Module.finrank ℚ K) → ℝ) :=
    (((mixedEmbedding.latticeBasis K).repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ _)).trans
      (LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm)).toContinuousLinearEquiv
  let Bfwd : ℝ := ‖Φ.toContinuousLinearMap‖ + 1
  let Binv : ℝ := ‖Φ.symm.toContinuousLinearMap‖ + 1
  let dK : K := algebraMap (𝓞 K) K (sIntegerCommonDen K S M)
  have hdK_ne : dK ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp (sIntegerCommonDen_ne_zero K S M)
  let u : mixedSpace K := mixedEmbedding K dK
  let uInv : mixedSpace K := mixedEmbedding K dK⁻¹
  have hu_mul : uInv * u = 1 := by
    dsimp only [u, uInv]; rw [← map_mul, inv_mul_cancel₀ hdK_ne, map_one]
  let Bu : ℝ := ‖u‖ + 1
  let BuInv : ℝ := ‖uInv‖ + 1
  have h1s : 1 ≤ Bfwd ∧ 1 ≤ Binv ∧ 1 ≤ Bu ∧ 1 ≤ BuInv :=
    ⟨by dsimp [Bfwd]; linarith [norm_nonneg Φ.toContinuousLinearMap],
     by dsimp [Binv]; linarith [norm_nonneg Φ.symm.toContinuousLinearMap],
     by dsimp [Bu]; linarith [norm_nonneg u], by dsimp [BuInv]; linarith [norm_nonneg uInv]⟩
  refine ⟨(Bu * Bfwd)⁻¹, BuInv * Binv, by positivity,
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h1s.2.2.1 h1s.1)).trans
      (one_le_mul_of_one_le_of_one_le h1s.2.2.2 h1s.2.1), fun α ↦ ?_⟩
  let a : 𝓞 K := sIntegerClearedInt K S M α
  have hDa : u * mixedEmbedding K α.1 = mixedEmbedding K (algebraMap (𝓞 K) K a) := by
    dsimp only [u, dK, a]; rw [← map_mul, ← algebraMap_sIntegerClearedInt K S M α]
  have hnorm_Φ : ‖Φ (u * mixedEmbedding K α.1)‖ = (intSupNorm (sIntegerToIntVec K S M α) : ℝ) := by
    have hΦ_eq : Φ (u * mixedEmbedding K α.1) =
        fun j : Fin (Module.finrank ℚ K) ↦ (sIntegerToIntVec K S M α j : ℝ) := funext fun j ↦ by
      rw [hDa]
      change (mixedEmbedding.latticeBasis K).repr (mixedEmbedding K (algebraMap (𝓞 K) K a))
        (eIdx.symm j) = _
      rw [mixedEmbedding.latticeBasis_repr_apply, NumberField.integralBasis_repr_apply]
      simp [sIntegerToIntVec, eIdx, a]
    rw [hΦ_eq, norm_intVec_coe_eq_intSupNorm]
  have h_upper_u : ‖u * mixedEmbedding K α.1‖ ≤ Bu * ‖mixedEmbedding K α.1‖ :=
    (norm_mul_le_mixedSpace u _).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [Bu]; linarith) (norm_nonneg _))
  have h_lower_u : ‖mixedEmbedding K α.1‖ ≤ BuInv * ‖u * mixedEmbedding K α.1‖ := by
    have hmul : ‖mixedEmbedding K α.1‖ = ‖uInv * (u * mixedEmbedding K α.1)‖ := by
      rw [← mul_assoc, hu_mul, one_mul]
    rw [hmul]
    exact (norm_mul_le_mixedSpace _ _).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [BuInv]; linarith) (norm_nonneg _))
  constructor
  · have h1 : (intSupNorm (sIntegerToIntVec K S M α) : ℝ) ≤ Bfwd * ‖u * mixedEmbedding K α.1‖ := by
      rw [← hnorm_Φ]
      exact (Φ.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [Bfwd]; linarith) (norm_nonneg _))
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (h1.trans (mul_le_mul_of_nonneg_left h_upper_u (by positivity))).trans_eq (by ring)
  · have h1 : ‖u * mixedEmbedding K α.1‖ ≤ Binv * (intSupNorm (sIntegerToIntVec K S M α) : ℝ) := by
      rw [← hnorm_Φ]
      have h2 : ‖u * mixedEmbedding K α.1‖ = ‖Φ.symm (Φ (u * mixedEmbedding K α.1))‖ := by simp
      rw [h2]
      exact (Φ.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [Binv]; linarith) (norm_nonneg _))
    exact (h_lower_u.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by ring)

/-- Existential packaging of the injective coordinate map
`{α : K // α ∈ sIntegerBoundedSet K S M} → (Fin (Module.finrank ℚ K) → ℤ)` together with its
bi-Lipschitz norm bounds. -/
theorem exists_sIntegerBoundedSet_intVec_embedding (M : ℕ) :
    ∃ (ι : {α : K // α ∈ sIntegerBoundedSet K S M} → (Fin (Module.finrank ℚ K) → ℤ))
      (c₁ C₁ : ℝ),
      0 < c₁ ∧ c₁ ≤ C₁ ∧ Function.Injective ι ∧ (∀ α, ι α = 0 ↔ α.1 = 0) ∧
      ∀ α, c₁ * (intSupNorm (ι α) : ℝ) ≤ ‖mixedEmbedding K α.1‖ ∧
        ‖mixedEmbedding K α.1‖ ≤ C₁ * (intSupNorm (ι α) : ℝ) := by
  obtain ⟨c₁, C₁, hc₁, hcC, hbounds⟩ := exists_sIntegerToIntVec_norm_bounds K S M
  exact ⟨sIntegerToIntVec K S M, c₁, C₁, hc₁, hcC,
    sIntegerToIntVec_injective K S M, sIntegerToIntVec_eq_zero_iff K S M, hbounds⟩

variable {K S} in
/-- Uniform `S`-adic denominator bound over a compact subset `E ⊆ (𝔸_{K, S}ˣ)¹`: if `g ∈ E` and
`g_S · α` lies in `sLocalCompactBall K S n` for an `S`-integer `α`, then `α` belongs to
`sIntegerBoundedSet K S M` for a uniform `M` depending only on `E` and `n`. -/
theorem exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne
    {E : Set (sLocalIdeleNormOne K S)} (hE : IsCompact E) (n : ℕ) :
    ∃ M : ℕ, ∀ g ∈ E, ∀ α : K, α ∈ SIntegers K S →
      (fun v : S ↦ (g.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S n →
      α ∈ sIntegerBoundedSet K S M := by
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt c⁻¹ (show (1 : ℝ) < 2 by norm_num)
  refine ⟨L + n, fun g hg α hαS hball ↦ ⟨hαS, fun v ↦ ?_⟩⟩
  set gv : v.1.adicCompletion K := (g.1 : SLocalAdeleRing K S).2 v
  set gvinv : v.1.adicCompletion K := ((g.1⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v
  have hmul_one : gvinv * gv = 1 :=
    congrFun (congrArg Prod.snd (g.1.inv_mul : ((g.1⁻¹ : SLocalIdeleGroup K S) :
      SLocalAdeleRing K S) * (g.1 : SLocalAdeleRing K S) = 1)) v
  have hgvinv_ne : gvinv ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul_one; exact zero_ne_one hmul_one
  have hgvinv_norm : ‖gvinv‖ ≤ c⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left (by rw [← norm_mul, hmul_one, norm_one] : ‖gvinv‖ * ‖gv‖ = 1)]
    exact inv_anti₀ hc ((hbounds g hg).2.1 v).1
  have hval_inv : Valued.v gvinv ≤ WithZero.exp (L : ℤ) := by
    rw [← WithZero.exp_log ((Valued.v).ne_zero_iff.mpr hgvinv_ne), WithZero.exp_le_exp]
    by_cases hlog : WithZero.log (Valued.v gvinv) ≤ 0
    · exact hlog.trans (Int.natCast_nonneg L)
    · push Not at hlog
      set k : ℕ := (WithZero.log (Valued.v gvinv)).toNat
      have hk_eq : (k : ℤ) = WithZero.log (Valued.v gvinv) := Int.toNat_of_nonneg hlog.le
      have habs : (2 : ℝ) ≤ (v.1.asIdeal.absNorm : ℝ) := by
        have hnat : 1 < v.1.asIdeal.absNorm := by
          exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal v.1
        exact_mod_cast (show 2 ≤ v.1.asIdeal.absNorm by omega)
      have hpow_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ L :=
        ((pow_le_pow_left₀ zero_le_two habs k).trans_eq (by
          rw [← zpow_natCast, hk_eq, ← FinitePlace.norm_adicCompletion_eq_absNorm_zpow v.1
            hgvinv_ne])).trans_lt (hgvinv_norm.trans_lt hL)
      have hk_lt : k < L := (pow_lt_pow_iff_right₀ one_lt_two).mp hpow_lt
      omega
  rw [show algebraMap K (v.1.adicCompletion K) α =
      gvinv * (gv * algebraMap K (v.1.adicCompletion K) α) by rw [← mul_assoc, hmul_one, one_mul],
    map_mul]
  exact (mul_le_mul' hval_inv (hball v)).trans_eq (by rw [← WithZero.exp_add, Nat.cast_add])

end SIntegerLattice

/-! ### Section 3: Master Schwartz-sum bounds over `S`-integers -/

section MasterSchwartzBounds

private lemma tsum_le_tsum_of_inj_le {α β : Type*} {i : α → β} (hi : Function.Injective i)
    {F : α → ℝ} {G : β → ℝ} (hG_sum : Summable G) (hFG : ∀ a, F a ≤ G (i a))
    (hF : ∀ a, 0 ≤ F a) (hG : ∀ b, 0 ≤ G b) :
    Summable F ∧ ∑' a, F a ≤ ∑' b, G b := by
  have hcomp : Summable fun a ↦ G (i a) := hG_sum.comp_injective hi
  have hF_sum : Summable F := Summable.of_nonneg_of_le hF hFG hcomp
  exact ⟨hF_sum, (hF_sum.tsum_le_tsum hFG hcomp).trans (tsum_comp_le_tsum_of_inj hG_sum hG hi)⟩

variable {K : Type*} [Field K] [NumberField K]

private def sIntegerNonzeroToIntVec (S : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ)
    (α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0}) :
    {m : Fin (Module.finrank ℚ K) → ℤ // m ≠ 0} :=
  ⟨sIntegerToIntVec K S M ⟨α.1, α.2.1⟩, fun h0 ↦
    α.2.2 ((sIntegerToIntVec_eq_zero_iff K S M ⟨α.1, α.2.1⟩).mp h0)⟩

private lemma sIntegerNonzeroToIntVec_injective (S : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ) :
    Function.Injective (sIntegerNonzeroToIntVec (K := K) S M) := fun _ _ h ↦
  Subtype.ext (congrArg (Subtype.val : {α : K // α ∈ sIntegerBoundedSet K S M} → K)
    (sIntegerToIntVec_injective K S M (congrArg Subtype.val h)))

private lemma norm_schwartz_scaled_le_seminorm_div {S : Finset (HeightOneSpectrum (𝓞 K))} {M : ℕ}
    {c c₁ t : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) (ht : 0 < t)
    (hnorm : ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M},
      c₁ * (intSupNorm (sIntegerToIntVec K S M α) : ℝ) ≤ ‖mixedEmbedding K α.1‖)
    (f : 𝓢(mixedSpace K, ℂ)) {a : mixedSpace K} (ha : ∀ x, c * ‖x‖ ≤ ‖a * x‖)
    (k : ℕ) (α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0}) :
    ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖ ≤
      SchwartzMap.seminorm ℝ k 0 f /
        (t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) *
          (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ)) ^ k := by
  have hm_pos : (0 : ℝ) < (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ) := by
    exact_mod_cast intSupNorm_pos_of_ne_zero (sIntegerNonzeroToIntVec S M α).2
  have htd_pos : 0 < t ^ (Module.finrank ℚ K : ℝ)⁻¹ := Real.rpow_pos_of_pos ht _
  have hx_ge : t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) *
      (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ) ≤
      ‖(t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1)‖ := by
    rw [_root_.norm_smul, Real.norm_of_nonneg htd_pos.le]
    calc t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) *
          (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ)
        = t ^ (Module.finrank ℚ K : ℝ)⁻¹ *
            (c * (c₁ * (intSupNorm (sIntegerToIntVec K S M ⟨α.1, α.2.1⟩) : ℝ))) := by
          dsimp only [sIntegerNonzeroToIntVec]; ring
      _ ≤ t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * ‖mixedEmbedding K α.1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm ⟨α.1, α.2.1⟩) hc.le) htd_pos.le
      _ ≤ t ^ (Module.finrank ℚ K : ℝ)⁻¹ * ‖a * mixedEmbedding K α.1‖ :=
        mul_le_mul_of_nonneg_left (ha (mixedEmbedding K α.1)) htd_pos.le
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx_ge k)
    (norm_nonneg _)).trans (SchwartzMap.norm_pow_mul_le_seminorm ℝ f k _)

/-- **Small-`t` lattice-point-counting Schwartz bound**: for `0 < t ≤ 1`,
`t * ∑_{α ∈ sIntegerBoundedSet K S M \ {0}} ‖f (t^(1/d) • (a * mixedEmbedding K α))‖` is
uniformly bounded by `C_lat * (seminorm 0 0 f + seminorm (d + 1) 0 f)` with `C_lat` depending only
on `K`, `S`, `M`, and `c`. -/
theorem exists_sInteger_schwartz_small_t_bound
    (S : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_lat : ℝ, 0 ≤ C_lat ∧
      ∀ (f : 𝓢(mixedSpace K, ℂ)) (a : mixedSpace K),
        (∀ x, c * ‖x‖ ≤ ‖a * x‖) →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 →
          Summable (fun α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} ↦
            ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖) ∧
          t * ∑' α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
              ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖ ≤
            C_lat * (SchwartzMap.seminorm ℝ 0 0 f +
              SchwartzMap.seminorm ℝ (Module.finrank ℚ K + 1) 0 f) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨c₁, _, hc₁, _, hnorm⟩ := exists_sIntegerToIntVec_norm_bounds K S M
  have hc₀ : 0 < c * c₁ := mul_pos hc hc₁
  let C_lat : ℝ := max ((3 : ℝ) ^ Module.finrank ℚ K)
    (4 * (Module.finrank ℚ K : ℝ) * (3 : ℝ) ^ (Module.finrank ℚ K - 1) /
      (c * c₁) ^ (Module.finrank ℚ K + 1))
  refine ⟨C_lat, le_trans (by positivity) (le_max_left _ _), fun f a ha {t} ht0 ht1 ↦ ?_⟩
  let A₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  let A₁ : ℝ := SchwartzMap.seminorm ℝ (Module.finrank ℚ K + 1) 0 f
  have hA₀ : 0 ≤ A₀ := apply_nonneg _ _
  have hA₁ : 0 ≤ A₁ := apply_nonneg _ _
  let g : (Fin (Module.finrank ℚ K) → ℤ) → ℝ := fun m ↦
    min A₀ (A₁ / (t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) * (intSupNorm m : ℝ)) ^
      (Module.finrank ℚ K + 1))
  have hg_nonneg : ∀ m, 0 ≤ g m := fun _ ↦
    le_min hA₀ (div_nonneg hA₁ (pow_nonneg (by positivity) _))
  obtain ⟨hg_sum, hg_le⟩ := tsum_intLattice_scaled_le hd hc₀ hA₀ hA₁ ht0 ht1 hg_nonneg
    (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ min_le_right _ _)
  let F : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ :=
    fun α ↦ ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖
  have hpt : ∀ α, F α ≤ g (sIntegerNonzeroToIntVec S M α).1 := fun α ↦
    le_min (SchwartzMap.norm_le_seminorm ℝ f _)
      (norm_schwartz_scaled_le_seminorm_div hc hc₁ ht0 (fun β ↦ (hnorm β).1) f ha
        (Module.finrank ℚ K + 1) α)
  obtain ⟨hF_sum, htsum_le⟩ := tsum_le_tsum_of_inj_le
    (sIntegerNonzeroToIntVec_injective (K := K) S M) hg_sum hpt (fun _ ↦ norm_nonneg _)
    (fun m ↦ hg_nonneg m.1)
  refine ⟨hF_sum, ?_⟩
  have h1 : t * ∑' α, F α ≤ t * ∑' m : {m : Fin (Module.finrank ℚ K) → ℤ // m ≠ 0}, g m.1 :=
    mul_le_mul_of_nonneg_left htsum_le ht0.le
  have h2 : (3 : ℝ) ^ Module.finrank ℚ K * A₀ +
        (4 * (Module.finrank ℚ K : ℝ) * (3 : ℝ) ^ (Module.finrank ℚ K - 1) /
          (c * c₁) ^ (Module.finrank ℚ K + 1)) * A₁ ≤ C_lat * (A₀ + A₁) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA₀)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA₁)
  exact h1.trans (hg_le.trans h2)

/-- **Large-`t` rapid-decay Schwartz bound**: for every `N : ℕ` and `t ≥ 1`,
`t * ∑_{α ∈ sIntegerBoundedSet K S M \ {0}} ‖f (t^(1/d) • (a * mixedEmbedding K α))‖` decays at
rate `O(t ^ (-N))` controlled uniformly by a single Schwartz seminorm. -/
theorem exists_sInteger_schwartz_large_t_bound
    (S : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ C_lat : ℝ, 0 ≤ C_lat ∧
      ∀ (f : 𝓢(mixedSpace K, ℂ)) (a : mixedSpace K),
        (∀ x, c * ‖x‖ ≤ ‖a * x‖) →
        ∀ {t : ℝ}, 1 ≤ t →
          Summable (fun α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} ↦
            ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖) ∧
          t * ∑' α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
              ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖ ≤
            C_lat * SchwartzMap.seminorm ℝ ((N + 1) * Module.finrank ℚ K +
              Module.finrank ℚ K + 1) 0 f * t ^ (-(N : ℝ)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  set k : ℕ := (N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1
  have hk : Module.finrank ℚ K + 1 ≤ k := by omega
  obtain ⟨c₁, _, hc₁, _, hnorm⟩ := exists_sIntegerToIntVec_norm_bounds K S M
  have hc₀ : 0 < c * c₁ := mul_pos hc hc₁
  let C_lat : ℝ := 4 * (Module.finrank ℚ K : ℝ) * (3 : ℝ) ^ (Module.finrank ℚ K - 1) / (c * c₁) ^ k
  refine ⟨C_lat, by positivity, fun f a ha {t} ht1 ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hinv_t : ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) ^ k)⁻¹ ≤ t ^ (-((N : ℝ) + 1)) := by
    rw [Real.rpow_neg ht0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos ht0 _) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hreal : (((N + 1) * Module.finrank ℚ K : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show (N + 1) * Module.finrank ℚ K ≤ k by omega)
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hreal
  let B : ℝ := SchwartzMap.seminorm ℝ k 0 f / (c * c₁) ^ k * t ^ (-((N : ℝ) + 1))
  have hB : 0 ≤ B :=
    mul_nonneg (div_nonneg (apply_nonneg _ _) (by positivity)) (Real.rpow_nonneg ht0.le _)
  let F : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ :=
    fun α ↦ ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖
  have hpt : ∀ α, F α ≤ B * ((intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ) ^ k)⁻¹ := fun α ↦ by
    have h1 := norm_schwartz_scaled_le_seminorm_div hc hc₁ ht0 (fun β ↦ (hnorm β).1) f ha k α
    rw [show SchwartzMap.seminorm ℝ k 0 f / (t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) *
          (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ)) ^ k =
        (SchwartzMap.seminorm ℝ k 0 f / (c * c₁) ^ k * ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) ^ k)⁻¹) *
          ((intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ) ^ k)⁻¹ by
      rw [mul_pow, mul_pow]; ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_t (div_nonneg (apply_nonneg _ _) (by positivity)))
      (by positivity))
  obtain ⟨hF_sum, htsum_le⟩ := tsum_le_tsum_of_inj_le
    (sIntegerNonzeroToIntVec_injective (K := K) S M)
    ((summable_intSupNorm_inv_pow hd hk).mul_left B) hpt (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by positivity)
  refine ⟨hF_sum, ?_⟩
  have hsum_le : ∑' α, F α ≤ C_lat * SchwartzMap.seminorm ℝ k 0 f * t ^ (-((N : ℝ) + 1)) := by
    calc ∑' α, F α
        ≤ B * ∑' m : {m : Fin (Module.finrank ℚ K) → ℤ // m ≠ 0},
            ((intSupNorm m.1 : ℝ) ^ k)⁻¹ := htsum_le.trans_eq tsum_mul_left
      _ ≤ B * (4 * (Module.finrank ℚ K : ℝ) * (3 : ℝ) ^ (Module.finrank ℚ K - 1)) :=
          mul_le_mul_of_nonneg_left (tsum_intSupNorm_inv_pow_le hd hk) hB
      _ = C_lat * SchwartzMap.seminorm ℝ k 0 f * t ^ (-((N : ℝ) + 1)) := by
          dsimp only [B, C_lat]; ring
  have ht_mul_rpow : t * t ^ (-((N : ℝ) + 1)) = t ^ (-(N : ℝ)) := by
    calc t * t ^ (-((N : ℝ) + 1)) = t ^ (1 : ℝ) * t ^ (-((N : ℝ) + 1)) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + -((N : ℝ) + 1)) := (Real.rpow_add ht0 _ _).symm
      _ = t ^ (-(N : ℝ)) := by congr 1; ring
  refine (mul_le_mul_of_nonneg_left hsum_le ht0.le).trans_eq ?_
  rw [← ht_mul_rpow]; ring

/-- **Uniform Weierstrass M-test majorant on `[t₀, ∞)`**: for any `t₀ > 0`, there is a summable
nonnegative sequence `u` on `sIntegerBoundedSet K S M \ {0}` (depending only on `K`, `S`, `M`, `c`,
and `t₀`) dominating every summand uniformly for all `t ≥ t₀`, all `a` with `c ‖x‖ ≤ ‖a * x‖`, and
all archimedean Schwartz functions `f`. -/
theorem exists_sInteger_schwartz_weierstrass_majorant
    (S : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ) {c t₀ : ℝ}
    (hc : 0 < c) (ht₀ : 0 < t₀) :
    ∃ u : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ,
      Summable u ∧ (∀ α, 0 ≤ u α) ∧
      ∀ (f : 𝓢(mixedSpace K, ℂ)) (a : mixedSpace K),
        (∀ x, c * ‖x‖ ≤ ‖a * x‖) →
        ∀ {t : ℝ}, t₀ ≤ t →
          ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
            ‖f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖ ≤
              SchwartzMap.seminorm ℝ (Module.finrank ℚ K + 1) 0 f * u α := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨c₁, _, hc₁, _, hnorm⟩ := exists_sIntegerToIntVec_norm_bounds K S M
  have hc₀ : 0 < c * c₁ := mul_pos hc hc₁
  let u : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ :=
    fun α ↦ ((t₀ ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁)) ^ (Module.finrank ℚ K + 1))⁻¹ *
      ((intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ) ^ (Module.finrank ℚ K + 1))⁻¹
  refine ⟨u, ((summable_intSupNorm_inv_pow hd le_rfl).comp_injective
      (sIntegerNonzeroToIntVec_injective (K := K) S M)).mul_left _,
    fun _ ↦ by positivity, fun f a ha {t} ht α ↦ ?_⟩
  have ht0 : 0 < t := ht₀.trans_le ht
  have ht₀_pos : 0 < t₀ ^ (Module.finrank ℚ K : ℝ)⁻¹ := Real.rpow_pos_of_pos ht₀ _
  have hm_pos : (0 : ℝ) < (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ) := by
    exact_mod_cast intSupNorm_pos_of_ne_zero (sIntegerNonzeroToIntVec S M α).2
  have hden_le :
      (t₀ ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) *
        (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ)) ^ (Module.finrank ℚ K + 1) ≤
      (t ^ (Module.finrank ℚ K : ℝ)⁻¹ * (c * c₁) *
        (intSupNorm (sIntegerNonzeroToIntVec S M α).1 : ℝ)) ^ (Module.finrank ℚ K + 1) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht₀.le ht (by positivity)) hc₀.le) hm_pos.le) _
  have h1 := norm_schwartz_scaled_le_seminorm_div hc hc₁ ht0 (fun β ↦ (hnorm β).1) f ha
    (Module.finrank ℚ K + 1) α
  have h2 := div_le_div_of_nonneg_left
    (apply_nonneg (SchwartzMap.seminorm ℝ (Module.finrank ℚ K + 1) 0) f) (by positivity) hden_le
  refine h1.trans (h2.trans_eq ?_)
  dsimp only [u]; rw [mul_pow, div_eq_mul_inv, mul_inv]

end MasterSchwartzBounds

/-! ### Non-vacuity check on `ℚ` with `S = ∅` -/

section NonVacuity

/-- Concrete non-vacuity check on `K = ℚ` with `S = ∅` and `M = 0`: the bounded `S`-integer set
contains `1 ≠ 0`, and the archimedean Gaussian Schwartz function produces a summable, strictly
positive lattice series satisfying the small-`t` seminorm bound at `t = 1`. -/
theorem rat_empty_latticeBound_nonvacuity :
    ∃ C_lat : ℝ, 0 ≤ C_lat ∧
      let f : 𝓢(mixedSpace ℚ, ℂ) :=
        TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one)
      Summable (fun α : {α : ℚ // α ∈ sIntegerBoundedSet ℚ ∅ 0 ∧ α ≠ 0} ↦
        ‖f (mixedEmbedding ℚ α.1)‖) ∧
      0 < ∑' α : {α : ℚ // α ∈ sIntegerBoundedSet ℚ ∅ 0 ∧ α ≠ 0}, ‖f (mixedEmbedding ℚ α.1)‖ ∧
      ∑' α : {α : ℚ // α ∈ sIntegerBoundedSet ℚ ∅ 0 ∧ α ≠ 0}, ‖f (mixedEmbedding ℚ α.1)‖ ≤
        C_lat * (SchwartzMap.seminorm ℝ 0 0 f +
          SchwartzMap.seminorm ℝ (Module.finrank ℚ ℚ + 1) 0 f) := by
  obtain ⟨C_lat, hC, hbound⟩ := exists_sInteger_schwartz_small_t_bound (K := ℚ) ∅ 0 zero_lt_one
  let f := TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one)
  have h1 := hbound f 1 (fun x ↦ by simp) (t := 1) zero_lt_one le_rfl
  simp only [Real.one_rpow, one_smul, one_mul] at h1
  refine ⟨C_lat, hC, h1.1, ?_, h1.2⟩
  let α₁ : {α : ℚ // α ∈ sIntegerBoundedSet ℚ ∅ 0 ∧ α ≠ 0} :=
    ⟨1, by simpa only [map_one] using algebraMap_mem_sIntegerBoundedSet ℚ ∅ 0 1, one_ne_zero⟩
  have hpos : 0 < ‖f (mixedEmbedding ℚ α₁.1)‖ := by
    simp only [f, TauCeti.LFunctions.archGaussianSchwartz_apply,
      TauCeti.LFunctions.archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      Real.exp_pos]
  exact hpos.trans_le (h1.1.le_tsum α₁ fun _ _ ↦ norm_nonneg _)

end NonVacuity

end NumberField.AdelicTheta.Sec243
