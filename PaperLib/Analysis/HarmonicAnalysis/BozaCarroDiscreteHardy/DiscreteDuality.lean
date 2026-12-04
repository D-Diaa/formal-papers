/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteBMO

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete Fefferman–Stein Duality `(H^{1, ∞, 0}_{at}(ℤ^n))^* ≃ BMO(ℤ^n)`

Fefferman–Stein duality between the discrete atomic Hardy space `H^{1, ∞, 0}_{at}(ℤ^n)` and
discrete `BMO(ℤ^n)` modulo constants:

1. **Continuous `BMO(ℤ^n)` pairing**: `norm_sum_mul_atom_le_discreteCubeBMONorm`, truncation
   bound on finite atomic sums (`atomSpan n 1 ∞ 0`), continuous functional
   `discreteBMOLinearFunctional`, and the isometric-up-to-2 embedding
   `discreteBMOPairing : DiscreteBMOQuotient n →L[ℂ] StrongDual ℂ`
   `(DiscreteAtomicHardySpace n 1 ∞ 0)` with `‖discreteBMOPairing‖ ≤ 1`.
2. **Fefferman–Stein Banach isomorphism**: canonical dipole representer
   `discreteDualBMORep Λ j := Λ (δ_j - δ₀)`, proof of
   `discreteCubeBMOENorm (discreteDualBMORep Λ) ≤ 2 ‖Λ‖`,
   and continuous linear equivalence `discreteBMOEquivDualHardyOne` with inverse norm `≤ 2`.
3. **Separated dipole logarithmic growth witness**: for `n ≥ 1` and `R ≥ 1`, the dipole
   `separatedDipole hn R := δ₀ - δ_{R e₁}` satisfies two-sided logarithmic `H^{1, ∞, 0}` bounds
   `c_lo * log(1 + R) ≤ ‖δ₀ - δ_{R e₁}‖_{H^{1, ∞, 0}} ≤ C_up * (1 + log(1 + R))`, proved via
   dyadic cube-average telescoping (upper bound) and Fefferman–Stein pairing with the explicit
   unbounded `BMO(ℤ^n)` sequence `logAbsCoordBMO n hn j := log(1 + |j₀|)` (lower bound).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteBMOLinearFunctional`,
  `PaperLib.BozaCarroDiscreteHardy.discreteBMOPairing`,
  `PaperLib.BozaCarroDiscreteHardy.singleSubZero`,
  `PaperLib.BozaCarroDiscreteHardy.singleSubZeroHardy`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDualBMORep`,
  `PaperLib.BozaCarroDiscreteHardy.discreteBMOEquivDualHardyOne`,
  `PaperLib.BozaCarroDiscreteHardy.separatedDipole`,
  `PaperLib.BozaCarroDiscreteHardy.separatedDipoleHardy`,
  `PaperLib.BozaCarroDiscreteHardy.logAbsCoordBMO`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.norm_sum_mul_atom_le_discreteCubeBMONorm`,
  `PaperLib.BozaCarroDiscreteHardy.norm_discreteBMOEquivDualHardyOne_le`,
  `PaperLib.BozaCarroDiscreteHardy.norm_discreteBMOEquivDualHardyOne_symm_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyNorm_separatedDipole_le`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteCubeBMO_logAbsCoordBMO`,
  `PaperLib.BozaCarroDiscreteHardy.exists_log_le_discreteAtomicHardyNorm_separatedDipole`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* C. Fefferman and E. M. Stein, *`H^p` spaces of several variables*, Acta Math. **129** (1972),
  137–193.
* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa Cl.
  Sci. (3) **18** (1964), 137–160.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Fefferman–Stein Duality `(H^{1, ∞, 0}_{at}(ℤ^n))^* ≃ BMO(ℤ^n)` -/

section FeffermanStein

local instance : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- Fundamental atom pairing bound for `b ∈ BMO(ℤ^n)` and a `(1, ∞, 0)`-atom `a`. -/
theorem norm_sum_mul_atom_le_discreteCubeBMONorm {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom 1 ∞ 0 Q a) :
    ‖∑ j ∈ Q, b j * a j‖ ≤ discreteCubeBMONorm b := by
  have hcancel : ∑ j ∈ Q, b j * a j = ∑ j ∈ Q, (b j - discreteCubeMean b Q) * a j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.sum_eq_zero, mul_zero,
      sub_zero]
  rw [hcancel]
  have hnorm_le : ‖∑ j ∈ Q, (b j - discreteCubeMean b Q) * a j‖ ≤ discreteCubeMeanOsc b Q := calc
    ‖∑ j ∈ Q, (b j - discreteCubeMean b Q) * a j‖
      ≤ ∑ j ∈ Q, ‖(b j - discreteCubeMean b Q) * a j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖ * (Q.card : ℝ)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa [Real.rpow_neg_one] using ha.norm_le_card_top j) (norm_nonneg _)
    _ = discreteCubeMeanOsc b Q := by rw [discreteCubeMeanOsc_def, ← Finset.sum_mul, mul_comm]
  exact hnorm_le.trans (discreteCubeMeanOsc_le_discreteCubeBMONorm hb ha.isDiscreteCube)

private def clampComplex (M : ℝ) (z : ℂ) : ℂ :=
  ⟨max (-M) (min M z.re), max (-M) (min M z.im)⟩

private lemma norm_clampComplex_sub_le (M : ℝ) (z w : ℂ) :
    ‖clampComplex M z - clampComplex M w‖ ≤ ‖z - w‖ := by
  have hre_abs : ∀ a b : ℝ, |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := fun a b ↦ by
    have hmin : ∀ x y : ℝ, |min M x - min M y| ≤ |x - y| := fun x y ↦ by
      rw [abs_le]; constructor
      · rcases min_choice M x with h | h <;>
          linarith [min_le_left M y, min_le_right M y, neg_le_abs (x - y), abs_nonneg (x - y)]
      · rcases min_choice M y with h | h <;>
          linarith [min_le_left M x, min_le_right M x, le_abs_self (x - y), abs_nonneg (x - y)]
    have hmax : ∀ x y : ℝ, |max (-M) x - max (-M) y| ≤ |x - y| := fun x y ↦ by
      rw [abs_le]; constructor
      · rcases max_choice (-M) y with h | h <;>
          linarith [le_max_left (-M) x, le_max_right (-M) x, neg_le_abs (x - y),
            abs_nonneg (x - y)]
      · rcases max_choice (-M) x with h | h <;>
          linarith [le_max_left (-M) y, le_max_right (-M) y, le_abs_self (x - y),
            abs_nonneg (x - y)]
    exact (hmax _ _).trans (hmin a b)
  have hsq : ‖clampComplex M z - clampComplex M w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, ← sq, ← sq, ← sq, ← sq]
    refine add_le_add ?_ ?_
    · rw [← sq_abs (z - w).re, ← sq_abs (clampComplex M z - clampComplex M w).re]
      exact pow_le_pow_left₀ (abs_nonneg _) (hre_abs z.re w.re) 2
    · rw [← sq_abs (z - w).im, ← sq_abs (clampComplex M z - clampComplex M w).im]
      exact pow_le_pow_left₀ (abs_nonneg _) (hre_abs z.im w.im) 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_clampComplex_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖clampComplex M z‖ ≤ 2 * M := by
  have hre : |max (-M) (min M z.re)| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have him : |max (-M) (min M z.im)| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hsq : ‖clampComplex M z‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have hr : (clampComplex M z).re ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have hi : (clampComplex M z).im ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith [sq_nonneg M]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma clampComplex_eq_self {M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) : clampComplex M z = z := by
  obtain ⟨hr1, hr2⟩ := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨hi1, hi2⟩ := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  exact Complex.ext (by simp [clampComplex, min_eq_right hr2, max_eq_right hr1])
    (by simp [clampComplex, min_eq_right hi2, max_eq_right hi1])

private lemma discreteCubeBMOENorm_clampComplex_le {n : ℕ} (M : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMOENorm (fun j ↦ clampComplex M (b j)) ≤ 2 * discreteCubeBMOENorm b := by
  refine discreteCubeBMOENorm_le fun Q hQ ↦ ?_
  have hosc : discreteCubeMeanOsc (fun j ↦ clampComplex M (b j)) Q ≤
      2 * discreteCubeMeanOsc b Q := by
    refine (discreteCubeMeanOsc_le_two_mul_sub _ hQ.nonempty
      (clampComplex M (discreteCubeMean b Q))).trans ?_
    rw [discreteCubeMeanOsc_def]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      norm_clampComplex_sub_le M (b j) (discreteCubeMean b Q))
      (inv_nonneg.mpr (Nat.cast_nonneg _))) zero_le_two
  calc
    ENNReal.ofReal (discreteCubeMeanOsc (fun j ↦ clampComplex M (b j)) Q)
      ≤ ENNReal.ofReal (2 * discreteCubeMeanOsc b Q) := ENNReal.ofReal_le_ofReal hosc
    _ = 2 * ENNReal.ofReal (discreteCubeMeanOsc b Q) := by
        rw [ENNReal.ofReal_mul zero_le_two]; norm_num
    _ ≤ 2 * discreteCubeBMOENorm b :=
        mul_le_mul' le_rfl (discreteCubeMeanOsc_le_discreteCubeBMOENorm hQ)

private lemma norm_tsum_bmo_mul_atomSpan_le {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) (g : DiscreteAtomicHardySpace n 1 ∞ 0)
    (hg : g ∈ atomSpan n 1 ∞ 0) :
    ‖atomSpanPairingAux b g‖ ≤
      2 * discreteCubeBMONorm b * discreteAtomicHardyNorm n 1 ∞ 0 g.toFun := by
  obtain ⟨F, hF⟩ := finite_support_of_mem_atomSpan hg
  let M : ℝ := ∑ j ∈ F, ‖b j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let bM : (Fin n → ℤ) → ℂ := fun j ↦ clampComplex M (b j)
  have hbM_mem : MemDiscreteCubeBMO bM :=
    (discreteCubeBMOENorm_clampComplex_le M b).trans_lt (ENNReal.mul_lt_top (by norm_num) hb)
  have hbM_norm : discreteCubeBMONorm bM ≤ 2 * discreteCubeBMONorm b := by
    have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) hb).ne
      (discreteCubeBMOENorm_clampComplex_le M b)
    simpa [discreteCubeBMONorm_def, ENNReal.toReal_mul] using h
  have heq_sum : atomSpanPairingAux b g = atomSpanPairingAux bM g := by
    simp only [atomSpanPairingAux_def]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j ∈ F
    · rw [show bM j = b j from
        clampComplex_eq_self (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hj)]
    · simp [hF j hj]
  rw [heq_sum]
  refine inf_decomp_mul_le zero_lt_one g.mem (mul_nonneg zero_le_two (discreteCubeBMONorm_nonneg b))
    fun lam Q a hdec ↦ ?_
  have hprod_bM : Summable (Function.uncurry fun k : ℕ ↦ fun j : Fin n → ℤ ↦
      bM j * (lam k * a k j)) :=
    Summable.of_norm_bounded (g := fun x : ℕ × (Fin n → ℤ) ↦ (2 * M) * ‖lam x.1 * a x.1 x.2‖)
      ((hdec.summable_prod zero_lt_one le_rfl le_top).norm.mul_left _) fun x ↦ by
        simp only [Function.uncurry, norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_clampComplex_le hM _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have htsum_eq : atomSpanPairingAux bM g = ∑' k : ℕ, lam k * ∑ j ∈ Q k, bM j * a k j := by
    have hlhs : (fun j : Fin n → ℤ ↦ bM j * g.toFun j) =
        fun j ↦ ∑' k : ℕ, bM j * (lam k * a k j) := by
      ext j; rw [← (hdec.hasSum j).tsum_eq, tsum_mul_left]
    rw [atomSpanPairingAux_def, hlhs, hprod_bM.tsum_comm]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_eq_sum (s := Q k) fun j hj ↦ by simp [(hdec.atom k).eq_zero_of_notMem j hj],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hhas : HasSum (fun k : ℕ ↦ lam k * ∑ j ∈ Q k, bM j * a k j) (atomSpanPairingAux bM g) := by
    rw [htsum_eq]
    exact (Summable.of_norm_bounded (g := fun k ↦ ‖lam k‖ * discreteCubeBMONorm bM)
      ((hdec.summable_lam zero_lt_one le_rfl).mul_right _) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (norm_sum_mul_atom_le_discreteCubeBMONorm hbM_mem (hdec.atom k)) (norm_nonneg _)).hasSum
  have hbound := norm_tsum_hasSum_decomp_le zero_lt_one le_rfl
    (discreteCubeBMONorm_nonneg bM)
      (fun Q' a' ha' ↦ norm_sum_mul_atom_le_discreteCubeBMONorm hbM_mem ha')
    hdec hhas
  have hlam_nn : 0 ≤ ∑' k : ℕ, ‖lam k‖ ^ (1 : ℝ) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  exact hbound.trans (mul_le_mul_of_nonneg_right hbM_norm (Real.rpow_nonneg hlam_nn _))

/-- Continuous linear functional on `H^{1, ∞, 0}_{at}(ℤ^n)` induced by `b ∈ BMO(ℤ^n)`. -/
noncomputable def discreteBMOLinearFunctional {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0) :=
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  extendAtomSpanFunctional b (mul_nonneg zero_le_two (discreteCubeBMONorm_nonneg b))
    (norm_tsum_bmo_mul_atomSpan_le hb)

@[simp] theorem discreteBMOLinearFunctional_ofAtom {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom 1 ∞ 0 Q a) :
    discreteBMOLinearFunctional hb (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) =
      ∑ j ∈ Q, b j * a j := by
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  rw [discreteBMOLinearFunctional]
  exact extendAtomSpanFunctional_ofAtom b (mul_nonneg zero_le_two (discreteCubeBMONorm_nonneg b))
    (norm_tsum_bmo_mul_atomSpan_le hb) ha

/-- Atomic-decomposition series representation for `discreteBMOLinearFunctional`. -/
theorem discreteBMOLinearFunctional_eq_tsum_of_decomp {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {f : DiscreteAtomicHardySpace n 1 ∞ 0}
    {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)} {a : ℕ → (Fin n → ℤ) → ℂ}
    (hdec : IsDiscreteAtomicDecomp 1 ∞ 0 f.toFun lam Q a) :
    HasSum (fun k : ℕ ↦ lam k * ∑ j ∈ Q k, b j * a k j) (discreteBMOLinearFunctional hb f) := by
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  have ht := ((discreteBMOLinearFunctional hb).continuous.tendsto f).comp
    (DiscreteAtomicHardySpace.tendsto_sub_sum_range f.mem hdec)
  dsimp only [Function.comp_def] at ht
  have hpart : ∀ N : ℕ, (discreteBMOLinearFunctional hb)
      (∑ k ∈ Finset.range N, lam k • DiscreteAtomicHardySpace.ofAtom zero_lt_one (hdec.atom k)) =
      ∑ k ∈ Finset.range N, lam k * ∑ j ∈ Q k, b j * a k j := fun N ↦ by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteBMOLinearFunctional_ofAtom hb (hdec.atom k)]
  simp_rw [hpart] at ht
  have hs : Summable fun k : ℕ ↦ lam k * ∑ j ∈ Q k, b j * a k j :=
    Summable.of_norm_bounded (g := fun k ↦ ‖lam k‖ * discreteCubeBMONorm b)
      ((hdec.summable_lam zero_lt_one le_rfl).mul_right _) fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (norm_sum_mul_atom_le_discreteCubeBMONorm hb (hdec.atom k)) (norm_nonneg _)
  have hhas := hs.hasSum
  rwa [← tendsto_nhds_unique hhas.tendsto_sum_nat ht]

/-- Pointwise norm bound for `discreteBMOLinearFunctional`. -/
theorem norm_discreteBMOLinearFunctional_apply_le {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) (f : DiscreteAtomicHardySpace n 1 ∞ 0) :
    ‖discreteBMOLinearFunctional hb f‖ ≤ discreteCubeBMONorm b * ‖f‖ := by
  rw [DiscreteAtomicHardySpace.norm_one_def]
  refine inf_decomp_mul_le zero_lt_one f.mem (discreteCubeBMONorm_nonneg b) fun lam Q a hdec ↦ ?_
  simpa using norm_tsum_hasSum_decomp_le zero_lt_one le_rfl (discreteCubeBMONorm_nonneg b)
    (fun Q' a' ha' ↦ norm_sum_mul_atom_le_discreteCubeBMONorm hb ha') hdec
    (discreteBMOLinearFunctional_eq_tsum_of_decomp hb hdec)

/-- Operator norm bound `‖discreteBMOLinearFunctional hb‖ ≤ discreteCubeBMONorm b`. -/
theorem norm_discreteBMOLinearFunctional_le {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) : ‖discreteBMOLinearFunctional hb‖ ≤ discreteCubeBMONorm b :=
  ContinuousLinearMap.opNorm_le_bound _ (discreteCubeBMONorm_nonneg b)
    (norm_discreteBMOLinearFunctional_apply_le hb)

/-- Finite-sum formula for `discreteBMOLinearFunctional` on finitely supported elements. -/
theorem discreteBMOLinearFunctional_eq_sum_of_finite_support {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {f : DiscreteAtomicHardySpace n 1 ∞ 0}
    {F : Finset (Fin n → ℤ)} (hF : ∀ j ∉ F, f.toFun j = 0) :
    discreteBMOLinearFunctional hb f = ∑ j ∈ F, b j * f.toFun j := by
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  have hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ 0 → ∑ j ∈ F, multiPow j β * f.toFun j = 0 := by
    intro β hβ
    have hβ0 : β = 0 := funext fun l ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hβ)
    subst hβ0; simp only [multiPow_zero_exp, one_mul]
    have hts := tsum_eq_zero_of_memDiscreteAtomicHardy zero_lt_one le_rfl le_top f.mem
    rwa [tsum_eq_sum hF] at hts
  rw [discreteBMOLinearFunctional,
    extendAtomSpanFunctional_apply_of_mem _ _ _ (mem_atomSpan_of_finite_support hF hmom),
    atomSpanPairingAux_def]
  exact tsum_eq_sum fun j hj ↦ by simp [hF j hj]

/-- Continuous linear embedding `BMO(ℤ^n) / ℂ →L[ℂ] (H^{1, ∞, 0}_{at}(ℤ^n))^*` of norm `≤ 1`. -/
@[expose] noncomputable def discreteBMOPairing {n : ℕ} :
    DiscreteBMOQuotient n →L[ℂ] StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun b ↦ discreteBMOLinearFunctional b.mem) (fun b₁ b₂ h ↦ by
          obtain ⟨c, hc⟩ := mem_constBMOSubmodule_iff.mp ((Submodule.quotientRel_def _).mp h)
          have hc' : ∀ j, b₁.toFun j - b₂.toFun j = c := fun j ↦ by
            have hj := congrFun hc j
            simpa only [DiscreteBMOSpace.sub_toFun, Pi.sub_apply] using hj
          let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
          refine DiscreteAtomicHardySpace.ext_of_ofAtom fun {Q} {a} ha ↦ ?_
          rw [discreteBMOLinearFunctional_ofAtom b₁.mem ha,
            discreteBMOLinearFunctional_ofAtom b₂.mem ha]
          have hsub : ∑ j ∈ Q, (b₁.toFun j - b₂.toFun j) * a j = 0 := by
            simp_rw [hc', ← Finset.mul_sum, ha.sum_eq_zero, mul_zero]
          simpa [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hsub)
      map_add' := fun p q ↦ by
        let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
        induction p using DiscreteBMOQuotient.induction_on with
        | h b₁ h₁ => induction q using DiscreteBMOQuotient.induction_on with
          | h b₂ h₂ =>
            refine DiscreteAtomicHardySpace.ext_of_ofAtom fun {Q} {a} ha ↦ ?_
            have h1 : DiscreteBMOQuotient.mk h₁ + DiscreteBMOQuotient.mk h₂ =
                DiscreteBMOQuotient.mk (h₁.add h₂) := rfl
            rw [h1]
            change discreteBMOLinearFunctional (h₁.add h₂)
                (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) =
              discreteBMOLinearFunctional h₁ (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) +
                discreteBMOLinearFunctional h₂ (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha)
            simp only [discreteBMOLinearFunctional_ofAtom, Pi.add_apply, add_mul,
              Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
        induction p using DiscreteBMOQuotient.induction_on with
        | h b hb =>
          refine DiscreteAtomicHardySpace.ext_of_ofAtom fun {Q} {a} ha ↦ ?_
          have h1 : c • DiscreteBMOQuotient.mk hb = DiscreteBMOQuotient.mk (hb.smul c) := rfl
          rw [RingHom.id_apply, h1]
          change discreteBMOLinearFunctional (hb.smul c)
              (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) =
            c * discreteBMOLinearFunctional hb (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha)
          simp only [discreteBMOLinearFunctional_ofAtom, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum] }
    1
    (fun q ↦ by
      induction q using DiscreteBMOQuotient.induction_on with
      | h b hb =>
        rw [one_mul, DiscreteBMOQuotient.norm_mk]
        exact norm_discreteBMOLinearFunctional_le hb)

@[simp] theorem discreteBMOPairing_mk {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    discreteBMOPairing (DiscreteBMOQuotient.mk hb) = discreteBMOLinearFunctional hb := rfl

/-- Evaluation of `discreteBMOPairing` on a single `(1, ∞, 0)`-atom. -/
theorem discreteBMOPairing_ofAtom {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom 1 ∞ 0 Q a) :
    discreteBMOPairing (DiscreteBMOQuotient.mk hb)
      (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) =
      ∑ j ∈ Q, b j * a j := by
  rw [discreteBMOPairing_mk, discreteBMOLinearFunctional_ofAtom]

/-- Atomic-decomposition series representation for `discreteBMOPairing`. -/
theorem discreteBMOPairing_eq_tsum_of_decomp {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {f : DiscreteAtomicHardySpace n 1 ∞ 0}
    {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)} {a : ℕ → (Fin n → ℤ) → ℂ}
    (hdec : IsDiscreteAtomicDecomp 1 ∞ 0 f.toFun lam Q a) :
    HasSum (fun k : ℕ ↦ lam k * ∑ j ∈ Q k, b j * a k j)
      (discreteBMOPairing (DiscreteBMOQuotient.mk hb) f) := by
  rw [discreteBMOPairing_mk]; exact discreteBMOLinearFunctional_eq_tsum_of_decomp hb hdec

/-- Operator norm bound `‖discreteBMOPairing‖ ≤ 1`. -/
theorem norm_discreteBMOPairing_le {n : ℕ} :
    ‖(discreteBMOPairing (n := n) :
      DiscreteBMOQuotient n →L[ℂ] StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Elementary dipole `δ_j - δ₀` on `ℤ^n`. -/
@[expose] def singleSubZero {n : ℕ} (j : Fin n → ℤ) : (Fin n → ℤ) → ℂ :=
  fun k ↦ (if k = j then 1 else 0) - (if k = 0 then 1 else 0)

/-- The normalized dipole `|Q|⁻¹ (δ_j - δ₀)` is a `(1, ∞, 0)`-atom on `cubeContaining 0 j`. -/
theorem isDiscretePQAtom_invCard_singleSubZero {n : ℕ} (j : Fin n → ℤ) :
    IsDiscretePQAtom 1 ∞ 0 (cubeContaining 0 j)
      (((cubeContaining (0 : Fin n → ℤ) j).card : ℂ)⁻¹ • singleSubZero j) := by
  let Q := cubeContaining (0 : Fin n → ℤ) j
  have hQ := isDiscreteCube_cubeContaining (0 : Fin n → ℤ) j
  have h0 : (0 : Fin n → ℤ) ∈ Q := left_mem_cubeContaining 0 j
  have hj : j ∈ Q := right_mem_cubeContaining 0 j
  rw [isDiscretePQAtom_top_iff]
  refine ⟨hQ, fun k hk ↦ ?_, fun k ↦ ?_, fun β hβ ↦ ?_⟩
  · have hkj : k ≠ j := fun h ↦ hk (by subst h; exact hj)
    have hk0 : k ≠ 0 := fun h ↦ hk (by subst h; exact h0)
    simp [singleSubZero, hkj, hk0]
  · have hnorm1 : ‖singleSubZero j k‖ ≤ 1 := by
      by_cases hj0 : j = 0
      · subst hj0; simp [singleSubZero]
      · by_cases hkj : k = j <;> by_cases hk0 : k = 0
        · exact False.elim (hj0 (hkj.symm.trans hk0))
        · subst hkj; simp [singleSubZero, hj0]
        · subst hk0; simp [singleSubZero, Ne.symm hj0]
        · simp [singleSubZero, hkj, hk0]
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast, inv_one,
      Real.rpow_neg_one]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hnorm1
  · have hβ0 : β = 0 := funext fun l ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hβ)
    subst hβ0
    simp_rw [multiPow_zero_exp, one_mul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hsum : ∑ k ∈ Q, singleSubZero j k = 0 := by
      simp [singleSubZero, Finset.sum_sub_distrib, hj, h0]
    rw [hsum, mul_zero]

/-- `δ_j - δ₀` as an element of `H^{1, ∞, 0}_{at}(ℤ^n)`. -/
@[expose] noncomputable def singleSubZeroHardy {n : ℕ} (j : Fin n → ℤ) :
    DiscreteAtomicHardySpace n 1 ∞ 0 :=
  ((cubeContaining (0 : Fin n → ℤ) j).card : ℂ) •
    DiscreteAtomicHardySpace.ofAtom zero_lt_one (isDiscretePQAtom_invCard_singleSubZero j)

@[simp] theorem singleSubZeroHardy_toFun {n : ℕ} (j : Fin n → ℤ) :
    (singleSubZeroHardy j).toFun = singleSubZero j := by
  ext k
  have hne : ((cubeContaining (0 : Fin n → ℤ) j).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (isDiscreteCube_cubeContaining (0 : Fin n → ℤ) j).card_pos.ne'
  simp only [singleSubZeroHardy, DiscreteAtomicHardySpace.smul_toFun,
    DiscreteAtomicHardySpace.coe_ofAtom, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Explicit `BMO(ℤ^n)` representer `b(j) = Λ(δ_j - δ₀)` of `Λ ∈ (H^{1, ∞, 0}_{at}(ℤ^n))^*`. -/
@[expose] noncomputable def discreteDualBMORep {n : ℕ}
    (Λ : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0)) (j : Fin n → ℤ) : ℂ :=
  Λ (singleSubZeroHardy j)

/-- Definitional equation for `discreteDualBMORep`. -/
theorem discreteDualBMORep_def {n : ℕ}
    (Λ : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0)) (j : Fin n → ℤ) :
    discreteDualBMORep Λ j = Λ (singleSubZeroHardy j) := rfl

private lemma ofAtom_eq_sum_singleSubZero {n : ℕ} {Q : Finset (Fin n → ℤ)}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom 1 ∞ 0 Q a) :
    DiscreteAtomicHardySpace.ofAtom zero_lt_one ha = ∑ j ∈ Q, a j • singleSubZeroHardy j := by
  ext k
  have hsum : (∑ j ∈ Q, a j • singleSubZeroHardy j).toFun k =
      ∑ j ∈ Q, a j * singleSubZero j k := by
    have heval : ∀ (s : Finset (Fin n → ℤ)),
        (∑ j ∈ s, a j • singleSubZeroHardy j).toFun k = ∑ j ∈ s, a j * singleSubZero j k :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, DiscreteAtomicHardySpace.add_toFun,
            Pi.add_apply, ih, DiscreteAtomicHardySpace.smul_toFun, Pi.smul_apply, smul_eq_mul,
            singleSubZeroHardy_toFun]
    exact heval Q
  rw [DiscreteAtomicHardySpace.coe_ofAtom, hsum]
  simp_rw [singleSubZero, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Q, a j * (if k = j then (1 : ℂ) else 0) = a k := by
    by_cases hk : k ∈ Q
    · rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne.symm]) (fun h ↦ False.elim (h hk))]
      simp
    · rw [ha.eq_zero_of_notMem k hk]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rintro rfl; exact hk hj]
  have h2 : ∑ j ∈ Q, a j * (if k = (0 : Fin n → ℤ) then (1 : ℂ) else 0) = 0 := by
    simp_rw [← Finset.sum_mul, ha.sum_eq_zero, zero_mul]
  rw [h1, h2, sub_zero]

/-- Recovery of `Λ(a)` on a `(1, ∞, 0)`-atom via `discreteDualBMORep Λ`. -/
theorem apply_ofAtom_eq_sum_discreteDualBMORep {n : ℕ}
    (Λ : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0))
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom 1 ∞ 0 Q a) :
    Λ (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) = ∑ j ∈ Q, discreteDualBMORep Λ j * a j := by
  rw [ofAtom_eq_sum_singleSubZero ha, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, discreteDualBMORep_def]

/-- `BMO` seminorm bound `discreteCubeBMOENorm (discreteDualBMORep Λ) ≤ 2 * ‖Λ‖`. -/
theorem discreteCubeBMOENorm_discreteDualBMORep_le {n : ℕ}
    (Λ : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0)) :
    discreteCubeBMOENorm (discreteDualBMORep Λ) ≤ 2 * ENNReal.ofReal ‖Λ‖ := by
  let b := discreteDualBMORep Λ
  refine discreteCubeBMOENorm_le fun Q hQ ↦ ?_
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  let u : (Fin n → ℤ) → ℂ := fun j ↦
    if j ∈ Q ∧ b j - discreteCubeMean b Q ≠ 0 then
      star (b j - discreteCubeMean b Q) / (‖b j - discreteCubeMean b Q‖ : ℂ)
    else 0
  have hu_norm : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ by
    dsimp only [u]; split_ifs with h
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr h.2), div_self (norm_pos_iff.mpr h.2).ne']
    · norm_num
  have hu_mul : ∀ j ∈ Q, (b j - discreteCubeMean b Q) * u j =
      (‖b j - discreteCubeMean b Q‖ : ℂ) := fun j hj ↦ by
    dsimp only [u]; by_cases h0 : b j - discreteCubeMean b Q = 0
    · simp [hj, h0]
    · simp only [hj, h0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hnz : (‖b j - discreteCubeMean b Q‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      change (b j - discreteCubeMean b Q) *
        (starRingEnd ℂ (b j - discreteCubeMean b Q) / (‖b j - discreteCubeMean b Q‖ : ℂ)) = _
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _ hnz]
  let a : (Fin n → ℤ) → ℂ := fun j ↦
    if j ∈ Q then ((2 * (Q.card : ℂ))⁻¹ * (u j - discreteCubeMean u Q)) else 0
  have ha : IsDiscretePQAtom 1 ∞ 0 Q a := by
    rw [isDiscretePQAtom_top_iff]
    refine ⟨hQ, fun j hj ↦ by simp [a, hj], fun j ↦ ?_, fun β hβ ↦ ?_⟩
    · dsimp only [a]; split_ifs with hj
      · have hum : ‖discreteCubeMean u Q‖ ≤ 1 := by
          rw [discreteCubeMean_def, norm_mul, norm_inv, Complex.norm_natCast]
          calc
            (Q.card : ℝ)⁻¹ * ‖∑ i ∈ Q, u i‖ ≤ (Q.card : ℝ)⁻¹ * ∑ i ∈ Q, ‖u i‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hQ_pos.le)
            _ ≤ (Q.card : ℝ)⁻¹ * ∑ _i ∈ Q, (1 : ℝ) := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ hu_norm i) (inv_nonneg.mpr hQ_pos.le)
            _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hQ_pos.ne']
        have hdiff : ‖u j - discreteCubeMean u Q‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hu_norm j, hum])
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, mul_inv,
          inv_one, Real.rpow_neg_one]
        nlinarith [inv_nonneg.mpr hQ_pos.le]
      · simp [Real.rpow_nonneg (Nat.cast_nonneg _) _]
    · have hβ0 : β = 0 := funext fun l ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hβ)
      subst hβ0; simp only [multiPow_zero_exp, one_mul, a]
      have heq : (∑ j ∈ Q,
            if j ∈ Q then (2 * (Q.card : ℂ))⁻¹ * (u j - discreteCubeMean u Q) else 0) =
          (2 * (Q.card : ℂ))⁻¹ * ∑ j ∈ Q, (u j - discreteCubeMean u Q) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rw [heq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, discreteCubeMean_def,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hQ.card_pos.ne'), one_mul, sub_self,
        mul_zero]
  have hsum_a : ∑ j ∈ Q, b j * a j = (2⁻¹ : ℂ) * (discreteCubeMeanOsc b Q : ℂ) := by
    have hc1 : ∑ j ∈ Q, b j * a j = ∑ j ∈ Q, (b j - discreteCubeMean b Q) * a j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.sum_eq_zero, mul_zero,
        sub_zero]
    have hc2 : ∑ j ∈ Q, (b j - discreteCubeMean b Q) * a j = (2 * (Q.card : ℂ))⁻¹ *
        ∑ j ∈ Q, (b j - discreteCubeMean b Q) * (u j - discreteCubeMean u Q) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [a]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; ring
    have hc3 : ∑ j ∈ Q, (b j - discreteCubeMean b Q) * discreteCubeMean u Q = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        discreteCubeMean_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hQ.card_pos.ne'),
        one_mul, sub_self, zero_mul]
    rw [hc1, hc2]; simp_rw [mul_sub, Finset.sum_sub_distrib, hc3, sub_zero]
    have hc4 : ∑ j ∈ Q, (b j - discreteCubeMean b Q) * u j =
        ((∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl hu_mul
    rw [hc4, discreteCubeMeanOsc_def, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_inv]; ring
  have hbound : ‖Λ (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha)‖ ≤ ‖Λ‖ :=
    (Λ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg Λ)
      (DiscreteAtomicHardySpace.norm_ofAtom_le_one ha))
  rw [apply_ofAtom_eq_sum_discreteDualBMORep Λ ha] at hbound
  change ‖∑ j ∈ Q, b j * a j‖ ≤ ‖Λ‖ at hbound
  rw [hsum_a, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv,
    show ‖(2 : ℂ)‖ = 2 by norm_num, abs_of_nonneg (discreteCubeMeanOsc_nonneg b Q)] at hbound
  calc
    ENNReal.ofReal (discreteCubeMeanOsc b Q) ≤ ENNReal.ofReal (2 * ‖Λ‖) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * ENNReal.ofReal ‖Λ‖ := by rw [ENNReal.ofReal_mul zero_le_two]; norm_num

/-- Every `Λ ∈ (H^{1, ∞, 0}_{at}(ℤ^n))^*` induces a sequence in `BMO(ℤ^n)`. -/
theorem memDiscreteCubeBMO_discreteDualBMORep {n : ℕ}
    (Λ : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0)) :
    MemDiscreteCubeBMO (discreteDualBMORep Λ) :=
  (discreteCubeBMOENorm_discreteDualBMORep_le Λ).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

private noncomputable def discreteDualBMORepCLM (n : ℕ) :
    StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0) →L[ℂ] DiscreteBMOQuotient n :=
  LinearMap.mkContinuous
    { toFun := fun Λ ↦ DiscreteBMOQuotient.mk (memDiscreteCubeBMO_discreteDualBMORep Λ)
      map_add' := fun Λ₁ Λ₂ ↦ by
        rw [← DiscreteBMOQuotient.mk_add, DiscreteBMOQuotient.mk_eq_mk_iff]
        exact ⟨0, funext fun j ↦ by simp [discreteDualBMORep_def]⟩
      map_smul' := fun c Λ ↦ by
        rw [RingHom.id_apply, ← DiscreteBMOQuotient.mk_smul, DiscreteBMOQuotient.mk_eq_mk_iff]
        exact ⟨0, funext fun j ↦ by simp [discreteDualBMORep_def]⟩ }
    2
    (fun Λ ↦ by
      change ‖DiscreteBMOQuotient.mk (memDiscreteCubeBMO_discreteDualBMORep Λ)‖ ≤ 2 * ‖Λ‖
      rw [DiscreteBMOQuotient.norm_mk, discreteCubeBMONorm_def]
      have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top).ne
        (discreteCubeBMOENorm_discreteDualBMORep_le Λ)
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg Λ)] using h)

private lemma discreteDualBMORep_discreteBMOPairing {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) (j : Fin n → ℤ) :
    discreteDualBMORep (discreteBMOPairing (DiscreteBMOQuotient.mk hb)) j = b j - b 0 := by
  rw [discreteDualBMORep_def, discreteBMOPairing_mk]
  rw [discreteBMOLinearFunctional_eq_sum_of_finite_support hb (F := cubeContaining 0 j)
    (fun k hk ↦ by
      rw [singleSubZeroHardy_toFun]
      have hkj : k ≠ j := fun h ↦ hk (h ▸ right_mem_cubeContaining 0 j)
      have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ left_mem_cubeContaining 0 j)
      simp [singleSubZero, hkj, hk0])]
  simp only [singleSubZeroHardy_toFun, singleSubZero, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', right_mem_cubeContaining 0 j,
    left_mem_cubeContaining 0 j, ite_true]

/-- Fefferman–Stein Banach isomorphism `BMO(ℤ^n) / ℂ ≃L[ℂ] (H^{1, ∞, 0}_{at}(ℤ^n))^*`. -/
noncomputable def discreteBMOEquivDualHardyOne {n : ℕ} :
    DiscreteBMOQuotient n ≃L[ℂ] StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0) :=
  ContinuousLinearEquiv.equivOfInverse
    discreteBMOPairing
    (discreteDualBMORepCLM n)
    (fun q ↦ by
      induction q using DiscreteBMOQuotient.induction_on with
      | h b hb =>
        change DiscreteBMOQuotient.mk (memDiscreteCubeBMO_discreteDualBMORep
          (discreteBMOPairing (DiscreteBMOQuotient.mk hb))) = DiscreteBMOQuotient.mk hb
        rw [DiscreteBMOQuotient.mk_eq_mk_iff]
        refine ⟨-b 0, funext fun j ↦ ?_⟩
        rw [Pi.sub_apply, discreteDualBMORep_discreteBMOPairing hb j]
        ring)
    (fun Λ ↦ by
      let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
      refine DiscreteAtomicHardySpace.ext_of_ofAtom fun {Q} {a} ha ↦ ?_
      change discreteBMOPairing (DiscreteBMOQuotient.mk (memDiscreteCubeBMO_discreteDualBMORep Λ))
        (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) =
        Λ (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha)
      rw [discreteBMOPairing_ofAtom, apply_ofAtom_eq_sum_discreteDualBMORep])

/-- Forward action of `discreteBMOEquivDualHardyOne` equals `discreteBMOPairing`. -/
theorem discreteBMOEquivDualHardyOne_apply {n : ℕ} (q : DiscreteBMOQuotient n) :
    discreteBMOEquivDualHardyOne q = discreteBMOPairing q := by rfl

/-- Evaluation of `discreteBMOEquivDualHardyOne` on a `(1, ∞, 0)`-atom. -/
theorem discreteBMOEquivDualHardyOne_mk_ofAtom {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom 1 ∞ 0 Q a) :
    discreteBMOEquivDualHardyOne (DiscreteBMOQuotient.mk hb)
        (DiscreteAtomicHardySpace.ofAtom zero_lt_one ha) =
      ∑ j ∈ Q, b j * a j := by
  rw [discreteBMOEquivDualHardyOne_apply, discreteBMOPairing_ofAtom]

/-- Inverse action of `discreteBMOEquivDualHardyOne` maps `Λ` to `[discreteDualBMORep Λ]`. -/
theorem discreteBMOEquivDualHardyOne_symm_apply {n : ℕ}
    (Λ : StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0)) :
    (discreteBMOEquivDualHardyOne (n := n)).symm Λ =
      DiscreteBMOQuotient.mk (memDiscreteCubeBMO_discreteDualBMORep Λ) := by rfl

/-- Operator norm bound `‖discreteBMOEquivDualHardyOne‖ ≤ 1`. -/
theorem norm_discreteBMOEquivDualHardyOne_le {n : ℕ} :
    ‖((discreteBMOEquivDualHardyOne (n := n)) :
      DiscreteBMOQuotient n →L[ℂ] StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0))‖ ≤ 1 :=
  norm_discreteBMOPairing_le

/-- Inverse operator norm bound `‖(discreteBMOEquivDualHardyOne).symm‖ ≤ 2`. -/
theorem norm_discreteBMOEquivDualHardyOne_symm_le {n : ℕ} :
    ‖((discreteBMOEquivDualHardyOne (n := n)).symm :
      StrongDual ℂ (DiscreteAtomicHardySpace n 1 ∞ 0) →L[ℂ] DiscreteBMOQuotient n)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun Λ ↦ ?_
  rw [discreteBMOEquivDualHardyOne]
  change ‖(discreteDualBMORepCLM n) Λ‖ ≤ 2 * ‖Λ‖
  exact (discreteDualBMORepCLM n).le_opNorm Λ |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_two _) (norm_nonneg _))

end FeffermanStein

/-! ### 2. Separated Dipole Logarithmic Growth Witness -/

section SeparatedDipoleWitness

/-- Separated lattice dipole `δ₀ - δ_{R e₁}` along the first coordinate axis on `ℤ^n`. -/
@[expose] def separatedDipole {n : ℕ} (hn : 1 ≤ n) (R : ℕ) : (Fin n → ℤ) → ℂ :=
  fun j ↦ (if j = 0 then (1 : ℂ) else 0) -
    (if j = Pi.single (⟨0, hn⟩ : Fin n) (R : ℤ) then (1 : ℂ) else 0)

/-- Express `separatedDipole hn R` as `-singleSubZero (R • e₁)`. -/
theorem separatedDipole_eq_neg_singleSubZero {n : ℕ} (hn : 1 ≤ n) (R : ℕ) :
    separatedDipole hn R = - singleSubZero (Pi.single (⟨0, hn⟩ : Fin n) (R : ℤ)) := by
  ext j; simp [separatedDipole, singleSubZero]

/-- Every separated dipole `δ₀ - δ_{R e₁}` belongs to `H^{1, ∞, 0}_{at}(ℤ^n)`. -/
theorem memDiscreteAtomicHardy_separatedDipole {n : ℕ} (hn : 1 ≤ n) (R : ℕ) :
    MemDiscreteAtomicHardy n 1 ∞ 0 (separatedDipole hn R) := by
  rw [separatedDipole_eq_neg_singleSubZero]
  have hmem := (singleSubZeroHardy (Pi.single (⟨0, hn⟩ : Fin n) (R : ℤ))).mem.neg zero_lt_one
  rwa [singleSubZeroHardy_toFun] at hmem

/-- `δ₀ - δ_{R e₁}` as an element of `DiscreteAtomicHardySpace n 1 ∞ 0`. -/
@[expose] noncomputable def separatedDipoleHardy {n : ℕ} (hn : 1 ≤ n) (R : ℕ) :
    DiscreteAtomicHardySpace n 1 ∞ 0 :=
  ⟨separatedDipole hn R, memDiscreteAtomicHardy_separatedDipole hn R⟩

@[simp] theorem separatedDipoleHardy_toFun {n : ℕ} (hn : 1 ≤ n) (R : ℕ) :
    (separatedDipoleHardy hn R).toFun = separatedDipole hn R := rfl

private noncomputable def cubeAvg {n : ℕ} (Q : Finset (Fin n → ℤ)) : (Fin n → ℤ) → ℂ :=
  fun j ↦ if j ∈ Q then (Q.card : ℂ)⁻¹ else 0

private lemma cubeAvg_discreteCube_one {n : ℕ} (u : Fin n → ℤ) :
    cubeAvg (discreteCube u 1) = fun j ↦ if j = u then (1 : ℂ) else 0 := by
  ext j; simp [cubeAvg, discreteCube_one]

private lemma isDiscretePQAtom_cubeAvgDiff {n : ℕ} {A B : Finset (Fin n → ℤ)}
    (hA : IsDiscreteCube A) (hB : IsDiscreteCube B) (hAB : A ⊆ B)
    (hcard : B.card = 2 ^ n * A.card) :
    IsDiscretePQAtom 1 ∞ 0 B
      (((2 ^ n : ℕ) : ℂ)⁻¹ • (cubeAvg A - cubeAvg B)) := by
  rw [isDiscretePQAtom_top_iff]
  refine ⟨hB, fun j hj ↦ ?_, fun j ↦ ?_, fun β hβ ↦ ?_⟩
  · have hjA : j ∉ A := fun h ↦ hj (hAB h)
    simp [cubeAvg, hj, hjA]
  · have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hAB_le : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    have hdiff_le : ‖cubeAvg A j - cubeAvg B j‖ ≤ (A.card : ℝ)⁻¹ := by
      by_cases hjA : j ∈ A
      · have hjB : j ∈ B := hAB hjA
        have hsubC : (A.card : ℂ)⁻¹ - (B.card : ℂ)⁻¹ =
            (((A.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast; rfl
        simp only [cubeAvg, hjA, hjB, ↓reduceIte]
        rw [hsubC, Complex.norm_real, Real.norm_eq_abs]
        have hnonneg : 0 ≤ (A.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹ :=
          sub_nonneg.mpr (inv_anti₀ hA_pos hAB_le)
        rw [abs_of_nonneg hnonneg]
        linarith [inv_nonneg.mpr hB_pos.le]
      · by_cases hjB : j ∈ B
        · simp only [cubeAvg, hjA, hjB, ↓reduceIte, zero_sub, norm_neg, norm_inv,
            Complex.norm_natCast]
          exact inv_anti₀ hA_pos hAB_le
        · simp [cubeAvg, hjA, hjB, inv_nonneg.mpr hA_pos.le]
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, norm_mul, norm_inv, Complex.norm_natCast,
      inv_one, Real.rpow_neg_one]
    have hprod : ((2 ^ n : ℕ) : ℝ)⁻¹ * (A.card : ℝ)⁻¹ = (B.card : ℝ)⁻¹ := by
      rw [hcard, Nat.cast_mul, mul_inv]
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have hβ0 : β = 0 := funext fun l ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hβ)
    subst hβ0
    simp_rw [multiPow_zero_exp, one_mul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Pi.sub_apply, Finset.sum_sub_distrib]
    have hsumA : ∑ j ∈ B, cubeAvg A j = 1 := by
      have h1 : ∑ j ∈ B, cubeAvg A j = ∑ j ∈ A, (A.card : ℂ)⁻¹ := by
        rw [← Finset.sum_subset hAB (fun j _ hjA ↦ by simp [cubeAvg, hjA])]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [cubeAvg, hj]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne')
    have hsumB : ∑ j ∈ B, cubeAvg B j = 1 := by
      have h1 : ∑ j ∈ B, cubeAvg B j = ∑ _j ∈ B, (B.card : ℂ)⁻¹ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [cubeAvg, hj]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB.card_pos.ne')
    rw [hsumA, hsumB, sub_self, mul_zero]

/-- Upper logarithmic `H^{1, ∞, 0}_{at}` norm bound for the separated dipole `δ₀ - δ_{R e₁}`. -/
theorem exists_discreteAtomicHardyNorm_separatedDipole_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_up > (0 : ℝ), ∀ R : ℕ, 1 ≤ R →
      discreteAtomicHardyNorm n 1 ∞ 0 (separatedDipole hn R) ≤
        C_up * (1 + Real.log (1 + (R : ℝ))) := by
  refine ⟨(4 + 2 / Real.log 2) * (2 : ℝ) ^ n, ?_, fun R hR ↦ ?_⟩
  · exact mul_pos (add_pos (by norm_num) (div_pos zero_lt_two (Real.log_pos one_lt_two)))
      (pow_pos zero_lt_two n)
  · let K : ℕ := Nat.clog 2 (R + 1)
    let xR : Fin n → ℤ := Pi.single (⟨0, hn⟩ : Fin n) (R : ℤ)
    let Q₀ : ℕ → Finset (Fin n → ℤ) := fun k ↦ discreteCube (0 : Fin n → ℤ) (2 ^ k)
    let Q₁ : ℕ → Finset (Fin n → ℤ) := fun k ↦ discreteCube xR (2 ^ k)
    have hQ₀_cube : ∀ k, IsDiscreteCube (Q₀ k) := fun k ↦
      isDiscreteCube_discreteCube _ (Nat.one_le_pow k 2 zero_lt_two)
    have hQ₁_cube : ∀ k, IsDiscreteCube (Q₁ k) := fun k ↦
      isDiscreteCube_discreteCube _ (Nat.one_le_pow k 2 zero_lt_two)
    have hQ₀_sub : ∀ k, Q₀ k ⊆ Q₀ (k + 1) := fun k j hj ↦ by
      rw [mem_discreteCube] at hj ⊢; intro i
      have hi := hj i
      have hpow : (2 ^ k : ℤ) ≤ (2 ^ (k + 1) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k)
      exact ⟨hi.1, hi.2.trans_le (Int.add_le_add_left hpow _)⟩
    have hQ₁_sub : ∀ k, Q₁ k ⊆ Q₁ (k + 1) := fun k j hj ↦ by
      rw [mem_discreteCube] at hj ⊢; intro i
      have hi := hj i
      have hpow : (2 ^ k : ℤ) ≤ (2 ^ (k + 1) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k)
      exact ⟨hi.1, hi.2.trans_le (Int.add_le_add_left hpow _)⟩
    have hR_le_pow : R ≤ 2 ^ K := by
      have h := Nat.le_pow_clog one_lt_two (R + 1)
      dsimp only [K]
      omega
    have hQ₁_sub_Q₀ : Q₁ K ⊆ Q₀ (K + 1) := fun j hj ↦ by
      rw [mem_discreteCube] at hj ⊢; intro i
      have hi := hj i
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0
        have hxR0 : xR ⟨0, hn⟩ = (R : ℤ) := Pi.single_eq_same _ _
        rw [hxR0] at hi
        simp only [Pi.zero_apply]
        have hpow : ((2 ^ (K + 1) : ℕ) : ℤ) = ((2 ^ K : ℕ) : ℤ) + ((2 ^ K : ℕ) : ℤ) := by
          have : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
          omega
        exact ⟨by omega, by omega⟩
      · have hxRi : xR i = 0 := Pi.single_eq_of_ne hi0 _
        rw [hxRi] at hi
        simp only [Pi.zero_apply] at hi ⊢
        have hpow : ((2 ^ K : ℕ) : ℤ) ≤ ((2 ^ (K + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.le_succ K)
        exact ⟨hi.1, hi.2.trans_le (by omega)⟩
    have hcard₀ : ∀ k, (Q₀ (k + 1)).card = 2 ^ n * (Q₀ k).card := fun k ↦ by
      simp only [Q₀, card_discreteCube]
      rw [pow_succ', mul_pow]
    have hcard₁ : ∀ k, (Q₁ (k + 1)).card = 2 ^ n * (Q₁ k).card := fun k ↦ by
      simp only [Q₁, card_discreteCube]
      rw [pow_succ', mul_pow]
    have hcard_cross : (Q₀ (K + 1)).card = 2 ^ n * (Q₁ K).card := by
      simp only [Q₀, Q₁, card_discreteCube]
      rw [pow_succ', mul_pow]
    let d₀ : ℕ → (Fin n → ℤ) → ℂ := fun k ↦
      ((2 ^ n : ℕ) : ℂ)⁻¹ • (cubeAvg (Q₀ k) - cubeAvg (Q₀ (k + 1)))
    let d₁ : ℕ → (Fin n → ℤ) → ℂ := fun k ↦
      ((2 ^ n : ℕ) : ℂ)⁻¹ • (cubeAvg (Q₁ k) - cubeAvg (Q₁ (k + 1)))
    let dCross : (Fin n → ℤ) → ℂ :=
      ((2 ^ n : ℕ) : ℂ)⁻¹ • (cubeAvg (Q₁ K) - cubeAvg (Q₀ (K + 1)))
    let c2n : ℂ := ((2 ^ n : ℕ) : ℂ)
    have hmul_c2n : ∀ x : ℂ, c2n * (((2 ^ n : ℕ) : ℂ)⁻¹ * x) = x := fun x ↦ by
      have hnz : c2n ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
      dsimp only [c2n]
      rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
    let lam : ℕ → ℂ := fun m ↦
      if m < K + 1 then c2n else if m < 2 * K + 2 then -c2n else 0
    let Qs : ℕ → Finset (Fin n → ℤ) := fun m ↦
      if m < K + 1 then Q₀ (m + 1)
      else if m = K + 1 then Q₀ (K + 1)
      else if m < 2 * K + 2 then Q₁ (m - (K + 2) + 1)
      else discreteCube 0 1
    let as : ℕ → (Fin n → ℤ) → ℂ := fun m ↦
      if m < K + 1 then d₀ m
      else if m = K + 1 then dCross
      else if m < 2 * K + 2 then d₁ (m - (K + 2))
      else 0
    have hatom : ∀ m : ℕ, IsDiscretePQAtom 1 ∞ 0 (Qs m) (as m) := fun m ↦ by
      dsimp only [Qs, as]
      split_ifs with h1 h2 h3
      · exact isDiscretePQAtom_cubeAvgDiff (hQ₀_cube m) (hQ₀_cube (m + 1)) (hQ₀_sub m) (hcard₀ m)
      · exact isDiscretePQAtom_cubeAvgDiff (hQ₁_cube K) (hQ₀_cube (K + 1)) hQ₁_sub_Q₀ hcard_cross
      · have hidx : m - (K + 2) + 1 = (m - (K + 2)) + 1 := rfl
        rw [hidx]
        exact isDiscretePQAtom_cubeAvgDiff (hQ₁_cube _) (hQ₁_cube _) (hQ₁_sub _) (hcard₁ _)
      · exact isDiscretePQAtom_zero 1 ∞ 0 (isDiscreteCube_discreteCube 0 le_rfl)
    have hsum_dip : ∀ j : Fin n → ℤ,
        ∑ m ∈ Finset.range (2 * K + 2), lam m * as m j = separatedDipole hn R j := fun j ↦ by
      have hsplit : Finset.range (2 * K + 2) =
          (Finset.range (K + 1) ∪ {K + 1}) ∪
            (Finset.range K).image (fun r ↦ K + 2 + r) := by
        ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_image]
        constructor
        · intro hm
          by_cases h1 : m < K + 1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : m = K + 1
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨m - (K + 2), by omega, by omega⟩
        · rintro ((h1 | rfl) | ⟨r, hr, rfl⟩) <;> omega
      have hd1 : Disjoint (Finset.range (K + 1)) ({K + 1} : Finset ℕ) := by
        simp [Finset.disjoint_singleton_right]
      have hd2 : Disjoint (Finset.range (K + 1) ∪ {K + 1})
          ((Finset.range K).image (fun r ↦ K + 2 + r)) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_image] at hm1 hm2
        omega
      rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have hs1 : ∑ m ∈ Finset.range (K + 1), lam m * as m j =
          cubeAvg (Q₀ 0) j - cubeAvg (Q₀ (K + 1)) j := by
        have hterm : ∀ m ∈ Finset.range (K + 1),
            lam m * as m j = cubeAvg (Q₀ m) j - cubeAvg (Q₀ (m + 1)) j := fun m hm ↦ by
          rw [Finset.mem_range] at hm
          dsimp only [lam, as, d₀]
          simp only [hm, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          exact hmul_c2n (cubeAvg (Q₀ m) j - cubeAvg (Q₀ (m + 1)) j)
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun m ↦ cubeAvg (Q₀ m) j) (K + 1)]
      have hs2 : lam (K + 1) * as (K + 1) j = cubeAvg (Q₀ (K + 1)) j - cubeAvg (Q₁ K) j := by
        dsimp only [lam, as, dCross]
        simp only [lt_self_iff_false, ↓reduceIte, show K + 1 < 2 * K + 2 by omega, neg_mul,
          Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hmul_c2n (cubeAvg (Q₁ K) j - cubeAvg (Q₀ (K + 1)) j)]
        ring
      have hs3 : ∑ m ∈ (Finset.range K).image (fun r ↦ K + 2 + r), lam m * as m j =
          cubeAvg (Q₁ K) j - cubeAvg (Q₁ 0) j := by
        rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ by omega)]
        have hterm : ∀ r ∈ Finset.range K,
            lam (K + 2 + r) * as (K + 2 + r) j =
              cubeAvg (Q₁ (r + 1)) j - cubeAvg (Q₁ r) j := fun r hr ↦ by
          rw [Finset.mem_range] at hr
          dsimp only [lam, as, d₁]
          have hn1 : ¬ (K + 2 + r < K + 1) := by omega
          have hn2 : ¬ (K + 2 + r = K + 1) := by omega
          have hl2 : K + 2 + r < 2 * K + 2 := by omega
          simp only [hn1, hn2, hl2, ↓reduceIte, show K + 2 + r - (K + 2) = r by omega, neg_mul,
            Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          rw [hmul_c2n (cubeAvg (Q₁ r) j - cubeAvg (Q₁ (r + 1)) j)]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun r ↦ cubeAvg (Q₁ r) j) K]
      rw [hs1, hs2, hs3]
      have hq0 : cubeAvg (Q₀ 0) j = if j = 0 then (1 : ℂ) else 0 := by
        simpa [Q₀, pow_zero] using congrFun (cubeAvg_discreteCube_one (0 : Fin n → ℤ)) j
      have hq1 : cubeAvg (Q₁ 0) j = if j = xR then (1 : ℂ) else 0 := by
        simpa [Q₁, pow_zero] using congrFun (cubeAvg_discreteCube_one xR) j
      rw [hq0, hq1, separatedDipole]
      ring
    have hs_rpow : Summable fun m : ℕ ↦ ‖lam m‖ ^ (1 : ℝ) := by
      refine summable_of_ne_finset_zero (s := Finset.range (2 * K + 2)) fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      dsimp only [lam]
      have hn1 : ¬ m < K + 1 := by omega
      have hn2 : ¬ m < 2 * K + 2 := by omega
      simp [hn1, hn2]
    have hdec : IsDiscreteAtomicDecomp 1 ∞ 0 (separatedDipole hn R) lam Qs as :=
      { atom := hatom
        summable_rpow := hs_rpow
        hasSum := fun j ↦ by
          rw [← hsum_dip j]
          exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
            rw [Finset.mem_range, not_lt] at hm
            dsimp only [lam]
            have hn1 : ¬ m < K + 1 := by omega
            have hn2 : ¬ m < 2 * K + 2 := by omega
            simp [hn1, hn2] }
    have hnorm_lam : ∑' m : ℕ, ‖lam m‖ₑ ^ (1 : ℝ) ≤
        ENNReal.ofReal ((2 * (K : ℝ) + 2) * (2 : ℝ) ^ n) := by
      have hts : (∑' m : ℕ, ‖lam m‖ₑ ^ (1 : ℝ)) =
          ∑ m ∈ Finset.range (2 * K + 2), ‖lam m‖ₑ := by
        simp only [ENNReal.rpow_one]
        exact tsum_eq_sum fun m hm ↦ by
          rw [Finset.mem_range, not_lt] at hm
          dsimp only [lam]
          have hn1 : ¬ m < K + 1 := by omega
          have hn2 : ¬ m < 2 * K + 2 := by omega
          simp [hn1, hn2]
      rw [hts]
      have hterm : ∀ m ∈ Finset.range (2 * K + 2), ‖lam m‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) :=
        fun m _ ↦ by
          dsimp only [lam]
          have hc2n_norm : ‖c2n‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [← ofReal_norm]
            simp [c2n]
          split_ifs
          · exact hc2n_norm.le
          · rw [eNorm_neg]; exact hc2n_norm.le
          · simp
      calc
        ∑ m ∈ Finset.range (2 * K + 2), ‖lam m‖ₑ
          ≤ ∑ _m ∈ Finset.range (2 * K + 2), ENNReal.ofReal ((2 : ℝ) ^ n) :=
              Finset.sum_le_sum hterm
        _ = ((2 * K + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ n) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal ((2 * (K : ℝ) + 2) * (2 : ℝ) ^ n) := by
              rw [ENNReal.ofReal_mul (by positivity)]
              congr 1
              norm_cast
    have hnorm_le : discreteAtomicHardyNorm n 1 ∞ 0 (separatedDipole hn R) ≤
        (2 * (K : ℝ) + 2) * (2 : ℝ) ^ n := by
      rw [discreteAtomicHardyNorm_def, discreteAtomicHardyENorm_def, div_one, ENNReal.rpow_one]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((discreteAtomicHardyEPow_le_of_decomp hdec).trans hnorm_lam)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hK_pos : 1 ≤ K := by
      dsimp only [K]
      exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by simpa using by omega : 2 ^ 0 < R + 1)
    have hpow_lt : 2 ^ (K - 1) < R + 1 :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega : K - 1 < K)
    have hpow_le_R1 : (2 : ℝ) ^ (K - 1 : ℕ) ≤ 1 + (R : ℝ) := by
      exact_mod_cast (show 2 ^ (K - 1) ≤ 1 + R by omega)
    have hlog_bound : (K : ℝ) - 1 ≤ Real.log (1 + (R : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos one_lt_two),
        show ((K : ℝ) - 1) = ((K - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hK_pos, Nat.cast_one],
        ← Real.log_pow]
      exact Real.log_le_log (pow_pos zero_lt_two _) hpow_le_R1
    have hK_le : 2 * (K : ℝ) + 2 ≤ (4 + 2 / Real.log 2) * (1 + Real.log (1 + (R : ℝ))) := by
      have hlog_nn : 0 ≤ Real.log (1 + (R : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R])
      have h2l : 0 ≤ 2 / Real.log 2 := div_nonneg zero_le_two (Real.log_pos one_lt_two).le
      have hdiv_eq : 2 * (Real.log (1 + (R : ℝ)) / Real.log 2) =
          (2 / Real.log 2) * Real.log (1 + (R : ℝ)) := by ring
      have hstep : 2 * (K : ℝ) + 2 ≤ 4 + (2 / Real.log 2) * Real.log (1 + (R : ℝ)) := by
        linarith
      calc
        2 * (K : ℝ) + 2 ≤ 4 + (2 / Real.log 2) * Real.log (1 + (R : ℝ)) := hstep
        _ ≤ (4 + 2 / Real.log 2) + (4 + 2 / Real.log 2) * Real.log (1 + (R : ℝ)) := by
            nlinarith [mul_nonneg h2l hlog_nn]
        _ = (4 + 2 / Real.log 2) * (1 + Real.log (1 + (R : ℝ))) := by ring
    exact (hnorm_le.trans (mul_le_mul_of_nonneg_right hK_le (pow_nonneg zero_lt_two.le n))).trans_eq
      (by ring)

/-- Unbounded `BMO(ℤ^n)` sequence `j ↦ log(1 + |j₀|)` along the first coordinate. -/
@[expose] noncomputable def logAbsCoordBMO (n : ℕ) (hn : 1 ≤ n) : (Fin n → ℤ) → ℂ :=
  fun j ↦ (Real.log (1 + |(j ⟨0, hn⟩ : ℝ)|) : ℂ)

private lemma factorial_le_prod_succ (T : Finset ℕ) :
    (T.card.factorial : ℝ) ≤ ∏ t ∈ T, ((t : ℝ) + 1) := by
  have hgen : ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
      (k.factorial : ℝ) ≤ ∏ t ∈ S, ((t : ℝ) + 1) := by
    intro k
    induction k with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero.mp hS]
      simp
    | succ k ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let M : ℕ := S.max' hSne
      have hM_mem : M ∈ S := Finset.max'_mem S hSne
      have hS_sub : S ⊆ Finset.range (M + 1) := fun t ht ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S t ht))
      have hk_le_M : k ≤ M := by
        have := Finset.card_le_card hS_sub
        rw [Finset.card_range, hS] at this
        omega
      have hS'_card : (S.erase M).card = k := by
        rw [Finset.card_erase_of_mem hM_mem, hS]
        omega
      have hih := ih (S.erase M) hS'_card
      rw [← Finset.mul_prod_erase S (fun t ↦ (t : ℝ) + 1) hM_mem, Nat.factorial_succ,
        Nat.cast_mul]
      have hle_M1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
        exact_mod_cast (by omega : k + 1 ≤ M + 1)
      exact mul_le_mul hle_M1 hih (by positivity) (by positivity)
  exact hgen T.card T rfl

private lemma sum_log_div_le_of_inj {S : Finset ℤ} (φ : ℤ → ℕ)
    (hinj : Set.InjOn φ (S : Set ℤ)) {X : ℝ} (hX1 : 1 ≤ X)
    (habs : ∀ m ∈ S, |(m : ℝ)| = (φ m : ℝ)) :
    ∑ m ∈ S, Real.log (X / (1 + |(m : ℝ)|)) ≤ X := by
  let T : Finset ℕ := S.image φ
  have hcard : T.card = S.card := Finset.card_image_of_injOn hinj
  have hpos_m : ∀ m ∈ S, 0 < X / (1 + |(m : ℝ)|) := fun m _ ↦
    div_pos (by linarith) (by linarith [abs_nonneg (m : ℝ)])
  have hsum_eq : ∑ m ∈ S, Real.log (X / (1 + |(m : ℝ)|)) =
      Real.log (∏ m ∈ S, (X / (1 + |(m : ℝ)|))) :=
    (Real.log_prod fun m hm ↦ (hpos_m m hm).ne').symm
  have hprod_eq : ∏ m ∈ S, (X / (1 + |(m : ℝ)|)) =
      X ^ S.card / ∏ t ∈ T, ((t : ℝ) + 1) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
    congr 1
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun m hm ↦ by rw [habs m hm]; ring
  have hfact_pos : (0 : ℝ) < (T.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hX0 : 0 ≤ X := by linarith
  have hdiv_le : X ^ S.card / ∏ t ∈ T, ((t : ℝ) + 1) ≤ Real.exp X := by
    calc
      X ^ S.card / ∏ t ∈ T, ((t : ℝ) + 1)
        ≤ X ^ S.card / (T.card.factorial : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg hX0 _) hfact_pos (factorial_le_prod_succ T)
      _ = X ^ T.card / (T.card.factorial : ℝ) := by rw [hcard]
      _ ≤ Real.exp X := Real.pow_div_factorial_le_exp X hX0 T.card
  have hprod_pos' : 0 < ∏ m ∈ S, (X / (1 + |(m : ℝ)|)) := Finset.prod_pos hpos_m
  rw [hsum_eq, hprod_eq]
  exact (Real.log_le_log (hprod_eq ▸ hprod_pos') hdiv_le).trans_eq (Real.log_exp X)

private lemma logAbs_interval_bound (a : ℤ) (L : ℕ) (hL : 1 ≤ L) :
    ∃ c : ℝ, ∑ m ∈ Finset.Ico a (a + L), |Real.log (1 + |(m : ℝ)|) - c| ≤ 6 * (L : ℝ) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  by_cases hpos : (L : ℤ) ≤ a
  · refine ⟨Real.log (1 + (a : ℝ)), ?_⟩
    have hterm : ∀ m ∈ Finset.Ico a (a + L),
        |Real.log (1 + |(m : ℝ)|) - Real.log (1 + (a : ℝ))| ≤ 1 := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
      have ham : (a : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hm.1
      have hm2a : (m : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * a)
      rw [abs_of_nonneg hm0]
      have hdiff_nn : 0 ≤ Real.log (1 + (m : ℝ)) - Real.log (1 + (a : ℝ)) :=
        sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
      rw [abs_of_nonneg hdiff_nn, ← Real.log_div (by linarith) (by linarith)]
      have hratio : (1 + (m : ℝ)) / (1 + (a : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hratio).trans hlog2
    calc
      ∑ m ∈ Finset.Ico a (a + L), |Real.log (1 + |(m : ℝ)|) - Real.log (1 + (a : ℝ))|
        ≤ ∑ _m ∈ Finset.Ico a (a + L), (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (L : ℝ) := by simp
      _ ≤ 6 * (L : ℝ) := by linarith
  · by_cases hneg : a + (L : ℤ) ≤ -(L : ℤ)
    · let b : ℤ := a + (L : ℤ) - 1
      refine ⟨Real.log (1 + |(b : ℝ)|), ?_⟩
      have hterm : ∀ m ∈ Finset.Ico a (a + L),
          |Real.log (1 + |(m : ℝ)|) - Real.log (1 + |(b : ℝ)|)| ≤ 1 := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        have hb_neg : (b : ℝ) < 0 := by exact_mod_cast (by dsimp [b]; omega : b < 0)
        have hm_neg : (m : ℝ) < 0 := by exact_mod_cast (by dsimp [b] at *; omega : m < 0)
        have hbm : -(b : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (by dsimp [b]; omega : -b ≤ -m)
        have hm2b : -(m : ℝ) ≤ 2 * (-(b : ℝ)) := by
          exact_mod_cast (by dsimp [b]; omega : -m ≤ 2 * (-b))
        rw [abs_of_neg hb_neg, abs_of_neg hm_neg]
        have hdiff_nn : 0 ≤ Real.log (1 + -(m : ℝ)) - Real.log (1 + -(b : ℝ)) :=
          sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
        rw [abs_of_nonneg hdiff_nn, ← Real.log_div (by linarith) (by linarith)]
        have hratio : (1 + -(m : ℝ)) / (1 + -(b : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hratio).trans hlog2
      calc
        ∑ m ∈ Finset.Ico a (a + L), |Real.log (1 + |(m : ℝ)|) - Real.log (1 + |(b : ℝ)|)|
          ≤ ∑ _m ∈ Finset.Ico a (a + L), (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (L : ℝ) := by simp
        _ ≤ 6 * (L : ℝ) := by linarith
    · let X : ℝ := 1 + 2 * (L : ℝ)
      have hX1 : 1 ≤ X := by dsimp [X]; linarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
      refine ⟨Real.log X, ?_⟩
      let S := Finset.Ico a (a + L)
      let Spos := S.filter fun m : ℤ ↦ 0 ≤ m
      let Sneg := S.filter fun m : ℤ ↦ m < 0
      have hpart : S = Spos ∪ Sneg := by
        ext m; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
        rcases le_or_gt 0 m with hm | hm <;> simp [hm]
      have hdisj : Disjoint Spos Sneg := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Spos, Sneg, Finset.mem_filter] at hm1 hm2; omega
      have hm_le : ∀ m ∈ S, |(m : ℝ)| ≤ 2 * (L : ℝ) := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
      have hterm_eq : ∀ m ∈ S,
          |Real.log (1 + |(m : ℝ)|) - Real.log X| = Real.log (X / (1 + |(m : ℝ)|)) :=
        fun m hm ↦ by
          have h1m : 1 + |(m : ℝ)| ≤ X := by dsimp [X]; linarith [hm_le m hm]
          have h1m_pos : 0 < 1 + |(m : ℝ)| := by linarith [abs_nonneg (m : ℝ)]
          have hle0 : Real.log (1 + |(m : ℝ)|) - Real.log X ≤ 0 :=
            sub_nonpos.mpr (Real.log_le_log h1m_pos h1m)
          rw [abs_of_nonpos hle0, neg_sub, ← Real.log_div (by linarith) h1m_pos.ne']
      have hSpos : ∑ m ∈ Spos, Real.log (X / (1 + |(m : ℝ)|)) ≤ X := by
        refine sum_log_div_le_of_inj Int.toNat ?_ hX1 ?_
        · intro m₁ hm₁ m₂ hm₂ h
          simp only [Spos, Finset.coe_filter, Set.mem_ofPred_eq] at hm₁ hm₂
          omega
        · intro m hm
          simp only [Spos, Finset.mem_filter] at hm
          rw [abs_of_nonneg (Int.cast_nonneg hm.2)]
          exact_mod_cast (Int.toNat_of_nonneg hm.2).symm
      have hSneg : ∑ m ∈ Sneg, Real.log (X / (1 + |(m : ℝ)|)) ≤ X := by
        refine sum_log_div_le_of_inj (fun m ↦ (-m).toNat) ?_ hX1 ?_
        · intro m₁ hm₁ m₂ hm₂ h
          simp only [Sneg, Finset.coe_filter, Set.mem_ofPred_eq] at hm₁ hm₂
          dsimp only at h
          omega
        · intro m hm
          simp only [Sneg, Finset.mem_filter] at hm
          rw [abs_of_neg (Int.cast_lt_zero.mpr hm.2)]
          exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -m)).symm
      calc
        ∑ m ∈ S, |Real.log (1 + |(m : ℝ)|) - Real.log X|
          = ∑ m ∈ S, Real.log (X / (1 + |(m : ℝ)|)) := Finset.sum_congr rfl hterm_eq
        _ = (∑ m ∈ Spos, Real.log (X / (1 + |(m : ℝ)|))) +
              (∑ m ∈ Sneg, Real.log (X / (1 + |(m : ℝ)|))) := by
            rw [hpart, Finset.sum_union hdisj]
        _ ≤ X + X := add_le_add hSpos hSneg
        _ ≤ 6 * (L : ℝ) := by
            have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
            dsimp [X]; linarith

/-- Uniform `BMO(ℤ^n)` seminorm bound `discreteCubeBMOENorm (logAbsCoordBMO n hn) ≤ 12`. -/
theorem discreteCubeBMOENorm_logAbsCoordBMO_le (n : ℕ) (hn : 1 ≤ n) :
    discreteCubeBMOENorm (logAbsCoordBMO n hn) ≤ 12 := by
  cases n with
  | zero => omega
  | succ m =>
    refine discreteCubeBMOENorm_le fun Q hQ ↦ ?_
    obtain ⟨u, L, hL, rfl⟩ := (isDiscreteCube_def Q).mp hQ
    obtain ⟨c₀, hc₀⟩ := logAbs_interval_bound (u 0) L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have heq_cube : discreteCube u L =
        (Finset.Ico (u 0) (u 0 + L) ×ˢ discreteCube (u ∘ Fin.succ) L).map
          (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℤ)).toEmbedding := by
      ext j
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product, Finset.mem_Ico,
        mem_discreteCube, Fin.forall_fin_succ, Function.comp_apply]
      constructor
      · intro hj
        refine ⟨(j 0, fun i ↦ j i.succ), ⟨hj.1, fun i ↦ hj.2 i⟩, ?_⟩
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      · rintro ⟨⟨k, x'⟩, ⟨hk, hx'⟩, rfl⟩
        exact ⟨hk, hx'⟩
    have hsum_eq : ∑ j ∈ discreteCube u L, ‖logAbsCoordBMO (m + 1) hn j - (c₀ : ℂ)‖ =
        (L ^ m : ℝ) * ∑ k ∈ Finset.Ico (u 0) (u 0 + L), |Real.log (1 + |(k : ℝ)|) - c₀| := by
      rw [heq_cube, Finset.sum_map, Finset.sum_product]
      simp only [Equiv.coe_toEmbedding]
      have hterm : ∀ k ∈ Finset.Ico (u 0) (u 0 + L),
          ∑ x' ∈ discreteCube (u ∘ Fin.succ) L,
            ‖logAbsCoordBMO (m + 1) hn (Fin.consEquiv _ (k, x')) - (c₀ : ℂ)‖ =
          (L ^ m : ℝ) * |Real.log (1 + |(k : ℝ)|) - c₀| := fun k _ ↦ by
        have hcon : ∀ x' ∈ discreteCube (u ∘ Fin.succ) L,
            ‖logAbsCoordBMO (m + 1) hn (Fin.consEquiv _ (k, x')) - (c₀ : ℂ)‖ =
              |Real.log (1 + |(k : ℝ)|) - c₀| := fun x' _ ↦ by
          simp only [logAbsCoordBMO, Fin.consEquiv_apply,
            show (⟨0, hn⟩ : Fin (m + 1)) = 0 from rfl, Fin.cons_zero, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_discreteCube, nsmul_eq_mul]
        norm_cast
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hosc : discreteCubeMeanOsc (logAbsCoordBMO (m + 1) hn) (discreteCube u L) ≤ 12 := by
      refine (discreteCubeMeanOsc_le_two_mul_sub _ (discreteCube_nonempty u hL) (c₀ : ℂ)).trans ?_
      have hcard_eq : ((discreteCube u L).card : ℝ) = (L : ℝ) * (L ^ m : ℝ) := by
        rw [card_discreteCube, pow_succ']; push_cast; rfl
      have hLpow_ne : (L ^ m : ℝ) ≠ 0 := pow_ne_zero m hL_pos.ne'
      have halg : ((discreteCube u L).card : ℝ)⁻¹ *
          ∑ j ∈ discreteCube u L, ‖logAbsCoordBMO (m + 1) hn j - (c₀ : ℂ)‖ =
          (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico (u 0) (u 0 + L), |Real.log (1 + |(k : ℝ)|) - c₀| := by
        rw [hsum_eq, hcard_eq]; field_simp
      rw [halg]
      have hdiv6 : (L : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ico (u 0) (u 0 + L), |Real.log (1 + |(k : ℝ)|) - c₀| ≤ 6 := by
        rw [← div_eq_inv_mul, div_le_iff₀ hL_pos]
        exact hc₀
      linarith
    calc
      ENNReal.ofReal (discreteCubeMeanOsc (logAbsCoordBMO (m + 1) hn) (discreteCube u L))
        ≤ ENNReal.ofReal 12 := ENNReal.ofReal_le_ofReal hosc
      _ = 12 := by norm_num

/-- `logAbsCoordBMO n hn` belongs to `BMO(ℤ^n)`. -/
theorem memDiscreteCubeBMO_logAbsCoordBMO (n : ℕ) (hn : 1 ≤ n) :
    MemDiscreteCubeBMO (logAbsCoordBMO n hn) :=
  (discreteCubeBMOENorm_logAbsCoordBMO_le n hn).trans_lt (by norm_num)

/-- Real-valued `BMO(ℤ^n)` seminorm bound `discreteCubeBMONorm (logAbsCoordBMO n hn) ≤ 12`. -/
theorem discreteCubeBMONorm_logAbsCoordBMO_le (n : ℕ) (hn : 1 ≤ n) :
    discreteCubeBMONorm (logAbsCoordBMO n hn) ≤ 12 := by
  rw [discreteCubeBMONorm_def]
  have h := ENNReal.toReal_mono (by norm_num) (discreteCubeBMOENorm_logAbsCoordBMO_le n hn)
  simpa using h

/-- Lower logarithmic `H^{1, ∞, 0}_{at}` norm bound for the separated dipole `δ₀ - δ_{R e₁}`. -/
theorem exists_log_le_discreteAtomicHardyNorm_separatedDipole {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_lo > (0 : ℝ), ∀ R : ℕ, 1 ≤ R →
      c_lo * Real.log (1 + (R : ℝ)) ≤
        discreteAtomicHardyNorm n 1 ∞ 0 (separatedDipole hn R) := by
  refine ⟨1 / 12, by norm_num, fun R hR ↦ ?_⟩
  let hb := memDiscreteCubeBMO_logAbsCoordBMO n hn
  let f := separatedDipoleHardy hn R
  let xR : Fin n → ℤ := Pi.single (⟨0, hn⟩ : Fin n) (R : ℤ)
  let F : Finset (Fin n → ℤ) := {0, xR}
  have hxR_ne : xR ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp only [xR, Pi.single_eq_same, Pi.zero_apply] at h0
    omega
  have hsupp : ∀ j ∉ F, f.toFun j = 0 := fun j hj ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [f, separatedDipole, hj.1, hj.2, xR]
  have hpair : discreteBMOLinearFunctional hb f = -(Real.log (1 + (R : ℝ)) : ℂ) := by
    rw [discreteBMOLinearFunctional_eq_sum_of_finite_support hb hsupp,
      Finset.sum_pair hxR_ne.symm]
    have h0 : logAbsCoordBMO n hn 0 * f.toFun 0 = 0 := by
      simp [logAbsCoordBMO]
    have hRval : logAbsCoordBMO n hn xR * f.toFun xR = -(Real.log (1 + (R : ℝ)) : ℂ) := by
      have hf0 : f.toFun xR = -1 := by
        simp [f, separatedDipole, hxR_ne, xR]
      have hbR : logAbsCoordBMO n hn xR = (Real.log (1 + (R : ℝ)) : ℂ) := by
        simp [logAbsCoordBMO, xR, abs_of_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ))]
      rw [hf0, hbR]; ring
    rw [h0, hRval, zero_add]
  have hlog_nn : 0 ≤ Real.log (1 + (R : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R])
  have hnorm_pair : Real.log (1 + (R : ℝ)) ≤
      discreteCubeBMONorm (logAbsCoordBMO n hn) *
        discreteAtomicHardyNorm n 1 ∞ 0 (separatedDipole hn R) := by
    have hle := norm_discreteBMOLinearFunctional_apply_le hb f
    rw [hpair, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      DiscreteAtomicHardySpace.norm_one_def] at hle
    exact hle
  have h12 : Real.log (1 + (R : ℝ)) ≤
      12 * discreteAtomicHardyNorm n 1 ∞ 0 (separatedDipole hn R) :=
    hnorm_pair.trans (mul_le_mul_of_nonneg_right
      (discreteCubeBMONorm_logAbsCoordBMO_le n hn) (ENNReal.toReal_nonneg))
  linarith

end SeparatedDipoleWitness

end PaperLib.BozaCarroDiscreteHardy
