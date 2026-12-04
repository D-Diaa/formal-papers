module

public import PaperLib.Analysis.PolyaSchur.Multiplier
public import PaperLib.Analysis.ODE.Pantograph.DeformedExp
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Zeros of the Deformed Exponential Function

Establishes the zero distribution of `PaperLib.Pantograph.deformedExp θ` and
`PaperLib.Pantograph.realDeformedExp θ` for `θ ∈ [-1, 1)` under standard Lean axioms, following
Tschakaloff (1936), Morris–Feldstein–Bowen (1972), and Laguerre–Pólya multiplier theory:
conjugation symmetry, explicit loci at `θ ∈ {0, -1}`, Laguerre multiplier approximants
`Complex.deformedExpApproxPoly`, reality of all zeros on `[-1, 1)`,
isolation/negativity/simplicity/infinitude for `0 < θ < 1`, smallest-modulus zero
`Real.deformedExpMinZero` with separation `‖z₀‖ < ‖θ * z‖` on `[-1, 0]`, and witnesses.
-/

@[expose] public section

open Filter Metric Polynomial Set Topology
open scoped Nat
open PaperLib.Pantograph

/-! ### Conjugation Symmetry and Explicit Zero Loci at `θ = 0` and `θ = -1` -/

namespace Complex

/-- Complex conjugation symmetry of `PaperLib.Pantograph.deformedExp` for `‖r‖ ≤ 1`. -/
theorem deformedExp_conj {r : ℂ} (hr : ‖r‖ ≤ 1) (z : ℂ) :
    starRingEnd ℂ (deformedExp r z) = deformedExp (starRingEnd ℂ r) (starRingEnd ℂ z) := by
  have hsum : HasSum (fun n : ℕ ↦ (starRingEnd ℂ r) ^ n.choose 2 / (n ! : ℂ) *
      (starRingEnd ℂ z) ^ n) (starRingEnd ℂ (deformedExp r z)) := by
    simpa only [Function.comp_def, map_div₀, map_mul, map_pow, map_natCast] using
      (hasSum_deformedExp_term hr z).map (starRingEnd ℂ) continuous_conj
  exact hsum.unique (hasSum_deformedExp_term (by simpa using hr) (starRingEnd ℂ z))

/-- Exact zero characterization at `θ = 0`:
`PaperLib.Pantograph.deformedExp 0 z = 0 ↔ z = -1`. -/
theorem deformedExp_zero_eq_zero_iff {z : ℂ} : deformedExp 0 z = 0 ↔ z = -1 := by
  rw [deformedExp_zero_left, add_eq_zero_iff_eq_neg']

/-- Exact zero characterization at `θ = -1`:
`PaperLib.Pantograph.deformedExp (-1) z = 0 ↔ ∃ k : ℤ, z = (((k : ℝ) - 1 / 4) * Real.pi : ℂ)`.
-/
theorem deformedExp_neg_one_eq_zero_iff {z : ℂ} :
    deformedExp (-1) z = 0 ↔ ∃ k : ℤ, z = (((k : ℝ) - 1 / 4) * Real.pi : ℂ) := by
  rw [deformedExp_neg_one_left]
  have hsin : sin (z + (Real.pi / 4 : ℝ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (cos z + sin z) := by
    rw [sin_add, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [show cos z + sin z = 0 ↔ sin (z + (Real.pi / 4 : ℝ)) = 0 by
    rw [hsin, mul_eq_zero, or_iff_right hs2], sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [eq_sub_of_add_eq hk]; push_cast; ring⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; push_cast; ring⟩⟩

end Complex

namespace Real

/-- Exact zero characterization on `ℝ` at `θ = -1`:
`PaperLib.Pantograph.realDeformedExp (-1) x = 0 ↔ ∃ k : ℤ, x = ((k : ℝ) - 1 / 4) * Real.pi`.
-/
theorem deformedExp_neg_one_eq_zero_iff {x : ℝ} :
    realDeformedExp (-1) x = 0 ↔ ∃ k : ℤ, x = ((k : ℝ) - 1 / 4) * Real.pi := by
  rw [← Complex.ofReal_inj, ofReal_realDeformedExp]; push_cast
  rw [Complex.deformedExp_neg_one_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Complex.ofReal_injective (by simpa using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by subst hk; push_cast; rfl⟩⟩

end Real

/-! ### Laguerre Multiplier Approximants and Hurwitz Reality for `|θ| < 1` -/

namespace Complex

/-- Seed polynomial `(1 + n⁻¹ * X) ^ n` for `θ ∈ (0, 1)`. -/
noncomputable def deformedExpPosSeedPoly (n : ℕ) : ℝ[X] := (1 + C ((n : ℝ)⁻¹) * X) ^ n

/-- Definitional unfolding of `Complex.deformedExpPosSeedPoly`. -/
theorem deformedExpPosSeedPoly_def :
    deformedExpPosSeedPoly = fun n : ℕ ↦ (1 + C ((n : ℝ)⁻¹) * X) ^ n := rfl

/-- Applied unfolding of `Complex.deformedExpPosSeedPoly`. -/
theorem deformedExpPosSeedPoly_apply (n : ℕ) :
    deformedExpPosSeedPoly n = (1 + C ((n : ℝ)⁻¹) * X) ^ n := rfl

/-- Alternating seed polynomial for `θ ∈ (-1, 0)`. -/
noncomputable def deformedExpNegSeedPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k : ℝ) * (-1 : ℝ) ^ (k * (k - 1) / 2)) / (n : ℝ) ^ k) * X ^ k

/-- Definitional unfolding of `Complex.deformedExpNegSeedPoly`. -/
theorem deformedExpNegSeedPoly_def : deformedExpNegSeedPoly = fun n : ℕ ↦
    ∑ k ∈ Finset.range (n + 1),
      C (((n.choose k : ℝ) * (-1 : ℝ) ^ (k * (k - 1) / 2)) / (n : ℝ) ^ k) * X ^ k := rfl

/-- Applied unfolding of `Complex.deformedExpNegSeedPoly`. -/
theorem deformedExpNegSeedPoly_apply (n : ℕ) : deformedExpNegSeedPoly n =
    ∑ k ∈ Finset.range (n + 1),
      C (((n.choose k : ℝ) * (-1 : ℝ) ^ (k * (k - 1) / 2)) / (n : ℝ) ^ k) * X ^ k := rfl

/-- Real-hyperbolic polynomial approximant `(I - n⁻⁴ ϑ²) ^ ⌊-(1/2) log|θ| n⁴⌋` applied to
`deformedExpPosSeedPoly n` or `deformedExpNegSeedPoly n`. -/
noncomputable def deformedExpApproxPoly (θ : ℝ) (n : ℕ) : ℝ[X] :=
  ((LinearMap.id - ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 • (eulerOp ∘ₗ eulerOp) :
    Module.End ℝ ℝ[X]) ^ ⌊-(1 / 2 : ℝ) * Real.log |θ| * (n : ℝ) ^ 4⌋₊)
    (if 0 < θ then deformedExpPosSeedPoly n else deformedExpNegSeedPoly n)

/-- Definitional unfolding of `Complex.deformedExpApproxPoly`. -/
theorem deformedExpApproxPoly_def : deformedExpApproxPoly = fun (θ : ℝ) (n : ℕ) ↦
    ((LinearMap.id - ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 • (eulerOp ∘ₗ eulerOp) :
      Module.End ℝ ℝ[X]) ^ ⌊-(1 / 2 : ℝ) * Real.log |θ| * (n : ℝ) ^ 4⌋₊)
      (if 0 < θ then deformedExpPosSeedPoly n else deformedExpNegSeedPoly n) := rfl

/-- Applied unfolding of `Complex.deformedExpApproxPoly`. -/
theorem deformedExpApproxPoly_apply (θ : ℝ) (n : ℕ) : deformedExpApproxPoly θ n =
    ((LinearMap.id - ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 • (eulerOp ∘ₗ eulerOp) :
      Module.End ℝ ℝ[X]) ^ ⌊-(1 / 2 : ℝ) * Real.log |θ| * (n : ℝ) ^ 4⌋₊)
      (if 0 < θ then deformedExpPosSeedPoly n else deformedExpNegSeedPoly n) := rfl

/-- `deformedExpPosSeedPoly n` is real hyperbolic for every `n`. -/
theorem isRealHyperbolic_deformedExpPosSeedPoly (n : ℕ) :
    IsRealHyperbolic (deformedExpPosSeedPoly n) :=
  (isRealHyperbolic_of_natDegree_le_one ((natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)))).pow n

private lemma natDegree_deformedExpPosSeedPoly_le (n : ℕ) :
    (deformedExpPosSeedPoly n).natDegree ≤ n :=
  natDegree_pow_le.trans <| (Nat.mul_le_mul_left n <| (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans_eq (mul_one n)

private lemma coeff_finset_range_C_mul_X_pow (n : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), C (f j) * X ^ j).coeff k = if k ≤ n then f k else 0 := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk)
      fun hk' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk']; simp
  · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk

private lemma coeff_deformedExpPosSeedPoly (n k : ℕ) :
    (deformedExpPosSeedPoly n).coeff k = if k ≤ n then (n.choose k : ℝ) / (n : ℝ) ^ k else 0 := by
  rw [deformedExpPosSeedPoly_apply, add_comm 1 _, add_pow, show ∑ j ∈ Finset.range (n + 1),
      (C ((n : ℝ)⁻¹) * X) ^ j * 1 ^ (n - j) * (n.choose j : ℝ[X]) =
      ∑ j ∈ Finset.range (n + 1), C ((n.choose j : ℝ) / (n : ℝ) ^ j) * X ^ j from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, mul_pow, ← C_pow, ← map_natCast C, div_eq_mul_inv, inv_pow, C_mul]
      ring, coeff_finset_range_C_mul_X_pow]

private lemma coeff_deformedExpNegSeedPoly (n k : ℕ) :
    (deformedExpNegSeedPoly n).coeff k =
      if k ≤ n then (n.choose k : ℝ) * (-1 : ℝ) ^ (k * (k - 1) / 2) / (n : ℝ) ^ k else 0 := by
  rw [deformedExpNegSeedPoly_apply, coeff_finset_range_C_mul_X_pow]

private lemma natDegree_deformedExpNegSeedPoly_le (n : ℕ) :
    (deformedExpNegSeedPoly n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj ↦
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma complex_I_tri_comb (k : ℕ) :
    ((1 - I) / 2) * I ^ k + ((1 + I) / 2) * (-I) ^ k = (-1 : ℂ) ^ (k * (k - 1) / 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hi4 : I ^ 4 = 1 := by rw [show I ^ 4 = (I ^ 2) ^ 2 by ring, I_sq, neg_one_sq]
    have hni4 : (-I) ^ 4 = 1 := by rw [show (-I) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq, neg_one_sq]
    rcases k with _ | _ | _ | _ | m
    · simp only [pow_zero]; ring
    · simp; ring_nf; rw [I_sq]; norm_num
    · rw [show 2 * (2 - 1) / 2 = 1 by decide]; simp [I_sq]; ring
    · rw [show 3 * (3 - 1) / 2 = 3 by decide, pow_succ _ 2, pow_succ _ 2]; simp [I_sq]
      ring_nf; rw [I_sq]
    · have h1 : (m + 4) * (m + 4 - 1) = m * (m - 1) + 2 * (2 * (2 * m + 3)) := by
        cases m with | zero => decide | succ t => simp; ring
      rw [pow_add I m 4, hi4, mul_one, pow_add (-I) m 4, hni4, mul_one,
        (congrArg (· / 2) h1).trans (Nat.add_mul_div_left _ _ zero_lt_two),
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]; exact ih m (by omega)

private lemma aeval_deformedExpNegSeedPoly (n : ℕ) (z : ℂ) :
    aeval z (deformedExpNegSeedPoly n) =
      ((1 - I) / 2) * (1 + I * z / n) ^ n + ((1 + I) / 2) * (1 - I * z / n) ^ n := by
  rw [deformedExpNegSeedPoly_apply, map_sum]
  have hpow (s : ℂ) : (1 + s * (z / (n : ℂ))) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * s ^ k * (z / n) ^ k := by
    rw [add_comm 1 _, add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  rw [show 1 + I * z / (n : ℂ) = 1 + I * (z / n) by ring,
    show 1 - I * z / (n : ℂ) = 1 + (-I) * (z / n) by ring, hpow I, hpow (-I),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [map_mul, aeval_C, map_pow, aeval_X]; push_cast
    rw [← complex_I_tri_comb k, div_pow]; ring

/-- `deformedExpNegSeedPoly n` is real hyperbolic for every `n`. -/
theorem isRealHyperbolic_deformedExpNegSeedPoly (n : ℕ) :
    IsRealHyperbolic (deformedExpNegSeedPoly n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [deformedExpNegSeedPoly_apply]
  · refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz hzero ↦ ?_
    rw [aeval_deformedExpNegSeedPoly n z] at hzero
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    have h1I : ‖(1 - I) / 2‖ = ‖(1 + I) / 2‖ := by
      simpa [conj_I] using (norm_conj ((1 - I) / 2)).symm
    have h1I_ne : ‖(1 + I) / 2‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h ↦ by have := congrArg re h; simp at this
    rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, h1I] at hnorm
    have hsq := congrArg (· ^ 2)
      ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp (mul_left_cancel₀ h1I_ne hnorm))
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at hsq
    have hw : (I * z / (n : ℂ)).re = -z.im / (n : ℝ) := by
      rw [← ofReal_natCast, div_ofReal_re, mul_re, I_re, I_im]; ring
    have hdiff : normSq (1 - I * z / n) - normSq (1 + I * z / n) = 4 * z.im / (n : ℝ) := by
      simp only [normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im]; rw [hw]; ring
    linarith [div_pos (by linarith : 0 < 4 * z.im) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]

private lemma natDegree_pow_one_sub_smul_eulerOp_sq_le (a : ℝ) (m : ℕ) (p : ℝ[X]) :
    (((LinearMap.id - a • (eulerOp ∘ₗ eulerOp) : Module.End ℝ ℝ[X]) ^ m) p).natDegree ≤
      p.natDegree := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    exact (natDegree_sub_le _ _).trans (max_le ih ((natDegree_smul_le _ _).trans
      ((natDegree_eulerOp_le _).trans ((natDegree_eulerOp_le _).trans ih))))

private lemma coeff_pow_one_sub_smul_eulerOp_sq (a : ℝ) (m : ℕ) (p : ℝ[X]) (k : ℕ) :
    (((LinearMap.id - a • (eulerOp ∘ₗ eulerOp) : Module.End ℝ ℝ[X]) ^ m) p).coeff k =
      (1 - a * (k : ℝ) ^ 2) ^ m * p.coeff k := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, coeff_eulerOp, coeff_eulerOp, ih]; ring

private lemma natDegree_deformedExpApproxPoly_le (θ : ℝ) (n : ℕ) :
    (deformedExpApproxPoly θ n).natDegree ≤ n :=
  (natDegree_pow_one_sub_smul_eulerOp_sq_le _ _ _).trans (by
    split_ifs <;> [exact natDegree_deformedExpPosSeedPoly_le n;
      exact natDegree_deformedExpNegSeedPoly_le n])

/-- For every `n ≥ 2`, `Complex.deformedExpApproxPoly θ n` is real hyperbolic. -/
theorem isRealHyperbolic_deformedExpApproxPoly {θ : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    IsRealHyperbolic (deformedExpApproxPoly θ n) := by
  rw [deformedExpApproxPoly_apply]
  refine isRealHyperbolic_one_sub_sq_inv_eulerOp_sq (by nlinarith) ?_ ?_ _
  · refine lt_of_le_of_lt ?_ (by nlinarith : n < n ^ 2)
    split_ifs <;> [exact natDegree_deformedExpPosSeedPoly_le n;
      exact natDegree_deformedExpNegSeedPoly_le n]
  · split_ifs <;> [exact isRealHyperbolic_deformedExpPosSeedPoly n;
      exact isRealHyperbolic_deformedExpNegSeedPoly n]

private lemma coeff_deformedExpApproxPoly_zero (θ : ℝ) (n : ℕ) :
    (deformedExpApproxPoly θ n).coeff 0 = 1 := by
  rw [deformedExpApproxPoly_apply, coeff_pow_one_sub_smul_eulerOp_sq]
  split_ifs <;> simp [coeff_deformedExpPosSeedPoly, coeff_deformedExpNegSeedPoly]

private lemma abs_choose_div_pow_le_inv_factorial (n k : ℕ) :
    (n.choose k : ℝ) / (n : ℝ) ^ k ≤ 1 / (k ! : ℝ) := by
  by_cases hn : n = 0
  · subst hn; cases k with | zero => simp | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  · rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) k)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)), one_mul]
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k)

private lemma abs_coeff_deformedExpApproxPoly_le (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    |(deformedExpApproxPoly θ n).coeff k| ≤ 1 / (k ! : ℝ) := by
  rw [deformedExpApproxPoly_apply, coeff_pow_one_sub_smul_eulerOp_sq, abs_mul]
  by_cases hkn : k ≤ n
  · have hu1 : ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2 ≤ 1 := by
      rw [show ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 / (n : ℝ) ^ 4 by
        push_cast; ring, div_le_one (by positivity)]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact (by gcongr : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2).trans <| by
        simpa [← pow_mul] using
          le_self_pow₀ (by nlinarith : (1 : ℝ) ≤ (n : ℝ) ^ 2) (by decide : 2 ≠ 0)
    rw [abs_pow, abs_of_nonneg (sub_nonneg.mpr hu1)]
    refine (mul_le_mul (pow_le_one₀ (sub_nonneg.mpr hu1) (sub_le_self 1 (by positivity))) ?_
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    split_ifs
    · rw [coeff_deformedExpPosSeedPoly, ite_eq_left_iff.mpr fun h ↦ absurd hkn h,
        abs_of_nonneg (by positivity)]; exact abs_choose_div_pow_le_inv_factorial n k
    · rw [coeff_deformedExpNegSeedPoly, ite_eq_left_iff.mpr fun h ↦ absurd hkn h, abs_div,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      exact abs_choose_div_pow_le_inv_factorial n k
  · split_ifs <;> simp [coeff_deformedExpPosSeedPoly, coeff_deformedExpNegSeedPoly, hkn]

private lemma tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 / (k ! : ℝ))) := by
  have hev : ∀ᶠ n : ℕ in atTop, (n.choose k : ℝ) / (n : ℝ) ^ k =
      (1 / (k ! : ℝ)) * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hkn : k ≤ n := (le_max_left k 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (le_max_right k 1).trans hn; omega)
    have hk_ne : (k ! : ℝ) ≠ 0 := by positivity
    have hdesc := Nat.descFactorial_eq_prod_range n k
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at hdesc
    have hprod : ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) = (n.choose k : ℝ) * (k ! : ℝ) := by
      rw [← Nat.cast_mul, hdesc, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi ↦
        (Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hkn)).symm
    rw [show ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) =
        (∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ))) / (n : ℝ) ^ k by
      rw [show (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) by simp, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by field_simp [hn_pos.ne'], hprod]
    field_simp [hk_ne, hn_pos.ne']
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hprod_lim : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := tendsto_finsetProd _ fun i _ ↦ by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.mul hprod_lim

private lemma tendsto_multiplier_factor {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 - ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2) ^ ⌊c * (n : ℝ) ^ 4⌋₊)
      atTop (𝓝 (Real.exp (-c * (k : ℝ) ^ 2))) := by
  rcases eq_or_ne k 0 with rfl | _
  · simp
  · have hpow4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hev_dom : ∀ᶠ n : ℕ in atTop, 2 * (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 ∧ (1 : ℝ) ≤ (n : ℝ) ^ 4 :=
      (hpow4.eventually_ge_atTop _).and (hpow4.eventually_ge_atTop _)
    have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < 1 - (k : ℝ) ^ 2 / (n : ℝ) ^ 4 :=
      hev_dom.mono fun n ⟨_, hn4⟩ ↦ by
        rw [sub_pos, div_lt_one (by linarith)]; linarith [sq_nonneg (k : ℝ)]
    have hev : ∀ᶠ n : ℕ in atTop, (1 - ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2) ^
        ⌊c * (n : ℝ) ^ 4⌋₊ = Real.exp ((⌊c * (n : ℝ) ^ 4⌋₊ : ℝ) *
          Real.log (1 - (k : ℝ) ^ 2 / (n : ℝ) ^ 4)) := hpos_ev.mono fun n hpos ↦ by
      rw [show ((n ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 / (n : ℝ) ^ 4 by
        push_cast; ring]
      (conv_lhs => rw [← Real.exp_log hpos]); rw [← Real.exp_nat_mul]
    refine Tendsto.congr' (EventuallyEq.symm hev)
      (Real.continuous_exp.continuousAt.tendsto.comp ?_)
    have hfloor : Tendsto (fun n : ℕ ↦ (⌊c * (n : ℝ) ^ 4⌋₊ : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using (tendsto_const_nhds (x := c)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpow4)) tendsto_const_nhds
        (hev_dom.mono fun n ⟨_, hn4⟩ ↦ by
          have hlt := Nat.lt_floor_add_one (c * (n : ℝ) ^ 4)
          have h := div_le_div_of_nonneg_right (by linarith : c * (n : ℝ) ^ 4 - 1 ≤
            (⌊c * (n : ℝ) ^ 4⌋₊ : ℝ)) (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ 4)
          rwa [sub_div, mul_div_cancel_right₀ _ (by linarith), one_div] at h)
        (hev_dom.mono fun n ⟨_, hn4⟩ ↦
          (div_le_iff₀ (by linarith)).mpr (Nat.floor_le (by positivity)))
    have hhi : Tendsto (fun n : ℕ ↦ -((⌊c * (n : ℝ) ^ 4⌋₊ : ℝ) / (n : ℝ) ^ 4) * (k : ℝ) ^ 2)
        atTop (𝓝 (-c * (k : ℝ) ^ 2)) := hfloor.neg.mul_const ((k : ℝ) ^ 2)
    have hden : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) ^ 2 / (n : ℝ) ^ 4) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ) ^ 2)).div_atTop hpow4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [Pi.div_def, div_one] using hhi.div hden one_ne_zero) hhi ?_ ?_
    · filter_upwards [hev_dom, hpos_ev] with n ⟨_, hn4⟩ hpos
      have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by linarith
      have hsub : (n : ℝ) ^ 4 - (k : ℝ) ^ 2 ≠ 0 := by
        have := (div_lt_one hn4_pos).mp (sub_pos.mp hpos); linarith
      have hlog := Real.one_sub_inv_le_log_of_pos hpos
      rw [show 1 - (1 - (k : ℝ) ^ 2 / (n : ℝ) ^ 4)⁻¹ = -((k : ℝ) ^ 2 / (n : ℝ) ^ 4) /
          (1 - (k : ℝ) ^ 2 / (n : ℝ) ^ 4) by
        field_simp [hpos.ne', hn4_pos.ne', hsub]; ring] at hlog
      exact (le_of_eq (by field_simp [hn4_pos.ne', hpos.ne', hsub])).trans
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) ⌊c * (n : ℝ) ^ 4⌋₊))
    · filter_upwards [hev_dom, hpos_ev] with n ⟨_, hn4⟩ hpos
      have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by linarith
      exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos)
        (Nat.cast_nonneg (α := ℝ) ⌊c * (n : ℝ) ^ 4⌋₊)).trans
        (le_of_eq (by field_simp [hn4_pos.ne']; ring))

private lemma nat_mul_pred_div_two_cast (k : ℕ) :
    ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  cases k with | zero => simp | succ m =>
    rw [Nat.cast_div (Nat.even_mul_pred_self (m + 1)).two_dvd (by positivity)]; push_cast; ring

private lemma tendsto_coeff_deformedExpApproxPoly {θ : ℝ} (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (deformedExpApproxPoly θ n).coeff k) atTop
      (𝓝 (θ ^ (k * (k - 1) / 2) * (Real.sqrt |θ|) ^ k / (k ! : ℝ))) := by
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hc : 0 < -(1 / 2 : ℝ) * Real.log |θ| :=
    mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg hθ_pos hθ1)
  have hmult := tendsto_multiplier_factor hc k
  have hseed : Tendsto (fun n : ℕ ↦
      (if 0 < θ then deformedExpPosSeedPoly n else deformedExpNegSeedPoly n).coeff k) atTop
      (𝓝 ((if 0 < θ then (1 : ℝ) else (-1 : ℝ) ^ (k * (k - 1) / 2)) / (k ! : ℝ))) := by
    split_ifs with hpos
    · exact (tendsto_choose_div_pow k).congr'
        ((eventually_ge_atTop k).mono fun n hn ↦ by simp [coeff_deformedExpPosSeedPoly, hn])
    · simpa only [one_div, inv_mul_eq_div] using ((tendsto_choose_div_pow k).mul_const
        ((-1 : ℝ) ^ (k * (k - 1) / 2))).congr' ((eventually_ge_atTop k).mono fun n hn ↦ by
        simp [coeff_deformedExpNegSeedPoly, hn]; ring)
  have hexp_eq : Real.exp (-(-(1 / 2 : ℝ) * Real.log |θ|) * (k : ℝ) ^ 2) *
      ((if 0 < θ then (1 : ℝ) else (-1 : ℝ) ^ (k * (k - 1) / 2)) / (k ! : ℝ)) =
      θ ^ (k * (k - 1) / 2) * (Real.sqrt |θ|) ^ k / (k ! : ℝ) := by
    rw [show Real.exp (-(-(1 / 2 : ℝ) * Real.log |θ|) * (k : ℝ) ^ 2) =
        |θ| ^ (k * (k - 1) / 2) * (Real.sqrt |θ|) ^ k by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |θ| (k * (k - 1) / 2),
        ← Real.rpow_natCast (|θ| ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hθ_pos.le,
        ← Real.rpow_add hθ_pos, Real.rpow_def_of_pos hθ_pos, nat_mul_pred_div_two_cast]
      congr 1; ring]
    split_ifs with hpos
    · simp only [abs_of_pos hpos]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hθ0), show (-θ) ^ (k * (k - 1) / 2) *
        (Real.sqrt (-θ)) ^ k * ((-1 : ℝ) ^ (k * (k - 1) / 2) / (k ! : ℝ)) =
        ((-1 : ℝ) * (-θ)) ^ (k * (k - 1) / 2) * (Real.sqrt (-θ)) ^ k / (k ! : ℝ) by
          rw [mul_pow]; ring]; simp
  refine (hexp_eq ▸ hmult.mul hseed).congr fun n ↦ by
    rw [deformedExpApproxPoly_apply, coeff_pow_one_sub_smul_eulerOp_sq]

/-- The real-hyperbolic approximants `aeval z (deformedExpApproxPoly θ n)` converge locally
uniformly on `ℂ` to `z ↦ PaperLib.Pantograph.deformedExp θ (√|θ| * z)` for `0 < |θ| < 1`. -/
theorem tendstoLocallyUniformlyOn_deformedExpApproxPoly {θ : ℝ} (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ aeval z (deformedExpApproxPoly θ n))
      (fun z : ℂ ↦ deformedExp (θ : ℂ) ((Real.sqrt |θ| : ℂ) * z)) atTop Set.univ := by
  let a : ℕ → ℝ := fun k ↦ θ ^ (k * (k - 1) / 2) * (Real.sqrt |θ|) ^ k / (k ! : ℝ)
  have ha_bd (k : ℕ) : |a k| ≤ 1 / (k ! : ℝ) := by
    rw [show |a k| = |θ| ^ (k * (k - 1) / 2) * (Real.sqrt |θ|) ^ k / (k ! : ℝ) by
      dsimp [a]; rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _),
        Nat.abs_cast]]
    exact div_le_div_of_nonneg_right ((mul_le_mul (pow_le_one₀ (abs_nonneg _) hθ1.le)
      (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hθ1.le))
      (by positivity) zero_le_one).trans_eq (one_mul 1)) (Nat.cast_nonneg _)
  have hunif : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ aeval z (deformedExpApproxPoly θ n))
      (fun z : ℂ ↦ deformedExp (θ : ℂ) ((Real.sqrt |θ| : ℂ) * z)) atTop (closedBall 0 R) := by
    intro R hR; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hsum_bd : Summable fun k : ℕ ↦ 2 * R ^ k / (k ! : ℝ) := by
      simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial R).mul_left 2
    obtain ⟨K₀, hK₀⟩ := ((tendsto_sum_nat_add (f := fun k ↦ 2 * R ^ k / (k ! : ℝ))).eventually
      (gt_mem_nhds (half_pos hε))).exists
    have hfin_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K₀,
        |(deformedExpApproxPoly θ n).coeff k - a k| * R ^ k) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ k ∈ Finset.range K₀, |a k - a k| * R ^ k by simp]
      exact tendsto_finsetSum (Finset.range K₀) fun k _ ↦ ((tendsto_coeff_deformedExpApproxPoly
        hθ0 hθ1 k).sub (tendsto_const_nhds (x := a k))).abs.mul_const (R ^ k)
    filter_upwards [eventually_ge_atTop 2, hfin_lim.eventually (gt_mem_nhds (half_pos hε))]
      with n hn2 hn_fin z hz
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
    let b : ℕ → ℝ := fun k ↦ |(deformedExpApproxPoly θ n).coeff k - a k| * R ^ k
    have hcoeff_bd (k : ℕ) : |(deformedExpApproxPoly θ n).coeff k - a k| ≤ 2 / (k ! : ℝ) :=
      (abs_sub _ _).trans ((add_le_add (abs_coeff_deformedExpApproxPoly_le θ hn2 k)
        (ha_bd k)).trans_eq (by ring))
    have hdiff : HasSum (fun k : ℕ ↦ ((a k - (deformedExpApproxPoly θ n).coeff k : ℝ) : ℂ) *
        z ^ k) (deformedExp (θ : ℂ) ((Real.sqrt |θ| : ℂ) * z) -
          aeval z (deformedExpApproxPoly θ n)) := by
      have h1 : HasSum (fun k : ℕ ↦ (a k : ℂ) * z ^ k)
          (deformedExp (θ : ℂ) ((Real.sqrt |θ| : ℂ) * z)) :=
        (hasSum_deformedExp_term (p := (θ : ℂ)) (by simpa using hθ1.le)
          ((Real.sqrt |θ| : ℂ) * z)).congr_fun fun k ↦ by
            dsimp [a]; push_cast; rw [Nat.choose_two_right, mul_pow]; ring
      have h2 : HasSum (fun k : ℕ ↦ ((deformedExpApproxPoly θ n).coeff k : ℂ) * z ^ k)
          (aeval z (deformedExpApproxPoly θ n)) := by
        rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_deformedExpApproxPoly_le θ n))]
        exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          rw [coeff_eq_zero_of_natDegree_lt ((natDegree_deformedExpApproxPoly_le θ n).trans_lt
            (by simpa [Finset.mem_range] using hk)), ofReal_zero, zero_mul]
      simpa only [ofReal_sub, sub_mul] using h1.sub h2
    have hnorm_sum : Summable b := hsum_bd.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      (mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg hR k)).trans_eq (by ring)
    have hterm (k : ℕ) :
        ‖((a k - (deformedExpApproxPoly θ n).coeff k : ℝ) : ℂ) * z ^ k‖ ≤ b k := by
      dsimp [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_pow]; gcongr
    refine (dist_eq_norm _ _).trans_lt <| lt_of_le_of_lt ((hdiff.tsum_eq ▸
      norm_tsum_le_tsum_norm (hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
      ((hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hnorm_sum)) ?_
    rw [← hnorm_sum.sum_add_tsum_nat_add K₀, ← add_halves ε]
    exact add_lt_add hn_fin ((((summable_nat_add_iff K₀).mpr hnorm_sum).tsum_le_tsum (fun k ↦
      (mul_le_mul_of_nonneg_right (hcoeff_bd (k + K₀)) (pow_nonneg hR _)).trans_eq (by ring))
      ((summable_nat_add_iff K₀).mpr hsum_bd)).trans_lt hK₀)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK; obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (hunif (max R 0) (le_max_right R 0)).mono
    (hR.trans (closedBall_subset_closedBall (le_max_left R 0)))

private theorem deformedExp_im_eq_zero_of_ne_zero {θ : ℝ} (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1)
    {z : ℂ} (hz : deformedExp (θ : ℂ) z = 0) : z.im = 0 := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.im}
  have hΩ_conv : Convex ℝ Ω := convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ by
    change 0 < (a • x + b • y).im; rw [add_im, smul_im, smul_im, smul_eq_mul, smul_eq_mul]
    exact add_pos (mul_pos ha hx) (mul_pos hb hy)
  have hne : ∃ᶠ n : ℕ in atTop, ∀ w ∈ Ω, aeval w (deformedExpApproxPoly θ n) ≠ 0 :=
    ((eventually_ge_atTop 2).mono fun n hn w hw ↦ (isRealHyperbolic_deformedExpApproxPoly hn)
      |>.aeval_ne_zero_of_im_pos (fun h ↦ by
        have hc := coeff_deformedExpApproxPoly_zero θ n; rw [h, coeff_zero] at hc; norm_num at hc)
      hw).frequently
  have hhur := TauCeti.hurwitz (isOpen_lt continuous_const continuous_im) hΩ_conv.isPreconnected
    (Eventually.of_forall fun n ↦ (Polynomial.differentiable_aeval _).differentiableOn)
    ((tendstoLocallyUniformlyOn_deformedExpApproxPoly hθ0 hθ1).mono (subset_univ Ω)) hne
  have hno_upper : ∀ w : ℂ, 0 < w.im → deformedExp (θ : ℂ) w ≠ 0 := by
    have hnot_zero : ¬ ∀ w ∈ Ω, deformedExp (θ : ℂ) ((Real.sqrt |θ| : ℂ) * w) = 0 := fun hall ↦ by
      have hcont : Continuous fun t : ℝ ↦
          deformedExp (θ : ℂ) ((Real.sqrt |θ| : ℂ) * ((t : ℂ) * I)) :=
        (continuous_deformedExp (p := (θ : ℂ)) (by simpa using hθ1.le)).comp
          (continuous_const.mul (continuous_ofReal.mul continuous_const))
      have hlim := tendsto_nhds_unique (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
        (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
          (hall _ (by change 0 < ((t : ℂ) * I).im; simpa using ht)).symm))
      rw [ofReal_zero, zero_mul, mul_zero, deformedExp_zero_right] at hlim; exact one_ne_zero hlim
    intro w hw; have hs_pos : 0 < Real.sqrt |θ| := Real.sqrt_pos.mpr (abs_pos.mpr hθ0)
    simpa [mul_div_cancel₀ w (ofReal_ne_zero.mpr hs_pos.ne')] using
      (hhur.resolve_right hnot_zero) (w / (Real.sqrt |θ| : ℂ)) (by
        change 0 < (w / (Real.sqrt |θ| : ℂ)).im; rw [div_ofReal_im]; exact div_pos hw hs_pos)
  rcases lt_trichotomy z.im 0 with him | him | him
  · have hc := deformedExp_conj (r := (θ : ℂ)) (by simpa using hθ1.le) z
    rw [conj_ofReal, hz, map_zero] at hc
    exact absurd hc.symm (hno_upper (starRingEnd ℂ z) (by simp [him]))
  · exact him
  · exact absurd hz (hno_upper z him)

/-- **Reality of all zeros for `|θ| < 1`**: every zero of `PaperLib.Pantograph.deformedExp θ` is
real. -/
theorem deformedExp_im_eq_zero_of_eq_zero {θ : ℝ} (hθ : |θ| < 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : z.im = 0 := by
  by_cases hθ0 : θ = 0
  · subst hθ0; rw [ofReal_zero, deformedExp_zero_eq_zero_iff] at hz; simp [hz]
  · exact deformedExp_im_eq_zero_of_ne_zero hθ0 hθ hz

/-- **Reality of all zeros for `θ ∈ [-1, 1)`**: every zero of `PaperLib.Pantograph.deformedExp θ`
is real. -/
theorem deformedExp_im_eq_zero_of_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : z.im = 0 := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · push_cast at hz; obtain ⟨k, rfl⟩ := deformedExp_neg_one_eq_zero_iff.mp hz; simp
  · exact deformedExp_im_eq_zero_of_eq_zero (abs_lt.mpr ⟨hgt, hθ.2⟩) hz

/-- **Reality of all zeros for `θ ∈ [-1, 0]`**: every zero of `PaperLib.Pantograph.deformedExp θ`
is real. -/
theorem deformedExp_im_eq_zero_of_eq_zero_of_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : z.im = 0 :=
  deformedExp_im_eq_zero_of_Ico ⟨hθ.1, lt_of_le_of_lt hθ.2 zero_lt_one⟩ hz

private lemma eq_re_of_deformedExp_eq_zero {θ : ℝ} (hθ : |θ| < 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : z = (z.re : ℂ) ∧ realDeformedExp θ z.re = 0 := by
  have hz_eq : z = (z.re : ℂ) := ext rfl (by simp [deformedExp_im_eq_zero_of_eq_zero hθ hz])
  exact ⟨hz_eq, by rwa [hz_eq, ← ofReal_realDeformedExp, ofReal_eq_zero] at hz⟩

end Complex

/-! ### Isolation, Negative Simplicity, and Infinitely Many Zeros for `0 < θ < 1` -/

namespace Complex

/-- For `|θ| ≤ 1`, `PaperLib.Pantograph.deformedExp θ` has only finitely many zeros in every closed
ball. -/
theorem finite_deformedExp_eq_zero_closedBall {θ : ℝ} (hθ : |θ| ≤ 1) (R : ℝ) :
    {z ∈ closedBall (0 : ℂ) R | deformedExp (θ : ℂ) z = 0}.Finite :=
  (analyticOnNhd_deformedExp (p := (θ : ℂ)) (by simpa using hθ))
    |>.finite_setOf_mem_and_eq_zero_of_isCompact isConnected_univ.isPreconnected
    (mem_univ (0 : ℂ)) (by simp) (isCompact_closedBall (0 : ℂ) R) (subset_univ _)

/-- For `0 ≤ θ < 1`, every complex zero of `PaperLib.Pantograph.deformedExp θ` has negative real
part. -/
theorem deformedExp_re_neg_of_eq_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : z.re < 0 := by
  have hx0 := (eq_re_of_deformedExp_eq_zero (abs_lt.mpr ⟨by linarith, hθ1⟩) hz).2
  by_contra hge; push Not at hge; exact (realDeformedExp_pos_of_nonneg hθ0 hθ1.le hge).ne' hx0

end Complex

namespace Real

/-- For `|θ| ≤ 1`, `PaperLib.Pantograph.realDeformedExp θ` has only finitely many zeros in every
closed interval. -/
theorem finite_deformedExp_eq_zero_Icc {θ : ℝ} (hθ : |θ| ≤ 1) (a b : ℝ) :
    {x ∈ Set.Icc a b | realDeformedExp θ x = 0}.Finite := by
  refine ((Complex.finite_deformedExp_eq_zero_closedBall hθ (max |a| |b|)).preimage
    Complex.ofReal_injective.injOn).subset fun x ⟨hx, hx0⟩ ↦ ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1, le_max_left |a| |b|, neg_abs_le a],
      by linarith [hx.2, le_max_right |a| |b|, le_abs_self b]⟩
  · rw [← ofReal_realDeformedExp, hx0, Complex.ofReal_zero]

/-- For `0 ≤ θ < 1`, every real zero of `PaperLib.Pantograph.realDeformedExp θ` is strictly
negative. -/
theorem deformedExp_lt_zero_of_eq_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : realDeformedExp θ x = 0) : x < 0 := by
  simpa using Complex.deformedExp_re_neg_of_eq_zero hθ0 hθ1 (z := (x : ℂ))
    (by rw [← ofReal_realDeformedExp, hx, Complex.ofReal_zero])

end Real

namespace Complex

open PaperLib.Complex in
/-- **Infinitely many zeros for `0 < θ < 1`**: via zero growth order (`orderLE_zero_deformedExp`)
and Hadamard factorization (`exists_hadamard_factorization_of_orderLE`), a finite zero set would
force polynomial growth, contradicting super-polynomial growth on `[0, ∞)`. -/
theorem infinite_deformedExp_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    {z : ℂ | deformedExp (θ : ℂ) z = 0}.Infinite := by
  intro hfin; let f : ℂ → ℂ := deformedExp (θ : ℂ)
  have hθ_abs : ‖(θ : ℂ)‖ < 1 := by simpa [norm_real, Real.norm_eq_abs, abs_of_pos hθ0] using hθ1
  have hf_diff : Differentiable ℂ f := differentiable_deformedExp hθ_abs.le
  have hne : f ≠ 0 := fun h ↦ by have := congrFun h 0; simp [f] at this
  obtain ⟨P, hP_deg, hfac⟩ := exists_hadamard_factorization_of_orderLE le_rfl hf_diff hne
    (orderLE_zero_deformedExp hθ_abs)
  have hm0 : analyticOrderNatAt f 0 = 0 := congrArg ENat.toNat
    ((hf_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp [f]))
  have hP_C : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero (by simpa using hP_deg)
  have hcexp0 : exp (P.coeff 0) = 1 := by
    have h0 := (hfac 0).symm
    rw [hm0, pow_zero, one_mul, hP_C, eval_C, canonicalProduct_zero, mul_one] at h0
    simpa [f] using h0
  have hfin_supp : (Function.support (nonzeroZeroDivisor f)).Finite :=
    hfin.subset fun z hz ↦ ((mem_support_nonzeroZeroDivisor_iff hf_diff hne).mp hz).2
  have := hfin_supp.fintype; let S := hfin_supp.toFinset
  have hfac_prod (z : ℂ) : f z = ∏ ρ ∈ S, (1 - z / ρ) ^ nonzeroZeroDivisor f ρ := by
    have hz := hfac z
    rw [hm0, pow_zero, one_mul, hP_C, eval_C, hcexp0, one_mul, canonicalProduct_def,
      divisorCanonicalProduct_def, tprod_fintype, ← Finset.prod_subtype S (fun _ ↦
        hfin_supp.mem_toFinset) (fun ρ ↦ Complex.weierstrassFactor ⌊(0 : ℝ)⌋₊ (z / ρ) ^
          nonzeroZeroDivisor f ρ)] at hz
    exact hz.trans (Finset.prod_congr rfl fun _ _ ↦ by
      simp [Complex.weierstrassFactor_zero_left])
  let N := ∑ ρ ∈ S, nonzeroZeroDivisor f ρ
  let K := ∏ ρ ∈ S, (1 + ‖ρ‖⁻¹) ^ nonzeroZeroDivisor f ρ
  let c := θ ^ ((N + 1) * N / 2) / (((N + 1)! : ℕ) : ℝ); have hc_pos : 0 < c := by positivity
  let x₀ := max 1 ((K + 1) / c); have hx1 : 1 ≤ x₀ := le_max_left 1 _
  have hup : realDeformedExp θ x₀ ≤ K * x₀ ^ N := by
    refine ((realDeformedExp_eq_re_complex θ x₀).symm ▸ re_le_norm (f (x₀ : ℂ))).trans ?_
    rw [hfac_prod (x₀ : ℂ), norm_prod, show K * x₀ ^ N = ∏ ρ ∈ S,
        ((1 + ‖ρ‖⁻¹) * x₀) ^ nonzeroZeroDivisor f ρ by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ _ ↦ by
      rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
        rw [norm_one, norm_div, norm_real, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans_le hx1), div_eq_mul_inv]; linarith)) _
  have hlow : c * x₀ ^ (N + 1) ≤ realDeformedExp θ x₀ := by
    have hs := summable_realDeformedExp_term (abs_of_pos hθ0 ▸ hθ1.le) x₀
    rw [realDeformedExp_def]
    exact (le_of_eq (by dsimp [c]; rw [Nat.choose_two_right, Nat.add_sub_cancel])).trans
      (hs.le_tsum (N + 1) fun _ _ ↦ by positivity)
  have hcx : K + 1 ≤ c * x₀ := by rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp (le_max_right 1 _)
  rw [pow_succ'] at hlow; nlinarith [pow_pos (zero_lt_one.trans_le hx1) N]

end Complex

namespace Real

/-- **Infinitely many real zeros for `0 < θ < 1`**. -/
theorem infinite_deformedExp_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    {x : ℝ | realDeformedExp θ x = 0}.Infinite := by
  have himg : {z : ℂ | deformedExp (θ : ℂ) z = 0} ⊆
      ((↑) : ℝ → ℂ) '' {x : ℝ | realDeformedExp θ x = 0} := fun z hz ↦ by
    obtain ⟨hz_eq, hx0⟩ :=
      Complex.eq_re_of_deformedExp_eq_zero (abs_lt.mpr ⟨by linarith, hθ1⟩) hz
    exact ⟨z.re, hx0, hz_eq.symm⟩
  exact ((Complex.infinite_deformedExp_eq_zero hθ0 hθ1).mono himg).of_image ((↑) : ℝ → ℂ)

private lemma analyticOrderAt_ne_top_univ {f : ℝ → ℝ} (han : AnalyticOnNhd ℝ f univ)
    (hf0 : f 0 ≠ 0) (t : ℝ) : analyticOrderAt f t ≠ ⊤ :=
  han.analyticOrderAt_ne_top_of_isPreconnected isConnected_univ.isPreconnected
    (mem_univ (0 : ℝ)) (mem_univ t)
    (by rw [(han 0 (mem_univ 0)).analyticOrderAt_eq_zero.mpr hf0]; simp)

private lemma analyticOrderNatAt_pos_of_eq_zero {f : ℝ → ℝ} (han : AnalyticOnNhd ℝ f univ)
    (hf0 : f 0 ≠ 0) {x : ℝ} (hx : f x = 0) : 1 ≤ analyticOrderNatAt f x := by
  have hnz : analyticOrderAt f x ≠ 0 := by
    rw [ne_eq, (han x (mem_univ x)).analyticOrderAt_eq_zero]; exact not_not.mpr hx
  cases h : analyticOrderAt f x with
  | top => exact absurd h (analyticOrderAt_ne_top_univ han hf0 x)
  | coe k => cases k with | zero => exact absurd h hnz | succ m =>
    rw [analyticOrderNatAt, h, ENat.toNat_natCast]; exact Nat.succ_pos m

/-- **Simplicity of all zeros for `0 < θ < 1` (`Real`)**: at every zero `x` of
`PaperLib.Pantograph.realDeformedExp θ`, `deriv (PaperLib.Pantograph.realDeformedExp θ) x ≠ 0`.
-/
theorem deriv_deformedExp_ne_zero_of_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : realDeformedExp θ x = 0) : deriv (realDeformedExp θ) x ≠ 0 := by
  have hθ : |θ| ≤ 1 := abs_le.mpr ⟨by linarith, hθ1.le⟩
  have hx_lt : x < 0 := deformedExp_lt_zero_of_eq_zero hθ0.le hθ1 hx
  let g := realDeformedExp θ; let m := analyticOrderNatAt g
  have han_g : AnalyticOnNhd ℝ g univ := analyticOnNhd_realDeformedExp hθ
  have hfin_S := finite_deformedExp_eq_zero_Icc hθ x 0; let S := hfin_S.toFinset
  have hmS {w} (hw : w ∈ S) : w ∈ Icc x 0 ∧ g w = 0 := hfin_S.mem_toFinset.mp hw
  have hx_mem_S : x ∈ S := hfin_S.mem_toFinset.mpr ⟨⟨le_rfl, hx_lt.le⟩, hx⟩
  have hm_pos : ∀ w ∈ S, 1 ≤ m w :=
    fun w hw ↦ analyticOrderNatAt_pos_of_eq_zero han_g (by simp [g]) (hmS hw).2
  have hd_pos {u : ℝ} (hu : deriv g u = 0) : 1 ≤ analyticOrderNatAt (deriv g) u :=
    analyticOrderNatAt_pos_of_eq_zero (fun v _ ↦ (han_g v (mem_univ v)).deriv)
      (by simp [g, deriv_realDeformedExp hθ]) hu
  have hR_fin : {t ∈ Icc x 0 | deriv g t = 0}.Finite := (hfin_S.subset (by
    rintro _ ⟨t, ⟨⟨_, ht0⟩, hdt⟩, rfl⟩; exact ⟨⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos
      hθ0.le ht0⟩, by simpa [g, deriv_realDeformedExp hθ t] using hdt⟩)).of_finite_image
    fun _ _ _ _ h ↦ mul_left_cancel₀ hθ0.ne' h; let R_deriv := hR_fin.toFinset
  have hderiv_order (t : ℝ) (ht : g t = 0) : analyticOrderNatAt (deriv g) t = m t - 1 := by
    have heq := (han_g t (mem_univ t)).analyticOrderAt_deriv_add_one
    rw [show (fun y ↦ g y - g t) = g from funext fun y ↦ by simp [ht]] at heq
    cases hd : analyticOrderAt (deriv g) t with
    | top =>
      exact absurd (by rw [hd] at heq; simpa using heq.symm)
        (analyticOrderAt_ne_top_univ han_g (by simp [g]) t)
    | coe n =>
      dsimp [m]; rw [analyticOrderNatAt, analyticOrderNatAt, ← heq, hd,
        show (↑n + 1 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) by norm_cast,
        ENat.toNat_natCast, ENat.toNat_natCast]; omega
  have hcomp_order (t : ℝ) : analyticOrderNatAt (deriv g) t = m (θ * t) := by
    rw [show deriv g = g ∘ fun u : ℝ ↦ θ * u from
      funext fun u ↦ deriv_realDeformedExp hθ u]
    exact congrArg ENat.toNat (analyticOrderAt_comp_of_deriv_ne_zero (f := g) (by fun_prop)
      (by rw [deriv_const_mul_field, deriv_id'', mul_one]; exact hθ0.ne'))
  let M := ∑ w ∈ S, m w; let S₂ := S.filter (fun w ↦ 2 ≤ m w)
  have hS₂_sub : S₂ ⊆ R_deriv := fun w hw ↦ hR_fin.mem_toFinset.mpr
    ⟨(hmS (Finset.mem_filter.mp hw).1).1, by_contra fun hne ↦ by
      have h1 : 1 ≤ analyticOrderNatAt (deriv g) w := by
        rw [hderiv_order w (hmS (Finset.mem_filter.mp hw).1).2]
        have := (Finset.mem_filter.mp hw).2; omega
      have h0 : analyticOrderNatAt (deriv g) w = 0 :=
        congrArg ENat.toNat ((han_g w (mem_univ w)).deriv.analyticOrderAt_eq_zero.mpr hne)
      omega⟩
  obtain ⟨k, hk_card⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨x, hx_mem_S⟩).ne'
  let e : Fin (k + 1) ↪o ℝ := S.orderEmbOfFin hk_card
  have hrolle (j : Fin k) : ∃ ξ ∈ Ioo (e j.castSucc) (e j.succ), deriv g ξ = 0 :=
    exists_deriv_eq_zero (e.lt_iff_lt.mpr (by simp [Fin.lt_def]))
      (continuous_realDeformedExp hθ).continuousOn
      ((hmS (S.orderEmbOfFin_mem hk_card _)).2.trans (hmS (S.orderEmbOfFin_mem hk_card _)).2.symm)
  choose ξ hξ_mem hξ_deriv using hrolle; have hξ_not_S (j : Fin k) : ξ j ∉ S := fun hmem ↦ by
    obtain ⟨_, hm_eq⟩ := (by simpa only [e, S.range_orderEmbOfFin hk_card, Finset.mem_coe]
      using hmem : ξ j ∈ range e)
    have h1 := Fin.lt_def.mp (e.lt_iff_lt.mp (hm_eq ▸ (hξ_mem j).1))
    have h2 := Fin.lt_def.mp (e.lt_iff_lt.mp (hm_eq ▸ (hξ_mem j).2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  have hξ_inj : Function.Injective ξ := fun j₁ j₂ _ ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h <;>
      linarith [e.le_iff_le.mpr (Fin.succ_le_castSucc_iff.mpr h),
        (hξ_mem j₁).1, (hξ_mem j₁).2, (hξ_mem j₂).1, (hξ_mem j₂).2]
  let S_rolle := Finset.univ.image ξ; have hS_rolle_sub : S_rolle ⊆ R_deriv := fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact hR_fin.mem_toFinset.mpr ⟨⟨(hmS (S.orderEmbOfFin_mem hk_card j.castSucc)).1.1.trans
      (hξ_mem j).1.le, (hξ_mem j).2.le.trans (hmS (S.orderEmbOfFin_mem hk_card j.succ)).1.2⟩,
      hξ_deriv j⟩
  have hdisj : Disjoint S₂ S_rolle := Finset.disjoint_left.mpr fun _ ht₂ htR ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htR; exact hξ_not_S j (Finset.mem_filter.mp ht₂).1
  have hsum_S₂ : ∑ w ∈ S₂, analyticOrderNatAt (deriv g) w + S.card = M := by
    have hsub : ∑ w ∈ S₂, analyticOrderNatAt (deriv g) w = ∑ w ∈ S, (m w - 1) := by
      rw [Finset.sum_congr rfl fun w hw ↦ hderiv_order w (hmS (Finset.filter_subset _ S hw)).2]
      exact Finset.sum_subset (Finset.filter_subset _ S) fun w hw hnw ↦ by
        simp only [Finset.mem_filter, not_and] at hnw; have := hm_pos w hw; have := hnw hw; omega
    rw [hsub, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw ↦ by have := hm_pos w hw; omega
  have hsum_rolle : S.card - 1 ≤ ∑ t ∈ S_rolle, analyticOrderNatAt (deriv g) t := by
    rw [show S.card - 1 = S_rolle.card by rw [hk_card, Nat.succ_sub_one,
      Finset.card_image_of_injective _ hξ_inj, Finset.card_fin], Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun t ht ↦ hd_pos (hR_fin.mem_toFinset.mp (hS_rolle_sub ht)).2
  have hlow : M - 1 ≤ ∑ t ∈ R_deriv, analyticOrderNatAt (deriv g) t := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun t ↦ analyticOrderNatAt (deriv g) t)
      (Finset.union_subset hS₂_sub hS_rolle_sub)
    rw [Finset.sum_union hdisj] at h1; have := Finset.card_pos.mpr ⟨x, hx_mem_S⟩; omega
  have hmap_sub : R_deriv.image (fun t ↦ θ * t) ⊆ S.erase x := fun w hw ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw; have htI := (hR_fin.mem_toFinset.mp ht).1
    have hlt : x < θ * t := by nlinarith [htI.1, htI.2, hx_lt, hθ0, hθ1]
    exact Finset.mem_erase.mpr ⟨hlt.ne', hfin_S.mem_toFinset.mpr
      ⟨⟨hlt.le, mul_nonpos_of_nonneg_of_nonpos hθ0.le htI.2⟩,
        by simpa [g, deriv_realDeformedExp hθ t] using (hR_fin.mem_toFinset.mp ht).2⟩⟩
  have hup : ∑ t ∈ R_deriv, analyticOrderNatAt (deriv g) t ≤ M - m x := by
    rw [Finset.sum_congr rfl fun t _ ↦ hcomp_order t,
      ← Finset.sum_image (f := m) fun _ _ _ _ h ↦ mul_left_cancel₀ hθ0.ne' h]
    have := Finset.add_sum_erase S m hx_mem_S
    exact (Finset.sum_le_sum_of_subset hmap_sub).trans_eq (by dsimp [M]; omega)
  have hmx_le : m x ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx_mem_S
  intro hdx; have := hm_pos x hx_mem_S; have := hd_pos hdx; have := hderiv_order x hx; omega

/-- **Simplicity of all zeros for `0 < θ < 1` (`Real`, analytic order)**:
`analyticOrderNatAt (PaperLib.Pantograph.realDeformedExp θ) x = 1` at every zero `x`. -/
theorem analyticOrderNatAt_deformedExp_eq_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : realDeformedExp θ x = 0) : analyticOrderNatAt (realDeformedExp θ) x = 1 := by
  simp [analyticOrderNatAt, (analyticAt_realDeformedExp (abs_le.mpr ⟨by linarith, hθ1.le⟩) x)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hx (deriv_deformedExp_ne_zero_of_eq_zero hθ0
      hθ1 hx)]

end Real

namespace Complex

/-- **Simplicity of all zeros for `0 < θ < 1` (`Complex`)**: at every complex zero `z` of
`PaperLib.Pantograph.deformedExp θ`, `deriv (PaperLib.Pantograph.deformedExp θ) z ≠ 0`. -/
theorem deriv_deformedExp_ne_zero_of_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : deriv (deformedExp (θ : ℂ)) z ≠ 0 := by
  have hθ : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
  obtain ⟨hz_eq, hx0⟩ := eq_re_of_deformedExp_eq_zero hθ hz
  rw [hz_eq, deriv_deformedExp (by simpa using hθ.le), ← ofReal_mul, ← ofReal_realDeformedExp,
    ne_eq, ofReal_eq_zero]
  simpa [deriv_realDeformedExp hθ.le] using Real.deriv_deformedExp_ne_zero_of_eq_zero hθ0 hθ1
    hx0

/-- **Simplicity of all zeros for `0 < θ < 1` (`Complex`, analytic order)**:
`analyticOrderNatAt (PaperLib.Pantograph.deformedExp θ) z = 1` at every zero `z`. -/
theorem analyticOrderNatAt_deformedExp_eq_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : analyticOrderNatAt (deformedExp (θ : ℂ)) z = 1 := by
  have hθ : ‖(θ : ℂ)‖ ≤ 1 := by
    simpa [norm_real, Real.norm_eq_abs] using abs_le.mpr ⟨by linarith, hθ1.le⟩
  simp [analyticOrderNatAt, (analyticAt_deformedExp (p := (θ : ℂ)) hθ z)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (deriv_deformedExp_ne_zero_of_eq_zero hθ0 hθ1 hz)]

end Complex

/-! ### Smallest-Modulus Zero for `θ ∈ [-1, 1)` and Unified `Real.deformedExpMinZero` -/

namespace Real

private lemma exp_three_halves_lt_nine_halves : exp (3 / 2 : ℝ) < 9 / 2 := by
  have hsq : exp (3 / 2 : ℝ) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num,
      exp_nat_mul]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by decide)).trans (by norm_num)
  nlinarith [exp_pos (3 / 2 : ℝ)]

/-- For `θ ∈ (-1, 0)`, `PaperLib.Pantograph.realDeformedExp θ (-3 / 2) ≤ -1 / 2`. -/
theorem deformedExp_neg_three_halves_le {θ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0) :
    realDeformedExp θ (-3 / 2) ≤ -1 / 2 := by
  have hθ_abs : |θ| ≤ 1 := abs_le.mpr ⟨hθ0.le, by linarith⟩
  have hs := summable_realDeformedExp_term hθ_abs (-3 / 2)
  rw [realDeformedExp_def, ← hs.sum_add_tsum_nat_add 3]
  have hhead : (∑ n ∈ Finset.range 3, θ ^ n.choose 2 / (n ! : ℝ) * (-3 / 2 : ℝ) ^ n) =
      -1 / 2 - (9 / 8) * |θ| := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, abs_of_neg hθ1]
    norm_num [Nat.choose_two_right, Nat.factorial]; ring
  have hs_exp := summable_pow_div_factorial (3 / 2 : ℝ)
  have hsum_tail : (∑' n : ℕ, (3 / 2 : ℝ) ^ (n + 3) / ((n + 3)! : ℝ)) = exp (3 / 2) - 29 / 8 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only
    rw [← hs_exp.sum_add_tsum_nat_add 3]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have htail_bd : (∑' n : ℕ, θ ^ (n + 3).choose 2 / ((n + 3)! : ℝ) * (-3 / 2 : ℝ) ^ (n + 3)) ≤
      |θ| * (exp (3 / 2) - 29 / 8) := by
    rw [← hsum_tail, ← tsum_mul_left]
    refine ((summable_nat_add_iff 3).mpr hs).tsum_le_tsum (fun n ↦ ?_)
      (((summable_nat_add_iff 3).mpr hs_exp).mul_left |θ|)
    have htri : 1 ≤ (n + 3).choose 2 := Nat.choose_pos (by omega)
    have hpow : |θ| ^ (n + 3).choose 2 ≤ |θ| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg θ) hθ_abs htri
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_pow, abs_pow, Nat.abs_cast, show |(-3 / 2 : ℝ)| = 3 / 2 by
      norm_num, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have := exp_three_halves_lt_nine_halves; nlinarith [abs_nonneg θ]

/-- Largest negative real zero (and smallest-modulus complex zero) of
`PaperLib.Pantograph.realDeformedExp θ` for `θ ∈ [-1, 1)`, defaulting to `0` outside `[-1, 1)`.
-/
noncomputable def deformedExpMinZero (θ : ℝ) : ℝ :=
  if θ ∈ Ico (-1 : ℝ) 1 then sSup {x : ℝ | realDeformedExp θ x = 0 ∧ x < 0} else 0

/-- Definitional unfolding of `Real.deformedExpMinZero`. -/
theorem deformedExpMinZero_def (θ : ℝ) :
    deformedExpMinZero θ =
      if θ ∈ Ico (-1 : ℝ) 1 then sSup {x : ℝ | realDeformedExp θ x = 0 ∧ x < 0} else 0 := rfl

private lemma deformedExp_pos_on_Ioo_of_no_zeros {θ r : ℝ} (hθ : |θ| ≤ 1) (hr : 0 < r)
    (hno : ∀ t ∈ Ioo (-r) r, realDeformedExp θ t ≠ 0) {x : ℝ} (hx : x ∈ Ioo (-r) r) :
    0 < realDeformedExp θ x := by
  by_contra hle; push Not at hle
  have hneg : realDeformedExp θ x < 0 := lt_of_le_of_ne hle (hno x hx)
  rcases le_total x 0 with hx0 | hx0
  · obtain ⟨t, htI, ht0⟩ := intermediate_value_Icc hx0 (continuous_realDeformedExp hθ).continuousOn
      (⟨hneg.le, by simp⟩ : (0 : ℝ) ∈ Icc (realDeformedExp θ x) (realDeformedExp θ 0))
    exact hno t ⟨hx.1.trans_le htI.1, htI.2.trans_lt hr⟩ ht0
  · obtain ⟨t, htI, ht0⟩ := intermediate_value_Icc' hx0 (continuous_realDeformedExp hθ).continuousOn
      (⟨hneg.le, by simp⟩ : (0 : ℝ) ∈ Icc (realDeformedExp θ x) (realDeformedExp θ 0))
    exact hno t ⟨(neg_lt_zero.mpr hr).trans_le htI.1, htI.2.trans_lt hx.2⟩ ht0

private lemma exists_min_zero_of_Ioo_neg {θ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0) :
    ∃ z₀ ∈ Ioo (-3 / 2 : ℝ) 0, realDeformedExp θ z₀ = 0 ∧
      (∀ x : ℝ, realDeformedExp θ x = 0 → x < 0 → x ≤ z₀) ∧
      (∀ t ∈ Ioo z₀ (-z₀), 0 < realDeformedExp θ t) ∧
      (∀ z : ℂ, deformedExp (θ : ℂ) z = 0 → ‖(z₀ : ℂ)‖ ≤ ‖z‖) ∧
      (∀ z : ℂ, deformedExp (θ : ℂ) z = 0 → z ≠ (z₀ : ℂ) →
        ‖(z₀ : ℂ)‖ < ‖(θ : ℂ) * z‖) := by
  have hθ_abs : |θ| < 1 := abs_lt.mpr ⟨hθ0, lt_trans hθ1 zero_lt_one⟩
  have h32 := deformedExp_neg_three_halves_le hθ0 hθ1
  obtain ⟨x₁, hx₁_mem, hx₁_zero⟩ := intermediate_value_Icc (by norm_num : (-3 / 2 : ℝ) ≤ 0)
    (continuous_realDeformedExp hθ_abs.le).continuousOn
    (⟨by linarith, by simp⟩ : (0 : ℝ) ∈ Icc (realDeformedExp θ (-3 / 2)) (realDeformedExp θ 0))
  have hx₁_neg : x₁ < 0 := lt_of_le_of_ne hx₁_mem.2 fun h ↦ by
    rw [h, realDeformedExp_zero_right] at hx₁_zero; norm_num at hx₁_zero
  have hx₁_gt : -3 / 2 < x₁ := lt_of_le_of_ne hx₁_mem.1 fun h ↦ by rw [← h] at hx₁_zero; linarith
  have hfin := Complex.finite_deformedExp_eq_zero_closedBall hθ_abs.le (3 / 2)
  have hx₁_S : (x₁ : ℂ) ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨by
    rw [mem_closedBall_zero_iff, Complex.norm_real, norm_eq_abs, abs_of_neg hx₁_neg]; linarith,
    by rw [← ofReal_realDeformedExp, hx₁_zero, Complex.ofReal_zero]⟩
  obtain ⟨w₀, hw₀_S, hw₀_min⟩ := hfin.toFinset.exists_min_image (fun z : ℂ ↦ ‖z‖) ⟨_, hx₁_S⟩
  have hw₀_zero : deformedExp (θ : ℂ) w₀ = 0 := (hfin.mem_toFinset.mp hw₀_S).2
  let r₀ : ℝ := ‖w₀‖; have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr fun h ↦ by simp [h] at hw₀_zero
  have hr₀_lt : r₀ < 3 / 2 := (hw₀_min _ hx₁_S).trans_lt (by
    rw [Complex.norm_real, norm_eq_abs, abs_of_neg hx₁_neg]; linarith)
  have hr₀_min (z : ℂ) (hz : deformedExp (θ : ℂ) z = 0) : r₀ ≤ ‖z‖ :=
    if h3 : ‖z‖ ≤ 3 / 2 then hw₀_min z (hfin.mem_toFinset.mpr
      ⟨by simpa [mem_closedBall_zero_iff] using h3, hz⟩) else by linarith
  have hpos_Ioo : ∀ t ∈ Ioo (-r₀) r₀, 0 < realDeformedExp θ t := fun t ht ↦
    deformedExp_pos_on_Ioo_of_no_zeros hθ_abs.le hr₀_pos (fun u hu hu0 ↦ by
      have hle := hr₀_min (u : ℂ) (by rw [← ofReal_realDeformedExp, hu0, Complex.ofReal_zero])
      rw [Complex.norm_real, norm_eq_abs] at hle
      rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hu.1, hu.2]) ht
  have hmono : StrictMonoOn (realDeformedExp θ) (Icc 0 (r₀ / |θ|)) := strictMonoOn_of_deriv_pos
    (convex_Icc 0 _) (continuous_realDeformedExp hθ_abs.le).continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [deriv_realDeformedExp hθ_abs.le, abs_of_neg hθ1] at *
      have hlt := (lt_div_iff₀ (neg_pos.mpr hθ1)).mp ht.2
      exact hpos_Ioo _ ⟨by linarith, by nlinarith [ht.1]⟩
  have hpos_r₀ : 0 < realDeformedExp θ r₀ := by
    have hgt := hmono ⟨le_rfl, div_nonneg hr₀_pos.le (abs_nonneg θ)⟩ ⟨hr₀_pos.le, (le_div_iff₀
      (abs_pos.mpr hθ1.ne)).mpr (mul_le_of_le_one_right hr₀_pos.le hθ_abs.le)⟩ hr₀_pos
    rw [realDeformedExp_zero_right] at hgt; linarith
  obtain ⟨hw₀_re, hw₀_real⟩ := Complex.eq_re_of_deformedExp_eq_zero hθ_abs hw₀_zero
  have hw₀_neg : w₀.re = -r₀ := ((abs_eq hr₀_pos.le).mp (by rw [← norm_eq_abs,
    ← Complex.norm_real, ← hw₀_re])).resolve_left fun h ↦ hpos_r₀.ne' (h ▸ hw₀_real)
  let z₀ : ℝ := -r₀; have hz₀_w₀ : (z₀ : ℂ) = w₀ := by rw [hw₀_re, hw₀_neg]
  have hz₀_zero : realDeformedExp θ z₀ = 0 := by rwa [show z₀ = w₀.re from hw₀_neg.symm]
  refine ⟨z₀, ⟨by linarith, neg_lt_zero.mpr hr₀_pos⟩, hz₀_zero, fun x hx0 hx_neg ↦ ?_,
    fun t ht ↦ hpos_Ioo t ⟨ht.1, by simpa [z₀] using ht.2⟩,
    fun z hz ↦ by rw [hz₀_w₀]; exact hr₀_min z hz, fun z hz hne ↦ ?_⟩
  · have hle := hr₀_min (x : ℂ) (by rw [← ofReal_realDeformedExp, hx0, Complex.ofReal_zero])
    rw [Complex.norm_real, norm_eq_abs, abs_of_neg hx_neg] at hle; linarith
  · by_contra hle; push Not at hle
    obtain ⟨hz_eq, hx0⟩ := Complex.eq_re_of_deformedExp_eq_zero hθ_abs hz
    have hθ_mul : |θ| * |z.re| ≤ r₀ := by
      rw [Complex.norm_mul, hz_eq, Complex.norm_real, Complex.norm_real] at hle
      simpa [norm_eq_abs, hz₀_w₀] using hle
    have hx_lt_z₀ : z.re < z₀ := by
      rcases lt_trichotomy z.re z₀ with hlt | heq | hgt
      · exact hlt
      · exact absurd (hz_eq.trans (congrArg ((↑) : ℝ → ℂ) heq)) hne
      · rcases le_or_gt z.re 0 with hz0 | hz0
        · exact False.elim ((hpos_Ioo z.re ⟨hgt, lt_of_le_of_lt hz0 hr₀_pos⟩).ne' hx0)
        · have hgt1 := hmono ⟨le_rfl, div_nonneg hr₀_pos.le (abs_nonneg θ)⟩ ⟨hz0.le, (le_abs_self
            z.re).trans ((le_div_iff₀' (abs_pos.mpr hθ1.ne)).mpr hθ_mul)⟩ hz0
          rw [realDeformedExp_zero_right] at hgt1; linarith
    obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_zero hx_lt_z₀
      (continuous_realDeformedExp hθ_abs.le).continuousOn (hx0.trans hz₀_zero.symm)
    rw [deriv_realDeformedExp hθ_abs.le] at hξ_deriv; have h1 : (-θ) * (-z.re) ≤ r₀ := by
      rwa [abs_of_neg hθ1, abs_of_neg (lt_trans hx_lt_z₀ (neg_lt_zero.mpr hr₀_pos))] at hθ_mul
    have hlo := mul_pos_of_neg_of_neg hθ1 (lt_trans hξ_mem.2 (neg_lt_zero.mpr hr₀_pos))
    exact (hpos_Ioo (θ * ξ) ⟨by linarith, by nlinarith [hξ_mem.1, hθ1, h1]⟩).ne' hξ_deriv

private lemma neg_one_root_nonpos_of_lt_zero {x : ℝ} (hx0 : realDeformedExp (-1) x = 0)
    (_ : x < 0) : x ≤ -Real.pi / 4 := by
  obtain ⟨k, rfl⟩ := deformedExp_neg_one_eq_zero_iff.mp hx0
  have hk : k ≤ 0 := by_contra fun hk1 ↦
    by nlinarith [(show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k)), Real.pi_pos]
  nlinarith [(show (k : ℝ) ≤ 0 by exact_mod_cast hk), Real.pi_pos]

private lemma neg_one_root_norm_gt {k : ℤ} (hkne : k ≠ 0) :
    Real.pi / 4 < ‖(((k : ℝ) - 1 / 4) * Real.pi : ℂ)‖ := by
  rw [show (((k : ℝ) - 1 / 4) * Real.pi : ℂ) = ((((k : ℝ) - 1 / 4) * Real.pi : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real, norm_eq_abs]; rcases Int.lt_or_gt_of_ne hkne with hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    rw [abs_of_neg (by nlinarith [Real.pi_pos])]; nlinarith [Real.pi_pos]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_pos (by nlinarith [Real.pi_pos])]; nlinarith [Real.pi_pos]

private lemma exists_min_zero_of_Ico {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    ∃ z₀ : ℝ, z₀ < 0 ∧ realDeformedExp θ z₀ = 0 ∧
      (∀ x : ℝ, realDeformedExp θ x = 0 → x < 0 → x ≤ z₀) ∧
      (∀ t ∈ Ioo z₀ (-z₀), 0 < realDeformedExp θ t) ∧
      (∀ z : ℂ, deformedExp (θ : ℂ) z = 0 → ‖(z₀ : ℂ)‖ ≤ ‖z‖) ∧
      (θ ≤ 0 → ∀ z : ℂ, deformedExp (θ : ℂ) z = 0 → z ≠ (z₀ : ℂ) →
        ‖(z₀ : ℂ)‖ < ‖(θ : ℂ) * z‖) := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · rcases eq_or_lt_of_le hθ0 with rfl | hgt
    · have hsep_neg1 (z : ℂ) (hz : deformedExp ((-1 : ℝ) : ℂ) z = 0)
          (hne : z ≠ ((-Real.pi / 4 : ℝ) : ℂ)) :
          ‖((-Real.pi / 4 : ℝ) : ℂ)‖ < ‖((-1 : ℝ) : ℂ) * z‖ := by
        obtain ⟨k, rfl⟩ := Complex.deformedExp_neg_one_eq_zero_iff.mp (by simpa using hz)
        have hkne : k ≠ 0 := fun h ↦ hne (by rw [h]; push_cast; ring)
        rw [Complex.norm_real, norm_eq_abs, abs_of_neg (by linarith [Real.pi_pos]),
          Complex.norm_mul, Complex.norm_real, norm_eq_abs, abs_neg, abs_one, one_mul,
          neg_div, neg_neg]; exact neg_one_root_norm_gt hkne
      refine ⟨-Real.pi / 4, by linarith [Real.pi_pos], deformedExp_neg_one_eq_zero_iff.mpr
        ⟨0, by norm_num; ring⟩, fun _ ↦ neg_one_root_nonpos_of_lt_zero, fun t ht ↦ ?_,
        fun z hz ↦ if hne : z = ((-Real.pi / 4 : ℝ) : ℂ) then by rw [hne]
          else by simpa using (hsep_neg1 z hz hne).le, fun _ ↦ hsep_neg1⟩
      refine deformedExp_pos_on_Ioo_of_no_zeros (r := Real.pi / 4) (by norm_num) (by positivity)
        (fun u hu hu0 ↦ ?_) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨k, rfl⟩ := deformedExp_neg_one_eq_zero_iff.mp hu0
      rcases le_or_gt k 0 with hk | hk
      · nlinarith [(show (k : ℝ) ≤ 0 by exact_mod_cast hk), Real.pi_pos, hu.1]
      · nlinarith [(show (1 : ℝ) ≤ k by exact_mod_cast hk), Real.pi_pos, hu.2]
    · obtain ⟨z₀, hz₀_mem, hz₀_zero, hmax, hpos_Ioo, hmin, hsep⟩ :=
        exists_min_zero_of_Ioo_neg hgt hneg
      exact ⟨z₀, hz₀_mem.2, hz₀_zero, hmax, hpos_Ioo, hmin, fun _ ↦ hsep⟩
  · refine ⟨-1, by norm_num, by simp,
      fun x hx0 _ ↦ by rw [realDeformedExp_zero_left] at hx0; linarith,
      fun t ht ↦ by rw [realDeformedExp_zero_left]; linarith [ht.1], fun z hz ↦ by
        rw [Complex.ofReal_zero, Complex.deformedExp_zero_eq_zero_iff] at hz; simp [hz],
      fun _ z hz hne ↦ by
        rw [Complex.ofReal_zero, Complex.deformedExp_zero_eq_zero_iff] at hz
        exact absurd (by rw [hz]; push_cast; rfl) hne⟩
  · have hθ_abs : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
    obtain ⟨a, ha⟩ := (Complex.infinite_deformedExp_eq_zero hpos hθ1).nonempty
    obtain ⟨_, ha_real⟩ := Complex.eq_re_of_deformedExp_eq_zero hθ_abs ha
    have hfin := finite_deformedExp_eq_zero_Icc hθ_abs.le a.re 0
    have ha_S : a.re ∈ hfin.toFinset := hfin.mem_toFinset.mpr
      ⟨⟨le_rfl, (deformedExp_lt_zero_of_eq_zero hpos.le hθ1 ha_real).le⟩, ha_real⟩
    let z₀ : ℝ := hfin.toFinset.max' ⟨a.re, ha_S⟩
    have hz₀_zero : realDeformedExp θ z₀ = 0 :=
      (hfin.mem_toFinset.mp (hfin.toFinset.max'_mem _)).2
    have hz₀_lt : z₀ < 0 := deformedExp_lt_zero_of_eq_zero hpos.le hθ1 hz₀_zero
    have hmax : ∀ x : ℝ, realDeformedExp θ x = 0 → x < 0 → x ≤ z₀ := fun x hx0 _ ↦ by
      rcases le_or_gt x a.re with hle | hgt
      · exact hle.trans (hfin.toFinset.le_max' a.re ha_S)
      · exact hfin.toFinset.le_max' x (hfin.mem_toFinset.mpr
          ⟨⟨hgt.le, (deformedExp_lt_zero_of_eq_zero hpos.le hθ1 hx0).le⟩, hx0⟩)
    refine ⟨z₀, hz₀_lt, hz₀_zero, hmax, fun t ht ↦ ?_, fun z hz ↦ ?_,
      fun hle ↦ False.elim (not_lt.mpr hle hpos)⟩
    · rcases le_or_gt 0 t with ht0 | ht0
      · exact realDeformedExp_pos_of_nonneg hpos.le hθ1.le ht0
      · refine deformedExp_pos_on_Ioo_of_no_zeros hθ_abs.le (neg_pos.mpr hz₀_lt)
          (fun u hu hu0 ↦ ?_) ⟨by simpa using ht.1, lt_trans ht0 (neg_pos.mpr hz₀_lt)⟩
        rw [neg_neg] at hu; rcases lt_or_ge u 0 with hu_neg | hu_nonneg
        · linarith [hmax u hu0 hu_neg, hu.1]
        · exact (realDeformedExp_pos_of_nonneg hpos.le hθ1.le hu_nonneg).ne' hu0
    · obtain ⟨hz_eq, hx0⟩ := Complex.eq_re_of_deformedExp_eq_zero hθ_abs hz
      have hx_neg : z.re < 0 := deformedExp_lt_zero_of_eq_zero hpos.le hθ1 hx0
      rw [hz_eq, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
        abs_of_neg hz₀_lt, abs_of_neg hx_neg]; linarith [hmax z.re hx0 hx_neg]

private lemma deformedExpMinZero_eq_witness {θ z₀ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1)
    (hz₀_neg : z₀ < 0) (hz₀_zero : realDeformedExp θ z₀ = 0)
    (hmax : ∀ x : ℝ, realDeformedExp θ x = 0 → x < 0 → x ≤ z₀) : deformedExpMinZero θ = z₀ := by
  rw [deformedExpMinZero_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ0, hθ1⟩ h]
  exact IsGreatest.csSup_eq ⟨⟨hz₀_zero, hz₀_neg⟩, fun x hx ↦ hmax x hx.1 hx.2⟩

private lemma deformedExpMinZero_spec {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    deformedExpMinZero θ < 0 ∧ realDeformedExp θ (deformedExpMinZero θ) = 0 ∧
      (∀ t ∈ Ioo (deformedExpMinZero θ) (-deformedExpMinZero θ), 0 < realDeformedExp θ t) ∧
      (∀ z : ℂ, deformedExp (θ : ℂ) z = 0 → ‖(deformedExpMinZero θ : ℂ)‖ ≤ ‖z‖) ∧
      (θ ≤ 0 → ∀ z : ℂ, deformedExp (θ : ℂ) z = 0 →
        z ≠ (deformedExpMinZero θ : ℂ) → ‖(deformedExpMinZero θ : ℂ)‖ < ‖(θ : ℂ) * z‖) := by
  obtain ⟨z₀, hz₀_neg, hz₀_zero, hmax, hpos, hmin, hsep⟩ := exists_min_zero_of_Ico hθ0 hθ1
  rw [deformedExpMinZero_eq_witness hθ0 hθ1 hz₀_neg hz₀_zero hmax]
  exact ⟨hz₀_neg, hz₀_zero, hpos, hmin, hsep⟩

/-- For `θ ∈ [-1, 1)`, `Real.deformedExpMinZero θ` is a root of
`PaperLib.Pantograph.realDeformedExp θ`. -/
theorem deformedExpMinZero_eq_zero {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    realDeformedExp θ (deformedExpMinZero θ) = 0 := (deformedExpMinZero_spec hθ0 hθ1).2.1

/-- For `θ ∈ [-1, 1)`, `Real.deformedExpMinZero θ < 0`. -/
theorem deformedExpMinZero_lt_zero {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    deformedExpMinZero θ < 0 := (deformedExpMinZero_spec hθ0 hθ1).1

/-- Exact value at `θ = 0`: `Real.deformedExpMinZero 0 = -1`. -/
@[simp] theorem deformedExpMinZero_zero : deformedExpMinZero 0 = -1 :=
  deformedExpMinZero_eq_witness (by norm_num) (by norm_num) (by norm_num)
    (by simp) fun x hx _ ↦ by rw [realDeformedExp_zero_left] at hx; linarith

/-- Exact value at `θ = -1`: `Real.deformedExpMinZero (-1) = -Real.pi / 4`. -/
@[simp] theorem deformedExpMinZero_neg_one : deformedExpMinZero (-1) = -Real.pi / 4 :=
  deformedExpMinZero_eq_witness le_rfl (by norm_num) (by linarith [Real.pi_pos])
    (deformedExp_neg_one_eq_zero_iff.mpr ⟨0, by norm_num; ring⟩)
    fun _ ↦ neg_one_root_nonpos_of_lt_zero

/-- For `θ ∈ [-1, 0]`, `Real.deformedExpMinZero θ ∈ (-3 / 2, 0)`. -/
theorem deformedExpMinZero_mem_Ioo {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ ≤ 0) :
    deformedExpMinZero θ ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hgt
  · rw [deformedExpMinZero_neg_one]
    exact ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_pos]⟩
  · rcases eq_or_lt_of_le hθ1 with rfl | hneg
    · rw [deformedExpMinZero_zero]; constructor <;> norm_num
    · obtain ⟨z₀, hz₀_mem, hz₀_zero, hmax, _, _, _⟩ := exists_min_zero_of_Ioo_neg hgt hneg
      rwa [deformedExpMinZero_eq_witness hθ0 (lt_trans hneg zero_lt_one) hz₀_mem.2 hz₀_zero hmax]

/-- For `θ ∈ [-1, 1)`, `PaperLib.Pantograph.realDeformedExp θ > 0` on
`(Real.deformedExpMinZero θ, -Real.deformedExpMinZero θ)`. -/
theorem deformedExp_pos_on_Ioo {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (deformedExpMinZero θ) (-deformedExpMinZero θ)) :
    0 < realDeformedExp θ x := (deformedExpMinZero_spec hθ0 hθ1).2.2.1 x hx

/-- For `0 ≤ θ < 1`, `PaperLib.Pantograph.realDeformedExp θ x > 0` for all
`x > Real.deformedExpMinZero θ`. -/
theorem deformedExp_pos_of_gt_minZero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : deformedExpMinZero θ < x) : 0 < realDeformedExp θ x := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact realDeformedExp_pos_of_nonneg hθ0 hθ1.le hx0
  · exact deformedExp_pos_on_Ioo (by linarith) hθ1
      ⟨hx, lt_trans hx0 (neg_pos.mpr (deformedExpMinZero_lt_zero (by linarith) hθ1))⟩

/-- For `θ ∈ [-1, 1)`, `Real.deformedExpMinZero θ` has minimum modulus among all complex zeros. -/
theorem deformedExpMinZero_le_norm {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) : ‖(deformedExpMinZero θ : ℂ)‖ ≤ ‖z‖ :=
  (deformedExpMinZero_spec hθ0 hθ1).2.2.2.1 z hz

/-- **Modulus separation for `-1 ≤ θ ≤ 0`**: every other root `z ≠ Real.deformedExpMinZero θ`
satisfies `‖(Real.deformedExpMinZero θ : ℂ)‖ < ‖(θ : ℂ) * z‖`. -/
theorem deformedExpMinZero_lt_norm_mul {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ ≤ 0) {z : ℂ}
    (hz : deformedExp (θ : ℂ) z = 0) (hne : z ≠ (deformedExpMinZero θ : ℂ)) :
    ‖(deformedExpMinZero θ : ℂ)‖ < ‖(θ : ℂ) * z‖ :=
  (deformedExpMinZero_spec hθ0 (lt_of_le_of_lt hθ1 zero_lt_one)).2.2.2.2 hθ1 z hz hne

/-- For `θ ∈ [-1, 1)`,
`0 < deriv (PaperLib.Pantograph.realDeformedExp θ) (Real.deformedExpMinZero θ)`. -/
theorem deriv_deformedExp_minZero_pos {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    0 < deriv (realDeformedExp θ) (deformedExpMinZero θ) := by
  rw [deriv_realDeformedExp (abs_le.mpr ⟨hθ0, hθ1.le⟩)]; rcases eq_or_lt_of_le hθ0 with rfl | _
  · rw [deformedExpMinZero_neg_one, neg_one_mul, neg_div, neg_neg, realDeformedExp_neg_one_left,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; positivity
  · exact deformedExp_pos_on_Ioo hθ0 hθ1 ⟨by nlinarith [deformedExpMinZero_lt_zero hθ0 hθ1],
      by nlinarith [deformedExpMinZero_lt_zero hθ0 hθ1]⟩

/-- For `θ ∈ [-1, 1)`,
`deriv (PaperLib.Pantograph.realDeformedExp θ) (Real.deformedExpMinZero θ) ≠ 0`. -/
theorem deriv_deformedExp_minZero_ne_zero {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    deriv (realDeformedExp θ) (deformedExpMinZero θ) ≠ 0 :=
  (deriv_deformedExp_minZero_pos hθ0 hθ1).ne'

/-- Uniqueness characterization of `Real.deformedExpMinZero θ` for `θ ∈ [-1, 1)`. -/
theorem exists_unique_deformedExpMinZero {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    ∃! z₀ : ℝ, realDeformedExp θ z₀ = 0 ∧ z₀ < 0 ∧
      ∀ z : ℂ, deformedExp (θ : ℂ) z = 0 → ‖(z₀ : ℂ)‖ ≤ ‖z‖ := by
  refine ⟨deformedExpMinZero θ, ⟨deformedExpMinZero_eq_zero hθ0 hθ1,
    deformedExpMinZero_lt_zero hθ0 hθ1, fun _ hz ↦ deformedExpMinZero_le_norm hθ0 hθ1 hz⟩, ?_⟩
  rintro x ⟨hx0, hx_neg, hmin⟩
  have h1 := hmin (deformedExpMinZero θ : ℂ)
    (by rw [← ofReal_realDeformedExp, deformedExpMinZero_eq_zero hθ0 hθ1, Complex.ofReal_zero])
  have h2 := deformedExpMinZero_le_norm hθ0 hθ1 (z := (x : ℂ))
    (by rw [← ofReal_realDeformedExp, hx0, Complex.ofReal_zero])
  rw [Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
    abs_of_neg hx_neg, abs_of_neg (deformedExpMinZero_lt_zero hθ0 hθ1)] at h1 h2; linarith

end Real

namespace Complex

/-- For `θ ∈ [-1, 1)`, `PaperLib.Pantograph.deformedExp θ (Real.deformedExpMinZero θ : ℂ) = 0`. -/
theorem deformedExp_minZero_eq_zero {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    deformedExp (θ : ℂ) (Real.deformedExpMinZero θ : ℂ) = 0 := by
  rw [← ofReal_realDeformedExp, Real.deformedExpMinZero_eq_zero hθ0 hθ1, ofReal_zero]

/-- For `θ ∈ [-1, 1)`, `(PaperLib.Pantograph.deformedExp θ x).re > 0` on
`(Real.deformedExpMinZero θ, -Real.deformedExpMinZero θ)`. -/
theorem deformedExp_pos_on_Ioo {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.deformedExpMinZero θ) (-Real.deformedExpMinZero θ)) :
    0 < (deformedExp (θ : ℂ) (x : ℂ)).re := by
  rw [← realDeformedExp_eq_re_complex]; exact Real.deformedExp_pos_on_Ioo hθ0 hθ1 hx

/-- For `θ ∈ [-1, 1)`, `Real.deformedExpMinZero θ` is a simple zero of
`PaperLib.Pantograph.deformedExp θ`. -/
theorem analyticOrderNatAt_deformedExp_minZero {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    analyticOrderNatAt (deformedExp (θ : ℂ)) (Real.deformedExpMinZero θ : ℂ) = 1 := by
  have hθ : |θ| ≤ 1 := abs_le.mpr ⟨hθ0, hθ1.le⟩
  have hd : deriv (deformedExp (θ : ℂ)) (Real.deformedExpMinZero θ : ℂ) ≠ 0 := by
    rw [deriv_deformedExp (by simpa using hθ), ← ofReal_mul, ← ofReal_realDeformedExp, ne_eq,
      ofReal_eq_zero]
    simpa [deriv_realDeformedExp hθ] using Real.deriv_deformedExp_minZero_ne_zero hθ0 hθ1
  simp [analyticOrderNatAt, (analyticAt_deformedExp (p := (θ : ℂ)) (by simpa using hθ) _)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (deformedExp_minZero_eq_zero hθ0 hθ1) hd]

end Complex

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace Real

/-- Concrete non-vacuity witness at `θ = 1 / 2`. -/
theorem deformedExp_half_minZero_props :
    realDeformedExp (1 / 2) (deformedExpMinZero (1 / 2)) = 0 ∧ deformedExpMinZero (1 / 2) < 0 ∧
      deriv (realDeformedExp (1 / 2)) (deformedExpMinZero (1 / 2)) ≠ 0 ∧
      {z : ℂ | deformedExp (1 / 2 : ℂ) z = 0}.Infinite :=
  ⟨deformedExpMinZero_eq_zero (by norm_num) (by norm_num),
    deformedExpMinZero_lt_zero (by norm_num) (by norm_num),
    deriv_deformedExp_minZero_ne_zero (by norm_num) (by norm_num),
    by simpa using Complex.infinite_deformedExp_eq_zero (θ := 1 / 2) (by norm_num) (by norm_num)⟩

/-- Concrete non-vacuity witness at `θ = -1 / 2`. -/
theorem deformedExp_neg_half_minZero_props :
    realDeformedExp (-1 / 2) (deformedExpMinZero (-1 / 2)) = 0 ∧
      deformedExpMinZero (-1 / 2) ∈ Set.Ioo (-3 / 2 : ℝ) 0 ∧
      deriv (realDeformedExp (-1 / 2)) (deformedExpMinZero (-1 / 2)) ≠ 0 ∧
      ∀ z : ℂ, deformedExp (-1 / 2 : ℂ) z = 0 → z ≠ (deformedExpMinZero (-1 / 2) : ℂ) →
        ‖(deformedExpMinZero (-1 / 2) : ℂ)‖ < ‖(-1 / 2 : ℂ) * z‖ :=
  ⟨deformedExpMinZero_eq_zero (by norm_num) (by norm_num),
    deformedExpMinZero_mem_Ioo (by norm_num) (by norm_num),
    deriv_deformedExp_minZero_ne_zero (by norm_num) (by norm_num), fun z hz hne ↦ by
      simpa using deformedExpMinZero_lt_norm_mul (θ := -1 / 2) (by norm_num) (by norm_num)
        (by simpa using hz) hne⟩

/-- Sharpness witness for `0 ≤ θ` in `Real.deformedExp_pos_of_gt_minZero` at `θ = -1`. -/
theorem not_deformedExp_pos_of_gt_minZero_neg_one :
    ∃ x : ℝ, deformedExpMinZero (-1) < x ∧ realDeformedExp (-1) x = 0 :=
  ⟨3 * Real.pi / 4, by rw [deformedExpMinZero_neg_one]; linarith [Real.pi_pos],
    deformedExp_neg_one_eq_zero_iff.mpr ⟨1, by norm_num; ring⟩⟩

end Real

namespace Complex

/-- Sharpness witness for `0 < θ` in `Complex.infinite_deformedExp_eq_zero`: finite at `θ = 0`. -/
theorem not_infinite_deformedExp_zero_eq_zero : ¬ {z : ℂ | deformedExp 0 z = 0}.Infinite := by
  rw [show {z : ℂ | deformedExp 0 z = 0} = {(-1 : ℂ)} from Set.ext fun _ ↦
    deformedExp_zero_eq_zero_iff, not_infinite]; exact finite_singleton (-1 : ℂ)

/-- Sharpness witness for `θ < 1`: at `θ = 1`,
`PaperLib.Pantograph.deformedExp 1 z = exp z ≠ 0`. -/
theorem deformedExp_one_ne_zero (z : ℂ) : deformedExp 1 z ≠ 0 := by
  rw [deformedExp_one_left]; exact exp_ne_zero z

/-- At `θ = 1`, the zero set of `PaperLib.Pantograph.deformedExp 1` is empty. -/
theorem deformedExp_one_eq_zero_empty : {z : ℂ | deformedExp 1 z = 0} = ∅ := by
  rw [eq_empty_iff_forall_notMem]; exact deformedExp_one_ne_zero

end Complex
