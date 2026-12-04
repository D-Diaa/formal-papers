module

public import PaperLib.Algebra.Polynomial.PolyaPositive.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.Algebra.Polynomial.PolyaPositive.Dubickas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Poincaré's Multiplier Theorem and Positivity of Cyclotomic Polynomials

This module establishes Poincaré's multiplier characterization of real polynomials strictly positive
on `[0, ∞)` and on `(0, ∞)`, together with half-line positivity and Pólya--Meissner coefficient
positivity for cyclotomic polynomials and their finite products:

1. **Poincaré's Multiplier Theorem on `[0, ∞)`**:
   A real polynomial `p : ℝ[X]` is strictly positive on `[0, ∞)`
   (`PaperLib.Polynomial.IsPosOnNonneg`) if and only if `p.eval 0 ≠ 0` and there exists a monic
   multiplier `g : ℝ[X]` such that `p * g` has nonnegative coefficients
   (`PaperLib.Polynomial.exists_monic_hasNonnegCoeffs_mul_iff_isPosOnNonneg`).
2. **Poincaré's Multiplier Theorem on `(0, ∞)`**:
   A nonzero real polynomial `p : ℝ[X]` satisfies `0 < p.eval x` for all `x > 0` if and only if
   there exists a monic multiplier `g : ℝ[X]` such that `p * g` has nonnegative coefficients
   (`PaperLib.Polynomial.exists_monic_hasNonnegCoeffs_mul_iff_pos_on_Ioi`).
3. **Positivity and Pólya--Meissner Positivity for Cyclotomic Polynomials**:
   For every `n ≠ 1`, `Polynomial.cyclotomic n ℝ` is strictly positive on `[0, ∞)`
   (`PaperLib.Polynomial.isPosOnNonneg_cyclotomic`), as is any finite multiset product of
   cyclotomic polynomials with indices `d ≠ 1`
   (`PaperLib.Polynomial.isPosOnNonneg_prod_cyclotomic`). Applying
   `PaperLib.Polynomial.exists_polya_pos_coeffs` and
   `PaperLib.Polynomial.exists_polya_int_even_pow` yields strictly positive coefficients up to
   degree for sufficiently high powers of `1 + X` over both `ℝ[X]` and `ℤ[X]`.
4. **Sharpness**:
   `PaperLib.Polynomial.monic_one_hasNonnegCoeffs_X_mul_one` witnesses the necessity of
   `p.eval 0 ≠ 0` on `[0, ∞)`, and `PaperLib.Polynomial.not_isPosOnNonneg_cyclotomic_one` witnesses
   the sharpness of `n ≠ 1` for cyclotomic polynomials.

## Main results

* `PaperLib.Polynomial.exists_monic_hasNonnegCoeffs_mul_iff_isPosOnNonneg`: Poincaré's multiplier
  theorem on `[0, ∞)`.
* `PaperLib.Polynomial.exists_monic_hasNonnegCoeffs_mul_iff_pos_on_Ioi`: Poincaré's multiplier
  theorem on `(0, ∞)` for nonzero polynomials.
* `PaperLib.Polynomial.isPosOnNonneg_cyclotomic`,
  `PaperLib.Polynomial.isPosOnNonneg_prod_cyclotomic`: strict positivity on `[0, ∞)` for
  cyclotomic polynomials `n ≠ 1` and their finite products.
* `PaperLib.Polynomial.exists_polya_pos_coeffs_prod_cyclotomic`,
  `PaperLib.Polynomial.exists_polya_int_even_pow_prod_cyclotomic`: Pólya--Meissner
  positive-coefficient multipliers for finite products of cyclotomic polynomials (`d ≠ 1`) over
  `ℝ[X]` and `ℤ[X]`.
* `PaperLib.Polynomial.monic_one_hasNonnegCoeffs_X_mul_one`,
  `PaperLib.Polynomial.not_isPosOnNonneg_cyclotomic_one`: sharpness results.

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis*, Springer-Verlag, New York, 1972,
  doi:10.1007/978-1-4757-1640-5.
* V. De Angelis, *Positivity conditions for polynomials*, Ergodic Theory Dynam. Systems (1994),
  doi:10.1017/s0143385700007719.
* A. Prestel and C. N. Delzell, *Positive Polynomials*, Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2001, doi:10.1007/978-3-662-04648-7.

## Tags

polynomial, Poincare multiplier, cyclotomic polynomial, positivity, nonnegative coefficients
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section PoincareMultiplier

private theorem pos_on_Ioi_of_monic_mul_hasNonnegCoeffs {p g : ℝ[X]} (hp0 : p ≠ 0)
    (hg : g.Monic) (hpg : (p * g).HasNonnegCoeffs) :
    ∀ x : ℝ, 0 < x → 0 < p.eval x := by
  have hpg0 : p * g ≠ 0 := mul_ne_zero hp0 hg.ne_zero
  have hpg_pos : ∀ x : ℝ, 0 < x → 0 < (p * g).eval x :=
    fun _ hx ↦ HasNonnegCoeffs.eval_pos hpg hpg0 hx
  have hne : ∀ x : ℝ, 0 < x → p.eval x ≠ 0 := by
    intro x hx hpx
    have hlt := hpg_pos x hx
    rw [eval_mul, hpx, zero_mul] at hlt
    exact lt_irrefl 0 hlt
  have hlc_pos : 0 < p.leadingCoeff := by
    have hlc_nonneg : 0 ≤ (p * g).leadingCoeff := hpg.coeff_nonneg (p * g).natDegree
    have hlc_ne : (p * g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpg0
    have hpg_lc_pos : 0 < (p * g).leadingCoeff := lt_of_le_of_ne hlc_nonneg hlc_ne.symm
    rwa [leadingCoeff_mul, hg.leadingCoeff, mul_one] at hpg_lc_pos
  intro x hx
  by_contra hle
  push Not at hle
  have hlt : p.eval x < 0 := lt_of_le_of_ne hle (hne x hx)
  by_cases hdeg : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero hdeg] at hlt hlc_pos
    rw [eval_C] at hlt
    rw [leadingCoeff_C] at hlc_pos
    exact lt_asymm hlc_pos hlt
  · replace hdeg : 0 < p.degree := not_le.mp hdeg
    have htend : Filter.Tendsto (fun y : ℝ ↦ p.eval y) Filter.atTop Filter.atTop :=
      p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc_pos.le
    obtain ⟨y, hxy, hy_pos⟩ :=
      ((Filter.eventually_ge_atTop x).and (htend.eventually_gt_atTop 0)).exists
    have h0_mem : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) := ⟨hlt.le, hy_pos.le⟩
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hxy p.continuous.continuousOn h0_mem
    exact hne r (lt_of_lt_of_le hx hr_mem.1) hr0

private theorem eval_zero_nonneg_of_pos_on_Ioi {p : ℝ[X]}
    (hpos : ∀ x : ℝ, 0 < x → 0 < p.eval x) : 0 ≤ p.eval 0 := by
  have htend_arg :
      Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ p.eval ((1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (nhds (p.eval 0)) :=
    p.continuous.continuousAt.tendsto.comp htend_arg
  exact ge_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ (hpos _ (by positivity)).le)

/-- **Poincaré's Multiplier Theorem on `[0, ∞)`**: a real polynomial `p : ℝ[X]` is strictly
positive on `[0, ∞)` if and only if `p.eval 0 ≠ 0` and there exists a monic multiplier `g : ℝ[X]`
such that `p * g` has nonnegative coefficients. -/
theorem exists_monic_hasNonnegCoeffs_mul_iff_isPosOnNonneg (p : ℝ[X]) :
    IsPosOnNonneg p ↔
      p.eval 0 ≠ 0 ∧ ∃ g : ℝ[X], g.Monic ∧ (p * g).HasNonnegCoeffs := by
  constructor
  · intro hp
    refine ⟨(hp 0 le_rfl).ne', ?_⟩
    obtain ⟨M₀, hM₀⟩ := exists_polya_pos_coeffs hp
    refine ⟨(X + 1 : ℝ[X]) ^ M₀, ?_, ?_⟩
    · rw [← C_1]
      exact (monic_X_add_C (1 : ℝ)).pow M₀
    · rw [mul_comm p ((X + 1 : ℝ[X]) ^ M₀), add_comm X 1]
      exact (hM₀ M₀ le_rfl).1
  · rintro ⟨hp0_eval, g, hg_mon, hpg⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp0_eval
    have hIoi : ∀ x : ℝ, 0 < x → 0 < p.eval x :=
      pos_on_Ioi_of_monic_mul_hasNonnegCoeffs hp0 hg_mon hpg
    have h0_pos : 0 < p.eval 0 :=
      lt_of_le_of_ne (eval_zero_nonneg_of_pos_on_Ioi hIoi) hp0_eval.symm
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact h0_pos
    · exact hIoi x hx_pos

/-- **Poincaré's Multiplier Theorem on `(0, ∞)`**: a nonzero real polynomial `p : ℝ[X]` is
strictly positive on `(0, ∞)` if and only if there exists a monic multiplier `g : ℝ[X]` such that
`p * g` has nonnegative coefficients. -/
theorem exists_monic_hasNonnegCoeffs_mul_iff_pos_on_Ioi {p : ℝ[X]} (hp0 : p ≠ 0) :
    (∀ x : ℝ, 0 < x → 0 < p.eval x) ↔
      ∃ g : ℝ[X], g.Monic ∧ (p * g).HasNonnegCoeffs := by
  constructor
  · intro hIoi
    obtain ⟨q, hpq, hnotdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 0
    simp only [map_zero, sub_zero] at hpq hnotdvd
    have hq_eval0_ne : q.eval 0 ≠ 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact mt X_dvd_iff.mpr hnotdvd
    have hq_Ioi : ∀ x : ℝ, 0 < x → 0 < q.eval x := by
      intro x hx
      have hpx := hIoi x hx
      rw [hpq, eval_mul, eval_pow, eval_X] at hpx
      exact pos_of_mul_pos_right hpx (pow_pos hx _).le
    have hq0_pos : 0 < q.eval 0 :=
      lt_of_le_of_ne (eval_zero_nonneg_of_pos_on_Ioi hq_Ioi) hq_eval0_ne.symm
    have hq_pos : IsPosOnNonneg q := fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · exact hq0_pos
      · exact hq_Ioi x hx_pos
    obtain ⟨M₀, hM₀⟩ := exists_polya_pos_coeffs hq_pos
    refine ⟨(X + 1 : ℝ[X]) ^ M₀, ?_, ?_⟩
    · rw [← C_1]
      exact (monic_X_add_C (1 : ℝ)).pow M₀
    · have hprod : p * (X + 1 : ℝ[X]) ^ M₀ = X ^ p.rootMultiplicity 0 * ((1 + X) ^ M₀ * q) := by
        conv_lhs => rw [hpq, add_comm X 1]
        ring
      rw [hprod]
      exact (hasNonnegCoeffs_X_pow _).mul (hM₀ M₀ le_rfl).1
  · rintro ⟨g, hg_mon, hpg⟩
    exact pos_on_Ioi_of_monic_mul_hasNonnegCoeffs hp0 hg_mon hpg

end PoincareMultiplier

section CyclotomicPositivity

/-- For every `n ≠ 1`, the cyclotomic polynomial `Polynomial.cyclotomic n ℝ` is strictly positive on
`[0, ∞)`. -/
theorem isPosOnNonneg_cyclotomic {n : ℕ} (hn : n ≠ 1) : IsPosOnNonneg (cyclotomic n ℝ) := by
  rcases lt_trichotomy n 2 with hn2 | rfl | hn2
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [cyclotomic_zero]
    exact isPosOnNonneg_one
  · rw [cyclotomic_two, ← C_1]
    exact isPosOnNonneg_X_add_C zero_lt_one
  · intro x _
    exact cyclotomic_pos hn2 x

/-- Any finite multiset product of cyclotomic polynomials `Polynomial.cyclotomic d ℝ` with `d ≠ 1`
is strictly positive on `[0, ∞)`. -/
theorem isPosOnNonneg_prod_cyclotomic {s : Multiset ℕ} (hs : ∀ d ∈ s, d ≠ 1) :
    IsPosOnNonneg (s.map fun d ↦ cyclotomic d ℝ).prod := by
  apply isPosOnNonneg_multisetProd
  intro q hq
  rw [Multiset.mem_map] at hq
  obtain ⟨d, hd, rfl⟩ := hq
  exact isPosOnNonneg_cyclotomic (hs d hd)

/-- **Pólya--Meissner positivity for cyclotomic products (`ℝ[X]`)**: for any finite multiset `s` of
natural indices `d ≠ 1`, multiplying `(s.map fun d ↦ cyclotomic d ℝ).prod` by `(1 + X) ^ M` for
all sufficiently large `M` yields nonnegative coefficients everywhere and strictly positive
coefficients in every degree `k ≤ M + (s.map fun d ↦ cyclotomic d ℝ).prod.natDegree`. -/
theorem exists_polya_pos_coeffs_prod_cyclotomic {s : Multiset ℕ} (hs : ∀ d ∈ s, d ≠ 1) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((1 + X) ^ M * (s.map fun d ↦ cyclotomic d ℝ).prod).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (M + (s.map fun d ↦ cyclotomic d ℝ).prod.natDegree)
          ((1 + X) ^ M * (s.map fun d ↦ cyclotomic d ℝ).prod) :=
  exists_polya_pos_coeffs (isPosOnNonneg_prod_cyclotomic hs)

/-- **Pólya--Meissner positivity for cyclotomic products (`ℤ[X]`, even exponent)**: for any finite
multiset `s` of natural indices `d ≠ 1`, multiplying `(s.map fun d ↦ cyclotomic d ℤ).prod` by
`(1 + X) ^ (2 * N)` for all sufficiently large `N` yields nonnegative integer coefficients
everywhere and strictly positive integer coefficients in every degree
`k ≤ 2 * N + (s.map fun d ↦ cyclotomic d ℤ).prod.natDegree`. -/
theorem exists_polya_int_even_pow_prod_cyclotomic {s : Multiset ℕ} (hs : ∀ d ∈ s, d ≠ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((1 + X) ^ (2 * N) * (s.map fun d ↦ cyclotomic d ℤ).prod).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (2 * N + (s.map fun d ↦ cyclotomic d ℤ).prod.natDegree)
          ((1 + X) ^ (2 * N) * (s.map fun d ↦ cyclotomic d ℤ).prod) := by
  apply exists_polya_int_even_pow
  have hmap :
      ((s.map fun d ↦ cyclotomic d ℤ).prod).map (Int.castRingHom ℝ) =
        (s.map fun d ↦ cyclotomic d ℝ).prod := by
    rw [_root_.Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun d _ ↦ by simp
  rw [hmap]
  exact isPosOnNonneg_prod_cyclotomic hs

end CyclotomicPositivity

section Witnesses

/-- Sharpness witness for `p.eval 0 ≠ 0` in Poincaré's multiplier theorem on `[0, ∞)`: `1 : ℝ[X]`
is monic and `X * 1` has nonnegative coefficients, even though `X` vanishes at `0` and fails
`PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem monic_one_hasNonnegCoeffs_X_mul_one :
    (1 : ℝ[X]).Monic ∧ ((X : ℝ[X]) * 1).HasNonnegCoeffs :=
  ⟨monic_one, by simpa using hasNonnegCoeffs_X (R := ℝ)⟩

/-- Sharpness witness for `n ≠ 1` in `PaperLib.Polynomial.isPosOnNonneg_cyclotomic`:
`cyclotomic 1 ℝ` is not strictly positive on `[0, ∞)`. -/
theorem not_isPosOnNonneg_cyclotomic_one : ¬ IsPosOnNonneg (cyclotomic 1 ℝ) := by
  rw [cyclotomic_one, isPosOnNonneg_iff]
  push Not
  exact ⟨0, le_rfl, by norm_num⟩

private theorem polya_cyclotomic_six_witness :
    ((X + 1) ^ 3 * cyclotomic 6 ℝ).HasNonnegCoeffs ∧
      HasPosCoeffsUpTo 5 ((X + 1) ^ 3 * cyclotomic 6 ℝ) := by
  rw [cyclotomic_six, add_comm X 1]
  exact ⟨polya_witness_X_sq_sub_X_add_one.2.1, polya_witness_X_sq_sub_X_add_one.2.2⟩

end Witnesses

end PaperLib.Polynomial
