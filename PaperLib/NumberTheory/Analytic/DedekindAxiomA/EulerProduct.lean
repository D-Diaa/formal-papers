module

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.LSeries.ThreeFourOne

/-!
# Ideal Zeta Function, Continuation, Euler Product, and 3-4-1 Nonvanishing under Axiom A

Under standard Lean axioms, this module develops the analytic theory of the ideal zeta function
$\zeta_D(w)$ of a Dedekind domain `D` with finite quotients (`Ring.HasFiniteQuotients D`)
satisfying Knopfmacher's Axiom A with exponent `ρ > 0`: convergence on `Re w > ρ`, meromorphic
continuation across `Re w = ρ` via Abel summation (`PaperLib.IsDedekindDomain.shiftedIdealCount`),
the unrestricted Euler product and `3-4-1` nonvanishing on `Re w ≥ ρ` away from `w = ρ`, and the
logarithmic derivative / Wiener--Ikehara boundary data.

## Main declarations

- `PaperLib.IsDedekindDomain.idealZeta`, `PaperLib.IsDedekindDomain.idealZeta_def`: the ideal zeta
  function `LSeries (fun n ↦ (idealNormCount D n : ℂ))`.
- `PaperLib.IsDedekindDomain.IsAxiomA.LSeriesSummable_idealNormCount`,
  `PaperLib.IsDedekindDomain.IsAxiomA.abscissaOfAbsConv_idealNormCount_le`,
  `PaperLib.IsDedekindDomain.IsAxiomA.summable_idealTerm_one_of_lt_re`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealZeta_eq_tsum`: convergence and ideal-indexed expansion
  on `Re w > ρ`.
- `PaperLib.IsDedekindDomain.shiftedIdealCount`, `PaperLib.IsDedekindDomain.shiftedIdealCount_def`,
  `PaperLib.IsDedekindDomain.shiftedIdealCount_zero`,
  `PaperLib.IsDedekindDomain.shiftedIdealCount_of_ne_zero`,
  `PaperLib.IsDedekindDomain.LSeries_shiftedIdealCount`: shifted coefficients `c_{D,ρ}(n)` and
  shifted `L`-series identity `LSeries (shiftedIdealCount D ρ) s = idealZeta D (s + ρ - 1)`.
- `PaperLib.IsDedekindDomain.IsAxiomA.exists_isBigO_sum_Icc_shiftedIdealCount_sub`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_differentiableOn_eq_idealZeta_sub`: Abel summation
  remainder bound and holomorphic continuation of `ζ_D(s + ρ - 1) - ρ · κ_D / (s - 1)` to
  `Re s > r` (`r < 1`).
- `PaperLib.IsDedekindDomain.hasProd_eulerFactor_idealZeta`,
  `PaperLib.IsDedekindDomain.exp_tsum_neg_log_one_sub_eq_idealZeta`,
  `PaperLib.IsDedekindDomain.idealZeta_ne_zero_of_lt_re`,
  `PaperLib.IsDedekindDomain.norm_idealZeta_threeFourOne_ge_one`,
  `PaperLib.IsDedekindDomain.IsAxiomA.ne_zero_of_eqOn_idealZeta`: Euler product, `3-4-1` bound,
  and nonvanishing on `Re w ≥ ρ` away from `w = ρ`.
- `PaperLib.IsDedekindDomain.convolution_idealVonMangoldtNormCoeff_idealNormCount`,
  `PaperLib.IsDedekindDomain.IsAxiomA.LSeriesSummable_idealVonMangoldtNormCoeff`,
  `PaperLib.IsDedekindDomain.IsAxiomA.LSeriesHasSum_idealVonMangoldtNormCoeff`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_continuousOn_eq_neg_deriv_idealZeta_div_sub`:
  convolution identity, logarithmic derivative series, and continuous extension of
  `-ζ_D'/ζ_D - 1/(w - ρ)` to `Re w ≥ ρ`.

## References

- J. Knopfmacher, *Abstract Analytic Number Theory*, North-Holland, 1975, Chapters 4 and 6.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter II.1.
-/

public section

namespace PaperLib.IsDedekindDomain

open _root_.IsDedekindDomain
open Asymptotics Complex Filter MeasureTheory
open scoped nonZeroDivisors Topology

/-! ### Ideal zeta function and convergence on `Re w > ρ` -/

section IdealZetaDefs

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The ideal zeta function $\zeta_D(w) = \sum_{n=1}^{\infty} a_D(n) n^{-w}$ attached to a
Dedekind domain `D` with finite quotients. -/
noncomputable def idealZeta (w : ℂ) : ℂ :=
  LSeries (fun n ↦ (idealNormCount D n : ℂ)) w

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealZeta`. -/
theorem idealZeta_def (w : ℂ) :
    idealZeta D w = LSeries (fun n ↦ (idealNormCount D n : ℂ)) w := by rfl

private theorem fiber_tsum_idealTerm_one (w : ℂ) (n : ℕ) :
    ∑' I : (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n},
        (Ideal.absNorm ((I : (Ideal D)⁰) : Ideal D) : ℂ) ^ (-w) =
      LSeries.term (fun k ↦ (idealNormCount D k : ℂ)) w n := by
  have hset : (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n} =
      (normFiber D n : Set ((Ideal D)⁰)) := by
    ext I
    simp [mem_normFiber]
  rw [hset, Finset.tsum_subtype' (normFiber D n)
    (fun I ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w))]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normFiber_zero]
  · rw [LSeries.term_of_ne_zero hn, idealNormCount_def, div_eq_mul_inv, ← Complex.cpow_neg]
    calc ∑ I ∈ normFiber D n, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)
        = ∑ _I ∈ normFiber D n, (n : ℂ) ^ (-w) :=
          Finset.sum_congr rfl fun I hI ↦ by rw [mem_normFiber.mp hI]
      _ = ((normFiber D n).card : ℂ) * (n : ℂ) ^ (-w) := by
          rw [Finset.sum_const, nsmul_eq_mul]

end IdealZetaDefs

section Convergence

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem isBigO_sum_Icc_norm_idealNormCount {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(idealNormCount D k : ℂ)‖) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ρ := by
  have hsum (n : ℕ) :
      ∑ k ∈ Finset.Icc 1 n, ‖(idealNormCount D k : ℂ)‖ = (idealCount D n : ℝ) := by
    have hfloor : ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, idealNormCount D k = idealCount D n :=
      sum_Icc_idealNormCount_eq_idealCount D n.cast_nonneg
    rw [Nat.floor_natCast] at hfloor
    simp_rw [Complex.norm_natCast, ← Nat.cast_sum, hfloor]
  simp_rw [hsum]
  exact hA.idealCount_isBigO_rpow.comp_tendsto tendsto_natCast_atTop_atTop

/-- Under Axiom A with exponent `ρ`, the `L`-series of `idealNormCount D` converges absolutely on
`Re w > ρ`. -/
theorem IsAxiomA.LSeriesSummable_idealNormCount {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    LSeriesSummable (fun n ↦ (idealNormCount D n : ℂ)) w := by
  have hρ : 0 ≤ ρ := ((isAxiomA_iff D ρ).mp hA).1.le
  exact LSeriesSummable_of_sum_norm_bigO (isBigO_sum_Icc_norm_idealNormCount hA) hρ hw

/-- Under Axiom A with exponent `ρ`, the abscissa of absolute convergence of `idealNormCount D` is
at most `ρ`. -/
theorem IsAxiomA.abscissaOfAbsConv_idealNormCount_le {ρ : ℝ} (hA : IsAxiomA D ρ) :
    LSeries.abscissaOfAbsConv (fun n ↦ (idealNormCount D n : ℂ)) ≤ ρ :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    hA.LSeriesSummable_idealNormCount (by simpa using hy)

/-- Under Axiom A with exponent `ρ`, the ideal-indexed series `∑_{I ≠ 0} N(I)^{-w}` converges
absolutely on `Re w > ρ`. -/
theorem IsAxiomA.summable_idealTerm_one_of_lt_re {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    Summable (fun I : (Ideal D)⁰ ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)) := by
  refine summable_norm_iff.mp ?_
  rw [summable_partition (f := fun I : (Ideal D)⁰ ↦ ‖(Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)‖)
    (fun _ ↦ norm_nonneg _)
    (s := fun n ↦ (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n})
    fun I ↦ ⟨Ideal.absNorm (I : Ideal D), rfl, fun _ hn ↦ hn.symm⟩]
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hfin : Finite ((fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n}) :=
      (finite_normFiber D n).to_subtype
    exact Summable.of_finite
  · have hL := summable_norm_iff.mpr (hA.LSeriesSummable_idealNormCount hw)
    refine hL.congr fun n ↦ ?_
    have hset : (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n} =
        (normFiber D n : Set ((Ideal D)⁰)) := by
      ext I
      simp [mem_normFiber]
    rw [hset, Finset.tsum_subtype' (normFiber D n)
      (fun I ↦ ‖(Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)‖)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [normFiber_zero]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_natCast, div_eq_mul_inv,
        ← Real.rpow_neg n.cast_nonneg, idealNormCount_def]
      calc ((normFiber D n).card : ℝ) * (n : ℝ) ^ (-w.re)
          = ∑ _I ∈ normFiber D n, (n : ℝ) ^ (-w.re) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ I ∈ normFiber D n, ‖(Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)‖ := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            rw [mem_normFiber.mp hI, Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re]

/-- Under Axiom A with exponent `ρ`, `idealZeta D w` equals the ideal-indexed sum
`∑' I : (Ideal D)⁰, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)` on `Re w > ρ`. -/
theorem IsAxiomA.idealZeta_eq_tsum {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ} (hw : ρ < w.re) :
    idealZeta D w = ∑' I : (Ideal D)⁰, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w) := by
  have hsum := hA.summable_idealTerm_one_of_lt_re hw
  have hfib := hsum.hasSum.tsum_fiberwise fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)
  have hL : LSeriesHasSum (fun n ↦ (idealNormCount D n : ℂ)) w
      (∑' I : (Ideal D)⁰, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)) := by
    refine hfib.congr_fun fun n ↦ (fiber_tsum_idealTerm_one D w n).symm
  rw [idealZeta_def]
  exact hL.LSeries_eq

end Convergence

/-! ### Meromorphic continuation across `Re w = ρ` -/

section Continuation

section ShiftedDefs

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Coefficients shifted by `n ^ (1 - ρ)` so that `LSeries (shiftedIdealCount D ρ) s` equals
`idealZeta D (s + ρ - 1)` and has its simple pole at `s = 1`. -/
noncomputable def shiftedIdealCount (ρ : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (idealNormCount D n : ℂ) * (n : ℂ) ^ ((1 - ρ : ℝ) : ℂ)

/-- Definitional equality for `PaperLib.IsDedekindDomain.shiftedIdealCount`. -/
theorem shiftedIdealCount_def (ρ : ℝ) (n : ℕ) :
    shiftedIdealCount D ρ n =
      if n = 0 then 0 else (idealNormCount D n : ℂ) * (n : ℂ) ^ ((1 - ρ : ℝ) : ℂ) := by rfl

/-- The zeroth shifted ideal-norm coefficient is `0`. -/
@[simp]
theorem shiftedIdealCount_zero (ρ : ℝ) : shiftedIdealCount D ρ 0 = 0 := by
  rw [shiftedIdealCount_def, ite_eq_left rfl]

/-- Evaluation of `PaperLib.IsDedekindDomain.shiftedIdealCount` at positive integers. -/
@[simp]
theorem shiftedIdealCount_of_ne_zero (ρ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    shiftedIdealCount D ρ n =
      (idealNormCount D n : ℂ) * (n : ℂ) ^ ((1 - ρ : ℝ) : ℂ) := by
  rw [shiftedIdealCount_def, ite_eq_right hn]

private theorem term_shiftedIdealCount (ρ : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (shiftedIdealCount D ρ) s n =
      LSeries.term (fun k ↦ (idealNormCount D k : ℂ)) (s + ((ρ - 1 : ℝ) : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      shiftedIdealCount_of_ne_zero D ρ hn, mul_div_assoc, ← Complex.cpow_sub _ _ hn0]
    have hexp : ((1 - ρ : ℝ) : ℂ) - s = -(s + ((ρ - 1 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_neg, div_eq_mul_inv]

/-- The `L`-series of `shiftedIdealCount D ρ` agrees everywhere with the shifted ideal zeta
function `idealZeta D (s + (ρ - 1))`. -/
theorem LSeries_shiftedIdealCount (ρ : ℝ) (s : ℂ) :
    LSeries (shiftedIdealCount D ρ) s = idealZeta D (s + ((ρ - 1 : ℝ) : ℂ)) := by
  rw [idealZeta_def]
  exact tsum_congr (term_shiftedIdealCount D ρ s)

private theorem sum_Icc_shiftedIdealCount_eq_real (ρ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k =
      ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 - ρ) * (idealNormCount D k : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    omega
  rw [shiftedIdealCount_of_ne_zero D ρ hk0, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_cpow k.cast_nonneg, Complex.ofReal_natCast, mul_comm]

end ShiftedDefs

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem LSeriesSummable_shiftedIdealCount {ρ : ℝ} (hA : IsAxiomA D ρ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable (shiftedIdealCount D ρ) s := by
  have hw : ρ < (s + ((ρ - 1 : ℝ) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  exact (hA.LSeriesSummable_idealNormCount hw).congr fun n ↦
    (term_shiftedIdealCount D ρ s n).symm

private theorem integral_rpow_neg_mul_sum_Icc_eq {ρ κ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (c : ℕ → ℝ) (hc : ∀ t : ℝ, 0 ≤ t → ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = (idealCount D t : ℝ)) :
    ∫ t in (1 : ℝ)..n, t ^ ((1 - ρ) - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k =
      κ * ((n : ℝ) - 1) +
        ∫ t in (1 : ℝ)..n, t ^ (-ρ) * ((idealCount D t : ℝ) - κ * t ^ ρ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-ρ)) (Set.uIcc 1 n) := by
    intro t ht
    rw [Set.uIcc_of_le hn1] at ht
    exact (Real.continuousAt_rpow_const t (-ρ) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hS_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k)
      volume 1 n := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hn1]
    exact integrableOn_mul_sum_Icc c zero_le_one
      (hrpow_cont.mono (by rw [Set.uIcc_of_le hn1])).integrableOn_Icc
  have hκ_int : IntervalIntegrable (fun _ : ℝ ↦ κ) volume 1 n :=
    continuous_const.intervalIntegrable 1 n
  have hdiff_eq : Set.EqOn
      (fun t : ℝ ↦ t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k - κ)
      (fun t : ℝ ↦ t ^ (-ρ) * ((idealCount D t : ℝ) - κ * t ^ ρ))
      (Set.uIcc 1 n) := by
    intro t ht
    rw [Set.uIcc_of_le hn1] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only
    rw [hc t ht0.le, mul_sub, ← mul_assoc, mul_comm (t ^ (-ρ)) κ, mul_assoc,
      ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
  have heq_lhs : ∫ t in (1 : ℝ)..n, t ^ ((1 - ρ) - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k =
      ∫ t in (1 : ℝ)..n, t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show (1 - ρ) - 1 = -ρ by ring]
  rw [heq_lhs, ← intervalIntegral.integral_congr hdiff_eq,
    intervalIntegral.integral_sub hS_int hκ_int, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Abel summation remainder bound for shifted ideal counts.** Under Axiom A with exponent `ρ`,
there exists `r < 1` such that `∑_{k=1}^n idealNormCount D k * k ^ (1 - ρ) - ρ * κ_D * n =
O(n ^ r)` as `n → ∞`. -/
theorem IsAxiomA.exists_isBigO_sum_Icc_shiftedIdealCount_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ r < (1 : ℝ),
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k -
        (ρ * axiomAConstant D ρ : ℂ) * n) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
  obtain ⟨η, hη, C, hC0, hC⟩ := hA.exists_abs_sub_le
  set κ : ℝ := axiomAConstant D ρ
  set m : ℝ := max 0 (1 + η - ρ)
  have hm_nonneg : 0 ≤ m := le_max_left 0 _
  have hm_lt : m < 1 := max_lt zero_lt_one (by linarith [hη.2])
  set r : ℝ := (1 + m) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hmr : m < r := by dsimp [r]; linarith
  have hηρ_le : 1 + η - ρ ≤ r := (le_max_right 0 _).trans hmr.le
  have hηρ_sub : η - ρ ≤ r - 1 := by linarith
  refine ⟨r, hr_lt, IsBigO.of_bound (|1 - ρ| * κ + C + |1 - ρ| * (C / r)) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let c : ℕ → ℝ := fun k ↦ (idealNormCount D k : ℝ)
  have hc_sum (t : ℝ) (ht : 0 ≤ t) :
      ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = (idealCount D t : ℝ) := by
    rw [← Nat.cast_sum, sum_Icc_idealNormCount_eq_idealCount D ht]
  have hc_sum_nat : ∑ k ∈ Finset.Icc 1 n, c k = (idealCount D n : ℝ) := by
    simpa [Nat.floor_natCast] using hc_sum n hn0.le
  have habel := TauCeti.sum_Icc_rpow_mul_eq c (1 - ρ) (n : ℝ)
  rw [Nat.floor_natCast, hc_sum_nat,
    integral_rpow_neg_mul_sum_Icc_eq hn c hc_sum (κ := κ)] at habel
  let E : ℝ → ℝ := fun t ↦ (idealCount D t : ℝ) - κ * t ^ ρ
  have hE_n : (idealCount D n : ℝ) = κ * (n : ℝ) ^ ρ + E n := by simp [E]
  have hpow : (n : ℝ) ^ (1 - ρ) * (n : ℝ) ^ ρ = n := by
    rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]
  have hreal_diff :
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 - ρ) * c k - ρ * κ * n =
        (1 - ρ) * κ + (n : ℝ) ^ (1 - ρ) * E n -
          (1 - ρ) * ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t := by
    rw [habel, hE_n]
    change (n : ℝ) ^ (1 - ρ) * (κ * (n : ℝ) ^ ρ + E n) -
        (1 - ρ) * (κ * ((n : ℝ) - 1) + ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t) - ρ * κ * n = _
    rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (1 - ρ)) κ, mul_assoc, hpow]
    ring
  have hint_bound : |∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t| ≤ (C / r) * (n : ℝ) ^ r := by
    have hI : ∫ t in (1 : ℝ)..n, |t ^ (-ρ) * E t| ≤ ∫ t in (1 : ℝ)..n, C * t ^ (r - 1) := by
      have hmaj_cont : ContinuousOn (fun t : ℝ ↦ C * t ^ (r - 1)) (Set.Icc 1 n) :=
        continuousOn_const.mul fun t ht ↦
          (Real.continuousAt_rpow_const t (r - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
      refine intervalIntegral.integral_mono_on hn1 ?_ (hmaj_cont.intervalIntegrable_of_Icc hn1)
        fun t ht ↦ ?_
      · have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-ρ)) (Set.Icc 1 n) := fun t ht ↦
          (Real.continuousAt_rpow_const t (-ρ) (Or.inl (by linarith [ht.1]))).continuousWithinAt
        have hS_int : IntegrableOn (fun t : ℝ ↦ t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k)
            (Set.Icc 1 n) := integrableOn_mul_sum_Icc c zero_le_one hrpow_cont.integrableOn_Icc
        have hmul_int : IntegrableOn (fun t : ℝ ↦ t ^ (-ρ) * E t) (Set.Icc 1 n) := by
          refine IntegrableOn.congr_fun
            (hS_int.sub ((continuousOn_const (c := κ)).integrableOn_Icc)) (fun t ht ↦ ?_)
            measurableSet_Icc
          have ht0 : 0 < t := by linarith [ht.1]
          dsimp only [Pi.sub_apply]
          rw [hc_sum t ht0.le]
          simp only [E]
          rw [mul_sub, ← mul_assoc, mul_comm (t ^ (-ρ)) κ, mul_assoc, ← Real.rpow_add ht0,
            neg_add_cancel, Real.rpow_zero, mul_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hn1).mpr hmul_int.abs
      · have ht0 : 0 < t := by linarith [ht.1]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        calc t ^ (-ρ) * |E t|
            ≤ t ^ (-ρ) * (C * t ^ η) :=
              mul_le_mul_of_nonneg_left (hC t ht.1) (Real.rpow_nonneg ht0.le _)
          _ = C * t ^ (η - ρ) := by
              rw [← mul_assoc, mul_comm (t ^ (-ρ)) C, mul_assoc, ← Real.rpow_add ht0,
                neg_add_eq_sub]
          _ ≤ C * t ^ (r - 1) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.1 hηρ_sub) hC0
    have hI_val : ∫ t in (1 : ℝ)..n, C * t ^ (r - 1) = C * (((n : ℝ) ^ r - 1) / r) := by
      have h0 : (0 : ℝ) ∉ Set.uIcc 1 (n : ℝ) := by
        rw [Set.uIcc_of_le hn1]; exact fun h ↦ by linarith [h.1]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩),
        Real.one_rpow, sub_add_cancel]
    have hI_le : C * (((n : ℝ) ^ r - 1) / r) ≤ (C / r) * (n : ℝ) ^ r := by
      calc C * (((n : ℝ) ^ r - 1) / r)
          ≤ C * ((n : ℝ) ^ r / r) := by gcongr; linarith
        _ = (C / r) * (n : ℝ) ^ r := by ring
    exact (intervalIntegral.abs_integral_le_integral_abs hn1).trans (hI.trans (hI_val ▸ hI_le))
  have h1 : |(1 - ρ) * κ| ≤ (|1 - ρ| * κ) * (n : ℝ) ^ r := by
    rw [abs_mul, abs_of_nonneg hA.axiomAConstant_pos.le]
    exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hA.axiomAConstant_pos.le)
      (Real.one_le_rpow hn1 hr_pos.le)
  have h2 : |(n : ℝ) ^ (1 - ρ) * E n| ≤ C * (n : ℝ) ^ r := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
    calc (n : ℝ) ^ (1 - ρ) * |E n|
        ≤ (n : ℝ) ^ (1 - ρ) * (C * (n : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_left (hC n hn1) (Real.rpow_nonneg hn0.le _)
      _ = C * (n : ℝ) ^ (1 + η - ρ) := by
          rw [← mul_assoc, mul_comm ((n : ℝ) ^ (1 - ρ)) C, mul_assoc, ← Real.rpow_add hn0,
            show (1 - ρ) + η = 1 + η - ρ by ring]
      _ ≤ C * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hηρ_le) hC0
  have h3 : |(1 - ρ) * ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t| ≤ (|1 - ρ| * (C / r)) * (n : ℝ) ^ r := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hint_bound (abs_nonneg _)
  have hcast : ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k - (ρ * κ : ℂ) * n =
      ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 - ρ) * c k - ρ * κ * n : ℝ) : ℂ) := by
    rw [sum_Icc_shiftedIdealCount_eq_real, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, hreal_diff,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le r)]
  have htri1 := abs_sub ((1 - ρ) * κ + (n : ℝ) ^ (1 - ρ) * E n)
    ((1 - ρ) * ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t)
  have htri2 := abs_add_le ((1 - ρ) * κ) ((n : ℝ) ^ (1 - ρ) * E n)
  linarith [htri1, htri2, h1, h2, h3]

/-- **Meromorphic continuation across `Re w = ρ`.** Under Axiom A with exponent `ρ`, there exists
`r < 1` and a function holomorphic on `Re s > r` agreeing with
`idealZeta D (s + ρ - 1) - (ρ * axiomAConstant D ρ) / (s - 1)` on `Re s > 1`. -/
theorem IsAxiomA.exists_differentiableOn_eq_idealZeta_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ r < (1 : ℝ), ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | r < s.re} ∧
        ∀ s : ℂ, 1 < s.re →
          G s = idealZeta D (s + ((ρ - 1 : ℝ) : ℂ)) -
            ((ρ * axiomAConstant D ρ : ℝ) : ℂ) / (s - 1) := by
  obtain ⟨r, hr, hO⟩ := hA.exists_isBigO_sum_Icc_shiftedIdealCount_sub
  have hO' : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k -
      ((ρ * axiomAConstant D ρ : ℝ) : ℂ) * n) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
    simpa only [Complex.ofReal_mul] using hO
  obtain ⟨G, hG, hGL⟩ := TauCeti.LSeries.exists_differentiableOn_eq_LSeries_sub_div_of_isBigO
    (shiftedIdealCount D ρ) ((ρ * axiomAConstant D ρ : ℝ) : ℂ) hO'
    fun s hs ↦ LSeriesSummable_shiftedIdealCount hA hs
  refine ⟨r, hr, G, hG, fun s hs ↦ ?_⟩
  rw [hGL s hs, LSeries_shiftedIdealCount]

end Continuation

/-! ### Euler product, nonvanishing on `Re w > ρ`, and 3-4-1 nonvanishing on `Re w = ρ` -/

section PrimePowerNorm

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

private theorem absNorm_primeIdealPow_cpow_neg (P : HeightOneSpectrum D) (w : ℂ) (e : ℕ) :
    (Ideal.absNorm (P.primeIdealPow e : Ideal D) : ℂ) ^ (-w) =
      ((Ideal.absNorm P.asIdeal : ℂ) ^ (-w)) ^ e := by
  rw [HeightOneSpectrum.coe_primeIdealPow, map_pow, Nat.cast_pow, Complex.cpow_neg,
    Complex.cpow_neg, inv_pow, inv_inj, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end PrimePowerNorm

section EulerProductAndThreeFourOne

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem norm_absNorm_cpow_neg_lt_one (P : HeightOneSpectrum D) {w : ℂ} (hw : 0 < w.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-w)‖ < 1 := by
  have hP2 : 2 ≤ P.asIdeal.absNorm := two_le_absNorm_asIdeal P
  have hP0 : 0 < P.asIdeal.absNorm := by omega
  have hP1 : (1 : ℝ) < P.asIdeal.absNorm := by exact_mod_cast (by omega : 1 < P.asIdeal.absNorm)
  rw [Complex.norm_natCast_cpow_of_pos hP0, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hP1 (neg_lt_zero.mpr hw)

private theorem one_sub_absNorm_cpow_neg_ne_zero (P : HeightOneSpectrum D) {w : ℂ}
    (hw : 0 < w.re) :
    1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w) ≠ 0 := fun h ↦ by
  have hlt := norm_absNorm_cpow_neg_lt_one P hw
  rw [sub_eq_zero] at h
  rw [← h] at hlt
  simp at hlt

private theorem hasSum_primeIdealPow_eulerFactor (P : HeightOneSpectrum D) {w : ℂ}
    (hw : 0 < w.re) :
    HasSum (fun e : ℕ ↦ (Ideal.absNorm (P.primeIdealPow e : Ideal D) : ℂ) ^ (-w))
      (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))⁻¹ := by
  simpa only [← absNorm_primeIdealPow_cpow_neg P w] using
    hasSum_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one P hw)

private theorem finset_prod_eulerFactor_eq_tsum_indicator {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) (S : Finset (HeightOneSpectrum D)) :
    ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))⁻¹ =
      ∑' I : (Ideal D)⁰,
        Set.indicator {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D) (S : Set _)ᶜ}
          (fun I : (Ideal D)⁰ ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)) I := by
  classical
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  have hw0 : 0 < w.re := hρ.trans hw
  have hsum : Summable fun I : (Ideal D)⁰ ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w) :=
    hA.summable_idealTerm_one_of_lt_re hw
  induction S using Finset.induction_on with
  | empty =>
      have hset : {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D)
          ((∅ : Finset (HeightOneSpectrum D)) : Set _)ᶜ} = {1} := by
        ext I
        rw [Finset.coe_empty, Set.compl_empty, Set.mem_ofPred_eq, Ideal.isPrimeTo_univ_iff,
          Set.mem_singleton_iff, ← Ideal.one_eq_top]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [Finset.prod_empty, hset]
      simp [Set.indicator_singleton]
  | insert P S hPS ih =>
      let term : (Ideal D)⁰ → ℂ := fun I ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)
      let g : (Ideal D)⁰ → ℂ :=
        Set.indicator {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D) (S : Set _)ᶜ} term
      let pows : ℕ → ℂ := fun e ↦ term (P.primeIdealPow e)
      have hg_sum : Summable g := hsum.indicator _
      have hg_has : HasSum g (∏ Q ∈ S, (1 - (Ideal.absNorm Q.asIdeal : ℂ) ^ (-w))⁻¹) := by
        rw [ih]
        exact hg_sum.hasSum
      have hpows_has : HasSum pows (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))⁻¹ :=
        hasSum_primeIdealPow_eulerFactor P hw0
      have hprod_norm : Summable fun x : (Ideal D)⁰ × ℕ ↦ g x.1 * pows x.2 :=
        summable_mul_of_summable_norm hg_sum.norm hpows_has.summable.norm
      have hfib := (hg_has.mul hpows_has hprod_norm).tsum_fiberwise
        fun x : (Ideal D)⁰ × ℕ ↦ x.1 * P.primeIdealPow x.2
      rw [Finset.coe_insert, Finset.prod_insert hPS, mul_comm, ← hfib.tsum_eq]
      refine tsum_congr fun I ↦ ?_
      have hPSc : P ∈ (S : Set (HeightOneSpectrum D))ᶜ := Set.mem_compl hPS
      by_cases hI : Ideal.IsPrimeTo (I : Ideal D) (insert P (S : Set (HeightOneSpectrum D)))ᶜ
      · have hImem : I ∈ {I : (Ideal D)⁰ |
            Ideal.IsPrimeTo (I : Ideal D) (insert P (S : Set (HeightOneSpectrum D)))ᶜ} := hI
        rw [Set.indicator_of_mem hImem]
        obtain ⟨n, J, hJ, hIJ⟩ := hI.exists_eq_pow_mul (𝔭 := P)
        let B : (Ideal D)⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ.ne_bot⟩
        have hBP : B * P.primeIdealPow n = I :=
          Subtype.ext (by rw [Submonoid.coe_mul, P.coe_primeIdealPow, mul_comm, ← hIJ])
        have huniq : ∀ x : (fun x : (Ideal D)⁰ × ℕ ↦ x.1 * P.primeIdealPow x.2) ⁻¹' {I},
            x ≠ ⟨(B, n), hBP⟩ → g x.1.1 * pows x.1.2 = 0 := by
          rintro ⟨⟨B', m⟩, hBm⟩ hne
          by_contra hx0
          have hB' : Ideal.IsPrimeTo (B' : Ideal D) (S : Set _)ᶜ := by
            by_contra hnot
            apply hx0
            have hB'nmem : B' ∉ {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D) (S : Set _)ᶜ} :=
              hnot
            simp [g, Set.indicator_of_notMem hB'nmem]
          have hBm' : B' * P.primeIdealPow m = I := hBm
          have heq : P.asIdeal ^ m * (B' : Ideal D) = P.asIdeal ^ n * (B : Ideal D) := by
            have h1 := congrArg Subtype.val hBm'
            have h2 := congrArg Subtype.val hBP
            rw [Submonoid.coe_mul, P.coe_primeIdealPow, mul_comm] at h1 h2
            exact h1.trans h2.symm
          obtain ⟨hm, hBB⟩ := Ideal.eq_and_eq_of_pow_mul_eq_pow_mul P.ne_bot
            (hB'.not_dvd hPSc) (hJ.not_dvd hPSc) heq
          apply hne
          apply Subtype.ext
          exact Prod.ext (Subtype.ext hBB) hm
        rw [tsum_eq_single ⟨(B, n), hBP⟩ huniq]
        dsimp only
        have hJmem : B ∈ {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D) (S : Set _)ᶜ} := hJ
        dsimp only [g]
        rw [Set.indicator_of_mem hJmem]
        have hmult : ((Ideal.absNorm (B : Ideal D) *
            Ideal.absNorm (P.primeIdealPow n : Ideal D) : ℕ) : ℂ) ^ (-w) =
            (Ideal.absNorm (B : Ideal D) : ℂ) ^ (-w) *
              (Ideal.absNorm (P.primeIdealPow n : Ideal D) : ℂ) ^ (-w) := by
          rw [Nat.cast_mul]
          simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (Ideal.absNorm (B : Ideal D)))
              (Nat.cast_nonneg (Ideal.absNorm (P.primeIdealPow n : Ideal D))) (-w)
        have hnorm : Ideal.absNorm (B : Ideal D) *
            Ideal.absNorm (P.primeIdealPow n : Ideal D) = Ideal.absNorm (I : Ideal D) := by
          rw [← map_mul, ← Submonoid.coe_mul, hBP]
        calc term B * pows n
            = (Ideal.absNorm (B : Ideal D) : ℂ) ^ (-w) *
                (Ideal.absNorm (P.primeIdealPow n : Ideal D) : ℂ) ^ (-w) := rfl
          _ = ((Ideal.absNorm (B : Ideal D) *
                Ideal.absNorm (P.primeIdealPow n : Ideal D) : ℕ) : ℂ) ^ (-w) := hmult.symm
          _ = term I := by rw [hnorm]
      · have hInmem : I ∉ {I : (Ideal D)⁰ |
            Ideal.IsPrimeTo (I : Ideal D) (insert P (S : Set (HeightOneSpectrum D)))ᶜ} := hI
        rw [Set.indicator_of_notMem hInmem]
        refine (tsum_congr fun x ↦ ?_).trans tsum_zero
        rcases x with ⟨⟨B', m⟩, hBm⟩
        by_cases hB' : Ideal.IsPrimeTo (B' : Ideal D) (S : Set _)ᶜ
        · exfalso
          apply hI
          have hBm' : (B' : Ideal D) * P.asIdeal ^ m = (I : Ideal D) := by
            have h1 := congrArg Subtype.val hBm
            rwa [Submonoid.coe_mul, P.coe_primeIdealPow] at h1
          rw [← hBm']
          exact Ideal.isPrimeTo_mul_iff.mpr ⟨hB'.mono (Set.compl_subset_compl.mpr
            (Set.subset_insert P S)), (Ideal.isPrimeTo_asIdeal_iff.mpr (by simp)).pow m⟩
        · have hB'nmem : B' ∉ {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D) (S : Set _)ᶜ} :=
            hB'
          simp [g, Set.indicator_of_notMem hB'nmem]

/-- **The analytic Euler product of `idealZeta D`.** Under Axiom A with exponent `ρ`, on
`Re w > ρ` the local Euler factors `(1 - N(P)^{-w})⁻¹` multiply unconditionally to
`idealZeta D w`. -/
theorem hasProd_eulerFactor_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ} (hw : ρ < w.re) :
    HasProd (fun P : HeightOneSpectrum D ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))⁻¹)
      (idealZeta D w) := by
  have hsum := hA.summable_idealTerm_one_of_lt_re hw
  rw [HasProd, SummationFilter.unconditional_filter, hA.idealZeta_eq_tsum hw]
  simp_rw [finset_prod_eulerFactor_eq_tsum_indicator hA hw]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun I : (Ideal D)⁰ ↦ ‖(Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)‖)
    (summable_norm_iff.mpr hsum) (fun I ↦ ?_) (Eventually.of_forall fun S I ↦ ?_)
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ideal.eventually_isPrimeTo_compl (nonZeroDivisors.coe_ne_zero I)] with S hS
    have hImem : I ∈ {I : (Ideal D)⁰ | Ideal.IsPrimeTo (I : Ideal D) (S : Set _)ᶜ} := hS
    exact (Set.indicator_of_mem hImem
      (fun I : (Ideal D)⁰ ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w))).symm
  · exact norm_indicator_le_norm_self _ _

private theorem summable_neg_log_one_sub_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    Summable fun P : HeightOneSpectrum D ↦
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w)) := by
  have hsumP : Summable fun P : HeightOneSpectrum D ↦
      -((Ideal.absNorm P.asIdeal : ℂ) ^ (-w)) := by
    refine ((hA.summable_idealTerm_one_of_lt_re hw).comp_injective
      HeightOneSpectrum.primeIdealPow_one_injective).neg.congr fun P ↦ ?_
    simp [HeightOneSpectrum.coe_primeIdealPow]
  exact (Complex.summable_log_one_add_of_summable hsumP).neg.congr fun P ↦ by
    simp [sub_eq_add_neg]

/-- **Exponential Euler product of `idealZeta D`.** Under Axiom A with exponent `ρ`, on
`Re w > ρ` the exponential of `∑' P, -log (1 - N(P)^{-w})` equals `idealZeta D w`. -/
theorem exp_tsum_neg_log_one_sub_eq_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    Complex.exp (∑' P : HeightOneSpectrum D,
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))) = idealZeta D w := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  have hw0 : 0 < w.re := hρ.trans hw
  have hlog := summable_neg_log_one_sub_idealZeta hA hw
  have hprod := hlog.hasSum.cexp
  have hprod' : HasProd
      (fun P : HeightOneSpectrum D ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))⁻¹)
      (Complex.exp (∑' P : HeightOneSpectrum D,
        -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w)))) := by
    refine hprod.congr_fun fun P ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_neg, Complex.exp_log (one_sub_absNorm_cpow_neg_ne_zero P hw0)]
  exact hprod'.unique (hasProd_eulerFactor_idealZeta hA hw)

/-- Under Axiom A with exponent `ρ`, `idealZeta D w ≠ 0` on the half-plane `Re w > ρ`. -/
theorem idealZeta_ne_zero_of_lt_re {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ} (hw : ρ < w.re) :
    idealZeta D w ≠ 0 := by
  rw [← exp_tsum_neg_log_one_sub_eq_idealZeta hA hw]
  exact Complex.exp_ne_zero _

private theorem threeFourOne_local_idealZeta_nonneg (P : HeightOneSpectrum D) {σ : ℝ}
    (hσ : 0 < σ) (t : ℝ) :
    0 ≤ 3 * (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-(σ : ℂ)))).re +
      4 * (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + Complex.I * t)))).re +
      (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * t)))).re := by
  have hN2 : 2 ≤ Ideal.absNorm P.asIdeal := two_le_absNorm_asIdeal P
  have hN1 : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast (by omega : 1 < P.asIdeal.absNorm)
  have hN0 : (0 : ℝ) < Ideal.absNorm P.asIdeal := by positivity
  have hNc : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set a : ℝ := (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)
  set z : ℂ := (Ideal.absNorm P.asIdeal : ℂ) ^ (-(Complex.I * t))
  have ha0 : 0 ≤ a := Real.rpow_nonneg hN0.le _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (neg_lt_zero.mpr hσ)
  have hz : ‖z‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  have ha_eq : (Ideal.absNorm P.asIdeal : ℂ) ^ (-(σ : ℂ)) = (a : ℂ) := by
    simpa [a] using (Complex.ofReal_cpow hN0.le (-σ)).symm
  have haz1 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + Complex.I * t)) = (a : ℂ) * z := by
    rw [neg_add, Complex.cpow_add _ _ hNc, ha_eq]
  have haz2 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * t)) =
      (a : ℂ) * z ^ 2 := by
    have hpow : (Ideal.absNorm P.asIdeal : ℂ) ^ (-(2 * Complex.I * t)) = z ^ 2 := by
      rw [show -(2 * Complex.I * t) = (2 : ℕ) * -(Complex.I * t) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [neg_add, Complex.cpow_add _ _ hNc, ha_eq, hpow]
  rw [ha_eq, haz1, haz2]
  exact TauCeti.LSeries.threeFourOne_re_neg_log_one_sub_nonneg ha0 ha1 hz

/-- **The `3-4-1` bound for `idealZeta D`.** Under Axiom A with exponent `ρ`, for every real
`σ > ρ` and `t : ℝ`, `1 ≤ ‖ζ_D(σ) ^ 3 * ζ_D(σ + it) ^ 4 * ζ_D(σ + 2it)‖`. -/
theorem norm_idealZeta_threeFourOne_ge_one {ρ : ℝ} (hA : IsAxiomA D ρ) {σ : ℝ} (hσ : ρ < σ)
    (t : ℝ) :
    1 ≤ ‖idealZeta D (σ : ℂ) ^ 3 * idealZeta D ((σ : ℂ) + Complex.I * t) ^ 4 *
      idealZeta D ((σ : ℂ) + 2 * Complex.I * t)‖ := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  have hσ0 : 0 < σ := hρ.trans hσ
  have hw₀ : ρ < (σ : ℂ).re := by simpa using hσ
  have hw₁ : ρ < ((σ : ℂ) + Complex.I * t).re := by simpa using hσ
  have hw₂ : ρ < ((σ : ℂ) + 2 * Complex.I * t).re := by simpa using hσ
  have hs₀ := summable_neg_log_one_sub_idealZeta hA hw₀
  have hs₁ := summable_neg_log_one_sub_idealZeta hA hw₁
  have hs₂ := summable_neg_log_one_sub_idealZeta hA hw₂
  rw [← exp_tsum_neg_log_one_sub_eq_idealZeta hA hw₀,
    ← exp_tsum_neg_log_one_sub_eq_idealZeta hA hw₁,
    ← exp_tsum_neg_log_one_sub_eq_idealZeta hA hw₂,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp, Real.one_le_exp_iff]
  have hsum := Complex.hasSum_re
    (((hs₀.hasSum.mul_left 3).add (hs₁.hasSum.mul_left 4)).add hs₂.hasSum)
  push_cast
  refine hsum.nonneg fun P ↦ ?_
  simpa [Complex.mul_re] using threeFourOne_local_idealZeta_nonneg P hσ0 t

/-- **Boundary nonvanishing on `Re w = ρ`.** Under Axiom A with exponent `ρ`, any continuation `f`
of `idealZeta D` from `Re z > ρ` that is complex differentiable at `w` with `w.re = ρ` and
`w ≠ ρ` satisfies `f w ≠ 0`. -/
theorem IsAxiomA.ne_zero_of_eqOn_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {f : ℂ → ℂ} {w : ℂ}
    (hw : w.re = ρ) (hwρ : w ≠ (ρ : ℂ)) (hf : DifferentiableAt ℂ f w)
    (hfζ : Set.EqOn f (idealZeta D) {z : ℂ | ρ < z.re}) : f w ≠ 0 := by
  obtain ⟨r, hr, G, hG, hGζ⟩ := hA.exists_differentiableOn_eq_idealZeta_sub
  set c : ℂ := ((ρ - 1 : ℝ) : ℂ)
  set κ₀ : ℂ := ((ρ * axiomAConstant D ρ : ℝ) : ℂ)
  set f₀ : ℂ → ℂ := fun z ↦ G z + κ₀ / (z - 1)
  set f₁ : ℂ → ℂ := fun z ↦ f (z + c)
  set t : ℝ := w.im
  have hw_eq : (1 : ℂ) + Complex.I * t + c = w := by
    apply Complex.ext
    · simp [c, hw]
    · simp [c, t]
  have ht0 : t ≠ 0 := by
    intro ht
    apply hwρ
    apply Complex.ext
    · simp [hw]
    · rw [Complex.ofReal_im]
      exact ht
  have hopen : IsOpen {z : ℂ | r < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hbound : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      1 ≤ ‖f₀ σ ^ 3 * f₁ (σ + Complex.I * t) ^ 4 * f₀ (σ + 2 * Complex.I * t)‖ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hσ1 : 1 < (σ : ℂ).re := by simpa using hσ
    have hσ2 : 1 < ((σ : ℂ) + 2 * Complex.I * t).re := by simpa using hσ
    have hf₀_eq : f₀ σ = idealZeta D ((σ : ℂ) + c) := by
      simp [f₀, hGζ _ hσ1]
    have hf₂_eq : f₀ ((σ : ℂ) + 2 * Complex.I * t) =
        idealZeta D (((σ : ℂ) + 2 * Complex.I * t) + c) := by
      simp [f₀, hGζ _ hσ2]
    have hσ' : ρ < σ + (ρ - 1) := by linarith
    have hc1 : (σ : ℂ) + c = ((σ + (ρ - 1) : ℝ) : ℂ) := by
      simp [c]
    have hc2 : (σ : ℂ) + Complex.I * t + c = ((σ + (ρ - 1) : ℝ) : ℂ) + Complex.I * t := by
      simp only [c]
      push_cast
      ring
    have hc3 : (σ : ℂ) + 2 * Complex.I * t + c = ((σ + (ρ - 1) : ℝ) : ℂ) + 2 * Complex.I * t := by
      simp only [c]
      push_cast
      ring
    have hf₁_eq : f₁ ((σ : ℂ) + Complex.I * t) =
        idealZeta D (((σ + (ρ - 1) : ℝ) : ℂ) + Complex.I * t) := by
      dsimp only [f₁]
      rw [hc2]
      exact hfζ (by simpa using hσ')
    rw [hf₀_eq, hf₂_eq, hc1, hc3, hf₁_eq]
    exact norm_idealZeta_threeFourOne_ge_one hA hσ' t
  have h₀ : (fun σ : ℝ ↦ f₀ σ) =O[𝓝[>] 1] fun σ : ℝ ↦ (σ - 1)⁻¹ := by
    refine Asymptotics.isBigO_inv_sub_of_tendsto_sub_smul (r := κ₀)
      (eventually_nhdsWithin_of_forall fun _ h ↦ ne_of_gt h) ?_
    have hG1 : ContinuousAt G 1 :=
      (hG.differentiableAt (hopen.mem_nhds (by simpa using hr))).continuousAt
    have hlim : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * G σ + κ₀) (𝓝[>] 1) (𝓝 κ₀) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ (z - 1) * G z + κ₀) 1 :=
        ((continuousAt_id.sub continuousAt_const).mul hG1).add continuousAt_const
      have h1 : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt
      have hlim' : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * G σ + κ₀)
          (𝓝[>] 1) (𝓝 (((1 : ℂ) - 1) * G 1 + κ₀)) :=
        hcont.tendsto.comp h1
      simpa using hlim'
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ.ne')
    rw [real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    dsimp only [f₀]
    rw [mul_add, mul_div_cancel₀ _ hne]
  have h₁ : DifferentiableAt ℝ f₁ (1 + Complex.I * t) := by
    have hf' : DifferentiableAt ℂ f ((1 : ℂ) + Complex.I * t + c) := hw_eq ▸ hf
    have hc : DifferentiableAt ℂ f₁ (1 + Complex.I * t) :=
      hf'.comp (1 + Complex.I * t) (differentiableAt_id.add_const c)
    exact hc.restrictScalars ℝ
  have h₂ : ContinuousAt f₀ (1 + 2 * Complex.I * t) := by
    have hne : (1 : ℂ) + 2 * Complex.I * t - 1 ≠ 0 := by
      rw [add_sub_cancel_left]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht0)
    have hmem : {z : ℂ | r < z.re} ∈ 𝓝 ((1 : ℂ) + 2 * Complex.I * t) :=
      hopen.mem_nhds (by simpa using hr)
    exact (hG.differentiableAt hmem).continuousAt.add
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
  have hres := TauCeti.LSeries.ne_zero_of_threeFourOne hbound h₀ h₁ h₂
  simpa only [f₁, hw_eq] using hres

end EulerProductAndThreeFourOne

/-! ### Logarithmic derivative and Wiener--Ikehara boundary data -/

section Convolution

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Dirichlet convolution identity for the ideal von Mangoldt coefficients:**
`(idealVonMangoldtNormCoeff D) ⍟ (idealNormCount D) = logMul (idealNormCount D)`. -/
theorem convolution_idealVonMangoldtNormCoeff_idealNormCount :
    LSeries.convolution (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ))
        (fun n ↦ (idealNormCount D n : ℂ)) =
      LSeries.logMul (fun n ↦ (idealNormCount D n : ℂ)) := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.logMul]
  · have hreal :
        ∑ p ∈ n.divisorsAntidiagonal,
            idealVonMangoldtNormCoeff D p.1 * (idealNormCount D p.2 : ℝ) =
          (idealNormCount D n : ℝ) * Real.log n := by
      have h1 :
          ∑ p ∈ n.divisorsAntidiagonal,
              idealVonMangoldtNormCoeff D p.1 * (idealNormCount D p.2 : ℝ) =
            ∑ x ∈ n.divisorsAntidiagonal.sigma
                (fun p ↦ normFiber D p.1 ×ˢ normFiber D p.2),
              idealVonMangoldt D x.2.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_product, idealVonMangoldtNormCoeff_def, idealNormCount_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((normFiber D p.2).card : ℝ)]
      have h2 :
          (idealNormCount D n : ℝ) * Real.log n =
            ∑ y ∈ (normFiber D n).sigma idealDivisorsAntidiagonal,
              idealVonMangoldt D y.2.1 := by
        rw [Finset.sum_sigma, idealNormCount_def, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        rw [← mem_normFiber.mp hI, ← sum_idealVonMangoldt_dvd_eq_log_absNorm I]
      rw [h1, h2]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2.1 * x.2.2, x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro ⟨⟨a, b⟩, ⟨B, C⟩⟩ hx
        rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_product, mem_normFiber,
          mem_normFiber] at hx
        rw [Finset.mem_sigma, mem_normFiber, mem_idealDivisorsAntidiagonal]
        refine ⟨?_, rfl⟩
        rw [Submonoid.coe_mul, map_mul, hx.2.1, hx.2.2, hx.1.1]
      · rintro ⟨⟨a₁, b₁⟩, ⟨B₁, C₁⟩⟩ hx₁ ⟨⟨a₂, b₂⟩, ⟨B₂, C₂⟩⟩ hx₂ heq
        rw [Finset.mem_sigma, Finset.mem_product, mem_normFiber, mem_normFiber] at hx₁ hx₂
        have hBC : (B₁, C₁) = (B₂, C₂) := by simpa using congrArg Sigma.snd heq
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hBC
        have ha : a₁ = a₂ := hx₁.2.1.symm.trans hx₂.2.1
        have hb : b₁ = b₂ := hx₁.2.2.symm.trans hx₂.2.2
        cases ha
        cases hb
        rfl
      · rintro ⟨I, ⟨B, C⟩⟩ hy
        rw [Finset.mem_sigma, mem_normFiber, mem_idealDivisorsAntidiagonal] at hy
        refine ⟨⟨(Ideal.absNorm (B : Ideal D), Ideal.absNorm (C : Ideal D)), (B, C)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_product, mem_normFiber,
            mem_normFiber]
          refine ⟨⟨?_, hn⟩, rfl, rfl⟩
          rw [← map_mul, ← Submonoid.coe_mul, hy.2, hy.1]
        · rw [hy.2]
    rw [LSeries.convolution_def, LSeries.logMul, ← Complex.natCast_log,
      ← Complex.ofReal_natCast, mul_comm ((Real.log n : ℝ) : ℂ), ← Complex.ofReal_mul, ← hreal]
    simp

end Convolution

section LogarithmicDerivative

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with exponent `ρ`, the `L`-series of `idealVonMangoldtNormCoeff D` converges
absolutely on `Re w > ρ`. -/
theorem IsAxiomA.LSeriesSummable_idealVonMangoldtNormCoeff {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    LSeriesSummable (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w := by
  set δ : ℝ := (w.re - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set σ : ℝ := ρ + δ
  have hσρ : ρ < (σ : ℂ).re := by
    simp only [Complex.ofReal_re, σ]
    linarith
  have hwσ : w.re = σ + δ := by
    dsimp [σ, δ]
    ring
  have hsumσ := summable_norm_iff.mpr (hA.LSeriesSummable_idealNormCount hσρ)
  refine (hsumσ.mul_left δ⁻¹).of_norm_bounded fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcoeff : idealVonMangoldtNormCoeff D n ≤ (idealNormCount D n : ℝ) * Real.log n := by
      rw [idealVonMangoldtNormCoeff_def, idealNormCount_def]
      calc ∑ I ∈ normFiber D n, idealVonMangoldt D I
          ≤ ∑ _I ∈ normFiber D n, Real.log n := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hle := idealVonMangoldt_le_log_absNorm I
            rwa [mem_normFiber.mp hI] at hle
        _ = ((normFiber D n).card : ℝ) * Real.log n := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hlog : Real.log n ≤ (n : ℝ) ^ δ / δ := Real.log_le_rpow_div n.cast_nonneg hδ
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn,
      Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldtNormCoeff_nonneg D n),
      Complex.norm_natCast, Complex.ofReal_re]
    calc idealVonMangoldtNormCoeff D n / (n : ℝ) ^ w.re
        ≤ ((idealNormCount D n : ℝ) * Real.log n) / (n : ℝ) ^ w.re := by gcongr
      _ ≤ ((idealNormCount D n : ℝ) * ((n : ℝ) ^ δ / δ)) / (n : ℝ) ^ w.re := by gcongr
      _ = δ⁻¹ * ((idealNormCount D n : ℝ) / (n : ℝ) ^ σ) := by
          rw [hwσ, Real.rpow_add hn0]
          field_simp

/-- Under Axiom A with exponent `ρ`, the `L`-series of `idealVonMangoldtNormCoeff D` sums to
`-deriv (idealZeta D) w / idealZeta D w` on `Re w > ρ`. -/
theorem IsAxiomA.LSeriesHasSum_idealVonMangoldtNormCoeff {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    LSeriesHasSum (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w
      (-deriv (idealZeta D) w / idealZeta D w) := by
  have hΛ : LSeriesSummable (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w :=
    hA.LSeriesSummable_idealVonMangoldtNormCoeff hw
  have ha : LSeriesSummable (fun n ↦ (idealNormCount D n : ℂ)) w :=
    hA.LSeriesSummable_idealNormCount hw
  have hconv : LSeries (LSeries.convolution (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ))
      (fun n ↦ (idealNormCount D n : ℂ))) w =
      LSeries (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w * idealZeta D w := by
    rw [LSeries_convolution' hΛ ha, idealZeta_def]
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ (idealNormCount D n : ℂ)) < w.re :=
    hA.abscissaOfAbsConv_idealNormCount_le.trans_lt (by exact_mod_cast hw)
  have hderiv : deriv (idealZeta D) w =
      -LSeries (LSeries.logMul (fun n ↦ (idealNormCount D n : ℂ))) w := by
    rw [funext (idealZeta_def D), LSeries_deriv habs]
  have hmul : LSeries (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w * idealZeta D w =
      -deriv (idealZeta D) w := by
    rw [← hconv, convolution_idealVonMangoldtNormCoeff_idealNormCount, hderiv, neg_neg]
  have heq : LSeries (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w =
      -deriv (idealZeta D) w / idealZeta D w :=
    eq_div_of_mul_eq (idealZeta_ne_zero_of_lt_re hA hw) hmul
  exact heq ▸ hΛ.LSeriesHasSum

/-- **Boundary data for the Wiener--Ikehara theorem under Axiom A.** Under Axiom A with exponent
`ρ`, `-deriv (idealZeta D) w / idealZeta D w - 1 / (w - ρ)` extends from `Re w > ρ` to a function
continuous on `Re w ≥ ρ`. -/
theorem IsAxiomA.exists_continuousOn_eq_neg_deriv_idealZeta_div_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ G : ℂ → ℂ, ContinuousOn G {w : ℂ | ρ ≤ w.re} ∧
      ∀ w : ℂ, ρ < w.re → G w = -deriv (idealZeta D) w / idealZeta D w - 1 / (w - (ρ : ℂ)) := by
  obtain ⟨r, hr, G₀, hG₀, hG₀ζ⟩ := hA.exists_differentiableOn_eq_idealZeta_sub
  set c : ℂ := ((ρ - 1 : ℝ) : ℂ)
  set κ₀ : ℂ := ((ρ * axiomAConstant D ρ : ℝ) : ℂ)
  set U : Set ℂ := {s : ℂ | r < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsubU : {s : ℂ | 1 ≤ s.re} ⊆ U := fun _ hs ↦ hr.trans_le hs
  have hUs {s : ℂ} (hs : 1 ≤ s.re) : U ∈ 𝓝 s := hU.mem_nhds (hsubU hs)
  set H : ℂ → ℂ := fun s ↦ (s - 1) * G₀ s + κ₀
  have hH : DifferentiableOn ℂ H U := ((differentiableOn_id.sub_const 1).mul hG₀).add_const κ₀
  have hHζ {s : ℂ} (hs : 1 < s.re) : H s = (s - 1) * idealZeta D (s + c) := by
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    simp only [H, hG₀ζ s hs]
    field_simp [hs1]
    ring
  have hH_div {z : ℂ} (hz : ρ < z.re) : H (z - c) / (z - (ρ : ℂ)) = idealZeta D z := by
    have hzc : 1 < (z - c).re := by rw [Complex.sub_re, Complex.ofReal_re]; linarith
    have hzρ : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
    have hzc1 : z - c - 1 = z - (ρ : ℂ) := by simp only [c]; push_cast; ring
    have hzc' : z - c + c = z := sub_add_cancel z c
    rw [hHζ hzc, hzc1, hzc', mul_div_cancel_left₀ _ hzρ]
  have hH0 {s : ℂ} (hs : 1 ≤ s.re) : H s ≠ 0 := by
    rcases hs.lt_or_eq with hs' | hs'
    · have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs'
      have hw : ρ < (s + c).re := by rw [Complex.add_re, Complex.ofReal_re]; linarith
      rw [hHζ hs']
      exact mul_ne_zero hs1 (idealZeta_ne_zero_of_lt_re hA hw)
    · rcases eq_or_ne s 1 with rfl | hs1
      · have hpos : 0 < ρ * axiomAConstant D ρ :=
          mul_pos ((isAxiomA_iff D ρ).mp hA).1 hA.axiomAConstant_pos
        simpa [H, κ₀] using Complex.ofReal_ne_zero.mpr hpos.ne'
      · set w : ℂ := s + c
        have hw : w.re = ρ := by
          simp only [w, c, Complex.add_re, Complex.ofReal_re, ← hs']
          ring
        have hwρ : w ≠ (ρ : ℂ) := by
          intro h
          apply hs1
          have hc_eq : (ρ : ℂ) - c = 1 := by simp only [c]; push_cast; ring
          calc s = w - c := by simp [w]
            _ = (ρ : ℂ) - c := by rw [h]
            _ = 1 := hc_eq
        have hwc : w - c = s := by simp [w]
        set f : ℂ → ℂ := fun z ↦ H (z - c) / (z - (ρ : ℂ))
        have hdiff_H : DifferentiableAt ℂ (fun z ↦ H (z - c)) w :=
          (hH.differentiableAt (hUs (hwc ▸ hs))).comp w (differentiableAt_id.sub_const c)
        have hdiff_f : DifferentiableAt ℂ f w :=
          hdiff_H.div (differentiableAt_id.sub_const (ρ : ℂ)) (sub_ne_zero.mpr hwρ)
        have hne := hA.ne_zero_of_eqOn_idealZeta hw hwρ hdiff_f fun z hz ↦ hH_div hz
        intro hHs
        exact hne (by simp [f, hwc, hHs])
  refine ⟨fun w ↦ -logDeriv H (w - c), ?_, fun w hw ↦ ?_⟩
  · have hshift : Continuous (fun w : ℂ ↦ w - c) := continuous_id.sub continuous_const
    have hmap : Set.MapsTo (fun w : ℂ ↦ w - c) {w : ℂ | ρ ≤ w.re} {s : ℂ | 1 ≤ s.re} := by
      intro w (hw : ρ ≤ w.re)
      rw [Set.mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re]
      linarith
    have hcont_log : ContinuousOn (fun s : ℂ ↦ -deriv H s / H s) {s : ℂ | 1 ≤ s.re} :=
      ((hH.deriv hU).continuousOn.mono hsubU).neg.div (hH.continuousOn.mono hsubU)
        fun _ hs ↦ hH0 hs
    refine (hcont_log.comp hshift.continuousOn hmap).congr fun w _ ↦ ?_
    simp [logDeriv_apply, neg_div]
  · have hwc : 1 < (w - c).re := by rw [Complex.sub_re, Complex.ofReal_re]; linarith
    have hwρ : w - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hw
    have hH_at : DifferentiableAt ℂ H (w - c) := hH.differentiableAt (hUs hwc.le)
    have hHw_at : DifferentiableAt ℂ (fun z ↦ H (z - c)) w :=
      hH_at.comp w (differentiableAt_id.sub_const c)
    have hderiv_comp : deriv (fun z ↦ H (z - c)) w = deriv H (w - c) := by
      have hc := (hH_at.hasDerivAt.comp w ((hasDerivAt_id' w).sub_const c)).deriv
      simpa only [Function.comp_def, mul_one] using hc
    have hL : logDeriv (idealZeta D) w =
        logDeriv ((fun z ↦ H (z - c)) / fun z ↦ z - (ρ : ℂ)) w :=
      (logDeriv_congr_nhds <| eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
        fun z hz ↦ (hH_div hz).symm).eq_of_nhds
    dsimp only
    rw [neg_div, ← logDeriv_apply, hL,
      logDeriv_div (f := fun z ↦ H (z - c)) (g := fun z ↦ z - (ρ : ℂ)) w (hH0 hwc.le) hwρ
        hHw_at (differentiableAt_id.sub_const (ρ : ℂ)),
      logDeriv_apply (fun z ↦ H (z - c)), hderiv_comp, ← logDeriv_apply,
      logDeriv_apply (· - (ρ : ℂ)), deriv_sub_const, deriv_id'']
    ring

end LogarithmicDerivative

end PaperLib.IsDedekindDomain
