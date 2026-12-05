module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Lattice Gaussian-Theta Sums, Tail Decay, and Isotropic Witt-Torus Growth

Classical archimedean analysis of infinite Euclidean lattice Gaussian-theta series, zero-nonzero
tail stratification, exponential decay above a Siegel cutoff, and polynomial growth along the
split Levi torus of a Witt-decomposed Hermitian lattice (Weil, *Acta Math.* **113** (1965),
§§10–18, and Ichino, *Amer. J. Math.* **126** (2004), §1):

1. One-dimensional and rank-`d` lattice Gaussian sums (`oneDimGaussianTheta`,
   `nonzeroGaussianTail`, `rankGaussianTheta`), reflection symmetries, summability for `t ≠ 0`,
   origin lower bounds, antitonicity, and tensor factorization `Θ_d(t) = θ₁(t)^d`.
2. Sharp Gaussian-integral cusp bounds `θ₁(t) ≤ 1 + 1 / t` and `1 / (2 * t) ≤ θ₁(t)`, discrete
   lattice-box lower bound, geometric majorant, and `O(exp(-π t^2))` tail decay for `t ≥ t₀ > 0`.
3. Witt-split Levi torus majorant `wittTorusThetaMajorant` and full lattice theta series
   `wittLatticeThetaSeries` across `r` hyperbolic planes (`[E : F] = 2`), core rank `m₀`, and
   Siegel degree `n`, Fubini factorization, and two-sided growth `≍ ∏ i, (t i) ^ (2 * n)`.
4. Concrete numerical witnesses across unitary signatures and cusp divergence sharpness.

## Main declarations

- `oneDimGaussianTheta`, `nonzeroGaussianTail`, `rankGaussianTheta`,
  `summable_oneDimGaussian`, `oneDimGaussianTheta_eq_one_add_tail`, `rankGaussianTheta_eq_pow`.
- `nonzeroGaussianTail_le_inv`, `oneDimGaussianTheta_le_one_add_inv`,
  `one_div_two_mul_le_oneDimGaussianTheta`, `latticeBox_mul_exp_neg_pi_le_oneDimGaussianTheta`,
  `nonzeroGaussianTail_le_exp_cutoff`, `rankGaussianTheta_sub_one_le_exp_cutoff`.
- `wittTorusThetaMajorant`, `wittLatticeThetaSeries`, `wittLatticeThetaSeries_eq_majorant`,
  `wittTorusThetaMajorant_le_cutoff_prod`, `cutoff_prod_le_wittTorusThetaMajorant`,
  `exists_wittTorusThetaMajorant_growth_bounds`.
- `not_exists_upper_bound_oneDimGaussianTheta`,
  `not_exists_uniform_bound_wittTorusThetaMajorant`.
-/

@[expose] public section
noncomputable section

open Finset Filter MeasureTheory Set
open scoped Real Topology

namespace UnitaryShimura.LatticeThetaBound

/-! ### 1. One-Dimensional and Multi-Dimensional Lattice Gaussian Sums -/

/-- One-dimensional infinite lattice Gaussian-theta sum `∑_{m ∈ ℤ} exp(-π t² m²)`
(`\label{def:us-ltb-one-dim-theta}`). -/
def oneDimGaussianTheta (t : ℝ) : ℝ :=
  ∑' (m : ℤ), Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)

/-- Nonzero one-dimensional Gaussian lattice tail `∑_{m ∈ ℕ} 2 exp(-π t² (m + 1)²)`
(`\label{def:us-ltb-one-dim-theta}`). -/
def nonzeroGaussianTail (t : ℝ) : ℝ :=
  ∑' (m : ℕ), 2 * Real.exp (-Real.pi * t ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)

/-- Rank-`d` Euclidean lattice Gaussian-theta sum `∑_{v ∈ ℤ^d} exp(-π t² ∑ᵢ vᵢ²)`
(`\label{def:us-ltb-one-dim-theta}`). -/
def rankGaussianTheta (d : ℕ) (t : ℝ) : ℝ :=
  ∑' (v : Fin d → ℤ), Real.exp (-Real.pi * t ^ 2 * ∑ i, (v i : ℝ) ^ 2)

/-- Definitional unfolding of `oneDimGaussianTheta` (`\label{def:us-ltb-one-dim-theta}`). -/
theorem oneDimGaussianTheta_def (t : ℝ) :
    oneDimGaussianTheta t = ∑' (m : ℤ), Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2) := rfl

/-- Definitional unfolding of `nonzeroGaussianTail` (`\label{def:us-ltb-one-dim-theta}`). -/
theorem nonzeroGaussianTail_def (t : ℝ) :
    nonzeroGaussianTail t =
      ∑' (m : ℕ), 2 * Real.exp (-Real.pi * t ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := rfl

/-- Definitional unfolding of `rankGaussianTheta` (`\label{def:us-ltb-one-dim-theta}`). -/
theorem rankGaussianTheta_def (d : ℕ) (t : ℝ) :
    rankGaussianTheta d t =
      ∑' (v : Fin d → ℤ), Real.exp (-Real.pi * t ^ 2 * ∑ i, (v i : ℝ) ^ 2) := rfl

/-- Sign invariance of `oneDimGaussianTheta` (`\label{def:us-ltb-one-dim-theta}`). -/
@[simp] theorem oneDimGaussianTheta_neg (t : ℝ) :
    oneDimGaussianTheta (-t) = oneDimGaussianTheta t := by simp [oneDimGaussianTheta]

/-- Sign invariance of `nonzeroGaussianTail` (`\label{def:us-ltb-one-dim-theta}`). -/
@[simp] theorem nonzeroGaussianTail_neg (t : ℝ) :
    nonzeroGaussianTail (-t) = nonzeroGaussianTail t := by simp [nonzeroGaussianTail]

/-- Sign invariance of `rankGaussianTheta` (`\label{def:us-ltb-one-dim-theta}`). -/
@[simp] theorem rankGaussianTheta_neg (d : ℕ) (t : ℝ) :
    rankGaussianTheta d (-t) = rankGaussianTheta d t := by simp [rankGaussianTheta]

private lemma not_summable_const_nat {c : ℝ} (hc : c ≠ 0) : ¬ Summable (fun _ : ℕ => c) :=
  fun hs => hc (tendsto_const_nhds_iff.mp hs.tendsto_atTop_zero)

private lemma not_summable_const_int {c : ℝ} (hc : c ≠ 0) : ¬ Summable (fun _ : ℤ => c) :=
  fun hs => not_summable_const_nat hc (hs.comp_injective Nat.cast_injective)

/-- At `t = 0`, the infinite lattice sum evaluates to `0` (`\label{def:us-ltb-one-dim-theta}`). -/
@[simp] theorem oneDimGaussianTheta_zero : oneDimGaussianTheta 0 = 0 := by
  rw [oneDimGaussianTheta]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    Real.exp_zero]
  exact tsum_eq_zero_of_not_summable (not_summable_const_int one_ne_zero)

/-- At `t = 0`, `nonzeroGaussianTail 0 = 0` (`\label{def:us-ltb-one-dim-theta}`). -/
@[simp] theorem nonzeroGaussianTail_zero : nonzeroGaussianTail 0 = 0 := by
  rw [nonzeroGaussianTail]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    Real.exp_zero, mul_one]
  exact tsum_eq_zero_of_not_summable (not_summable_const_nat two_ne_zero)

/-- In rank zero, `rankGaussianTheta 0 t = 1` (`\label{def:us-ltb-one-dim-theta}`). -/
@[simp] theorem rankGaussianTheta_zero_rank (t : ℝ) : rankGaussianTheta 0 t = 1 := by
  rw [rankGaussianTheta, tsum_fintype]
  simp

private def realGaussianProfile (t x : ℝ) : ℝ := Real.exp (-Real.pi * t ^ 2 * x ^ 2)

private lemma realGaussianProfile_nonneg (t x : ℝ) : 0 ≤ realGaussianProfile t x :=
  Real.exp_nonneg _

private lemma realGaussianProfile_antiOn (t : ℝ) : AntitoneOn (realGaussianProfile t) (Ici 0) := by
  intro x hx y _ hxy
  have hmul : (Real.pi * t ^ 2) * x ^ 2 ≤ (Real.pi * t ^ 2) * y ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma integrableOn_realGaussianProfile_Ioi {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn (realGaussianProfile t) (Ioi 0) := by
  have hb : 0 < Real.pi * t ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero ht)
  refine ((integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi 0)).congr_fun
    (fun x _ => ?_) measurableSet_Ioi
  simp [realGaussianProfile, neg_mul]

private lemma summable_realGaussianProfile_nat {t : ℝ} (ht : t ≠ 0) :
    Summable (fun n : ℕ => realGaussianProfile t n) :=
  (realGaussianProfile_antiOn t).summable_of_integrableOn_Ioi_zero
    (integrableOn_realGaussianProfile_Ioi ht) (fun x _ => realGaussianProfile_nonneg t x)

/-- Reflection symmetry `m ↦ -m` (`\label{lem:us-ltb-summable-symmetry}`). -/
theorem gaussianSummand_even (t : ℝ) :
    Function.Even (fun m : ℤ => Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)) :=
  fun m => by simp

/-- Unconditional summability of the 1D lattice Gaussian family for `t ≠ 0`
(`\label{lem:us-ltb-summable-symmetry}`). -/
theorem summable_oneDimGaussian {t : ℝ} (ht : t ≠ 0) :
    Summable (fun m : ℤ => Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * t ^ 2 * ((n : ℤ) : ℝ) ^ 2)) := by
    simpa [realGaussianProfile] using summable_realGaussianProfile_nat ht
  exact ⟨hnat, hnat.congr (fun _ => by simp)⟩

/-- Summability of `nonzeroGaussianTail` for `t ≠ 0` (`\label{lem:us-ltb-summable-symmetry}`). -/
theorem summable_nonzeroGaussianTail {t : ℝ} (ht : t ≠ 0) :
    Summable (fun m : ℕ => 2 * Real.exp (-Real.pi * t ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
  ((summable_nat_add_iff 1).mpr (summable_realGaussianProfile_nat ht)).mul_left 2

/-- Zero-nonzero stratification `θ₁(t) = 1 + θ₁^{≠0}(t)` for `t ≠ 0`
(`\label{lem:us-ltb-summable-symmetry}`). -/
theorem oneDimGaussianTheta_eq_one_add_tail {t : ℝ} (ht : t ≠ 0) :
    oneDimGaussianTheta t = 1 + nonzeroGaussianTail t := by
  let f : ℤ → ℝ := fun m => Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)
  have h1 : Summable (fun n : ℕ => f n) :=
    (summable_int_iff_summable_nat_and_neg.mp (summable_oneDimGaussian ht)).1
  have hpos : Summable (fun n : ℕ => f (n + 1)) :=
    ((summable_nat_add_iff 1).mpr h1).congr (fun n => by simp [f, Nat.cast_add, Nat.cast_one])
  have hneg : Summable (fun n : ℕ => f (-(n + 1))) :=
    hpos.congr (fun n => (gaussianSummand_even t (n + 1)).symm)
  change (∑' m : ℤ, f m) = 1 + nonzeroGaussianTail t
  rw [tsum_of_add_one_of_neg_add_one hpos hneg]
  have heven : (∑' n : ℕ, f (-(n + 1))) = ∑' n : ℕ, f (n + 1) :=
    tsum_congr (fun n => gaussianSummand_even t (n + 1))
  have hpos_eq : (∑' n : ℕ, f (n + 1)) =
      ∑' n : ℕ, Real.exp (-Real.pi * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_congr (fun n => by simp [f, Nat.cast_add, Nat.cast_one])
  have hf0 : f 0 = 1 := by simp [f]
  rw [heven, hpos_eq, hf0, nonzeroGaussianTail, tsum_mul_left]
  ring

/-- Nonnegativity of `oneDimGaussianTheta` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem oneDimGaussianTheta_nonneg (t : ℝ) : 0 ≤ oneDimGaussianTheta t :=
  tsum_nonneg (fun _ => Real.exp_nonneg _)

/-- Nonnegativity of `nonzeroGaussianTail` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem nonzeroGaussianTail_nonneg (t : ℝ) : 0 ≤ nonzeroGaussianTail t :=
  tsum_nonneg (fun _ => mul_nonneg zero_le_two (Real.exp_nonneg _))

/-- Strict positivity of `nonzeroGaussianTail` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem nonzeroGaussianTail_pos {t : ℝ} (ht : t ≠ 0) : 0 < nonzeroGaussianTail t := by
  have hle : 2 * Real.exp (-Real.pi * t ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2) ≤ nonzeroGaussianTail t :=
    (summable_nonzeroGaussianTail ht).le_tsum 0
      (fun _ _ => mul_nonneg zero_le_two (Real.exp_nonneg _))
  exact lt_of_lt_of_le (mul_pos zero_lt_two (Real.exp_pos _)) hle

/-- Strict origin lower bound `1 < θ₁(t)` for `t ≠ 0` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem one_lt_oneDimGaussianTheta {t : ℝ} (ht : t ≠ 0) : 1 < oneDimGaussianTheta t := by
  rw [oneDimGaussianTheta_eq_one_add_tail ht]
  linarith [nonzeroGaussianTail_pos ht]

/-- Origin lower bound `1 ≤ θ₁(t)` for `t ≠ 0` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem one_le_oneDimGaussianTheta {t : ℝ} (ht : t ≠ 0) : 1 ≤ oneDimGaussianTheta t :=
  (one_lt_oneDimGaussianTheta ht).le

/-- Dilation antitonicity of `nonzeroGaussianTail` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem nonzeroGaussianTail_le_of_le {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    nonzeroGaussianTail t₂ ≤ nonzeroGaussianTail t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le hle
  refine (summable_nonzeroGaussianTail ht₂.ne').tsum_le_tsum ?_
    (summable_nonzeroGaussianTail ht₁.ne')
  intro m
  have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₁.le hle 2)
    (by positivity : 0 ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two

/-- Dilation antitonicity of `oneDimGaussianTheta` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem oneDimGaussianTheta_le_of_le {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    oneDimGaussianTheta t₂ ≤ oneDimGaussianTheta t₁ := by
  rw [oneDimGaussianTheta_eq_one_add_tail (ht₁.trans_le hle).ne',
    oneDimGaussianTheta_eq_one_add_tail ht₁.ne']
  linarith [nonzeroGaussianTail_le_of_le ht₁ hle]

/-- `oneDimGaussianTheta` is antitone on `Set.Ioi 0` (`\label{lem:us-ltb-positivity-mono}`). -/
theorem oneDimGaussianTheta_antiOn : AntitoneOn oneDimGaussianTheta (Ioi 0) :=
  fun _ hx _ _ hle => oneDimGaussianTheta_le_of_le hx hle

private lemma tsum_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) :=
  (hf.tsum_mul_tsum hg (hf.mul_of_nonneg hg hf0 hg0)).symm

private def finConsIntEquiv (d : ℕ) : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
  Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)

private lemma rankGaussian_cons_summand (d : ℕ) (t : ℝ) (p : ℤ × (Fin d → ℤ)) :
    Real.exp (-Real.pi * t ^ 2 * ∑ i : Fin (d + 1), (finConsIntEquiv d p i : ℝ) ^ 2) =
      Real.exp (-Real.pi * t ^ 2 * (p.1 : ℝ) ^ 2) *
        Real.exp (-Real.pi * t ^ 2 * ∑ j : Fin d, (p.2 j : ℝ) ^ 2) := by
  simp only [finConsIntEquiv, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← Real.exp_add]
  ring_nf

/-- Unconditional summability of the rank-`d` Gaussian lattice family for `t ≠ 0`
(`\label{prop:us-ltb-rank-factorization}`). -/
theorem summable_rankGaussian (d : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Summable (fun v : Fin d → ℤ => Real.exp (-Real.pi * t ^ 2 * ∑ i, (v i : ℝ) ^ 2)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    rw [← (finConsIntEquiv d).summable_iff]
    have hprod := (summable_oneDimGaussian ht).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    exact hprod.congr (fun p => (rankGaussian_cons_summand d t p).symm)

private lemma not_summable_const_fin_succ (d : ℕ) :
    ¬ Summable (fun _ : Fin (d + 1) → ℤ => (1 : ℝ)) := by
  intro hs
  have hinj : Function.Injective (fun n : ℕ => (fun _ : Fin (d + 1) => (n : ℤ))) :=
    fun _ _ hab => Nat.cast_injective (congrFun hab 0)
  exact not_summable_const_nat one_ne_zero (hs.comp_injective hinj)

/-- Recursive factorization `Θ_{d+1}(t) = θ₁(t) Θ_d(t)`
(`\label{prop:us-ltb-rank-factorization}`). -/
theorem rankGaussianTheta_succ (d : ℕ) (t : ℝ) :
    rankGaussianTheta (d + 1) t = oneDimGaussianTheta t * rankGaussianTheta d t := by
  by_cases ht : t = 0
  · subst ht
    rw [oneDimGaussianTheta_zero, zero_mul, rankGaussianTheta]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      Real.exp_zero]
    exact tsum_eq_zero_of_not_summable (not_summable_const_fin_succ d)
  · rw [rankGaussianTheta, ← (finConsIntEquiv d).tsum_eq,
      tsum_congr (rankGaussian_cons_summand d t)]
    exact tsum_prod_mul_of_nonneg (summable_oneDimGaussian ht) (summable_rankGaussian d ht)
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)

/-- Exact tensor-power factorization `Θ_d(t) = θ₁(t)^d`
(`\label{prop:us-ltb-rank-factorization}`). -/
theorem rankGaussianTheta_eq_pow (d : ℕ) (t : ℝ) :
    rankGaussianTheta d t = oneDimGaussianTheta t ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [rankGaussianTheta_succ, ih, pow_succ']

/-- Upper bound `Θ_d(t) ≤ θ₁(t)^d` (`\label{prop:us-ltb-rank-factorization}`). -/
theorem rankGaussianTheta_le_pow (d : ℕ) (t : ℝ) :
    rankGaussianTheta d t ≤ oneDimGaussianTheta t ^ d := (rankGaussianTheta_eq_pow d t).le

/-- Nonnegativity of `rankGaussianTheta d t` (`\label{prop:us-ltb-rank-factorization}`). -/
theorem rankGaussianTheta_nonneg (d : ℕ) (t : ℝ) : 0 ≤ rankGaussianTheta d t := by
  rw [rankGaussianTheta_eq_pow]
  exact pow_nonneg (oneDimGaussianTheta_nonneg t) d

/-- Origin lower bound `1 ≤ Θ_d(t)` for `t ≠ 0` (`\label{prop:us-ltb-rank-factorization}`). -/
theorem one_le_rankGaussianTheta (d : ℕ) {t : ℝ} (ht : t ≠ 0) :
    1 ≤ rankGaussianTheta d t := by
  rw [rankGaussianTheta_eq_pow]
  exact one_le_pow₀ (one_le_oneDimGaussianTheta ht)

/-- Antitonicity of `rankGaussianTheta d` (`\label{prop:us-ltb-rank-factorization}`). -/
theorem rankGaussianTheta_le_of_le (d : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    rankGaussianTheta d t₂ ≤ rankGaussianTheta d t₁ := by
  rw [rankGaussianTheta_eq_pow, rankGaussianTheta_eq_pow]
  exact pow_le_pow_left₀ (oneDimGaussianTheta_nonneg t₂)
    (oneDimGaussianTheta_le_of_le ht₁ hle) d

/-! ### 2. Sharp Gaussian-Integral Cusp Bounds and Exponential Tail Decay -/

private lemma integral_realGaussianProfile_Ioi {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), realGaussianProfile t x = 1 / (2 * t) := by
  have heq : (∫ x in Ioi (0 : ℝ), realGaussianProfile t x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(Real.pi * t ^ 2) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp [realGaussianProfile, neg_mul]
  rw [heq, integral_gaussian_Ioi (Real.pi * t ^ 2)]
  have hdiv : Real.pi / (Real.pi * t ^ 2) = (t ^ 2)⁻¹ := by
    field_simp [Real.pi_ne_zero, ht.ne']
  rw [hdiv, Real.sqrt_inv, Real.sqrt_sq ht.le]
  field_simp [ht.ne']

/-- Half-line Gaussian integral bound `θ₁^{≠0}(t) ≤ 1 / t` (`\label{thm:us-ltb-cusp-upper}`). -/
theorem nonzeroGaussianTail_le_inv {t : ℝ} (ht : 0 < t) : nonzeroGaussianTail t ≤ 1 / t := by
  have htsum := (realGaussianProfile_antiOn t).tsum_add_one_le_integral
    (integrableOn_realGaussianProfile_Ioi ht.ne') (fun x _ => realGaussianProfile_nonneg t x)
  rw [integral_realGaussianProfile_Ioi ht] at htsum
  have htail : nonzeroGaussianTail t = 2 * ∑' n : ℕ, realGaussianProfile t (n + 1 : ℕ) := by
    rw [nonzeroGaussianTail, ← tsum_mul_left]
    rfl
  have hmul : 2 * (1 / (2 * t)) = 1 / t := by field_simp [ht.ne']
  linarith

/-- Textbook Gaussian-integral cusp bound `θ₁(t) ≤ 1 + 1 / t` (`\label{thm:us-ltb-cusp-upper}`). -/
theorem oneDimGaussianTheta_le_one_add_inv {t : ℝ} (ht : 0 < t) :
    oneDimGaussianTheta t ≤ 1 + 1 / t := by
  rw [oneDimGaussianTheta_eq_one_add_tail ht.ne']
  linarith [nonzeroGaussianTail_le_inv ht]

/-- Rank-`d` cusp bound `Θ_d(t) ≤ (1 + 1 / t)^d` (`\label{thm:us-ltb-cusp-upper}`). -/
theorem rankGaussianTheta_le_one_add_inv_pow (d : ℕ) {t : ℝ} (ht : 0 < t) :
    rankGaussianTheta d t ≤ (1 + 1 / t) ^ d := by
  rw [rankGaussianTheta_eq_pow]
  exact pow_le_pow_left₀ (oneDimGaussianTheta_nonneg t) (oneDimGaussianTheta_le_one_add_inv ht) d

/-- Gaussian-integral cusp lower bound `1 / (2 * t) ≤ θ₁(t)` (`\label{thm:us-ltb-cusp-lower}`). -/
theorem one_div_two_mul_le_oneDimGaussianTheta {t : ℝ} (ht : 0 < t) :
    1 / (2 * t) ≤ oneDimGaussianTheta t := by
  have hint_le := (realGaussianProfile_antiOn t).integral_le_tsum
    (summable_realGaussianProfile_nat ht.ne') (fun x _ => realGaussianProfile_nonneg t x)
  rw [integral_realGaussianProfile_Ioi ht] at hint_le
  have hnat_split : (∑' n : ℕ, realGaussianProfile t n) =
      1 + ∑' n : ℕ, realGaussianProfile t (n + 1 : ℕ) := by
    rw [(summable_realGaussianProfile_nat ht.ne').tsum_eq_zero_add]
    simp [realGaussianProfile]
  have hshift_nn : 0 ≤ ∑' n : ℕ, realGaussianProfile t (n + 1 : ℕ) :=
    tsum_nonneg (fun _ => realGaussianProfile_nonneg t _)
  have htail : nonzeroGaussianTail t = 2 * ∑' n : ℕ, realGaussianProfile t (n + 1 : ℕ) := by
    rw [nonzeroGaussianTail, ← tsum_mul_left]
    rfl
  rw [oneDimGaussianTheta_eq_one_add_tail ht.ne', htail]
  linarith

/-- Rank-`d` cusp lower bound `(1 / (2 * t))^d ≤ Θ_d(t)` (`\label{thm:us-ltb-cusp-lower}`). -/
theorem one_div_two_mul_pow_le_rankGaussianTheta (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 / (2 * t)) ^ d ≤ rankGaussianTheta d t := by
  rw [rankGaussianTheta_eq_pow]
  exact pow_le_pow_left₀ (by positivity) (one_div_two_mul_le_oneDimGaussianTheta ht) d

/-- Lattice-box lower bound `(1 + 2 * ⌊1 / t⌋) * exp(-π) ≤ θ₁(t)`
(`\label{thm:us-ltb-cusp-lower}`). -/
theorem latticeBox_mul_exp_neg_pi_le_oneDimGaussianTheta {t : ℝ} (ht : 0 < t) :
    (1 + 2 * (Nat.floor (1 / t) : ℝ)) * Real.exp (-Real.pi) ≤ oneDimGaussianTheta t := by
  let N : ℕ := Nat.floor (1 / t)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsum_le : (∑ m ∈ S, Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)) ≤ oneDimGaussianTheta t :=
    (summable_oneDimGaussian ht.ne').sum_le_tsum S (fun _ _ => Real.exp_nonneg _)
  have hterm_ge : ∀ m ∈ S, Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_le : |(m : ℝ)| ≤ (N : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have htm : t * |(m : ℝ)| ≤ 1 := by
      calc
        t * |(m : ℝ)| ≤ t * (1 / t) :=
          mul_le_mul_of_nonneg_left (hm_le.trans (Nat.floor_le (by positivity))) ht.le
        _ = 1 := mul_one_div_cancel ht.ne'
    have hsq : t ^ 2 * (m : ℝ) ^ 2 ≤ 1 := by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg ht.le (abs_nonneg _)) htm 2
    have hpi_le := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hcard_le : (S.card : ℝ) * Real.exp (-Real.pi) ≤
      ∑ m ∈ S, Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum S _ _ hterm_ge
  have hZ : S.card = 2 * N + 1 := by
    simp [S]
    omega
  have hcard_eq : (S.card : ℝ) = 1 + 2 * (N : ℝ) := by
    rw [hZ]
    push_cast
    ring
  rw [← hcard_eq]
  exact hcard_le.trans hsum_le

/-- Geometric-series majorant `θ₁^{≠0}(t) ≤ 2 exp(-π t²) / (1 - exp(-π t²))`
(`\label{thm:us-ltb-exp-tail}`). -/
theorem nonzeroGaussianTail_le_geom {t : ℝ} (ht : 0 < t) :
    nonzeroGaussianTail t ≤
      2 * Real.exp (-Real.pi * t ^ 2) / (1 - Real.exp (-Real.pi * t ^ 2)) := by
  let q : ℝ := Real.exp (-Real.pi * t ^ 2)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos (sq_pos_of_pos ht)])
  have hle : nonzeroGaussianTail t ≤ ∑' m : ℕ, 2 * q * q ^ m := by
    refine (summable_nonzeroGaussianTail ht.ne').tsum_le_tsum ?_
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 * q))
    intro m
    have hm_le : (m + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hm_le (by positivity : 0 ≤ Real.pi * t ^ 2)
    have hexp_le : Real.exp (-Real.pi * t ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp ((-Real.pi * t ^ 2) * (m + 1 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hpow : Real.exp ((-Real.pi * t ^ 2) * (m + 1 : ℝ)) = q * q ^ m := by
      have hsplit : (-Real.pi * t ^ 2) * (m + 1 : ℝ) =
          (-Real.pi * t ^ 2) + (m : ℝ) * (-Real.pi * t ^ 2) := by ring
      rw [hsplit, Real.exp_add, Real.exp_nat_mul]
    calc
      2 * Real.exp (-Real.pi * t ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)
        ≤ 2 * Real.exp ((-Real.pi * t ^ 2) * (m + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le zero_le_two
      _ = 2 * q * q ^ m := by
          rw [hpow]
          ring
  have hgeom_eval : (∑' m : ℕ, 2 * q * q ^ m) = 2 * q / (1 - q) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  exact hle.trans_eq hgeom_eval

/-- Large-`t` upper bound `θ₁(t) ≤ 1 + 2 / (π t²)` (`\label{thm:us-ltb-exp-tail}`). -/
theorem oneDimGaussianTheta_le_one_add_two_div_pi_sq {t : ℝ} (ht : 0 < t) :
    oneDimGaussianTheta t ≤ 1 + 2 / (Real.pi * t ^ 2) := by
  let x : ℝ := Real.pi * t ^ 2
  have hx : 0 < x := mul_pos Real.pi_pos (sq_pos_of_pos ht)
  have hexp_gt : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hexp_pos : 0 < 1 - Real.exp (-x) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]
  have hratio : 2 * Real.exp (-x) / (1 - Real.exp (-x)) ≤ 2 / x := by
    rw [div_le_div_iff₀ hexp_pos hx]
    have hprod : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [mul_le_mul_of_nonneg_left hexp_gt (Real.exp_nonneg (-x))]
  have hg := nonzeroGaussianTail_le_geom ht
  have hnx : -Real.pi * t ^ 2 = -x := by ring
  rw [hnx] at hg
  rw [oneDimGaussianTheta_eq_one_add_tail ht.ne']
  exact add_le_add_right (hg.trans hratio) 1

/-- Exponential tail decay `θ₁^{≠0}(t) ≤ C(t₀) exp(-π t²)` for `t ≥ t₀ > 0`
(`\label{thm:us-ltb-exp-tail}`). -/
theorem nonzeroGaussianTail_le_exp_cutoff {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    nonzeroGaussianTail t ≤
      (2 / (1 - Real.exp (-Real.pi * t₀ ^ 2))) * Real.exp (-Real.pi * t ^ 2) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le ht 2) Real.pi_pos.le
  have hexp_le : Real.exp (-Real.pi * t ^ 2) ≤ Real.exp (-Real.pi * t₀ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp : 0 < Real.pi * t₀ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos ht₀)
  have hden₀ : 0 < 1 - Real.exp (-Real.pi * t₀ ^ 2) := by
    linarith [Real.exp_lt_one_iff.mpr (show -Real.pi * t₀ ^ 2 < 0 by linarith)]
  have hdiv_le :
      2 / (1 - Real.exp (-Real.pi * t ^ 2)) ≤ 2 / (1 - Real.exp (-Real.pi * t₀ ^ 2)) :=
    div_le_div_of_nonneg_left zero_le_two hden₀ (by linarith)
  calc
    nonzeroGaussianTail t
      ≤ 2 * Real.exp (-Real.pi * t ^ 2) / (1 - Real.exp (-Real.pi * t ^ 2)) :=
        nonzeroGaussianTail_le_geom ht_pos
    _ = (2 / (1 - Real.exp (-Real.pi * t ^ 2))) * Real.exp (-Real.pi * t ^ 2) := by ring
    _ ≤ (2 / (1 - Real.exp (-Real.pi * t₀ ^ 2))) * Real.exp (-Real.pi * t ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv_le (Real.exp_nonneg _)

private lemma pow_sub_one_le_mul_pow_pred (d : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    u ^ d - 1 ≤ (d : ℝ) * u ^ (d - 1) * (u - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ k =>
      have hstep : (k + 1 : ℝ) * u ^ k * (u - 1) ≤ (k + 1 : ℝ) * u ^ (k + 1) * (u - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_succ k)) (by positivity))
          (sub_nonneg.mpr hu)
      simp only [Nat.add_sub_cancel] at ih ⊢
      push_cast at ih
      have ih' := ih.trans hstep
      calc
        u ^ (k + 2) - 1 = (u ^ (k + 1) - 1) + u ^ (k + 1) * (u - 1) := by ring
        _ ≤ (k + 1 : ℝ) * u ^ (k + 1) * (u - 1) + u ^ (k + 1) * (u - 1) := add_le_add_left ih' _
        _ = ((k + 2 : ℕ) : ℝ) * u ^ (k + 1) * (u - 1) := by
            push_cast
            ring

/-- Multi-dimensional nonzero lattice exponential decay `Θ_d(t) - 1 = O_{d, t₀}(exp(-π t²))`
for `t ≥ t₀ > 0` (`\label{thm:us-ltb-exp-tail}`). -/
theorem rankGaussianTheta_sub_one_le_exp_cutoff (d : ℕ) {t₀ t : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    rankGaussianTheta d t - 1 ≤
      (d : ℝ) * (1 + 1 / t₀) ^ (d - 1) *
        (2 / (1 - Real.exp (-Real.pi * t₀ ^ 2))) * Real.exp (-Real.pi * t ^ 2) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hu_top : oneDimGaussianTheta t ≤ 1 + 1 / t₀ :=
    (oneDimGaussianTheta_le_of_le ht₀ ht).trans (oneDimGaussianTheta_le_one_add_inv ht₀)
  have hpow := pow_le_pow_left₀ (oneDimGaussianTheta_nonneg t) hu_top (d - 1)
  have hsub_eq : oneDimGaussianTheta t - 1 = nonzeroGaussianTail t := by
    rw [oneDimGaussianTheta_eq_one_add_tail ht_pos.ne']
    ring
  rw [rankGaussianTheta_eq_pow]
  calc
    oneDimGaussianTheta t ^ d - 1
      ≤ (d : ℝ) * oneDimGaussianTheta t ^ (d - 1) * (oneDimGaussianTheta t - 1) :=
        pow_sub_one_le_mul_pow_pred d (one_le_oneDimGaussianTheta ht_pos.ne')
    _ = (d : ℝ) * oneDimGaussianTheta t ^ (d - 1) * nonzeroGaussianTail t := by rw [hsub_eq]
    _ ≤ (d : ℝ) * (1 + 1 / t₀) ^ (d - 1) *
          ((2 / (1 - Real.exp (-Real.pi * t₀ ^ 2))) * Real.exp (-Real.pi * t ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d))
          (nonzeroGaussianTail_le_exp_cutoff ht₀ ht) (nonzeroGaussianTail_nonneg t) (by positivity)
    _ = (d : ℝ) * (1 + 1 / t₀) ^ (d - 1) *
          (2 / (1 - Real.exp (-Real.pi * t₀ ^ 2))) * Real.exp (-Real.pi * t ^ 2) := by ring

/-! ### 3. Witt-Split Isotropic Torus Scaling and Weil's Theta Growth Theorem -/

/-- Factored Witt-split Levi torus Gaussian-theta majorant across `r` hyperbolic planes
(`[E : F] = 2`), anisotropic core rank `m₀`, and Siegel degree `n`
(`\label{def:us-ltb-witt-majorant}`). -/
def wittTorusThetaMajorant (r m₀ n : ℕ) (t : Fin r → ℝ) : ℝ :=
  rankGaussianTheta (2 * m₀ * n) 1 *
    ∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))

/-- Unfactored multidimensional infinite lattice Gaussian-theta series over the Witt-decomposed
Hermitian lattice `(ℤ^{2n})^r × ℤ^{2 m₀ n} × (ℤ^{2n})^r` (`\label{def:us-ltb-witt-majorant}`). -/
def wittLatticeThetaSeries (r m₀ n : ℕ) (t : Fin r → ℝ) : ℝ :=
  ∑' p : (Fin r → Fin (2 * n) → ℤ) × (Fin (2 * m₀ * n) → ℤ) × (Fin r → Fin (2 * n) → ℤ),
    Real.exp (-Real.pi * (
      (∑ i : Fin r, (t i)⁻¹ ^ 2 * ∑ j : Fin (2 * n), (p.1 i j : ℝ) ^ 2) +
      (∑ k : Fin (2 * m₀ * n), (p.2.1 k : ℝ) ^ 2) +
      (∑ i : Fin r, (t i) ^ 2 * ∑ j : Fin (2 * n), (p.2.2 i j : ℝ) ^ 2)))

/-- Definitional unfolding of `wittTorusThetaMajorant` (`\label{def:us-ltb-witt-majorant}`). -/
theorem wittTorusThetaMajorant_def (r m₀ n : ℕ) (t : Fin r → ℝ) :
    wittTorusThetaMajorant r m₀ n t =
      rankGaussianTheta (2 * m₀ * n) 1 *
        ∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)) := rfl

/-- Definitional unfolding of `wittLatticeThetaSeries` (`\label{def:us-ltb-witt-majorant}`). -/
theorem wittLatticeThetaSeries_def (r m₀ n : ℕ) (t : Fin r → ℝ) :
    wittLatticeThetaSeries r m₀ n t =
      ∑' p : (Fin r → Fin (2 * n) → ℤ) × (Fin (2 * m₀ * n) → ℤ) × (Fin r → Fin (2 * n) → ℤ),
        Real.exp (-Real.pi * (
          (∑ i : Fin r, (t i)⁻¹ ^ 2 * ∑ j : Fin (2 * n), (p.1 i j : ℝ) ^ 2) +
          (∑ k : Fin (2 * m₀ * n), (p.2.1 k : ℝ) ^ 2) +
          (∑ i : Fin r, (t i) ^ 2 * ∑ j : Fin (2 * n), (p.2.2 i j : ℝ) ^ 2))) := rfl

/-- On an anisotropic space (`r = 0`), `wittTorusThetaMajorant` is constant
(`\label{def:us-ltb-witt-majorant}`). -/
@[simp] theorem wittTorusThetaMajorant_zero_witt (m₀ n : ℕ) (t : Fin 0 → ℝ) :
    wittTorusThetaMajorant 0 m₀ n t = rankGaussianTheta (2 * m₀ * n) 1 := by
  simp [wittTorusThetaMajorant]

/-- Degree `n = 0` identity (`\label{def:us-ltb-witt-majorant}`). -/
@[simp] theorem wittTorusThetaMajorant_zero_deg (r m₀ : ℕ) (t : Fin r → ℝ) :
    wittTorusThetaMajorant r m₀ 0 t = 1 := by simp [wittTorusThetaMajorant]

/-- Sign invariance `t ↦ -t` of `wittTorusThetaMajorant` (`\label{def:us-ltb-witt-majorant}`). -/
@[simp] theorem wittTorusThetaMajorant_neg (r m₀ n : ℕ) (t : Fin r → ℝ) :
    wittTorusThetaMajorant r m₀ n (-t) = wittTorusThetaMajorant r m₀ n t := by
  simp only [wittTorusThetaMajorant, Pi.neg_apply, inv_neg, rankGaussianTheta_neg]

/-- Weyl inversion symmetry `tᵢ ↦ tᵢ⁻¹` (`\label{def:us-ltb-witt-majorant}`). -/
@[simp] theorem wittTorusThetaMajorant_inv (r m₀ n : ℕ) (t : Fin r → ℝ) :
    wittTorusThetaMajorant r m₀ n (fun i => (t i)⁻¹) = wittTorusThetaMajorant r m₀ n t := by
  simp only [wittTorusThetaMajorant, inv_inv]
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => mul_comm _ _)

private def isotropicPlaneEquiv (r d : ℕ) :
    ((Fin d → ℤ) × (Fin r → Fin d → ℤ)) ≃ (Fin (r + 1) → Fin d → ℤ) :=
  Fin.consEquiv (fun _ : Fin (r + 1) => Fin d → ℤ)

private lemma isotropic_plane_summable (r d : ℕ) {s : Fin r → ℝ} (hs : ∀ i, s i ≠ 0) :
    Summable (fun x : Fin r → Fin d → ℤ =>
      Real.exp (-Real.pi * ∑ i : Fin r, (s i) ^ 2 * ∑ j : Fin d, (x i j : ℝ) ^ 2)) := by
  induction r with
  | zero => exact Summable.of_finite
  | succ r ih =>
    rw [← (isotropicPlaneEquiv r d).summable_iff]
    have hprod := (summable_rankGaussian d (hs 0)).mul_of_nonneg (ih (fun i => hs i.succ))
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    refine hprod.congr (fun p => ?_)
    simp only [Function.comp_apply, isotropicPlaneEquiv, Fin.consEquiv_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [← Real.exp_add]
    ring_nf

private lemma isotropic_plane_tsum_eq_prod (r d : ℕ) {s : Fin r → ℝ} (hs : ∀ i, s i ≠ 0) :
    (∑' x : Fin r → Fin d → ℤ,
      Real.exp (-Real.pi * ∑ i : Fin r, (s i) ^ 2 * ∑ j : Fin d, (x i j : ℝ) ^ 2)) =
        ∏ i : Fin r, rankGaussianTheta d (s i) := by
  induction r with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ r ih =>
    rw [← (isotropicPlaneEquiv r d).tsum_eq, Fin.prod_univ_succ]
    have hcongr :
        (∑' p : (Fin d → ℤ) × (Fin r → Fin d → ℤ),
          Real.exp (-Real.pi *
            ∑ i : Fin (r + 1), (s i) ^ 2 * ∑ j : Fin d, (isotropicPlaneEquiv r d p i j : ℝ) ^ 2)) =
        ∑' p : (Fin d → ℤ) × (Fin r → Fin d → ℤ),
          Real.exp (-Real.pi * (s 0) ^ 2 * ∑ j : Fin d, (p.1 j : ℝ) ^ 2) *
            Real.exp (-Real.pi * ∑ i : Fin r, (s i.succ) ^ 2 * ∑ j : Fin d, (p.2 i j : ℝ) ^ 2) := by
      refine tsum_congr (fun p => ?_)
      simp only [isotropicPlaneEquiv, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      rw [← Real.exp_add]
      ring_nf
    rw [hcongr, tsum_prod_mul_of_nonneg (summable_rankGaussian d (hs 0))
      (isotropic_plane_summable r d (fun i => hs i.succ))
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _), ih (fun i => hs i.succ)]
    rfl

/-- Full multidimensional Fubini factorization `wittLatticeThetaSeries r m₀ n t =
wittTorusThetaMajorant r m₀ n t` whenever `∀ i, t i ≠ 0` (`\label{prop:us-ltb-witt-fubini}`). -/
theorem wittLatticeThetaSeries_eq_majorant (r m₀ n : ℕ) {t : Fin r → ℝ} (ht : ∀ i, t i ≠ 0) :
    wittLatticeThetaSeries r m₀ n t = wittTorusThetaMajorant r m₀ n t := by
  have ht_inv : ∀ i, (t i)⁻¹ ≠ 0 := fun i => inv_ne_zero (ht i)
  let fMinus : (Fin r → Fin (2 * n) → ℤ) → ℝ := fun x =>
    Real.exp (-Real.pi * ∑ i : Fin r, (t i)⁻¹ ^ 2 * ∑ j : Fin (2 * n), (x i j : ℝ) ^ 2)
  let fCore : (Fin (2 * m₀ * n) → ℤ) → ℝ := fun x₀ =>
    Real.exp (-Real.pi * (1 : ℝ) ^ 2 * ∑ k : Fin (2 * m₀ * n), (x₀ k : ℝ) ^ 2)
  let fPlus : (Fin r → Fin (2 * n) → ℤ) → ℝ := fun y =>
    Real.exp (-Real.pi * ∑ i : Fin r, (t i) ^ 2 * ∑ j : Fin (2 * n), (y i j : ℝ) ^ 2)
  have hsMinus : Summable fMinus := isotropic_plane_summable r (2 * n) ht_inv
  have hsCore : Summable fCore := summable_rankGaussian (2 * m₀ * n) one_ne_zero
  have hsPlus : Summable fPlus := isotropic_plane_summable r (2 * n) ht
  have hsCorePlus := hsCore.mul_of_nonneg hsPlus
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hcongr : wittLatticeThetaSeries r m₀ n t =
      ∑' p : (Fin r → Fin (2 * n) → ℤ) ×
          ((Fin (2 * m₀ * n) → ℤ) × (Fin r → Fin (2 * n) → ℤ)),
        fMinus p.1 * (fCore p.2.1 * fPlus p.2.2) := by
    rw [wittLatticeThetaSeries]
    refine tsum_congr (fun p => ?_)
    simp only [fMinus, fCore, fPlus]
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hcongr, tsum_prod_mul_of_nonneg hsMinus hsCorePlus (fun _ => Real.exp_nonneg _)
      (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
    tsum_prod_mul_of_nonneg hsCore hsPlus (fun _ => Real.exp_nonneg _)
      (fun _ => Real.exp_nonneg _)]
  have hM : (∑' x, fMinus x) = ∏ i : Fin r, rankGaussianTheta (2 * n) (t i)⁻¹ :=
    isotropic_plane_tsum_eq_prod r (2 * n) ht_inv
  have hP : (∑' y, fPlus y) = ∏ i : Fin r, rankGaussianTheta (2 * n) (t i) :=
    isotropic_plane_tsum_eq_prod r (2 * n) ht
  have hC : (∑' x₀, fCore x₀) = rankGaussianTheta (2 * m₀ * n) 1 := rfl
  rw [hM, hC, hP, wittTorusThetaMajorant, Finset.prod_mul_distrib]
  ring

/-- Nonnegativity of `wittTorusThetaMajorant` (`\label{prop:us-ltb-witt-fubini}`). -/
theorem wittTorusThetaMajorant_nonneg (r m₀ n : ℕ) (t : Fin r → ℝ) :
    0 ≤ wittTorusThetaMajorant r m₀ n t := by
  rw [wittTorusThetaMajorant]
  refine mul_nonneg (rankGaussianTheta_nonneg _ 1) (Finset.prod_nonneg (fun _ _ => ?_))
  exact mul_nonneg (rankGaussianTheta_nonneg _ _) (rankGaussianTheta_nonneg _ _)

/-- Origin lower bound `1 ≤ wittTorusThetaMajorant` (`\label{prop:us-ltb-witt-fubini}`). -/
theorem one_le_wittTorusThetaMajorant (r m₀ n : ℕ) {t : Fin r → ℝ} (ht : ∀ i, t i ≠ 0) :
    1 ≤ wittTorusThetaMajorant r m₀ n t := by
  rw [wittTorusThetaMajorant]
  have hcore := one_le_rankGaussianTheta (2 * m₀ * n) one_ne_zero
  have hprod : 1 ≤ ∏ i : Fin r,
      (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)) := by
    refine Finset.one_le_prod₀ (fun i _ => ?_)
    nlinarith [one_le_rankGaussianTheta (2 * n) (inv_ne_zero (ht i)),
      one_le_rankGaussianTheta (2 * n) (ht i)]
  nlinarith

/-- **Weil Torus Growth Theorem**: for `t₀ > 0` and `∀ i, t₀ ≤ t i`,
`wittTorusThetaMajorant r m₀ n t ≤ 2^(2 m₀ n) * (1 + 1 / t₀)^(4 r n) * ∏ i, (t i)^(2 n)`
(`\label{thm:us-ltb-weil-torus-upper}`). -/
theorem wittTorusThetaMajorant_le_cutoff_prod (r m₀ n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {t : Fin r → ℝ} (ht : ∀ i, t₀ ≤ t i) :
    wittTorusThetaMajorant r m₀ n t ≤
      (2 : ℝ) ^ (2 * m₀ * n) * (1 + 1 / t₀) ^ (4 * r * n) * ∏ i : Fin r, (t i) ^ (2 * n) := by
  have hcore : rankGaussianTheta (2 * m₀ * n) 1 ≤ (2 : ℝ) ^ (2 * m₀ * n) :=
    (rankGaussianTheta_le_one_add_inv_pow (2 * m₀ * n) zero_lt_one).trans (by norm_num)
  have hfactor : ∀ i : Fin r,
      rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i) ≤
        (1 + 1 / t₀) ^ (4 * n) * (t i) ^ (2 * n) := by
    intro i
    have hti : 0 < t i := ht₀.trans_le (ht i)
    have hminus1 : rankGaussianTheta (2 * n) (t i)⁻¹ ≤ (1 + t i) ^ (2 * n) := by
      simpa [one_div, inv_inv] using rankGaussianTheta_le_one_add_inv_pow (2 * n) (inv_pos.mpr hti)
    have hlin_ti : 1 + t i ≤ (1 + 1 / t₀) * t i := by
      have hdiv : 1 ≤ t i / t₀ := (one_le_div ht₀).mpr (ht i)
      have hrew : (1 + 1 / t₀) * t i = t i + t i / t₀ := by ring
      linarith
    have hminus :
        rankGaussianTheta (2 * n) (t i)⁻¹ ≤ (1 + 1 / t₀) ^ (2 * n) * (t i) ^ (2 * n) := by
      have hm2 := pow_le_pow_left₀ (by positivity) hlin_ti (2 * n)
      rw [mul_pow] at hm2
      exact hminus1.trans hm2
    have hplus : rankGaussianTheta (2 * n) (t i) ≤ (1 + 1 / t₀) ^ (2 * n) :=
      (rankGaussianTheta_le_of_le (2 * n) ht₀ (ht i)).trans
        (rankGaussianTheta_le_one_add_inv_pow (2 * n) ht₀)
    calc
      rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)
        ≤ ((1 + 1 / t₀) ^ (2 * n) * (t i) ^ (2 * n)) * (1 + 1 / t₀) ^ (2 * n) :=
          mul_le_mul hminus hplus (rankGaussianTheta_nonneg _ _) (by positivity)
      _ = (1 + 1 / t₀) ^ (4 * n) * (t i) ^ (2 * n) := by
          have hexp : 2 * n + 2 * n = 4 * n := by omega
          rw [mul_right_comm, ← pow_add, hexp]
  have hprod :
      (∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))) ≤
        (1 + 1 / t₀) ^ (4 * r * n) * ∏ i : Fin r, (t i) ^ (2 * n) := by
    calc
      (∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)))
        ≤ ∏ i : Fin r, ((1 + 1 / t₀) ^ (4 * n) * (t i) ^ (2 * n)) :=
          Finset.prod_le_prod₀
            (fun _ _ => mul_nonneg (rankGaussianTheta_nonneg _ _) (rankGaussianTheta_nonneg _ _))
            (fun i _ => hfactor i)
      _ = (1 + 1 / t₀) ^ (4 * r * n) * ∏ i : Fin r, (t i) ^ (2 * n) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul]
          have hexp : 4 * n * r = 4 * r * n := by ring
          rw [hexp]
  rw [wittTorusThetaMajorant]
  calc
    rankGaussianTheta (2 * m₀ * n) 1 *
        ∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i))
      ≤ (2 : ℝ) ^ (2 * m₀ * n) * ((1 + 1 / t₀) ^ (4 * r * n) * ∏ i : Fin r, (t i) ^ (2 * n)) :=
        mul_le_mul hcore hprod
          (Finset.prod_nonneg (fun _ _ =>
            mul_nonneg (rankGaussianTheta_nonneg _ _) (rankGaussianTheta_nonneg _ _)))
          (by positivity)
    _ = (2 : ℝ) ^ (2 * m₀ * n) * (1 + 1 / t₀) ^ (4 * r * n) * ∏ i : Fin r, (t i) ^ (2 * n) := by
        ring

/-- Full lattice theta series moderation bound (`\label{thm:us-ltb-weil-torus-upper}`). -/
theorem wittLatticeThetaSeries_le_cutoff_prod (r m₀ n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {t : Fin r → ℝ} (ht : ∀ i, t₀ ≤ t i) :
    wittLatticeThetaSeries r m₀ n t ≤
      (2 : ℝ) ^ (2 * m₀ * n) * (1 + 1 / t₀) ^ (4 * r * n) * ∏ i : Fin r, (t i) ^ (2 * n) := by
  rw [wittLatticeThetaSeries_eq_majorant r m₀ n (fun i => (ht₀.trans_le (ht i)).ne')]
  exact wittTorusThetaMajorant_le_cutoff_prod r m₀ n ht₀ ht

/-- **Sharp Cusp Lower Bound**: `(1 / 2)^(2 r n) * ∏ i, (t i)^(2 n) ≤ wittTorusThetaMajorant`
(`\label{thm:us-ltb-weil-torus-lower}`). -/
theorem cutoff_prod_le_wittTorusThetaMajorant (r m₀ n : ℕ) {t : Fin r → ℝ} (ht : ∀ i, 0 < t i) :
    (1 / 2 : ℝ) ^ (2 * r * n) * (∏ i : Fin r, (t i) ^ (2 * n)) ≤
      wittTorusThetaMajorant r m₀ n t := by
  have hcore := one_le_rankGaussianTheta (2 * m₀ * n) one_ne_zero
  have hfactor : ∀ i : Fin r, (1 / 2 : ℝ) ^ (2 * n) * (t i) ^ (2 * n) ≤
      rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i) := by
    intro i
    have hti : 0 < t i := ht i
    have hlow := one_div_two_mul_pow_le_rankGaussianTheta (2 * n) (inv_pos.mpr hti)
    have halg : (1 / (2 * (t i)⁻¹)) ^ (2 * n) = (1 / 2 : ℝ) ^ (2 * n) * (t i) ^ (2 * n) := by
      rw [← mul_pow]
      congr 1
      field_simp [hti.ne']
    rw [halg] at hlow
    calc
      (1 / 2 : ℝ) ^ (2 * n) * (t i) ^ (2 * n)
        = ((1 / 2 : ℝ) ^ (2 * n) * (t i) ^ (2 * n)) * 1 := (mul_one _).symm
      _ ≤ rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i) :=
          mul_le_mul hlow (one_le_rankGaussianTheta (2 * n) hti.ne')
            zero_le_one (rankGaussianTheta_nonneg _ _)
  have hprod : (1 / 2 : ℝ) ^ (2 * r * n) * (∏ i : Fin r, (t i) ^ (2 * n)) ≤
      ∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)) := by
    have hp := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (by positivity) (pow_nonneg (ht i).le _)) (fun i _ => hfactor i)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul] at hp
    have hexp : 2 * n * r = 2 * r * n := by ring
    rwa [hexp] at hp
  rw [wittTorusThetaMajorant]
  calc
    (1 / 2 : ℝ) ^ (2 * r * n) * (∏ i : Fin r, (t i) ^ (2 * n))
      = 1 * ((1 / 2 : ℝ) ^ (2 * r * n) * (∏ i : Fin r, (t i) ^ (2 * n))) := (one_mul _).symm
    _ ≤ rankGaussianTheta (2 * m₀ * n) 1 *
          ∏ i : Fin r, (rankGaussianTheta (2 * n) (t i)⁻¹ * rankGaussianTheta (2 * n) (t i)) :=
        mul_le_mul hcore hprod
          (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => pow_nonneg (ht i).le _)))
          (rankGaussianTheta_nonneg _ 1)

/-- Combined two-sided polynomial growth equivalence (`\label{thm:us-ltb-weil-torus-lower}`). -/
theorem exists_wittTorusThetaMajorant_growth_bounds (r m₀ n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C_min > 0, ∃ C_maj > 0, ∀ t : Fin r → ℝ, (∀ i, t₀ ≤ t i) →
      C_min * (∏ i : Fin r, (t i) ^ (2 * n)) ≤ wittTorusThetaMajorant r m₀ n t ∧
        wittTorusThetaMajorant r m₀ n t ≤ C_maj * (∏ i : Fin r, (t i) ^ (2 * n)) :=
  ⟨(1 / 2 : ℝ) ^ (2 * r * n), by positivity,
    (2 : ℝ) ^ (2 * m₀ * n) * (1 + 1 / t₀) ^ (4 * r * n), by positivity,
    fun t ht => ⟨cutoff_prod_le_wittTorusThetaMajorant r m₀ n (fun i => ht₀.trans_le (ht i)),
      wittTorusThetaMajorant_le_cutoff_prod r m₀ n ht₀ ht⟩⟩

/-! ### 4. Concrete Unitary Lattice Witnesses and Cusp Divergence Sharpness -/

/-- Concrete enclosure `1 < θ₁(1) ≤ 2` (`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem oneDimGaussianTheta_witness_unit :
    1 < oneDimGaussianTheta 1 ∧ oneDimGaussianTheta 1 ≤ 2 :=
  ⟨one_lt_oneDimGaussianTheta one_ne_zero,
    (oneDimGaussianTheta_le_one_add_inv zero_lt_one).trans (by norm_num)⟩

/-- Concrete cusp enclosure `2 ≤ θ₁(1 / 4) ≤ 5` (`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem oneDimGaussianTheta_witness_quarter :
    2 ≤ oneDimGaussianTheta (1 / 4) ∧ oneDimGaussianTheta (1 / 4) ≤ 5 := by
  have ht : (0 : ℝ) < 1 / 4 := by norm_num
  exact ⟨le_trans (by norm_num) (one_div_two_mul_le_oneDimGaussianTheta ht),
    (oneDimGaussianTheta_le_one_add_inv ht).trans (by norm_num)⟩

/-- Concrete enclosure `0 < θ₁^{≠0}(1) ≤ 1` (`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem nonzeroGaussianTail_witness_unit :
    0 < nonzeroGaussianTail 1 ∧ nonzeroGaussianTail 1 ≤ 1 :=
  ⟨nonzeroGaussianTail_pos one_ne_zero,
    (nonzeroGaussianTail_le_inv zero_lt_one).trans (by norm_num)⟩

/-- Concrete enclosure `0 < θ₁^{≠0}(2) ≤ 1 / 2` (`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem nonzeroGaussianTail_witness_two :
    0 < nonzeroGaussianTail 2 ∧ nonzeroGaussianTail 2 ≤ 1 / 2 :=
  ⟨nonzeroGaussianTail_pos two_ne_zero, nonzeroGaussianTail_le_inv zero_lt_two⟩

/-- Concrete enclosure `1 < Θ₂(1) ≤ 4` (`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem rankGaussianTheta_witness_quad :
    1 < rankGaussianTheta 2 1 ∧ rankGaussianTheta 2 1 ≤ 4 := by
  rw [rankGaussianTheta_eq_pow]
  have h1 := one_lt_oneDimGaussianTheta (t := 1) one_ne_zero
  have h2 := oneDimGaussianTheta_witness_unit.2
  exact ⟨by nlinarith, by nlinarith [oneDimGaussianTheta_nonneg 1]⟩

/-- Concrete enclosure `16 ≤ Θ₄(1 / 4) ≤ 625` (`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem rankGaussianTheta_witness_dim_four :
    16 ≤ rankGaussianTheta 4 (1 / 4) ∧ rankGaussianTheta 4 (1 / 4) ≤ 625 := by
  have ht : (0 : ℝ) < 1 / 4 := by norm_num
  exact ⟨le_trans (by norm_num) (one_div_two_mul_pow_le_rankGaussianTheta 4 ht),
    (rankGaussianTheta_le_one_add_inv_pow 4 ht).trans (by norm_num)⟩

/-- Concrete witness for quasi-split signature `U(2, 1)` (`r = 1, m₀ = 1, n = 1`) at `t = (2)`
(`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem wittTorusThetaMajorant_witness_u21 :
    1 ≤ wittTorusThetaMajorant 1 1 1 (fun _ => 2) ∧
      wittTorusThetaMajorant 1 1 1 (fun _ => 2) ≤ 81 := by
  refine ⟨?_, ?_⟩
  · have hlow := cutoff_prod_le_wittTorusThetaMajorant 1 1 1
      (t := fun _ => (2 : ℝ)) (fun _ => zero_lt_two)
    rw [Fin.prod_univ_one] at hlow
    exact le_trans (by norm_num) hlow
  · rw [wittTorusThetaMajorant, Fin.prod_univ_one]
    simp only [Nat.mul_one]
    have hc : rankGaussianTheta 2 1 ≤ 4 := rankGaussianTheta_witness_quad.2
    have hm : rankGaussianTheta 2 (2 : ℝ)⁻¹ ≤ 9 :=
      (rankGaussianTheta_le_one_add_inv_pow 2 (by norm_num)).trans (by norm_num)
    have hp : rankGaussianTheta 2 2 ≤ 9 / 4 :=
      (rankGaussianTheta_le_one_add_inv_pow 2 zero_lt_two).trans (by norm_num)
    have hmp : rankGaussianTheta 2 (2 : ℝ)⁻¹ * rankGaussianTheta 2 2 ≤ 81 / 4 := by
      nlinarith [rankGaussianTheta_nonneg 2 (2 : ℝ)⁻¹, rankGaussianTheta_nonneg 2 2]
    have hnn_mp := mul_nonneg (rankGaussianTheta_nonneg 2 (2 : ℝ)⁻¹) (rankGaussianTheta_nonneg 2 2)
    nlinarith [rankGaussianTheta_nonneg 2 1]

/-- Concrete witness for split signature `U(2, 2)` (`r = 2, m₀ = 0, n = 1`) at `t = ![2, 4]`
(`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem wittTorusThetaMajorant_witness_u22 :
    4 ≤ wittTorusThetaMajorant 2 0 1 ![2, 4] ∧
      wittTorusThetaMajorant 2 0 1 ![2, 4] ≤ 800 := by
  have ht_pos : ∀ i : Fin 2, 0 < (![2, 4] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · norm_num
    · norm_num
  refine ⟨?_, ?_⟩
  · have hlow := cutoff_prod_le_wittTorusThetaMajorant 2 0 1 ht_pos
    rw [Fin.prod_univ_two] at hlow
    exact le_trans (by norm_num) hlow
  · rw [wittTorusThetaMajorant, Fin.prod_univ_two]
    simp only [Nat.mul_zero, Nat.mul_one, rankGaussianTheta_zero_rank, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm0 : rankGaussianTheta 2 (2 : ℝ)⁻¹ ≤ 9 :=
      (rankGaussianTheta_le_one_add_inv_pow 2 (by norm_num)).trans (by norm_num)
    have hp0 : rankGaussianTheta 2 2 ≤ 9 / 4 :=
      (rankGaussianTheta_le_one_add_inv_pow 2 zero_lt_two).trans (by norm_num)
    have hm1 : rankGaussianTheta 2 (4 : ℝ)⁻¹ ≤ 25 :=
      (rankGaussianTheta_le_one_add_inv_pow 2 (by norm_num)).trans (by norm_num)
    have hp1 : rankGaussianTheta 2 4 ≤ 25 / 16 :=
      (rankGaussianTheta_le_one_add_inv_pow 2 (by norm_num)).trans (by norm_num)
    have hf0 : rankGaussianTheta 2 (2 : ℝ)⁻¹ * rankGaussianTheta 2 2 ≤ 81 / 4 := by
      nlinarith [rankGaussianTheta_nonneg 2 (2 : ℝ)⁻¹, rankGaussianTheta_nonneg 2 2]
    have hf1 : rankGaussianTheta 2 (4 : ℝ)⁻¹ * rankGaussianTheta 2 4 ≤ 625 / 16 := by
      nlinarith [rankGaussianTheta_nonneg 2 (4 : ℝ)⁻¹, rankGaussianTheta_nonneg 2 4]
    have hnn0 := mul_nonneg (rankGaussianTheta_nonneg 2 (2 : ℝ)⁻¹) (rankGaussianTheta_nonneg 2 2)
    have hnn1 := mul_nonneg (rankGaussianTheta_nonneg 2 (4 : ℝ)⁻¹) (rankGaussianTheta_nonneg 2 4)
    nlinarith

/-- Concrete witness for `wittLatticeThetaSeries 1 1 1` in signature `U(2, 1)`
(`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem wittLatticeThetaSeries_witness_u21 :
    1 ≤ wittLatticeThetaSeries 1 1 1 (fun _ => 2) ∧
      wittLatticeThetaSeries 1 1 1 (fun _ => 2) ≤ 81 := by
  rw [wittLatticeThetaSeries_eq_majorant 1 1 1 (fun _ => two_ne_zero)]
  exact wittTorusThetaMajorant_witness_u21

/-- Concrete witness for `wittLatticeThetaSeries` on anisotropic `U(2, 0)` (`r = 0, m₀ = 2, n = 1`)
(`\label{prop:us-ltb-concrete-witnesses}`). -/
theorem wittLatticeThetaSeries_witness_anisotropic :
    1 ≤ wittLatticeThetaSeries 0 2 1 Fin.elim0 ∧
      wittLatticeThetaSeries 0 2 1 Fin.elim0 ≤ 16 := by
  rw [wittLatticeThetaSeries_eq_majorant 0 2 1 (fun i => Fin.elim0 i),
    wittTorusThetaMajorant_zero_witt]
  exact ⟨one_le_rankGaussianTheta 4 one_ne_zero,
    (rankGaussianTheta_le_one_add_inv_pow 4 zero_lt_one).trans (by norm_num)⟩

/-- **Cusp Singularity Theorem**: `oneDimGaussianTheta` has no uniform upper bound on `(0, ∞)`
(`\label{thm:us-ltb-unbounded-sharpness}`). -/
theorem not_exists_upper_bound_oneDimGaussianTheta :
    ¬ ∃ B : ℝ, ∀ t > 0, oneDimGaussianTheta t ≤ B := by
  rintro ⟨B, hB⟩
  let M : ℝ := max B 1 + 1
  have hM_pos : 0 < M := by linarith [le_max_right B 1]
  let t : ℝ := 1 / (2 * M)
  have ht_pos : 0 < t := by positivity
  have hlow : M ≤ oneDimGaussianTheta t := by
    have hb := one_div_two_mul_le_oneDimGaussianTheta ht_pos
    have halg : 1 / (2 * t) = M := by
      dsimp [t]
      field_simp [hM_pos.ne']
    rwa [halg] at hb
  linarith [hB t ht_pos, le_max_left B 1]

/-- **Necessity of the Polynomial Torus Growth Factor**: when `r ≥ 1` and `n ≥ 1`,
`wittTorusThetaMajorant r m₀ n` is unbounded on `{t | ∀ i, t₀ ≤ t i}`
(`\label{thm:us-ltb-unbounded-sharpness}`). -/
theorem not_exists_uniform_bound_wittTorusThetaMajorant {r m₀ n : ℕ}
    (hr : 0 < r) (hn : 0 < n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ¬ ∃ B : ℝ, ∀ t : Fin r → ℝ, (∀ i, t₀ ≤ t i) → wittTorusThetaMajorant r m₀ n t ≤ B := by
  rintro ⟨B, hB⟩
  let i₀ : Fin r := ⟨0, hr⟩
  let c : ℝ := max t₀ 2
  let T : ℝ := max c (2 * (|B| + 1))
  let t : Fin r → ℝ := Function.update (fun _ : Fin r => c) i₀ T
  have ht_cut : ∀ i : Fin r, t₀ ≤ t i := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [t, Function.update_self]
      exact (le_max_left t₀ 2).trans (le_max_left c (2 * (|B| + 1)))
    · simp only [t, Function.update_of_ne hi]
      exact le_max_left t₀ 2
  have hlow := cutoff_prod_le_wittTorusThetaMajorant r m₀ n (fun i => ht₀.trans_le (ht_cut i))
  have hprod_rewrite : (1 / 2 : ℝ) ^ (2 * r * n) * (∏ i : Fin r, (t i) ^ (2 * n)) =
      ∏ i : Fin r, (t i / 2) ^ (2 * n) := by
    have hrhs : (∏ i : Fin r, (t i / 2) ^ (2 * n)) =
        (∏ i : Fin r, (1 / 2 : ℝ) ^ (2 * n)) * ∏ i : Fin r, (t i) ^ (2 * n) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← mul_pow]
      ring_nf
    rw [hrhs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hexp : 2 * n * r = 2 * r * n := by ring
    rw [hexp]
  rw [hprod_rewrite] at hlow
  have herase_ge : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (t i / 2) ^ (2 * n) := by
    refine Finset.one_le_prod₀ (fun i hi => ?_)
    simp only [t, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    exact one_le_pow₀ (by linarith [le_max_right t₀ 2])
  have hsingle : (T / 2) ^ (2 * n) ≤ ∏ i : Fin r, (t i / 2) ^ (2 * n) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [t, Function.update_self]
    have hc2 : 2 ≤ T := (le_max_right t₀ 2).trans (le_max_left c (2 * (|B| + 1)))
    calc
      (T / 2) ^ (2 * n) = (T / 2) ^ (2 * n) * 1 := (mul_one _).symm
      _ ≤ (T / 2) ^ (2 * n) * ∏ i ∈ Finset.univ.erase i₀, (t i / 2) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left herase_ge (pow_nonneg (by linarith) _)
  have hc2 : 2 ≤ T := (le_max_right t₀ 2).trans (le_max_left c (2 * (|B| + 1)))
  have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ T / 2) (by omega : 1 ≤ 2 * n)
  linarith [pow_one (T / 2), le_max_right c (2 * (|B| + 1)), hB t ht_cut, le_abs_self B]

end UnitaryShimura.LatticeThetaBound
