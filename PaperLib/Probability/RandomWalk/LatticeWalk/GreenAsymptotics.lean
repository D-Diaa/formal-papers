/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Probability.RandomWalk.LatticeWalk.EdgeworthExpansion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Uchiyama's Green Function Asymptotic Expansion on `ℤᵈ`

We establish the fourth-order asymptotic expansion of the simple symmetric random walk Green
function `latticeGreen d x` (and equivalently `greenFun (SimpleGraph.latticeGraph d).srwMatrix x 0`)
on `ℤᵈ` for all dimensions `3 ≤ d` (Uchiyama 1998):

`G(x) = C_1(d) / |x|^(d - 2) +`
`  C_2(d) * (∑ j, (x_j / |x|)^4 - 3 / (d + 2)) / |x|^d + O(|x|^{-(d + 2)})`,

together with its decay at infinity (`Filter.Tendsto (latticeGreen d) Filter.cofinite (𝓝 0)`) and
properness on compact subsets of `(0, ∞)`.

## Main declarations

- `TauCeti.Probability.latticeGreenLeadingConst`, `TauCeti.Probability.latticeGreenSecondConst`,
  `TauCeti.Probability.latticeGreenLeadingConst_pos`,
  `TauCeti.Probability.latticeGreenSecondConst_pos`: explicit Gamma-function constants in the
  leading `|x|^{-(d - 2)}` and anisotropic subleading `|x|^{-d}` terms, and their positivity for
  `3 ≤ d`.
- `TauCeti.Probability.latticeNormSq`, `TauCeti.Probability.latticeNorm`: squared Euclidean norm
  and Euclidean norm on `Fin d → ℤ`, with `simp`/`grind` API and finite-ball cardinality bounds.
- `TauCeti.Probability.latticeGreen_asymptotic_uchiyama`,
  `TauCeti.Probability.latticeGreen_asymptotic_uchiyama_isBigO`,
  `TauCeti.Probability.greenFun_srwMatrix_latticeGraph_asymptotic_uchiyama`:
  Uchiyama's fourth-order Green function asymptotic expansion for `latticeGreen d` (quantitative
  and `Asymptotics.IsBigO Filter.cofinite` forms) and direct bridge to
  `ProbabilityTheory.Kernel.greenFun (SimpleGraph.latticeGraph d).srwMatrix x 0`.
- `TauCeti.Probability.tendsto_latticeGreen_cofinite_zero`,
  `TauCeti.Probability.isProper_latticeGreen`: vanishing of `latticeGreen d` along `Filter.cofinite`
  and finiteness of preimages of compact subsets of `(0, ∞)`.
- `TauCeti.Probability.latticeGreenLeadingConst_three_pos`,
  `TauCeti.Probability.latticeGreenSecondConst_three_pos`,
  `TauCeti.Probability.latticeNorm_unit_three`: concrete witnesses in dimension `3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics ENNReal Finset Nat Real Topology

namespace TauCeti.Probability

/-! ### Constants and Euclidean Lattice Norm -/

section ConstantsAndNorm

/-- Leading constant `d * Γ(d / 2 - 1) / (2 * π ^ (d / 2))` in the `ℤᵈ` Green function asymptotic
expansion `G(x) ~ latticeGreenLeadingConst d / |x| ^ (d - 2)`. -/
def latticeGreenLeadingConst (d : ℕ) : ℝ :=
  (d : ℝ) * Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2))

/-- Definitional expansion of `latticeGreenLeadingConst`. -/
theorem latticeGreenLeadingConst_def (d : ℕ) :
    latticeGreenLeadingConst d =
      (d : ℝ) * Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2)) := (rfl)

/-- Subleading anisotropic constant `d ^ 2 * (d + 2) * Γ(d / 2) / (24 * π ^ (d / 2))` in the `ℤᵈ`
Green function asymptotic expansion. -/
def latticeGreenSecondConst (d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 * ((d : ℝ) + 2) * Real.Gamma ((d : ℝ) / 2) / (24 * Real.pi ^ ((d : ℝ) / 2))

/-- Definitional expansion of `latticeGreenSecondConst`. -/
theorem latticeGreenSecondConst_def (d : ℕ) :
    latticeGreenSecondConst d =
      (d : ℝ) ^ 2 * ((d : ℝ) + 2) * Real.Gamma ((d : ℝ) / 2) /
        (24 * Real.pi ^ ((d : ℝ) / 2)) := (rfl)

/-- Positivity of `latticeGreenLeadingConst d` for all `3 ≤ d`. -/
theorem latticeGreenLeadingConst_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < latticeGreenLeadingConst d := by
  rw [latticeGreenLeadingConst_def]
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- Positivity of `latticeGreenSecondConst d` for all `3 ≤ d`. -/
theorem latticeGreenSecondConst_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < latticeGreenSecondConst d := by
  rw [latticeGreenSecondConst_def]
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- Squared Euclidean norm `∑ j : Fin d, (x j : ℝ) ^ 2` of a lattice point `x : Fin d → ℤ`. -/
def latticeNormSq {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ j : Fin d, (x j : ℝ) ^ 2

/-- Definitional expansion of `latticeNormSq`. -/
theorem latticeNormSq_def {d : ℕ} (x : Fin d → ℤ) :
    latticeNormSq x = ∑ j : Fin d, (x j : ℝ) ^ 2 := (rfl)

/-- Nonnegativity of `latticeNormSq x`. -/
theorem latticeNormSq_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ latticeNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem latticeNormSq_zero (d : ℕ) : latticeNormSq (0 : Fin d → ℤ) = 0 := by
  simp [latticeNormSq_def]

@[simp, grind =]
theorem latticeNormSq_neg {d : ℕ} (x : Fin d → ℤ) : latticeNormSq (-x) = latticeNormSq x := by
  simp [latticeNormSq_def]

/-- `latticeNormSq x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem latticeNormSq_eq_zero {d : ℕ} {x : Fin d → ℤ} : latticeNormSq x = 0 ↔ x = 0 := by
  rw [latticeNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun j ↦ Int.cast_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j))),
    by rintro rfl j _; simp⟩

/-- Euclidean norm `Real.sqrt (latticeNormSq x)` of a lattice point `x : Fin d → ℤ`. -/
def latticeNorm {d : ℕ} (x : Fin d → ℤ) : ℝ := Real.sqrt (latticeNormSq x)

/-- Definitional expansion of `latticeNorm`. -/
theorem latticeNorm_def {d : ℕ} (x : Fin d → ℤ) :
    latticeNorm x = Real.sqrt (latticeNormSq x) := (rfl)

/-- Nonnegativity of `latticeNorm x`. -/
theorem latticeNorm_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ latticeNorm x := Real.sqrt_nonneg _

@[simp, grind =]
theorem latticeNorm_sq {d : ℕ} (x : Fin d → ℤ) : (latticeNorm x) ^ 2 = latticeNormSq x :=
  Real.sq_sqrt (latticeNormSq_nonneg x)

@[simp, grind =]
theorem latticeNorm_zero (d : ℕ) : latticeNorm (0 : Fin d → ℤ) = 0 := by simp [latticeNorm_def]

@[simp, grind =]
theorem latticeNorm_neg {d : ℕ} (x : Fin d → ℤ) : latticeNorm (-x) = latticeNorm x := by
  simp [latticeNorm_def]

/-- `latticeNorm x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem latticeNorm_eq_zero {d : ℕ} {x : Fin d → ℤ} : latticeNorm x = 0 ↔ x = 0 := by
  rw [latticeNorm_def, Real.sqrt_eq_zero (latticeNormSq_nonneg x), latticeNormSq_eq_zero]

/-- Strict positivity of `latticeNorm x` for `x ≠ 0`. -/
theorem latticeNorm_pos_of_ne_zero {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) : 0 < latticeNorm x :=
  lt_of_le_of_ne (latticeNorm_nonneg x) (Ne.symm (latticeNorm_eq_zero.not.mpr hx))

/-- Bounded balls in `latticeNorm` are finite subsets of `Fin d → ℤ`. -/
theorem finite_setOf_latticeNorm_le (d : ℕ) (R : ℝ) :
    {x : Fin d → ℤ | latticeNorm x ≤ R}.Finite := by
  let N : ℤ := max 0 ⌈R⌉
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-N) N).subset fun x hx j _ ↦ ?_
  have hR : 0 ≤ R := (latticeNorm_nonneg x).trans hx
  have hsq : (x j : ℝ) ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)).trans
      (by rw [← latticeNormSq_def, ← latticeNorm_sq]
          exact pow_le_pow_left₀ (latticeNorm_nonneg x) hx 2)
  have habs : |(x j : ℝ)| ≤ (N : ℝ) := by
    have h1 : |(x j : ℝ)| ≤ R := by
      have := sq_le_sq.mp (by simpa [sq_abs] using hsq); rwa [abs_of_nonneg hR] at this
    exact h1.trans ((Int.le_ceil R).trans (by exact_mod_cast le_max_right 0 ⌈R⌉))
  have hle := abs_le.mp habs
  exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

/-- For any `R : ℝ`, `R ≤ latticeNorm x` holds eventually along `Filter.cofinite`. -/
theorem eventually_le_latticeNorm_cofinite (d : ℕ) (R : ℝ) :
    ∀ᶠ x : Fin d → ℤ in Filter.cofinite, R ≤ latticeNorm x := by
  rw [Filter.eventually_cofinite]
  exact (finite_setOf_latticeNorm_le d R).subset fun x hx ↦ le_of_not_ge hx

end ConstantsAndNorm

/-! ### Exact Inverse-Gamma Integration and Tail Estimates -/

section GreenIntegralAsymptotics

private def uchiyamaApprox (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) +
    latticeGreenSecondConst d *
      ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) /
        (latticeNorm x) ^ d

private lemma rpow_neg_half_shift (d : ℕ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    s ^ (-((d : ℝ) / 2 + (k : ℝ))) = s ^ (-(d : ℝ) / 2) / s ^ k := by
  rw [eq_div_iff (pow_ne_zero k hs.ne'), ← Real.rpow_natCast s k, ← Real.rpow_add hs]
  congr 1; ring

private lemma setIntegral_add4 {s : Set ℝ} {f0 f1 f2 f3 : ℝ → ℝ}
    (h0 : IntegrableOn f0 s) (h1 : IntegrableOn f1 s)
    (h2 : IntegrableOn f2 s) (h3 : IntegrableOn f3 s) :
    ∫ x in s, (((f0 x + f1 x) + f2 x) + f3 x) =
      (((∫ x in s, f0 x) + ∫ x in s, f1 x) + ∫ x in s, f2 x) + ∫ x in s, f3 x := by
  have h01 : IntegrableOn (fun x ↦ f0 x + f1 x) s := h0.add h1
  have h012 : IntegrableOn (fun x ↦ (f0 x + f1 x) + f2 x) s := h01.add h2
  rw [integral_add h012 h3, integral_add h01 h2, integral_add h0 h1]

private lemma invGamma_int {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ c * (s ^ (-(a + 1)) * Real.exp (-(r / s)))) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr).const_mul c

private lemma latticeEdgeworthIntegrand_eq_sum {d : ℕ} (x : Fin d → ℤ) {s : ℝ} (hs : 0 < s) :
    let r := latticeNormSq x / 2; let c2pi := (2 * Real.pi) ^ (-(d : ℝ) / 2)
    latticeEdgeworthIntegrand d x s =
      c2pi * (s ^ (-((d : ℝ) / 2 - 1 + 1)) * Real.exp (-(r / s))) +
      (c2pi / 24 * ∑ j : Fin d, (x j : ℝ) ^ 4) *
        (s ^ (-((d : ℝ) / 2 + 2 + 1)) * Real.exp (-(r / s))) +
      (c2pi / 24 * (-6 * latticeNormSq x)) *
        (s ^ (-((d : ℝ) / 2 + 1 + 1)) * Real.exp (-(r / s))) +
      (c2pi / 24 * (3 * (d : ℝ))) * (s ^ (-((d : ℝ) / 2 + 1)) * Real.exp (-(r / s))) := by
  intro r c2pi; simp only [latticeEdgeworthIntegrand_def, hermite4_def, ← latticeNormSq_def, c2pi]
  have hsum :
      ∑ j : Fin d, (((x j : ℝ) / Real.sqrt s) ^ 4 - 6 * ((x j : ℝ) / Real.sqrt s) ^ 2 + 3) =
        (∑ j : Fin d, (x j : ℝ) ^ 4) / s ^ 2 - 6 * latticeNormSq x / s + 3 * (d : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hs.le,
      show Real.sqrt s ^ 4 = s ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs.le],
      ← Finset.sum_div, ← Finset.mul_sum, latticeNormSq_def]; ring
  rw [hsum, Real.mul_rpow Real.two_pi_pos.le hs.le,
    show Real.exp (-(r / s)) = Real.exp (-latticeNormSq x / (2 * s)) by dsimp [r]; congr 1; ring,
    show s ^ (-((d : ℝ) / 2 - 1 + 1)) = s ^ (-(d : ℝ) / 2) by congr 1; ring,
    show s ^ (-((d : ℝ) / 2 + 2 + 1)) = s ^ (-(d : ℝ) / 2) / s ^ 3 by
      rw [← rpow_neg_half_shift d hs 3]; congr 1; push_cast; ring,
    show s ^ (-((d : ℝ) / 2 + 1 + 1)) = s ^ (-(d : ℝ) / 2) / s ^ 2 by
      rw [← rpow_neg_half_shift d hs 2]; congr 1; push_cast; ring,
    show s ^ (-((d : ℝ) / 2 + 1)) = s ^ (-(d : ℝ) / 2) / s by
      simpa using rpow_neg_half_shift d hs 1]
  field_simp [hs.ne']; ring

private lemma integrableOn_latticeEdgeworthIntegrand {d : ℕ} (hd : 3 ≤ d) {x : Fin d → ℤ}
    (hx : x ≠ 0) :
    IntegrableOn (latticeEdgeworthIntegrand d x) (Ioi 0) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  set r : ℝ := latticeNormSq x / 2; set c2pi : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hr : 0 < r := half_pos (by
    rw [← latticeNorm_sq]; exact pow_pos (latticeNorm_pos_of_ne_zero hx) 2)
  exact IntegrableOn.congr_fun
    ((((invGamma_int (a := (d : ℝ) / 2 - 1) (by linarith) hr c2pi).add
      (invGamma_int (a := (d : ℝ) / 2 + 2) (by linarith) hr _)).add
      (invGamma_int (a := (d : ℝ) / 2 + 1) (by linarith) hr _)).add
      (invGamma_int (a := (d : ℝ) / 2) (by linarith) hr _))
    (fun s (hs : 0 < s) ↦ (latticeEdgeworthIntegrand_eq_sum x hs).symm) measurableSet_Ioi

private lemma mul_integral_latticeEdgeworthIntegrand_eq {d : ℕ} (hd : 3 ≤ d) {x : Fin d → ℤ}
    (hx : x ≠ 0) :
    (d : ℝ) * ∫ s in Ioi (0 : ℝ), latticeEdgeworthIntegrand d x s = uchiyamaApprox d x := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  set R : ℝ := latticeNorm x; have hR : 0 < R := latticeNorm_pos_of_ne_zero hx
  set r : ℝ := latticeNormSq x / 2; set c2pi : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hr_eq : r = R ^ 2 / 2 := by dsimp [r, R]; rw [latticeNorm_sq]
  have hr : 0 < r := by rw [hr_eq]; positivity
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun s (hs : 0 < s) ↦ latticeEdgeworthIntegrand_eq_sum x hs),
    setIntegral_add4 (invGamma_int (a := (d : ℝ) / 2 - 1) (by linarith) hr c2pi)
      (invGamma_int (a := (d : ℝ) / 2 + 2) (by linarith) hr _)
      (invGamma_int (a := (d : ℝ) / 2 + 1) (by linarith) hr _)
      (invGamma_int (a := (d : ℝ) / 2) (by linarith) hr _)]
  simp only [integral_const_mul,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := (d : ℝ) / 2 - 1) (by linarith) hr,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := (d : ℝ) / 2 + 2) (by linarith) hr,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := (d : ℝ) / 2 + 1) (by linarith) hr,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := (d : ℝ) / 2) (by linarith) hr]
  have hrpow (k : ℤ) : (2 / R ^ 2) ^ ((d : ℝ) / 2 + (k : ℝ)) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ k / (R ^ d * R ^ (2 * k)) := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_intCast, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
      show (2 : ℕ) * ((d : ℝ) / 2 + (k : ℝ)) = (d : ℝ) + ((2 * k : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_add hR, Real.rpow_natCast, Real.rpow_intCast]
  have hG1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hG2 : Real.Gamma ((d : ℝ) / 2 + 2) =
      ((d : ℝ) / 2 + 1) * ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), hG1]; ring
  have hRd2 : R ^ (d - 2) = R ^ d / R ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hR.ne'), ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
  have hc2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, neg_div,
      Real.rpow_neg (by norm_num), Real.rpow_neg Real.pi_pos.le]
  dsimp only [c2pi]
  rw [show 1 / r = 2 / R ^ 2 by rw [hr_eq]; field_simp,
    show (2 / R ^ 2) ^ ((d : ℝ) / 2 - 1) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ)⁻¹ / (R ^ d * (R ^ 2)⁻¹) by
      simpa [sub_eq_add_neg, zpow_neg] using hrpow (-1),
    show (2 / R ^ 2) ^ ((d : ℝ) / 2 + 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * 4 / (R ^ d * R ^ 4) by
      simpa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] using hrpow 2,
    show (2 / R ^ 2) ^ ((d : ℝ) / 2 + 1) = (2 : ℝ) ^ ((d : ℝ) / 2) * 2 / (R ^ d * R ^ 2) by
      simpa using hrpow 1,
    show (2 / R ^ 2) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) / R ^ d by simpa using hrpow 0,
    hG2, hG1, hc2pi, uchiyamaApprox, latticeGreenLeadingConst_def, latticeGreenSecondConst_def,
    show ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 = (∑ j : Fin d, (x j : ℝ) ^ 4) / R ^ 4 by
      simp only [div_pow, ← Finset.sum_div, R],
    show latticeNormSq x = R ^ 2 by dsimp [R]; rw [latticeNorm_sq],
    show latticeNorm x = R from rfl, hRd2]
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2ne : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
  field_simp [hR.ne', hpi_ne, h2ne, hd2_ne]; ring

private lemma small_time_prod_tail {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin d → ℤ, 2 ≤ latticeNorm x →
      ∫ s in Ioc (0 : ℝ) ((latticeNorm x) ^ (2 - 1 / (d : ℝ))),
          ∏ j : Fin d, contSrw1D s (x j) ≤ C / (latticeNorm x) ^ (d + 2) := by
  have : NeZero d := ⟨by omega⟩
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  set a : ℝ := 1 / (4 * (d : ℝ)); have ha : 0 < a := by dsimp [a]; positivity
  set n : ℕ := d * (d + 4)
  refine ⟨(n ! : ℝ) / a ^ n, by positivity, fun x hR ↦ ?_⟩
  set R : ℝ := latticeNorm x
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  set s₀ : ℝ := R ^ (2 - 1 / (d : ℝ))
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hRpos _
  have hs₀_le : s₀ ≤ R ^ 2 := by
    rw [← Real.rpow_natCast R 2]
    refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
    have : 0 < 1 / (d : ℝ) := by positivity
    push_cast; linarith
  have hR_div_s₀ : R ^ 2 / s₀ = R ^ (1 / (d : ℝ)) := by
    dsimp [s₀]; rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hRpos]; congr 1; push_cast; ring
  have hR1d_le : R ^ (1 / (d : ℝ)) ≤ R := by
    conv_rhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hpt (s : ℝ) (hs : s ∈ Ioc 0 s₀) :
      ∏ j : Fin d, contSrw1D s (x j) ≤ Real.exp (-a * R ^ (1 / (d : ℝ))) := by
    have hs_pos : 0 < s := hs.1
    refine (contSrw_prod_le_exp hs_pos x).trans (Real.exp_le_exp.mpr ?_)
    rw [← latticeNormSq_def, ← latticeNorm_sq x]
    have h1 : a * R ^ (1 / (d : ℝ)) ≤ R ^ 2 / (4 * (d : ℝ) * s) := by
      rw [← hR_div_s₀, show a * (R ^ 2 / s₀) = R ^ 2 / (4 * (d : ℝ) * s₀) by dsimp [a]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact hs.2)
    have h2 : a * R ^ (1 / (d : ℝ)) ≤ Real.sqrt (R ^ 2 / (d : ℝ)) / 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hRpos.le]
      have : Real.sqrt (d : ℝ) ≤ 2 * (d : ℝ) :=
        (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      calc a * R ^ (1 / (d : ℝ)) ≤ a * R := mul_le_mul_of_nonneg_left hR1d_le ha.le
        _ = R / (2 * (2 * (d : ℝ))) := by dsimp [a]; ring
        _ ≤ R / (2 * Real.sqrt (d : ℝ)) :=
            div_le_div_of_nonneg_left hRpos.le (by positivity) (by linarith)
        _ = R / Real.sqrt (d : ℝ) / 2 := by ring
    linarith [le_min h1 h2]
  refine (setIntegral_mono_on ((integrableOn_prod_contSrw1D hd x).mono_set Ioc_subset_Ioi_self)
    (integrableOn_const (by simp)) measurableSet_Ioc hpt).trans ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hs₀_pos.le, smul_eq_mul]
  have hexp := exp_neg_mul_rpow_le ha n (Real.rpow_pos_of_pos hRpos (1 / (d : ℝ)))
  rw [← Real.rpow_mul hRpos.le, show 1 / (d : ℝ) * -(n : ℝ) = -((d + 4 : ℕ) : ℝ) by
    dsimp [n]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]] at hexp
  exact (mul_le_mul hs₀_le hexp (Real.exp_pos _).le (by positivity)).trans_eq (by
    rw [show R ^ 2 * ((n ! : ℝ) / a ^ n * R ^ (-((d + 4 : ℕ) : ℝ))) =
      (n ! : ℝ) / a ^ n * (R ^ (2 : ℝ) * R ^ (-((d + 4 : ℕ) : ℝ))) by rw [Real.rpow_two]; ring,
      ← Real.rpow_add hRpos,
      show (2 : ℝ) + -((d + 4 : ℕ) : ℝ) = -((d + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hRpos.le, Real.rpow_natCast]; ring)

private lemma inv_gamma_r4_le {R a : ℝ} (hR : 1 ≤ R) (ha : 0 < a) {k : ℕ} (hk : (k : ℝ) ≤ a) :
    R ^ (2 * k) * ∫ s in Ioi (0 : ℝ), s ^ (-(a + 1)) * Real.exp (-(R ^ 2 / 4 / s)) ≤
      (4 : ℝ) ^ a * Real.Gamma a := by
  have hRpos : 0 < R := by linarith
  have hr4 : 0 < R ^ 2 / 4 := by positivity
  rw [TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr4,
    show 1 / (R ^ 2 / 4) = 4 / R ^ 2 by field_simp,
    Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast R 2, ← Real.rpow_mul hRpos.le,
    show R ^ (2 * k) * ((4 : ℝ) ^ a / R ^ ((2 : ℕ) * a) * Real.Gamma a) =
      (4 : ℝ) ^ a * Real.Gamma a * (R ^ ((2 * k : ℕ) : ℝ) * R ^ (-((2 : ℕ) * a))) by
        rw [Real.rpow_natCast, Real.rpow_neg hRpos.le]; ring,
    ← Real.rpow_add hRpos]
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos ha).le)
    (Real.rpow_le_one_of_one_le_of_nonpos hR (by push_cast; linarith))

private lemma small_time_main_tail {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin d → ℤ, 2 ≤ latticeNorm x →
      |∫ s in Ioc (0 : ℝ) ((latticeNorm x) ^ (2 - 1 / (d : ℝ))),
          latticeEdgeworthIntegrand d x s| ≤
        C / (latticeNorm x) ^ (d + 2) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  set n : ℕ := d * (d + 2)
  set K : ℝ := (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2 - 1) +
    (4 : ℝ) ^ ((d : ℝ) / 2 + 2) * Real.Gamma ((d : ℝ) / 2 + 2) +
    6 * ((4 : ℝ) ^ ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1)) +
    3 * (d : ℝ) * ((4 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))
  have hK_pos : 0 < K := by
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < (d : ℝ) / 2 - 1)
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < (d : ℝ) / 2 + 2)
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < (d : ℝ) / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < (d : ℝ) / 2); dsimp [K]; positivity
  refine ⟨K * ((n ! : ℝ) / (1 / 4 : ℝ) ^ n), by positivity, fun x hR ↦ ?_⟩
  set R : ℝ := latticeNorm x
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hx : x ≠ 0 := latticeNorm_eq_zero.not.mp hRpos.ne'
  set s₀ : ℝ := R ^ (2 - 1 / (d : ℝ))
  have hr4 : 0 < R ^ 2 / 4 := by positivity
  set E : ℝ := Real.exp (-(1 / 4 : ℝ) * R ^ (1 / (d : ℝ)))
  have hR_div_s₀ : R ^ 2 / s₀ = R ^ (1 / (d : ℝ)) := by
    dsimp [s₀]; rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hRpos]; congr 1; push_cast; ring
  let g0 : ℝ → ℝ := fun s ↦ 1 * (s ^ (-((d : ℝ) / 2 - 1 + 1)) * Real.exp (-(R ^ 2 / 4 / s)))
  let g1 : ℝ → ℝ := fun s ↦ R ^ 4 * (s ^ (-((d : ℝ) / 2 + 2 + 1)) * Real.exp (-(R ^ 2 / 4 / s)))
  let g2 : ℝ → ℝ :=
    fun s ↦ (6 * R ^ 2) * (s ^ (-((d : ℝ) / 2 + 1 + 1)) * Real.exp (-(R ^ 2 / 4 / s)))
  let g3 : ℝ → ℝ :=
    fun s ↦ (3 * (d : ℝ)) * (s ^ (-((d : ℝ) / 2 + 1)) * Real.exp (-(R ^ 2 / 4 / s)))
  have i0 : IntegrableOn g0 (Ioi 0) := invGamma_int (a := (d : ℝ) / 2 - 1) (by linarith) hr4 1
  have i1 : IntegrableOn g1 (Ioi 0) :=
    invGamma_int (a := (d : ℝ) / 2 + 2) (by linarith) hr4 (R ^ 4)
  have i2 : IntegrableOn g2 (Ioi 0) :=
    invGamma_int (a := (d : ℝ) / 2 + 1) (by linarith) hr4 (6 * R ^ 2)
  have i3 : IntegrableOn g3 (Ioi 0) :=
    invGamma_int (a := (d : ℝ) / 2) (by linarith) hr4 (3 * (d : ℝ))
  have hdom : IntegrableOn (fun s ↦ E * (((g0 s + g1 s) + g2 s) + g3 s)) (Ioi 0) :=
    (((i0.add i1).add i2).add i3).const_mul E
  have hpt (s : ℝ) (hs : s ∈ Ioc 0 s₀) :
      |latticeEdgeworthIntegrand d x s| ≤ E * (((g0 s + g1 s) + g2 s) + g3 s) := by
    have hs_pos : 0 < s := hs.1
    have h2pi_le : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≤ 1 := by
      rw [neg_div, Real.rpow_neg Real.two_pi_pos.le]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by positivity))
    have hexp : Real.exp (-latticeNormSq x / (2 * s)) ≤ E * Real.exp (-(R ^ 2 / 4 / s)) := by
      rw [show Real.exp (-latticeNormSq x / (2 * s)) =
          Real.exp (-R ^ 2 / (4 * s)) * Real.exp (-(R ^ 2 / 4 / s)) by
            rw [← Real.exp_add]; dsimp [R]; rw [latticeNorm_sq]; congr 1; ring]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have : R ^ (1 / (d : ℝ)) ≤ R ^ 2 / s := by
        rw [← hR_div_s₀]; exact div_le_div_of_nonneg_left (by positivity) hs_pos hs.2
      linarith [show -R ^ 2 / (4 * s) = -(1 / 4) * (R ^ 2 / s) by ring]
    have hH_sum : |∑ j : Fin d, hermite4 ((x j : ℝ) / Real.sqrt s)| ≤
        R ^ 4 / s ^ 2 + 6 * R ^ 2 / s + 3 * (d : ℝ) := by
      have h4le : ∑ j : Fin d, (x j : ℝ) ^ 4 ≤ R ^ 4 :=
        calc ∑ j : Fin d, (x j : ℝ) ^ 4
            ≤ ∑ j : Fin d, R ^ 2 * (x j : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hj : (x j : ℝ) ^ 2 ≤ R ^ 2 := by
                dsimp [R]; rw [latticeNorm_sq, latticeNormSq_def]
                exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)
              nlinarith [sq_nonneg (x j : ℝ)]
          _ = R ^ 4 := by
              rw [← Finset.mul_sum, ← latticeNormSq_def, ← latticeNorm_sq x]; dsimp [R]; ring
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin d, |hermite4 ((x j : ℝ) / Real.sqrt s)|
          ≤ ∑ j : Fin d, ((x j : ℝ) ^ 4 / s ^ 2 + 6 * (x j : ℝ) ^ 2 / s + 3) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [hermite4_def, abs_le, div_pow, div_pow, Real.sq_sqrt hs_pos.le,
                show Real.sqrt s ^ 4 = s ^ 2 by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs_pos.le]]
              have : 0 ≤ (x j : ℝ) ^ 4 / s ^ 2 ∧ 0 ≤ (x j : ℝ) ^ 2 / s :=
                ⟨by positivity, by positivity⟩
              constructor <;>
                linarith [show 6 * ((x j : ℝ) ^ 2 / s) = 6 * (x j : ℝ) ^ 2 / s by ring]
        _ = (∑ j : Fin d, (x j : ℝ) ^ 4) / s ^ 2 + 6 * R ^ 2 / s + 3 * (d : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← latticeNormSq_def,
              ← latticeNorm_sq]; ring
        _ ≤ R ^ 4 / s ^ 2 + 6 * R ^ 2 / s + 3 * (d : ℝ) := by gcongr
    have hfac : |1 + (∑ j : Fin d, hermite4 ((x j : ℝ) / Real.sqrt s)) / (24 * s)| ≤
        1 + R ^ 4 / s ^ 3 + 6 * R ^ 2 / s ^ 2 + 3 * (d : ℝ) / s := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * s)]
      have := (div_le_div_of_nonneg_right hH_sum (by positivity : (0 : ℝ) ≤ 24 * s)).trans
        (div_le_div_of_nonneg_left (by positivity) hs_pos (by linarith))
      linarith [show (R ^ 4 / s ^ 2 + 6 * R ^ 2 / s + 3 * (d : ℝ)) / s =
        R ^ 4 / s ^ 3 + 6 * R ^ 2 / s ^ 2 + 3 * (d : ℝ) / s by field_simp]
    rw [latticeEdgeworthIntegrand_def, ← latticeNormSq_def, abs_mul, abs_mul,
      Real.mul_rpow Real.two_pi_pos.le hs_pos.le,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)),
      abs_of_pos (Real.exp_pos _)]
    have hm1 : (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
          Real.exp (-latticeNormSq x / (2 * s)) ≤
        s ^ (-(d : ℝ) / 2) * (E * Real.exp (-(R ^ 2 / 4 / s))) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_right h2pi_le
        (by positivity : (0 : ℝ) ≤ s ^ (-(d : ℝ) / 2))) hexp (Real.exp_pos _).le (by positivity)
      rwa [one_mul] at this
    refine (mul_le_mul hm1 hfac (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp [g0, g1, g2, g3]
    rw [show s ^ (-((d : ℝ) / 2 - 1 + 1)) = s ^ (-(d : ℝ) / 2) by congr 1; ring,
      show s ^ (-((d : ℝ) / 2 + 2 + 1)) = s ^ (-(d : ℝ) / 2) / s ^ 3 by
        rw [← rpow_neg_half_shift d hs_pos 3]; congr 1; push_cast; ring,
      show s ^ (-((d : ℝ) / 2 + 1 + 1)) = s ^ (-(d : ℝ) / 2) / s ^ 2 by
        rw [← rpow_neg_half_shift d hs_pos 2]; congr 1; push_cast; ring,
      show s ^ (-((d : ℝ) / 2 + 1)) = s ^ (-(d : ℝ) / 2) / s by
        simpa using rpow_neg_half_shift d hs_pos 1]; ring
  have hchain : |∫ s in Ioc 0 s₀, latticeEdgeworthIntegrand d x s| ≤
      E * ∫ s in Ioi (0 : ℝ), (((g0 s + g1 s) + g2 s) + g3 s) := by
    rw [← integral_const_mul]
    calc |∫ s in Ioc 0 s₀, latticeEdgeworthIntegrand d x s|
        ≤ ∫ s in Ioc 0 s₀, |latticeEdgeworthIntegrand d x s| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (latticeEdgeworthIntegrand d x)
      _ ≤ ∫ s in Ioc 0 s₀, E * (((g0 s + g1 s) + g2 s) + g3 s) :=
            setIntegral_mono_on
              ((integrableOn_latticeEdgeworthIntegrand hd hx).mono_set Ioc_subset_Ioi_self).abs
              (hdom.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hpt
      _ ≤ ∫ s in Ioi 0, E * (((g0 s + g1 s) + g2 s) + g3 s) :=
            setIntegral_mono_set hdom
              (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ by
                dsimp [g0, g1, g2, g3]; positivity)
              Ioc_subset_Ioi_self.eventuallySubset
  have hval_le : ∫ s in Ioi (0 : ℝ), (((g0 s + g1 s) + g2 s) + g3 s) ≤ K := by
    rw [setIntegral_add4 i0 i1 i2 i3]; simp only [g0, g1, g2, g3, integral_const_mul]
    have t0 := inv_gamma_r4_le (k := 0) hR1
      (by linarith : (0 : ℝ) < (d : ℝ) / 2 - 1) (by simp; linarith)
    have t1 := inv_gamma_r4_le (k := 2) hR1
      (by linarith : (0 : ℝ) < (d : ℝ) / 2 + 2) (by norm_num; linarith)
    have t2 := inv_gamma_r4_le (k := 1) hR1
      (by linarith : (0 : ℝ) < (d : ℝ) / 2 + 1) (by norm_num; linarith)
    have t3 := inv_gamma_r4_le (k := 0) hR1
      (by linarith : (0 : ℝ) < (d : ℝ) / 2) (by simp; linarith)
    simp only [Nat.mul_zero, pow_zero, one_mul, Nat.mul_one] at t0 t2 t3; dsimp [K]; nlinarith
  have hE_le : E ≤ (n ! : ℝ) / (1 / 4 : ℝ) ^ n / R ^ (d + 2) := by
    have h := exp_neg_mul_rpow_le (by norm_num : (0 : ℝ) < 1 / 4) n
      (Real.rpow_pos_of_pos hRpos (1 / (d : ℝ)))
    rwa [← Real.rpow_mul hRpos.le, show 1 / (d : ℝ) * -(n : ℝ) = -((d + 2 : ℕ) : ℝ) by
      dsimp [n]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity],
      Real.rpow_neg hRpos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h
  exact (hchain.trans (mul_le_mul_of_nonneg_left hval_le (Real.exp_pos _).le)).trans
    ((mul_le_mul_of_nonneg_right hE_le hK_pos.le).trans_eq (by ring))

private lemma large_time_error_tail {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin d → ℤ, 2 ≤ latticeNorm x →
      |∫ s in Ioi ((latticeNorm x) ^ (2 - 1 / (d : ℝ))),
          ((∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s)| ≤
        C / (latticeNorm x) ^ (d + 2) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C₁, hC₁, C₂, hC₂, hprod⟩ := exists_prod_contSrw1D_edgeworth_bound (by omega : 2 ≤ d)
  set K₁ : ℝ := C₁ * (4 : ℝ) ^ ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1)
  set K₂ : ℝ := C₂ / ((d : ℝ) / 2 + 2)
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨K₁ + K₂, by dsimp [K₁, K₂]; positivity, fun x hR ↦ ?_⟩
  set R : ℝ := latticeNorm x
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hx : x ≠ 0 := latticeNorm_eq_zero.not.mp hRpos.ne'
  set s₀ : ℝ := R ^ (2 - 1 / (d : ℝ))
  have hs₀_ge1 : 1 ≤ s₀ := Real.one_le_rpow hR1 (by
    have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith)
  have hs₀_pos : 0 < s₀ := by linarith
  set r4 : ℝ := R ^ 2 / 4
  have hr4 : 0 < r4 := by dsimp [r4]; positivity
  let e1 : ℝ → ℝ := fun s ↦ C₁ * (s ^ (-((d : ℝ) / 2 + 1 + 1)) * Real.exp (-(r4 / s)))
  let e2 : ℝ → ℝ := fun s ↦ C₂ * s ^ (-(d : ℝ) / 2 - 3)
  have ie1_0 : IntegrableOn e1 (Ioi 0) :=
    invGamma_int (a := (d : ℝ) / 2 + 1) (by linarith) hr4 C₁
  have ie1 : IntegrableOn e1 (Ioi s₀) := ie1_0.mono_set (Ioi_subset_Ioi hs₀_pos.le)
  have ie2 : IntegrableOn e2 (Ioi s₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(d : ℝ) / 2 - 3 < -1) hs₀_pos).const_mul C₂
  have hdiff_int : IntegrableOn
      (fun s ↦ (∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s) (Ioi s₀) :=
    ((integrableOn_prod_contSrw1D hd x).sub
      (integrableOn_latticeEdgeworthIntegrand hd hx)).mono_set (Ioi_subset_Ioi hs₀_pos.le)
  have h1 : |∫ s in Ioi s₀, ((∏ j : Fin d, contSrw1D s (x j)) -
        latticeEdgeworthIntegrand d x s)| ≤
      (∫ s in Ioi s₀, e1 s) + (∫ s in Ioi s₀, e2 s) := by
    rw [← integral_add ie1 ie2]
    calc |∫ s in Ioi s₀, ((∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s)|
        ≤ ∫ s in Ioi s₀, |(∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun s ↦ (∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s)
      _ ≤ ∫ s in Ioi s₀, (e1 s + e2 s) :=
            setIntegral_mono_on hdiff_int.abs (ie1.add ie2) measurableSet_Ioi
              fun s (hs : s₀ < s) ↦ (hprod (hs₀_ge1.trans hs.le) x).trans_eq (by
                dsimp [e1, e2, r4, R]
                rw [← latticeNormSq_def, latticeNorm_sq,
                  show s ^ (-(d : ℝ) / 2 - 2) = s ^ (-((d : ℝ) / 2 + 1 + 1)) by congr 1; ring,
                  show Real.exp (-latticeNormSq x / (4 * s)) =
                    Real.exp (-(latticeNormSq x / 4 / s)) by congr 1; ring]; ring)
  have he1_le : ∫ s in Ioi s₀, e1 s ≤ K₁ / R ^ (d + 2) := by
    refine (setIntegral_mono_set ie1_0
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ by dsimp [e1]; positivity)
      (Ioi_subset_Ioi hs₀_pos.le).eventuallySubset).trans_eq ?_
    dsimp [e1, K₁]
    rw [integral_const_mul,
      TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := (d : ℝ) / 2 + 1) (by linarith) hr4,
      show 1 / r4 = 4 / R ^ 2 by dsimp [r4]; field_simp,
      Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hRpos.le,
      show (2 : ℕ) * ((d : ℝ) / 2 + 1) = ((d + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]; ring
  have he2_le : ∫ s in Ioi s₀, e2 s ≤ K₂ / R ^ (d + 2) := by
    dsimp [e2, K₂]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(d : ℝ) / 2 - 3 < -1) hs₀_pos,
      show -(d : ℝ) / 2 - 3 + 1 = -((d : ℝ) / 2 + 2) by ring, neg_div_neg_eq]
    have hpow : s₀ ^ (-((d : ℝ) / 2 + 2)) ≤ (R ^ (d + 2))⁻¹ := by
      dsimp [s₀]
      rw [← Real.rpow_mul hRpos.le, ← Real.rpow_natCast R (d + 2), ← Real.rpow_neg hRpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
      have : 2 / (d : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_real
      rw [show (2 - 1 / (d : ℝ)) * -((d : ℝ) / 2 + 2) = -(d : ℝ) - 7 / 2 + 2 / (d : ℝ) by
        field_simp [show (d : ℝ) ≠ 0 by positivity]; ring]; push_cast; linarith
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity))
      hC₂.le).trans_eq (by rw [div_eq_mul_inv, div_eq_mul_inv]; ring)
  exact h1.trans ((add_le_add he1_le he2_le).trans_eq (by ring))

end GreenIntegralAsymptotics

/-! ### Main Theorems and Non-Vacuity Witnesses -/

section MainTheorems

/-- **Uchiyama's fourth-order Green function asymptotic expansion on `ℤᵈ` (`3 ≤ d`)**:
there exist `C > 0` and `R > 0` such that for all `x : Fin d → ℤ` with `R ≤ latticeNorm x`,
`|latticeGreen d x - (C₁ / |x|^(d-2) + C₂ * (∑ (x_j / |x|)^4 - 3/(d+2)) / |x|^d)|`
is bounded by `C / |x|^(d + 2)`. -/
theorem latticeGreen_asymptotic_uchiyama {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∃ R > 0, ∀ x : Fin d → ℤ, R ≤ latticeNorm x →
      |latticeGreen d x -
        (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) +
          latticeGreenSecondConst d *
            ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) /
              (latticeNorm x) ^ d)| ≤ C / (latticeNorm x) ^ (d + 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := small_time_prod_tail hd
  obtain ⟨C₂, hC₂, h2⟩ := small_time_main_tail hd
  obtain ⟨C₃, hC₃, h3⟩ := large_time_error_tail hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨(d : ℝ) * (C₁ + C₂ + C₃), by positivity, 2, by norm_num, fun x hR ↦ ?_⟩
  change |latticeGreen d x - uchiyamaApprox d x| ≤ _
  have hRpos : 0 < latticeNorm x := by linarith
  have hx : x ≠ 0 := latticeNorm_eq_zero.not.mp hRpos.ne'
  set s₀ : ℝ := (latticeNorm x) ^ (2 - 1 / (d : ℝ))
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hRpos _
  rw [latticeGreen_eq_mul_integral_prod hd x, ← mul_integral_latticeEdgeworthIntegrand_eq hd hx,
    ← mul_sub, abs_mul, abs_of_pos hd_pos]
  have hsplit_p : ∫ s in Ioi (0 : ℝ), ∏ j : Fin d, contSrw1D s (x j) =
      (∫ s in Ioc (0 : ℝ) s₀, ∏ j : Fin d, contSrw1D s (x j)) +
        ∫ s in Ioi s₀, ∏ j : Fin d, contSrw1D s (x j) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_prod_contSrw1D hd x).mono_set Ioc_subset_Ioi_self)
        ((integrableOn_prod_contSrw1D hd x).mono_set (Ioi_subset_Ioi hs₀_pos.le)),
      Ioc_union_Ioi_eq_Ioi hs₀_pos.le]
  have hsplit_m : ∫ s in Ioi (0 : ℝ), latticeEdgeworthIntegrand d x s =
      (∫ s in Ioc (0 : ℝ) s₀, latticeEdgeworthIntegrand d x s) +
        ∫ s in Ioi s₀, latticeEdgeworthIntegrand d x s := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_latticeEdgeworthIntegrand hd hx).mono_set Ioc_subset_Ioi_self)
        ((integrableOn_latticeEdgeworthIntegrand hd hx).mono_set (Ioi_subset_Ioi hs₀_pos.le)),
      Ioc_union_Ioi_eq_Ioi hs₀_pos.le]
  rw [show (∫ s in Ioi (0 : ℝ), ∏ j : Fin d, contSrw1D s (x j)) -
        ∫ s in Ioi (0 : ℝ), latticeEdgeworthIntegrand d x s =
      ((∫ s in Ioc (0 : ℝ) s₀, ∏ j : Fin d, contSrw1D s (x j)) -
        ∫ s in Ioc (0 : ℝ) s₀, latticeEdgeworthIntegrand d x s) +
      ∫ s in Ioi s₀, ((∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s) by
        rw [hsplit_p, hsplit_m, integral_sub
          ((integrableOn_prod_contSrw1D hd x).mono_set (Ioi_subset_Ioi hs₀_pos.le))
          ((integrableOn_latticeEdgeworthIntegrand hd hx).mono_set (Ioi_subset_Ioi hs₀_pos.le))]
        ring]
  have h1' : |∫ s in Ioc (0 : ℝ) s₀, ∏ j : Fin d, contSrw1D s (x j)| ≤
      C₁ / (latticeNorm x) ^ (d + 2) := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      Finset.prod_nonneg fun j _ ↦ contSrw1D_nonneg hs.1.le (x j))]
    exact h1 x hR
  have htri : |((∫ s in Ioc (0 : ℝ) s₀, ∏ j : Fin d, contSrw1D s (x j)) -
        ∫ s in Ioc (0 : ℝ) s₀, latticeEdgeworthIntegrand d x s) +
      ∫ s in Ioi s₀, ((∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s)| ≤
      (C₁ + C₂ + C₃) / (latticeNorm x) ^ (d + 2) := by
    have t1 := abs_add_le ((∫ s in Ioc (0 : ℝ) s₀, ∏ j : Fin d, contSrw1D s (x j)) -
        ∫ s in Ioc (0 : ℝ) s₀, latticeEdgeworthIntegrand d x s)
      (∫ s in Ioi s₀, ((∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s))
    have t2 := abs_sub (∫ s in Ioc (0 : ℝ) s₀, ∏ j : Fin d, contSrw1D s (x j))
      (∫ s in Ioc (0 : ℝ) s₀, latticeEdgeworthIntegrand d x s)
    linarith [h2 x hR, h3 x hR, show (C₁ + C₂ + C₃) / (latticeNorm x) ^ (d + 2) =
      C₁ / (latticeNorm x) ^ (d + 2) + C₂ / (latticeNorm x) ^ (d + 2) +
        C₃ / (latticeNorm x) ^ (d + 2) by ring]
  exact (mul_le_mul_of_nonneg_left htri hd_pos.le).trans_eq (by ring)

/-- `Asymptotics.IsBigO Filter.cofinite` form of Uchiyama's fourth-order Green function expansion
on `ℤᵈ` for `3 ≤ d`. -/
theorem latticeGreen_asymptotic_uchiyama_isBigO {d : ℕ} (hd : 3 ≤ d) :
    (fun x : Fin d → ℤ ↦ latticeGreen d x -
      (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) +
        latticeGreenSecondConst d *
          ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) /
            (latticeNorm x) ^ d)) =O[Filter.cofinite]
      (fun x : Fin d → ℤ ↦ ((latticeNorm x) ^ (d + 2))⁻¹) := by
  obtain ⟨C, _, R, hR, hbound⟩ := latticeGreen_asymptotic_uchiyama hd
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, (eventually_le_latticeNorm_cofinite d R).mono fun x hx ↦ ?_⟩
  have hpos : 0 < (latticeNorm x) ^ (d + 2) := pow_pos (lt_of_lt_of_le hR hx) (d + 2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_mul_inv]
  exact hbound x hx

/-- Direct bridge of Uchiyama's fourth-order Green function asymptotic expansion to the canonical
Markov kernel Green function
`ProbabilityTheory.Kernel.greenFun (SimpleGraph.latticeGraph d).srwMatrix x 0`
on `ℤᵈ` for `3 ≤ d`. -/
theorem greenFun_srwMatrix_latticeGraph_asymptotic_uchiyama {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∃ R > 0, ∀ x : Fin d → ℤ, R ≤ latticeNorm x →
      |ProbabilityTheory.Kernel.greenFun (SimpleGraph.latticeGraph d).srwMatrix x 0 -
        (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) +
          latticeGreenSecondConst d *
            ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) /
              (latticeNorm x) ^ d)| ≤ C / (latticeNorm x) ^ (d + 2) := by
  obtain ⟨C, hC, R, hR, hbound⟩ := latticeGreen_asymptotic_uchiyama hd
  refine ⟨C, hC, R, hR, fun x hx ↦ ?_⟩
  rw [SimpleGraph.greenFun_srwMatrix_latticeGraph_eq_tsum hd x, ← latticeGreen_def]
  exact hbound x hx

/-- For `3 ≤ d`, `latticeGreen d x → 0` along `Filter.cofinite` (as `|x| → ∞`). -/
theorem tendsto_latticeGreen_cofinite_zero {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto (fun x : Fin d → ℤ ↦ latticeGreen d x) Filter.cofinite (𝓝 0) := by
  obtain ⟨C, hC, R, _, hbound⟩ := latticeGreen_asymptotic_uchiyama hd
  have hc1 := latticeGreenLeadingConst_pos hd; have hc2 := latticeGreenSecondConst_pos hd
  set M : ℝ := latticeGreenLeadingConst d + 2 * latticeGreenSecondConst d + C
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_le_latticeNorm_cofinite d (max (max R 1) (M / ε + 1))] with x hx
  have hRx : R ≤ latticeNorm x := (le_trans (le_max_left R 1) (le_max_left _ _)).trans hx
  have h1x : 1 ≤ latticeNorm x := (le_trans (le_max_right R 1) (le_max_left _ _)).trans hx
  have hεx : M / ε + 1 ≤ latticeNorm x := (le_max_right _ _).trans hx
  have hpos : 0 < latticeNorm x := by linarith
  have h4le : ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 ≤ 1 := by
    calc ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4
        ≤ ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hsq : ((x j : ℝ) / latticeNorm x) ^ 2 ≤ 1 := by
            rw [div_pow, latticeNorm_sq, div_le_one (pow_pos hpos 2 |>.trans_eq (latticeNorm_sq x)),
              latticeNormSq_def]
            exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)
          nlinarith [sq_nonneg ((x j : ℝ) / latticeNorm x)]
      _ = 1 := by
          simp only [div_pow, ← Finset.sum_div, ← latticeNormSq_def, latticeNorm_sq]
          exact div_self (by rw [← latticeNorm_sq]; positivity)
  have haniso : ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) ≤ 2 := by
    have : 0 ≤ 3 / ((d : ℝ) + 2) := by positivity
    linarith
  have hpow (k : ℕ) (hk : 1 ≤ k) : latticeNorm x ≤ (latticeNorm x) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ h1x hk
  have hb := (abs_sub_le_iff.mp (hbound x hRx)).1
  have ht1 := div_le_div_of_nonneg_left hc1.le hpos (hpow (d - 2) (by omega))
  have ht2 : latticeGreenSecondConst d *
        ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) /
          (latticeNorm x) ^ d ≤ 2 * latticeGreenSecondConst d / latticeNorm x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haniso hc2.le) (by positivity)).trans
      (by rw [mul_comm (latticeGreenSecondConst d) 2]
          exact div_le_div_of_nonneg_left (by positivity) hpos (hpow d (by omega)))
  have ht3 := div_le_div_of_nonneg_left hC.le hpos (hpow (d + 2) (by omega))
  have hG_le : latticeGreen d x ≤ M / latticeNorm x := by
    dsimp [M]; linarith [show (latticeGreenLeadingConst d + 2 * latticeGreenSecondConst d + C) /
      latticeNorm x = latticeGreenLeadingConst d / latticeNorm x +
        2 * latticeGreenSecondConst d / latticeNorm x + C / latticeNorm x by ring]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (latticeGreen_nonneg d x)]
  exact hG_le.trans_lt ((div_lt_iff₀ hpos).mpr (by
    linarith [(div_lt_iff₀ hε).mp (by linarith : M / ε < latticeNorm x)]))

/-- Properness of `latticeGreen d` on compact subsets of `(0, ∞)` for `3 ≤ d`: the preimage of
every compact subset `I ⊆ Set.Ioi (0 : ℝ)` is finite. -/
theorem isProper_latticeGreen {d : ℕ} (hd : 3 ≤ d) {I : Set ℝ}
    (hI_cpt : IsCompact I) (hI_pos : I ⊆ Set.Ioi (0 : ℝ)) :
    ((fun x : Fin d → ℤ ↦ latticeGreen d x) ⁻¹' I).Finite := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, hmI, hm_min⟩ := hI_cpt.exists_isMinOn hne continuous_id.continuousOn
    have hev : ∀ᶠ x : Fin d → ℤ in Filter.cofinite, latticeGreen d x < m :=
      (tendsto_latticeGreen_cofinite_zero hd).eventually (Iio_mem_nhds (hI_pos hmI))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun x hx ↦ not_lt.mpr (hm_min hx)

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete `[Nontrivial]` witness: `0 < latticeGreenLeadingConst 3`. -/
theorem latticeGreenLeadingConst_three_pos : 0 < latticeGreenLeadingConst 3 :=
  latticeGreenLeadingConst_pos le_rfl

/-- Concrete `[Nontrivial]` witness: `0 < latticeGreenSecondConst 3`. -/
theorem latticeGreenSecondConst_three_pos : 0 < latticeGreenSecondConst 3 :=
  latticeGreenSecondConst_pos le_rfl

/-- Concrete unit-vector norm witness on `ℤ³`. -/
theorem latticeNorm_unit_three :
    latticeNorm (fun j : Fin 3 ↦ if j = 0 then (1 : ℤ) else 0) = 1 := by
  simp [latticeNorm_def, latticeNormSq_def]

end MainTheorems

end TauCeti.Probability
