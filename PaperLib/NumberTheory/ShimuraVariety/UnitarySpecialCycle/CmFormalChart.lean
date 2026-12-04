/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateMetric
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Trunc

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Polydisc and Serre–Tate Coordinate Charts Around Interior CM Points

Develops the concrete positive-dimensional $U(d, 1)$ formal polydisc / Serre–Tate coordinate chart
around an arbitrary interior CM point $z_{\mathrm{CM}} \in B_d$, the truncated formal Taylor jet
algebra $J^{(<K)}(R, \iota)$ and truncation homomorphism $J^{(<K)}$, and exact scaling and
equivariance under CM reflex automorphisms, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Explicit $U(d, 1)$ Ball-Boost Charts and Compact Stabilizers**:
   Constructs the singularity-free Hermitian Lorentz boost `unitaryBallBoost z₀` in $U(d, 1)$
   sending $0 \mapsto z_0$ for any $z_0 \in B_d$, proving `IsUnitarySig d (unitaryBallBoost z₀)`,
   exact inversion `unitaryBallBoost z₀ * unitaryBallBoost (-z₀) = 1`, basepoint transport
   `unitaryBallAct (unitaryBallBoost z₀) 0 = z₀`, and explicit automorphy factor
   `(1 - ‖z₀‖²)^{-1/2}`. Constructs the maximal compact stabilizer `unitaryBlockDiag U θ` in
   $U(d) \times U(1) \subset U(d, 1)$ and the concrete interior CM formal polydisc chart
   `cmChartEmbed` / `cmChartCoord`, proving exact chart membership in $B_d$, exact left-inverse
   coordinate recovery, and exact Bergman potential transport.
2. **Truncated Formal Jet Algebra $J^{(<K)}$ and Taylor Truncation Homomorphism**:
   Defines the total-degree vanishing ideal `jetOrderIdeal R ι K` in `MvPowerSeries ι R`, the
   quotient jet algebra `TruncJetAlgebra R ι K`, the $R$-algebra truncation homomorphism
   `jetTruncHom R ι K`, tower transition homomorphisms `jetProjHom`, well-defined coefficient
   extractors `truncJetCoeff`, and the multi-index bridge `jetCoeffs` / `jetCauchyMul` connecting
   `MvPowerSeries ι ℂ` directly to `SerreTateMetric.evalJet` and `MvPowerSeries.truncTotal`.
3. **Exact Scaling and Equivariance Under CM Reflex Automorphisms**:
   Constructs the diagonal scaling algebra endomorphism `diagScaleSeries` and coordinate
   permutation algebra automorphism `permSeries` on `MvPowerSeries ι R`, proving preservation of
   `jetOrderIdeal`, descent to `TruncJetAlgebra R ι K`, compatibility with `SerreTateMetric`
   actions (`diagScaleJet`, `permJet`, `cmReflexLeftPerm`), and exact Hermitian isometry and
   bounded distortion of `serreTateJetInner` and `serreTateJetNormSq`.
4. **Closed Ground Non-Vacuity and Sharpness Realizations**:
   Provides closed `0`-binder realizations on the $2$-dimensional ball $B_2$ at
   $z_{\mathrm{CM}} = (1/2, 0)$ verifying boost unitarity, chart invertibility, $J^{(<3)}$
   multiplicativity, and degree-cutoff sharpness at $K = 2$.

## Main definitions

* `unitaryBallBoost`, `unitaryBlockDiag`: explicit $U(d, 1)$ boost and $U(d) \times U(1)$
  stabilizer matrices.
* `cmChartEmbed`, `cmChartCoord`: holomorphic interior CM-point polydisc chart and its explicit
  inverse coordinate map.
* `jetOrderIdeal`, `TruncJetAlgebra`, `jetTruncHom`, `jetProjHom`, `truncJetCoeff`: order-$< K$
  vanishing ideal, truncated jet algebra, Taylor truncation homomorphism, and tower projections.
* `jetCoeffs`, `jetCauchyMul`: multi-index coefficient bridge and Cauchy convolution on `ι → ℕ`.
* `diagScaleSeries`, `diagScaleTruncJet`, `permSeries`, `permTruncJet`, `cmReflexSeriesEquiv`,
  `cmReflexTruncJetEquiv`: formal diagonal scaling, coordinate permutation, and CM reflex
  automorphisms on formal power series and truncated jet algebras.

## Main results

* `unitaryBallBoost_isUnitarySig`, `unitaryBallBoost_mul_neg`, `unitaryBallAct_boost_zero`,
  `cmChartEmbed_mem_unitBall`, `cmChartCoord_cmChartEmbed`, `ballBergmanPotential_cmChartEmbed`.
* `mem_jetOrderIdeal_iff_le_order`, `jetOrderIdeal_mul_le`, `jetTruncHom_eq_zero_iff_le_order`,
  `jetProjHom_comp_jetTruncHom`, `jetCoeffs_mul`, `eval_truncTotal_eq_evalJet`.
* `diagScaleSeries_comp`, `diagScaleTruncJet_jetTruncHom`, `permTruncJet_jetTruncHom`,
  `serreTateJetInner_cmReflexSeries_isometry`, `serreTateJetNormSq_diagScaleSeries_distortion`.
* `cmFormalChart_fin2_ground_realization`, `cmFormalChart_truncation_sharpness`.

## References

* W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Grundlehren **241**, Springer,
  1980, Chapter 2 (§2.2).
* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. **868**, Springer, 1981, 138–202.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–231.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, SMF, 2020, §7.2.
-/

public noncomputable section

open Complex Finset Matrix
open PaperLib.SpecialDivisorGreen
open PaperLib.SerreTateMetric
open PaperLib.UnitaryBallPolydisc
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open scoped BigOperators Matrix Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CmFormalChart

/-! ### Section 1: Explicit $U(d, 1)$ Ball-Boost Charts Around Interior CM Points -/

section BallBoostCharts

private lemma sigMatrix_eq_diag (d : ℕ) :
    sigMatrix d = Matrix.diagonal fun i ↦ if i = Fin.last d then (-1 : ℂ) else 1 :=
  rfl

private lemma isUnitarySig_iff_eq {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    IsUnitarySig d g ↔ gᴴ * sigMatrix d * g = sigMatrix d :=
  Iff.rfl

private lemma ballLift_eq_snoc {d : ℕ} (z : Fin d → ℂ) :
    ballLift z = Fin.snoc z (1 : ℂ) :=
  rfl

/-- Singularity-free Hermitian Lorentz boost matrix in `U(d, 1)` centered at `z₀ : Fin d → ℂ`:
with `s = √(1 - ballNormSq z₀)`, its block form is
`[[I_d + (s (1 + s))⁻¹ z₀ z₀*, s⁻¹ z₀], [s⁻¹ z₀*, s⁻¹]]`.
For every interior point `z₀ ∈ B_d`, this matrix lies in `U(d, 1)` and satisfies `g · 0 = z₀`. -/
@[expose] def unitaryBallBoost {d : ℕ} (z₀ : Fin d → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  let s : ℝ := Real.sqrt (1 - ballNormSq z₀)
  let c : ℂ := ((s * (1 + s) : ℝ) : ℂ)⁻¹
  let invS : ℂ := ((s : ℝ) : ℂ)⁻¹
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases invS (fun b ↦ invS * star (z₀ b)) j)
      (fun a ↦ Fin.lastCases (invS * z₀ a)
        (fun b ↦ (if a = b then (1 : ℂ) else 0) + c * z₀ a * star (z₀ b)) j)
      i

/-- Definitional entry characterization of `unitaryBallBoost` on the upper-left `d × d` block. -/
theorem unitaryBallBoost_castSucc_castSucc {d : ℕ} (z₀ : Fin d → ℂ) (a b : Fin d) :
    unitaryBallBoost z₀ a.castSucc b.castSucc =
      (if a = b then (1 : ℂ) else 0) +
        (((Real.sqrt (1 - ballNormSq z₀) * (1 + Real.sqrt (1 - ballNormSq z₀)) : ℝ) : ℂ)⁻¹) *
          z₀ a * star (z₀ b) := by
  simp [unitaryBallBoost]

/-- Entry characterization of `unitaryBallBoost` on the upper-right `d × 1` column. -/
theorem unitaryBallBoost_castSucc_last {d : ℕ} (z₀ : Fin d → ℂ) (a : Fin d) :
    unitaryBallBoost z₀ a.castSucc (Fin.last d) =
      (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) * z₀ a := by
  simp [unitaryBallBoost]

/-- Entry characterization of `unitaryBallBoost` on the lower-left `1 × d` row. -/
theorem unitaryBallBoost_last_castSucc {d : ℕ} (z₀ : Fin d → ℂ) (b : Fin d) :
    unitaryBallBoost z₀ (Fin.last d) b.castSucc =
      (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) * star (z₀ b) := by
  simp [unitaryBallBoost]

/-- Entry characterization of `unitaryBallBoost` at the lower-right corner. -/
theorem unitaryBallBoost_last_last {d : ℕ} (z₀ : Fin d → ℂ) :
    unitaryBallBoost z₀ (Fin.last d) (Fin.last d) =
      (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) := by
  simp [unitaryBallBoost]

/-- At the origin `0 ∈ B_d`, `unitaryBallBoost 0 = 1`. -/
@[simp]
theorem unitaryBallBoost_zero (d : ℕ) :
    unitaryBallBoost (0 : Fin d → ℂ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp [unitaryBallBoost_last_last, ballNormSq_zero]
  · simp [unitaryBallBoost_last_castSucc, (Fin.castSucc_ne_last b).symm]
  · simp [unitaryBallBoost_castSucc_last, Fin.castSucc_ne_last]
  · rw [unitaryBallBoost_castSucc_castSucc]
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, Matrix.one_apply,
      Fin.castSucc_inj]

/-- `unitaryBallBoost z₀` is Hermitian (`gᴴ = g`) for every `z₀ : Fin d → ℂ`. -/
theorem unitaryBallBoost_conjTranspose {d : ℕ} (z₀ : Fin d → ℂ) :
    (unitaryBallBoost z₀)ᴴ = unitaryBallBoost z₀ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · rw [unitaryBallBoost_last_last]
    simp
  · rw [unitaryBallBoost_castSucc_last, unitaryBallBoost_last_castSucc]
    simp
  · rw [unitaryBallBoost_last_castSucc, unitaryBallBoost_castSucc_last]
    simp
  · rw [unitaryBallBoost_castSucc_castSucc, unitaryBallBoost_castSucc_castSucc]
    simp only [star_add, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    have hite : (starRingEnd ℂ) (if b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    rw [hite]
    ring

/-- Conjugation by `sigMatrix d` negates the boost center:
`sigMatrix d * unitaryBallBoost z₀ * sigMatrix d = unitaryBallBoost (-z₀)`. -/
theorem sigMatrix_mul_boost_mul_sigMatrix {d : ℕ} (z₀ : Fin d → ℂ) :
    sigMatrix d * unitaryBallBoost z₀ * sigMatrix d = unitaryBallBoost (-z₀) := by
  have hnorm : ballNormSq (-z₀) = ballNormSq z₀ := by
    rw [ballNormSq_def, ballNormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  ext i j
  simp only [sigMatrix_eq_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp [unitaryBallBoost_last_last, hnorm]
  · simp [unitaryBallBoost_last_castSucc, Fin.castSucc_ne_last, hnorm]
  · simp [unitaryBallBoost_castSucc_last, Fin.castSucc_ne_last, hnorm]
  · simp [unitaryBallBoost_castSucc_castSucc, Fin.castSucc_ne_last, hnorm]

private lemma sum_star_mul_self_eq_ballNormSq {d : ℕ} (z₀ : Fin d → ℂ) :
    ∑ k : Fin d, star (z₀ k) * z₀ k = (ballNormSq z₀ : ℂ) := by
  rw [ballNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- **Indefinite Unitarity of `unitaryBallBoost`**: for every interior point `z₀ ∈ B_d`, the boost
matrix `unitaryBallBoost z₀` belongs to `U(d, 1)`. -/
theorem unitaryBallBoost_isUnitarySig {d : ℕ} {z₀ : Fin d → ℂ} (hz₀ : InUnitBall z₀) :
    IsUnitarySig d (unitaryBallBoost z₀) := by
  have hs_pos : 0 < Real.sqrt (1 - ballNormSq z₀) := Real.sqrt_pos.mpr (one_sub_ballNormSq_pos hz₀)
  have hr_sq : Real.sqrt (1 - ballNormSq z₀) ^ 2 = 1 - ballNormSq z₀ :=
    Real.sq_sqrt (one_sub_ballNormSq_pos hz₀).le
  set s : ℝ := Real.sqrt (1 - ballNormSq z₀) with hs_eq
  have hs_sq : (s : ℂ) ^ 2 = 1 - (ballNormSq z₀ : ℂ) := by
    exact_mod_cast hr_sq
  have hball : (ballNormSq z₀ : ℂ) = 1 - (s : ℂ) ^ 2 := by
    rw [hs_sq]
    ring
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs1_ne : (1 : ℂ) + (s : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + s := by linarith
    exact_mod_cast this.ne'
  have hsum : ∑ k : Fin d, star (z₀ k) * z₀ k = 1 - (s : ℂ) ^ 2 := by
    rw [sum_star_mul_self_eq_ballNormSq, hball]
  rw [isUnitarySig_iff_eq, unitaryBallBoost_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [sigMatrix_eq_diag, Matrix.mul_diagonal, Fin.castSucc_ne_last, ↓reduceIte, mul_one,
    mul_neg]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp only [Matrix.diagonal_apply_eq, ↓reduceIte, unitaryBallBoost_last_castSucc,
      unitaryBallBoost_castSucc_last, unitaryBallBoost_last_last, ← hs_eq]
    have hre : ∑ k : Fin d, ((s : ℂ)⁻¹ * star (z₀ k)) * ((s : ℂ)⁻¹ * z₀ k) =
        ((s : ℂ)⁻¹) ^ 2 * ∑ k : Fin d, star (z₀ k) * z₀ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hre, hsum]
    field_simp [hs_ne]
    ring
  · simp only [Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last b).symm,
      unitaryBallBoost_last_castSucc, unitaryBallBoost_castSucc_castSucc,
      unitaryBallBoost_last_last, ← hs_eq]
    have hre : ∑ k : Fin d, ((s : ℂ)⁻¹ * star (z₀ k)) *
        ((if k = b then (1 : ℂ) else 0) +
          (((s * (1 + s) : ℝ) : ℂ)⁻¹) * z₀ k * star (z₀ b)) =
        (s : ℂ)⁻¹ * star (z₀ b) +
          (s : ℂ)⁻¹ * (((s * (1 + s) : ℝ) : ℂ)⁻¹) * star (z₀ b) *
            ∑ k : Fin d, star (z₀ k) * z₀ k := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hre, hsum]
    push_cast
    field_simp [hs_ne, hs1_ne]
    ring
  · simp only [Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last a),
      unitaryBallBoost_castSucc_castSucc, unitaryBallBoost_castSucc_last,
      unitaryBallBoost_last_last, ← hs_eq]
    have hre : ∑ k : Fin d, ((if a = k then (1 : ℂ) else 0) +
          (((s * (1 + s) : ℝ) : ℂ)⁻¹) * z₀ a * star (z₀ k)) * ((s : ℂ)⁻¹ * z₀ k) =
        (s : ℂ)⁻¹ * z₀ a +
          (s : ℂ)⁻¹ * (((s * (1 + s) : ℝ) : ℂ)⁻¹) * z₀ a *
            ∑ k : Fin d, star (z₀ k) * z₀ k := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hre, hsum]
    push_cast
    field_simp [hs_ne, hs1_ne]
    ring
  · simp only [Matrix.diagonal_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte,
      unitaryBallBoost_castSucc_castSucc, unitaryBallBoost_castSucc_last,
      unitaryBallBoost_last_castSucc, ← hs_eq]
    set c : ℂ := ((s * (1 + s) : ℝ) : ℂ)⁻¹
    have hre : ∑ k : Fin d,
        ((if a = k then (1 : ℂ) else 0) + c * z₀ a * star (z₀ k)) *
        ((if k = b then (1 : ℂ) else 0) + c * z₀ k * star (z₀ b)) =
        (if a = b then (1 : ℂ) else 0) + 2 * c * z₀ a * star (z₀ b) +
          c ^ 2 * z₀ a * star (z₀ b) * ∑ k : Fin d, star (z₀ k) * z₀ k := by
      have hexp : ∀ k : Fin d,
          ((if a = k then (1 : ℂ) else 0) + c * z₀ a * star (z₀ k)) *
          ((if k = b then (1 : ℂ) else 0) + c * z₀ k * star (z₀ b)) =
          ((if a = k then (1 : ℂ) else 0) * (if k = b then (1 : ℂ) else 0) +
            (if a = k then (1 : ℂ) else 0) * (c * z₀ k * star (z₀ b))) +
          ((c * z₀ a * star (z₀ k)) * (if k = b then (1 : ℂ) else 0) +
            (c * z₀ a * star (z₀ k)) * (c * z₀ k * star (z₀ b))) := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin d, (if a = k then (1 : ℂ) else 0) * (if k = b then (1 : ℂ) else 0) =
          if a = b then 1 else 0 := by simp
      have h2 : ∑ k : Fin d, (if a = k then (1 : ℂ) else 0) * (c * z₀ k * star (z₀ b)) =
          c * z₀ a * star (z₀ b) := by simp
      have h3 : ∑ k : Fin d, (c * z₀ a * star (z₀ k)) * (if k = b then (1 : ℂ) else 0) =
          c * z₀ a * star (z₀ b) := by simp
      have h4 : ∑ k : Fin d, (c * z₀ a * star (z₀ k)) * (c * z₀ k * star (z₀ b)) =
          c ^ 2 * z₀ a * star (z₀ b) * ∑ k : Fin d, star (z₀ k) * z₀ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2, h3, h4]
      ring
    rw [hre, hsum]
    have hcancel : 2 * c * z₀ a * star (z₀ b) + c ^ 2 * z₀ a * star (z₀ b) * (1 - (s : ℂ) ^ 2) +
        -((s : ℂ)⁻¹ * z₀ a) * ((s : ℂ)⁻¹ * star (z₀ b)) = 0 := by
      simp only [c]
      push_cast
      field_simp [hs_ne, hs1_ne]
      ring
    linear_combination hcancel

/-- Exact inversion law `unitaryBallBoost z₀ * unitaryBallBoost (-z₀) = 1` for every `z₀ ∈ B_d`. -/
theorem unitaryBallBoost_mul_neg {d : ℕ} {z₀ : Fin d → ℂ} (hz₀ : InUnitBall z₀) :
    unitaryBallBoost z₀ * unitaryBallBoost (-z₀) = 1 := by
  have hsig_sq : sigMatrix d * sigMatrix d = 1 := by
    ext i j
    simp only [sigMatrix_eq_diag, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hl : i = Fin.last d <;> simp [hl]
    · simp [hij]
  have hu := unitaryBallBoost_isUnitarySig hz₀
  rw [isUnitarySig_iff_eq, unitaryBallBoost_conjTranspose] at hu
  rw [← sigMatrix_mul_boost_mul_sigMatrix]
  calc unitaryBallBoost z₀ * (sigMatrix d * unitaryBallBoost z₀ * sigMatrix d)
      = (unitaryBallBoost z₀ * sigMatrix d * unitaryBallBoost z₀) * sigMatrix d := by
          simp only [Matrix.mul_assoc]
    _ = sigMatrix d * sigMatrix d := by rw [hu]
    _ = 1 := hsig_sq

/-- Exact left-inversion law `unitaryBallBoost (-z₀) * unitaryBallBoost z₀ = 1` for `z₀ ∈ B_d`. -/
theorem unitaryBallBoost_neg_mul {d : ℕ} {z₀ : Fin d → ℂ} (hz₀ : InUnitBall z₀) :
    unitaryBallBoost (-z₀) * unitaryBallBoost z₀ = 1 := by
  have hneg : InUnitBall (-z₀) := by
    change ballNormSq (-z₀) < 1
    have hnorm : ballNormSq (-z₀) = ballNormSq z₀ := by
      rw [ballNormSq_def, ballNormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hnorm]
    exact hz₀
  simpa using unitaryBallBoost_mul_neg hneg

/-- Exact automorphy factor of `unitaryBallBoost z₀` at the origin `0 ∈ B_d`:
`j(unitaryBallBoost z₀, 0) = (√(1 - ‖z₀‖²))⁻¹`. -/
theorem unitaryAutomorphyFactor_boost_zero {d : ℕ} (z₀ : Fin d → ℂ) :
    unitaryAutomorphyFactor (unitaryBallBoost z₀) 0 =
      (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) := by
  rw [unitaryAutomorphyFactor_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  have h0 : ∀ i : Fin d, ballLift (0 : Fin d → ℂ) i.castSucc = 0 := fun i ↦ by
    simp [ballLift_eq_snoc]
  have hlast : ballLift (0 : Fin d → ℂ) (Fin.last d) = 1 := by
    simp [ballLift_eq_snoc]
  simp [h0, hlast, unitaryBallBoost_last_last]

/-- Exact basepoint transport: `unitaryBallBoost z₀` sends `0` to `z₀` for every `z₀ ∈ B_d`. -/
theorem unitaryBallAct_boost_zero {d : ℕ} {z₀ : Fin d → ℂ} (hz₀ : InUnitBall z₀) :
    unitaryBallAct (unitaryBallBoost z₀) 0 = z₀ := by
  have hs_ne : (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_ballNormSq_pos hz₀)).ne')
  ext i
  rw [unitaryBallAct_def]
  change (unitaryBallBoost z₀ *ᵥ ballLift 0) i.castSucc /
      (unitaryBallBoost z₀ *ᵥ ballLift 0) (Fin.last d) = z₀ i
  have hden : (unitaryBallBoost z₀ *ᵥ ballLift 0) (Fin.last d) =
      (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) :=
    unitaryAutomorphyFactor_boost_zero z₀
  have hnum : (unitaryBallBoost z₀ *ᵥ ballLift 0) i.castSucc =
      (((Real.sqrt (1 - ballNormSq z₀) : ℝ) : ℂ)⁻¹) * z₀ i := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have h0 : ∀ k : Fin d, ballLift (0 : Fin d → ℂ) k.castSucc = 0 := fun k ↦ by
      simp [ballLift_eq_snoc]
    have hlast : ballLift (0 : Fin d → ℂ) (Fin.last d) = 1 := by
      simp [ballLift_eq_snoc]
    simp [h0, hlast, unitaryBallBoost_castSucc_last]
  rw [hnum, hden, mul_div_cancel_left₀ _ hs_ne]

/-- Exact centering: `unitaryBallBoost (-z₀)` sends `z₀` back to the origin `0`. -/
theorem unitaryBallAct_boost_neg_self {d : ℕ} {z₀ : Fin d → ℂ} (hz₀ : InUnitBall z₀) :
    unitaryBallAct (unitaryBallBoost (-z₀)) z₀ = 0 := by
  calc unitaryBallAct (unitaryBallBoost (-z₀)) z₀
      = unitaryBallAct (unitaryBallBoost (-z₀)) (unitaryBallAct (unitaryBallBoost z₀) 0) := by
          rw [unitaryBallAct_boost_zero hz₀]
    _ = unitaryBallAct (unitaryBallBoost (-z₀) * unitaryBallBoost z₀) 0 :=
          (unitaryBallAct_mul (unitaryBallBoost_isUnitarySig hz₀) (inUnitBall_zero d)).symm
    _ = 0 := by rw [unitaryBallBoost_neg_mul hz₀, unitaryBallAct_one]

/-- Block-diagonal embedding of the maximal compact stabilizer `U(d) × U(1)` into `U(d, 1)`:
`unitaryBlockDiag U θ = diag(U, θ)`. -/
@[expose] def unitaryBlockDiag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (θ : ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases θ (fun _ ↦ 0) j)
      (fun a ↦ Fin.lastCases 0 (fun b ↦ U a b) j)
      i

/-- Identity specialization `unitaryBlockDiag 1 1 = 1`. -/
@[simp]
theorem unitaryBlockDiag_one (d : ℕ) :
    unitaryBlockDiag (1 : Matrix (Fin d) (Fin d) ℂ) 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp [unitaryBlockDiag]
  · simp [unitaryBlockDiag, (Fin.castSucc_ne_last b).symm]
  · simp [unitaryBlockDiag, Fin.castSucc_ne_last]
  · simp [unitaryBlockDiag, Matrix.one_apply, Fin.castSucc_inj]

/-- Every unitary pair `(U, θ) ∈ U(d) × U(1)` embeds into `U(d, 1)` via `unitaryBlockDiag`. -/
theorem unitaryBlockDiag_isUnitarySig {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    IsUnitarySig d (unitaryBlockDiag U θ) := by
  rw [isUnitarySig_iff_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [sigMatrix_eq_diag, Matrix.mul_diagonal, Fin.castSucc_ne_last, ↓reduceIte, mul_one,
    mul_neg, Matrix.conjTranspose_apply]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp only [unitaryBlockDiag, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      star_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.diagonal_apply_eq, ↓reduceIte]
    have hmul : star θ * θ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ, one_pow,
        Complex.ofReal_one]
    linear_combination -hmul
  · simp [unitaryBlockDiag, (Fin.castSucc_ne_last b).symm]
  · simp [unitaryBlockDiag, Fin.castSucc_ne_last]
  · simp only [unitaryBlockDiag, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      star_zero, mul_zero, add_zero, Matrix.diagonal_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
      ↓reduceIte]
    have hba := congrFun (congrFun hU a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hba

/-- Action of `unitaryBlockDiag U θ` on `B_d`: `unitaryAutomorphyFactor = θ` and
`unitaryBallAct = θ⁻¹ • (U *ᵥ z)`. -/
theorem unitaryBallAct_blockDiag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) {θ : ℂ}
    (z : Fin d → ℂ) :
    unitaryAutomorphyFactor (unitaryBlockDiag U θ) z = θ ∧
      unitaryBallAct (unitaryBlockDiag U θ) z = θ⁻¹ • (U *ᵥ z) := by
  have hden : unitaryAutomorphyFactor (unitaryBlockDiag U θ) z = θ := by
    rw [unitaryAutomorphyFactor_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [unitaryBlockDiag, ballLift_eq_snoc]
  refine ⟨hden, funext fun i ↦ ?_⟩
  rw [unitaryBallAct_def]
  change (unitaryBlockDiag U θ *ᵥ ballLift z) i.castSucc /
      unitaryAutomorphyFactor (unitaryBlockDiag U θ) z = θ⁻¹ * (U *ᵥ z) i
  rw [hden, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [unitaryBlockDiag, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
    zero_mul, add_zero, ballLift_eq_snoc, Fin.snoc_castSucc, div_eq_inv_mul]
  rfl

/-- Concrete holomorphic polydisc chart embedding around an interior CM point `z_cm ∈ B_d` with
polydisc radius profile `rad : Fin d → ℝ`, defined via the `U(d, 1)` boost `unitaryBallBoost z_cm`.
-/
@[expose] def cmChartEmbed {d : ℕ} (z_cm : Fin d → ℂ) (rad : Fin d → ℝ)
    (w : Fin d → ℂ) : Fin d → ℂ :=
  polydiscEmbedAt (unitaryBallBoost z_cm) rad w

/-- Explicit inverse local coordinate map `z ↦ (rad_i)⁻¹ · (unitaryBallBoost (-z_cm) · z)_i`
attached to the formal polydisc chart around `z_cm ∈ B_d`. -/
@[expose] def cmChartCoord {d : ℕ} (z_cm : Fin d → ℂ) (rad : Fin d → ℝ)
    (z : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ ((rad i : ℝ) : ℂ)⁻¹ * unitaryBallAct (unitaryBallBoost (-z_cm)) z i

/-- Definitional unfolding of `cmChartEmbed`. -/
theorem cmChartEmbed_def {d : ℕ} (z_cm : Fin d → ℂ) (rad : Fin d → ℝ) (w : Fin d → ℂ) :
    cmChartEmbed z_cm rad w = polydiscEmbedAt (unitaryBallBoost z_cm) rad w :=
  rfl

/-- Origin center evaluation `cmChartEmbed z_cm rad 0 = z_cm` for every `z_cm ∈ B_d`. -/
@[simp]
theorem cmChartEmbed_zero {d : ℕ} {z_cm : Fin d → ℂ} (hz : InUnitBall z_cm)
    (rad : Fin d → ℝ) :
    cmChartEmbed z_cm rad 0 = z_cm := by
  rw [cmChartEmbed_def, polydiscEmbedAt_zero, unitaryBallAct_boost_zero hz]

/-- Center coordinate evaluation `cmChartCoord z_cm rad z_cm = 0` for every `z_cm ∈ B_d`. -/
@[simp]
theorem cmChartCoord_self {d : ℕ} {z_cm : Fin d → ℂ} (hz : InUnitBall z_cm)
    (rad : Fin d → ℝ) :
    cmChartCoord z_cm rad z_cm = 0 := by
  ext i
  simp [cmChartCoord, unitaryBallAct_boost_neg_self hz]

/-- **Holomorphic CM Polydisc Chart Embedding Theorem**: for `1 ≤ d`, `z_cm ∈ B_d`,
`0 ≤ rad i`, `∑ rad_i² ≤ 1`, and `w ∈ Δ(1)`, `cmChartEmbed z_cm rad w` lies in `B_d` with exact
boundary-distance formula. -/
theorem cmChartEmbed_mem_unitBall {d : ℕ} (hd : 1 ≤ d) {z_cm : Fin d → ℂ} (hz : InUnitBall z_cm)
    {rad : Fin d → ℝ} (hrad_nn : ∀ i, 0 ≤ rad i) (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ 1)
    {w : Fin d → ℂ} (hw : InPolydisc (fun _ ↦ 1) w) :
    InUnitBall (cmChartEmbed z_cm rad w) ∧
      1 - ballNormSq (cmChartEmbed z_cm rad w) =
        (1 - ballNormSq (polydiscEmbedOrigin rad w)) /
          ‖unitaryAutomorphyFactor (unitaryBallBoost z_cm) (polydiscEmbedOrigin rad w)‖ ^ 2 :=
  polydiscEmbedAt_mem_unitBall hd (unitaryBallBoost_isUnitarySig hz) hrad_nn hrad_sum hw

/-- **Exact Chart-Coordinate Inversion**: on the open unit polydisc `Δ(1)` with `0 < rad i` and
`∑ rad_i² ≤ 1`, `cmChartCoord z_cm rad` is an exact left inverse of `cmChartEmbed z_cm rad`. -/
theorem cmChartCoord_cmChartEmbed {d : ℕ} (hd : 1 ≤ d) {z_cm : Fin d → ℂ} (hz : InUnitBall z_cm)
    {rad : Fin d → ℝ} (hrad_pos : ∀ i, 0 < rad i) (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ 1)
    {w : Fin d → ℂ} (hw : InPolydisc (fun _ ↦ 1) w) :
    cmChartCoord z_cm rad (cmChartEmbed z_cm rad w) = w := by
  have horig : InUnitBall (polydiscEmbedOrigin rad w) :=
    (polydiscEmbedOrigin_mem_unitBall hd (fun i ↦ (hrad_pos i).le) hrad_sum hw).1
  ext i
  rw [cmChartCoord, cmChartEmbed_def, polydiscEmbedAt_def,
    ← unitaryBallAct_mul (unitaryBallBoost_isUnitarySig hz) horig,
    unitaryBallBoost_neg_mul hz, unitaryBallAct_one, polydiscEmbedOrigin_apply]
  have hr : ((rad i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hrad_pos i).ne'
  rw [inv_mul_cancel_left₀ hr]

/-- **Exact Bergman Potential Transport Along the CM Formal Chart**: at every point `w ∈ Δ(1)`,
the unit-ball Bergman potential pulls back under `cmChartEmbed z_cm rad` by the automorphy factor
of `unitaryBallBoost z_cm`. -/
theorem ballBergmanPotential_cmChartEmbed {d : ℕ} (hd : 1 ≤ d) {z_cm : Fin d → ℂ}
    (hz : InUnitBall z_cm) {rad : Fin d → ℝ} (hrad_nn : ∀ i, 0 ≤ rad i)
    (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ 1) {w : Fin d → ℂ} (hw : InPolydisc (fun _ ↦ 1) w) :
    ballBergmanPotential (cmChartEmbed z_cm rad w) =
      ballBergmanPotential (polydiscEmbedOrigin rad w) +
        2 * Real.log ‖unitaryAutomorphyFactor (unitaryBallBoost z_cm)
          (polydiscEmbedOrigin rad w)‖ := by
  have horig : InUnitBall (polydiscEmbedOrigin rad w) :=
    (polydiscEmbedOrigin_mem_unitBall hd hrad_nn hrad_sum hw).1
  exact ballBergmanPotential_unitaryBallAct (unitaryBallBoost_isUnitarySig hz) horig

end BallBoostCharts

/-! ### Section 2: Truncated Formal Jet Algebra $J^{(<K)}$ and Taylor Truncation Homomorphism -/

section TruncatedJetAlgebra

/-- Ideal of formal multivariate power series vanishing to total order `≥ K`:
`jetOrderIdeal R ι K = {f ∈ MvPowerSeries ι R | ∀ m, m.degree < K → coeff m f = 0}`. -/
@[expose] def jetOrderIdeal (R : Type*) [CommRing R] (ι : Type*) (K : ℕ) :
    Ideal (MvPowerSeries ι R) where
  carrier := {f | ∀ m : ι →₀ ℕ, m.degree < K → MvPowerSeries.coeff m f = 0}
  add_mem' hf hg m hm := by
    rw [map_add, hf m hm, hg m hm, add_zero]
  zero_mem' m _ := by
    rw [map_zero]
  smul_mem' a f hf m hm := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hdeg : x.2.degree < K := by
      have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hle : x.2.degree ≤ m.degree := by
        rw [← hadd, map_add]
        exact Nat.le_add_left _ _
      exact lt_of_le_of_lt hle hm
    rw [hf x.2 hdeg, mul_zero]

/-- Membership characterization of `jetOrderIdeal R ι K`. -/
theorem mem_jetOrderIdeal_iff {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    {f : MvPowerSeries ι R} :
    f ∈ jetOrderIdeal R ι K ↔ ∀ m : ι →₀ ℕ, m.degree < K → MvPowerSeries.coeff m f = 0 :=
  Iff.rfl

/-- Exact equivalence between `jetOrderIdeal R ι K` and `MvPowerSeries.order ≥ K`. -/
theorem mem_jetOrderIdeal_iff_le_order {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    {f : MvPowerSeries ι R} :
    f ∈ jetOrderIdeal R ι K ↔ (K : ℕ∞) ≤ f.order := by
  rw [mem_jetOrderIdeal_iff]
  refine ⟨fun h ↦ MvPowerSeries.le_order fun m hm ↦ h m (Nat.cast_lt.mp hm), fun h m hm ↦ ?_⟩
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hm) h)

/-- At truncation order `K = 0`, `jetOrderIdeal R ι 0 = ⊤`. -/
@[simp]
theorem jetOrderIdeal_zero (R : Type*) [CommRing R] (ι : Type*) :
    jetOrderIdeal R ι 0 = ⊤ := by
  ext f
  simp [mem_jetOrderIdeal_iff]

/-- Antitonicity of `jetOrderIdeal` in the truncation order: `K₁ ≤ K₂ → I_{K₂} ≤ I_{K₁}`. -/
theorem jetOrderIdeal_anti (R : Type*) [CommRing R] (ι : Type*) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    jetOrderIdeal R ι K₂ ≤ jetOrderIdeal R ι K₁ := fun _ hf m hm ↦
  hf m (lt_of_lt_of_le hm hK)

/-- **Multiplicative Filtration Law for `jetOrderIdeal`**:
`jetOrderIdeal R ι K₁ * jetOrderIdeal R ι K₂ ≤ jetOrderIdeal R ι (K₁ + K₂)`. -/
theorem jetOrderIdeal_mul_le (R : Type*) [CommRing R] (ι : Type*) (K₁ K₂ : ℕ) :
    jetOrderIdeal R ι K₁ * jetOrderIdeal R ι K₂ ≤ jetOrderIdeal R ι (K₁ + K₂) := by
  rw [Ideal.mul_le]
  intro f hf g hg
  rw [mem_jetOrderIdeal_iff_le_order] at hf hg ⊢
  calc ((K₁ + K₂ : ℕ) : ℕ∞) = (K₁ : ℕ∞) + (K₂ : ℕ∞) := Nat.cast_add K₁ K₂
    _ ≤ f.order + g.order := add_le_add hf hg
    _ ≤ (f * g).order := MvPowerSeries.le_order_mul

/-- Truncated formal jet algebra `J^(<K)(R, ι) = R⟦T_i⟧ / jetOrderIdeal R ι K`. -/
abbrev TruncJetAlgebra (R : Type*) [CommRing R] (ι : Type*) (K : ℕ) : Type _ :=
  MvPowerSeries ι R ⧸ jetOrderIdeal R ι K

/-- Canonical **Taylor jet truncation $R$-algebra homomorphism**
`J^(<K) : MvPowerSeries ι R →ₐ[R] TruncJetAlgebra R ι K`. -/
@[expose] def jetTruncHom (R : Type*) [CommRing R] (ι : Type*) (K : ℕ) :
    MvPowerSeries ι R →ₐ[R] TruncJetAlgebra R ι K :=
  Ideal.Quotient.mkₐ R (jetOrderIdeal R ι K)

/-- Kernel characterization: `jetTruncHom R ι K f = 0 ↔ (K : ℕ∞) ≤ f.order`. -/
theorem jetTruncHom_eq_zero_iff_le_order {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    {f : MvPowerSeries ι R} :
    jetTruncHom R ι K f = 0 ↔ (K : ℕ∞) ≤ f.order := by
  rw [← mem_jetOrderIdeal_iff_le_order, jetTruncHom, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Exact equality criterion in `TruncJetAlgebra R ι K`: two formal power series have the same
order-`< K` jet if and only if all coefficients of total degree `< K` coincide. -/
theorem jetTruncHom_eq_iff {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    {f g : MvPowerSeries ι R} :
    jetTruncHom R ι K f = jetTruncHom R ι K g ↔
      ∀ m : ι →₀ ℕ, m.degree < K → MvPowerSeries.coeff m f = MvPowerSeries.coeff m g := by
  rw [← sub_eq_zero, ← map_sub, jetTruncHom, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, mem_jetOrderIdeal_iff]
  refine ⟨fun h m hm ↦ sub_eq_zero.mp (by simpa [map_sub] using h m hm), fun h m hm ↦ ?_⟩
  rw [map_sub, h m hm, sub_self]

/-- Surjectivity of the Taylor jet truncation homomorphism `jetTruncHom R ι K`. -/
theorem jetTruncHom_surjective (R : Type*) [CommRing R] (ι : Type*) (K : ℕ) :
    Function.Surjective (jetTruncHom R ι K) :=
  Ideal.Quotient.mk_surjective

/-- Functorial jet-tower transition $R$-algebra homomorphism
`J^(<K₂)(R, ι) →ₐ[R] J^(<K₁)(R, ι)` for `K₁ ≤ K₂`. -/
@[expose] def jetProjHom (R : Type*) [CommRing R] (ι : Type*) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    TruncJetAlgebra R ι K₂ →ₐ[R] TruncJetAlgebra R ι K₁ :=
  Ideal.Quotient.liftₐ (jetOrderIdeal R ι K₂) (jetTruncHom R ι K₁)
    (fun f hf ↦ by
      rw [jetTruncHom, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact jetOrderIdeal_anti R ι hK hf)

/-- Compatibility of `jetProjHom` with `jetTruncHom`:
`jetProjHom R ι hK (jetTruncHom R ι K₂ f) = jetTruncHom R ι K₁ f`. -/
@[simp]
theorem jetProjHom_jetTruncHom (R : Type*) [CommRing R] (ι : Type*) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (f : MvPowerSeries ι R) :
    jetProjHom R ι hK (jetTruncHom R ι K₂ f) = jetTruncHom R ι K₁ f :=
  rfl

/-- Functorial composition of tower transition homomorphisms:
`(jetProjHom R ι h₁₂).comp (jetProjHom R ι h₂₃) = jetProjHom R ι (h₁₂.trans h₂₃)`. -/
theorem jetProjHom_comp (R : Type*) [CommRing R] (ι : Type*) {K₁ K₂ K₃ : ℕ}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃) :
    (jetProjHom R ι h₁₂).comp (jetProjHom R ι h₂₃) = jetProjHom R ι (h₁₂.trans h₂₃) := by
  ext x
  obtain ⟨f, rfl⟩ := jetTruncHom_surjective R ι K₃ x
  rfl

/-- Well-defined `R`-linear coefficient extraction `truncJetCoeff m hm` on `TruncJetAlgebra R ι K`
for any multi-index `m` with `m.degree < K`. -/
@[expose] def truncJetCoeff {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    (m : ι →₀ ℕ) (hm : m.degree < K) : TruncJetAlgebra R ι K →ₗ[R] R :=
  Submodule.liftQ ((jetOrderIdeal R ι K).restrictScalars R)
    (MvPowerSeries.coeff (R := R) m)
    (fun _ hf ↦ LinearMap.mem_ker.mpr (hf m hm))

/-- Evaluating `truncJetCoeff m hm` on `jetTruncHom R ι K f` recovers `MvPowerSeries.coeff m f`. -/
@[simp]
theorem truncJetCoeff_jetTruncHom {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    (m : ι →₀ ℕ) (hm : m.degree < K) (f : MvPowerSeries ι R) :
    truncJetCoeff m hm (jetTruncHom R ι K f) = MvPowerSeries.coeff m f :=
  rfl

/-- Multi-index coefficient map `jetCoeffs f : (ι → ℕ) → R` bridging `MvPowerSeries ι R` with
`SerreTateMetric.jetIndexSet` for finite coordinate index type `ι`. -/
@[expose] def jetCoeffs {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (f : MvPowerSeries ι R) : (ι → ℕ) → R :=
  fun α ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) f

/-- Definitional unfolding of `jetCoeffs`. -/
theorem jetCoeffs_apply {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (f : MvPowerSeries ι R) (α : ι → ℕ) :
    jetCoeffs f α = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) f :=
  rfl

/-- Zero power series has identically zero `jetCoeffs`. -/
@[simp]
theorem jetCoeffs_zero {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] :
    jetCoeffs (0 : MvPowerSeries ι R) = 0 := by
  ext _
  simp [jetCoeffs_apply]

/-- Additivity of `jetCoeffs`: `jetCoeffs (f + g) = jetCoeffs f + jetCoeffs g`. -/
@[simp]
theorem jetCoeffs_add {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (f g : MvPowerSeries ι R) :
    jetCoeffs (f + g) = jetCoeffs f + jetCoeffs g := by
  ext α
  simp [jetCoeffs_apply]

/-- Cauchy convolution product on multi-index coefficient functions `(ι → ℕ) → R`:
`(c₁ ★ c₂)(α) = ∑_{β ≤ α} c₁(β) · c₂(α - β)`. -/
@[expose] def jetCauchyMul {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : (ι → ℕ) → R) : (ι → ℕ) → R :=
  fun α ↦ ∑ β ∈ Fintype.piFinset (fun i : ι ↦ Finset.range (α i + 1)),
    c₁ β * c₂ (fun i ↦ α i - β i)

/-- **Exact Multi-Index Cauchy Convolution Formula**: for any `f, g : MvPowerSeries ι R`,
`jetCoeffs (f * g) = jetCauchyMul (jetCoeffs f) (jetCoeffs g)`. -/
theorem jetCoeffs_mul {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : MvPowerSeries ι R) :
    jetCoeffs (f * g) = jetCauchyMul (jetCoeffs f) (jetCoeffs g) := by
  ext α
  rw [jetCoeffs_apply, MvPowerSeries.coeff_mul, jetCauchyMul]
  refine Finset.sum_bij (fun x _ ↦ (Finsupp.equivFunOnFinite x.1 : ι → ℕ))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun β hβ ↦ ?_) (fun x hx ↦ ?_)
  · have hadd : x.1 + x.2 = Finsupp.equivFunOnFinite.symm α := Finset.mem_antidiagonal.mp hx
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
    have hi : x.1 i + x.2 i = α i := by
      have := congrFun (congrArg DFunLike.coe hadd) i
      simpa using this
    change x.1 i < α i + 1
    omega
  · have h1 : x₁.1 = x₂.1 := Finsupp.equivFunOnFinite.injective h
    have ha1 := Finset.mem_antidiagonal.mp hx₁
    have ha2 := Finset.mem_antidiagonal.mp hx₂
    have h2 : x₁.2 = x₂.2 := by
      ext i
      have hi1 : x₁.1 i + x₁.2 i = α i := by simpa using congrFun (congrArg DFunLike.coe ha1) i
      have hi2 : x₂.1 i + x₂.2 i = α i := by simpa using congrFun (congrArg DFunLike.coe ha2) i
      rw [h1] at hi1
      omega
    exact Prod.ext h1 h2
  · refine ⟨(Finsupp.equivFunOnFinite.symm β, Finsupp.equivFunOnFinite.symm (fun i ↦ α i - β i)),
      ?_, by simp⟩
    rw [Finset.mem_antidiagonal]
    ext i
    have hle : β i ≤ α i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ i))
    simp [Nat.add_sub_cancel' hle]
  · have hadd : x.1 + x.2 = Finsupp.equivFunOnFinite.symm α := Finset.mem_antidiagonal.mp hx
    have hx2 :
        Finsupp.equivFunOnFinite.symm (fun i ↦ α i - Finsupp.equivFunOnFinite x.1 i) = x.2 := by
      ext i
      have hi : x.1 i + x.2 i = α i := by simpa using congrFun (congrArg DFunLike.coe hadd) i
      change α i - x.1 i = x.2 i
      omega
    rw [jetCoeffs_apply, jetCoeffs_apply, Finsupp.equivFunOnFinite.symm_apply_apply, hx2]

private lemma finsupp_degree_symm_eq_sum {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    (Finsupp.equivFunOnFinite.symm α).degree = ∑ i : ι, α i := by
  change (Finsupp.equivFunOnFinite.symm α).sum (fun _ k ↦ k) = ∑ i : ι, α i
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

/-- Exact jet equality criterion on `SerreTateMetric.jetIndexSet`:
`jetTruncHom R ι K f = jetTruncHom R ι K g ↔ ∀ α ∈ jetIndexSet ι K, jetCoeffs f α = jetCoeffs g α`.
-/
theorem jetTruncHom_eq_iff_jetIndexSet {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : ℕ} {f g : MvPowerSeries ι R} :
    jetTruncHom R ι K f = jetTruncHom R ι K g ↔
      ∀ α ∈ jetIndexSet ι K, jetCoeffs f α = jetCoeffs g α := by
  rw [jetTruncHom_eq_iff]
  constructor
  · intro h α hα
    rw [jetCoeffs_apply, jetCoeffs_apply]
    exact h _ (by rw [finsupp_degree_symm_eq_sum]; exact mem_jetIndexSet_iff.mp hα)
  · intro h m hm
    have hα : Finsupp.equivFunOnFinite m ∈ jetIndexSet ι K := by
      rw [mem_jetIndexSet_iff, ← finsupp_degree_symm_eq_sum,
        Finsupp.equivFunOnFinite.symm_apply_apply]
      exact hm
    simpa [jetCoeffs_apply] using h _ hα

/-- **Bridge Between `MvPowerSeries.truncTotal` and `SerreTateMetric.evalJet`**: for every formal
power series `f : MvPowerSeries ι ℂ` and point `z : ι → ℂ`, evaluating the degree-`< K` polynomial
truncation `truncTotal K f` at `z` equals `evalJet K (jetCoeffs f) z`. -/
theorem eval_truncTotal_eq_evalJet {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (f : MvPowerSeries ι ℂ) (z : ι → ℂ) :
    MvPolynomial.eval z (MvPowerSeries.truncTotal K f) = evalJet K (jetCoeffs f) z := by
  rw [MvPowerSeries.truncTotal, MvPowerSeries.truncFinset_apply, map_sum, evalJet_def]
  refine Finset.sum_bij (fun m _ ↦ Finsupp.equivFunOnFinite m)
    (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.injective h)
    (fun α hα ↦ ⟨Finsupp.equivFunOnFinite.symm α, ?_, Finsupp.equivFunOnFinite.apply_symm_apply α⟩)
    (fun m _ ↦ ?_)
  · rw [mem_jetIndexSet_iff, ← finsupp_degree_symm_eq_sum,
      Finsupp.equivFunOnFinite.symm_apply_apply]
    simpa using hm
  · have hlt : (Finsupp.equivFunOnFinite.symm α).degree < K := by
      rw [finsupp_degree_symm_eq_sum]
      exact mem_jetIndexSet_iff.mp hα
    simpa using hlt
  · rw [MvPolynomial.eval_monomial, jetCoeffs_apply, Finsupp.equivFunOnFinite.symm_apply_apply,
      polydiscMonomial_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl

end TruncatedJetAlgebra

/-! ### Section 3: Diagonal Scaling, Coordinate Permutations, and CM Reflex Equivariance -/

section ReflexAutomorphisms

private def diagScaleFun {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (lam : ι → R) (f : MvPowerSeries ι R) : MvPowerSeries ι R :=
  fun m ↦ (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m f

/-- Diagonal coordinate-scaling $R$-algebra endomorphism on `MvPowerSeries ι R`:
`coeff m (diagScaleSeries lam f) = (∏ i, lam i ^ m i) * coeff m f`. -/
def diagScaleSeries {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (lam : ι → R) : MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R where
  toFun := diagScaleFun lam
  map_one' := by
    classical
    ext m
    change (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m 1 = MvPowerSeries.coeff m 1
    rw [MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  map_mul' f g := by
    classical
    ext m
    change (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m (f * g) =
      MvPowerSeries.coeff m (diagScaleFun lam f * diagScaleFun lam g)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hprod : ∏ i : ι, lam i ^ m i =
        (∏ i : ι, lam i ^ x.1 i) * (∏ i : ι, lam i ^ x.2 i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add]
      congr 1
      exact (congrFun (congrArg DFunLike.coe hadd) i).symm
    change (∏ i : ι, lam i ^ m i) * (MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 g) =
      ((∏ i : ι, lam i ^ x.1 i) * MvPowerSeries.coeff x.1 f) *
        ((∏ i : ι, lam i ^ x.2 i) * MvPowerSeries.coeff x.2 g)
    rw [hprod]
    ring
  map_zero' := by
    ext m
    change (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m 0 = MvPowerSeries.coeff m 0
    simp
  map_add' f g := by
    ext m
    change (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m (f + g) =
      (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m f +
        (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m g
    rw [map_add, mul_add]
  commutes' r := by
    classical
    ext m
    change (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m (MvPowerSeries.C r) =
      MvPowerSeries.coeff m (MvPowerSeries.C r)
    rw [MvPowerSeries.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]

/-- Coefficient formula for `diagScaleSeries`. -/
@[simp]
theorem coeff_diagScaleSeries {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (lam : ι → R) (f : MvPowerSeries ι R) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (diagScaleSeries lam f) =
      (∏ i : ι, lam i ^ m i) * MvPowerSeries.coeff m f := by
  rfl

/-- Identity scaling `diagScaleSeries 1 = AlgHom.id`. -/
@[simp]
theorem diagScaleSeries_one (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] :
    diagScaleSeries (1 : ι → R) = AlgHom.id R (MvPowerSeries ι R) := by
  ext f m
  simp

/-- Multiplicative composition law for diagonal scaling:
`(diagScaleSeries lam₁).comp (diagScaleSeries lam₂) = diagScaleSeries (lam₁ * lam₂)`. -/
theorem diagScaleSeries_comp {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (lam₁ lam₂ : ι → R) :
    (diagScaleSeries lam₁).comp (diagScaleSeries lam₂) = diagScaleSeries (lam₁ * lam₂) := by
  ext f m
  simp only [AlgHom.comp_apply, coeff_diagScaleSeries, Pi.mul_apply, mul_pow,
    Finset.prod_mul_distrib, mul_assoc]

/-- Exact identification of `jetCoeffs (diagScaleSeries lam f)` with `SerreTateMetric.diagScaleJet`
over `ℂ`. -/
theorem jetCoeffs_diagScaleSeries_eq_diagScaleJet {ι : Type*} [Fintype ι]
    (lam : ι → ℂ) (f : MvPowerSeries ι ℂ) :
    jetCoeffs (diagScaleSeries lam f) = diagScaleJet lam (jetCoeffs f) := by
  ext α
  rfl

/-- `diagScaleSeries lam` preserves the order-`≥ K` vanishing ideal `jetOrderIdeal R ι K`. -/
theorem diagScaleSeries_mem_jetOrderIdeal {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {K : ℕ} (lam : ι → R) {f : MvPowerSeries ι R} (hf : f ∈ jetOrderIdeal R ι K) :
    diagScaleSeries lam f ∈ jetOrderIdeal R ι K := fun m hm ↦ by
  rw [coeff_diagScaleSeries, hf m hm, mul_zero]

/-- Induced diagonal-scaling $R$-algebra endomorphism on `TruncJetAlgebra R ι K`. -/
@[expose] def diagScaleTruncJet {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (K : ℕ)
    (lam : ι → R) : TruncJetAlgebra R ι K →ₐ[R] TruncJetAlgebra R ι K :=
  Ideal.Quotient.liftₐ (jetOrderIdeal R ι K)
    ((jetTruncHom R ι K).comp (diagScaleSeries lam))
    (fun f hf ↦ by
      rw [AlgHom.comp_apply, jetTruncHom, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact diagScaleSeries_mem_jetOrderIdeal lam hf)

/-- Intertwining of `diagScaleTruncJet` with `jetTruncHom`. -/
@[simp]
theorem diagScaleTruncJet_jetTruncHom {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (K : ℕ)
    (lam : ι → R) (f : MvPowerSeries ι R) :
    diagScaleTruncJet K lam (jetTruncHom R ι K f) = jetTruncHom R ι K (diagScaleSeries lam f) :=
  rfl

/-- Unit diagonal scaling $R$-algebra automorphism on `MvPowerSeries ι R`. -/
@[expose] def diagScaleSeriesEquiv {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (u : ι → Rˣ) : MvPowerSeries ι R ≃ₐ[R] MvPowerSeries ι R :=
  AlgEquiv.ofAlgHom
    (diagScaleSeries (fun i ↦ (u i : R)))
    (diagScaleSeries (fun i ↦ (((u i)⁻¹ : Rˣ) : R)))
    (by
      rw [diagScaleSeries_comp]
      have h1 : (fun i ↦ (u i : R)) * (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) = (1 : ι → R) := by
        ext i; simp
      rw [h1, diagScaleSeries_one])
    (by
      rw [diagScaleSeries_comp]
      have h1 : (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) * (fun i ↦ (u i : R)) = (1 : ι → R) := by
        ext i; simp
      rw [h1, diagScaleSeries_one])

/-- Coefficient formula for `diagScaleSeriesEquiv`. -/
@[simp]
theorem coeff_diagScaleSeriesEquiv {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (u : ι → Rˣ) (f : MvPowerSeries ι R) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (diagScaleSeriesEquiv u f) =
      (∏ i : ι, (u i : R) ^ m i) * MvPowerSeries.coeff m f :=
  coeff_diagScaleSeries (fun i ↦ (u i : R)) f m

private def permSeriesFun {R : Type*} [CommRing R] {ι : Type*}
    (g : Equiv.Perm ι) (f : MvPowerSeries ι R) : MvPowerSeries ι R :=
  fun m ↦ MvPowerSeries.coeff (m.equivMapDomain g.symm) f

private lemma equivMapDomain_eq_zero_iff {ι : Type*} (g : Equiv.Perm ι) (m : ι →₀ ℕ) :
    m.equivMapDomain g = 0 ↔ m = 0 := by
  constructor
  · intro h0
    ext i
    have hi := congrFun (congrArg DFunLike.coe h0) (g i)
    simpa [Finsupp.equivMapDomain_apply] using hi
  · rintro rfl
    simp

/-- Coordinate-permutation $R$-algebra endomorphism on `MvPowerSeries ι R` induced by
`g : Equiv.Perm ι`, acting on coefficients by `coeff m (permSeriesHom g f) = coeff (m ∘ g) f`. -/
def permSeriesHom {R : Type*} [CommRing R] {ι : Type*}
    (g : Equiv.Perm ι) : MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R where
  toFun := permSeriesFun g
  map_one' := by
    classical
    ext m
    change MvPowerSeries.coeff (m.equivMapDomain g.symm) (1 : MvPowerSeries ι R) =
      MvPowerSeries.coeff m 1
    simp only [MvPowerSeries.coeff_one, equivMapDomain_eq_zero_iff]
  map_mul' f h := by
    classical
    ext m
    change MvPowerSeries.coeff (m.equivMapDomain g.symm) (f * h) =
      MvPowerSeries.coeff m (permSeriesFun g f * permSeriesFun g h)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_bij (fun x _ ↦ (x.1.equivMapDomain g, x.2.equivMapDomain g))
      (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ heq ↦ ?_)
      (fun y hy ↦ ⟨(y.1.equivMapDomain g.symm, y.2.equivMapDomain g.symm), ?_, by
        ext i <;> simp [Finsupp.equivMapDomain_apply]⟩)
      (fun x _ ↦ by
        change MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 h =
          MvPowerSeries.coeff ((x.1.equivMapDomain g).equivMapDomain g.symm) f *
            MvPowerSeries.coeff ((x.2.equivMapDomain g).equivMapDomain g.symm) h
        have h1 : (x.1.equivMapDomain g).equivMapDomain g.symm = x.1 := by
          ext i; simp [Finsupp.equivMapDomain_apply]
        have h2 : (x.2.equivMapDomain g).equivMapDomain g.symm = x.2 := by
          ext i; simp [Finsupp.equivMapDomain_apply]
        rw [h1, h2])
    · rw [Finset.mem_antidiagonal] at hx ⊢
      ext i
      have hi := congrFun (congrArg DFunLike.coe hx) (g.symm i)
      simpa [Finsupp.equivMapDomain_apply] using hi
    · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_)
      · simpa [Finsupp.equivMapDomain_apply] using congrFun (congrArg DFunLike.coe h1) (g i)
      · simpa [Finsupp.equivMapDomain_apply] using congrFun (congrArg DFunLike.coe h2) (g i)
    · rw [Finset.mem_antidiagonal] at hy ⊢
      ext i
      have hi := congrFun (congrArg DFunLike.coe hy) (g i)
      simpa [Finsupp.equivMapDomain_apply] using hi
  map_zero' := by
    ext m
    change MvPowerSeries.coeff (m.equivMapDomain g.symm) (0 : MvPowerSeries ι R) =
      MvPowerSeries.coeff m 0
    simp
  map_add' f h := by
    ext m
    change MvPowerSeries.coeff (m.equivMapDomain g.symm) (f + h) =
      MvPowerSeries.coeff (m.equivMapDomain g.symm) f +
        MvPowerSeries.coeff (m.equivMapDomain g.symm) h
    rw [map_add]
  commutes' r := by
    classical
    ext m
    change MvPowerSeries.coeff (m.equivMapDomain g.symm) (MvPowerSeries.C r) =
      MvPowerSeries.coeff m (MvPowerSeries.C r)
    simp only [MvPowerSeries.coeff_C, equivMapDomain_eq_zero_iff]

/-- Coefficient formula for `permSeriesHom`. -/
@[simp]
theorem coeff_permSeriesHom {R : Type*} [CommRing R] {ι : Type*}
    (g : Equiv.Perm ι) (f : MvPowerSeries ι R) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (permSeriesHom g f) =
      MvPowerSeries.coeff (m.equivMapDomain g.symm) f := by
  rfl

/-- Identity permutation acts as `AlgHom.id` on `MvPowerSeries ι R`. -/
@[simp]
theorem permSeriesHom_one (R : Type*) [CommRing R] (ι : Type*) :
    permSeriesHom (1 : Equiv.Perm ι) = AlgHom.id R (MvPowerSeries ι R) := by
  ext f m
  simp only [coeff_permSeriesHom, AlgHom.coe_id, id_eq]
  refine congrArg (fun d ↦ MvPowerSeries.coeff d f) ?_
  ext i
  simp [Finsupp.equivMapDomain_apply]

/-- Composition law `(permSeriesHom g₁).comp (permSeriesHom g₂) = permSeriesHom (g₁ * g₂)`. -/
theorem permSeriesHom_comp {R : Type*} [CommRing R] {ι : Type*} (g₁ g₂ : Equiv.Perm ι) :
    (permSeriesHom (R := R) g₁).comp (permSeriesHom g₂) = permSeriesHom (g₁ * g₂) := by
  ext f m
  simp only [AlgHom.comp_apply, coeff_permSeriesHom]
  refine congrArg (fun d ↦ MvPowerSeries.coeff d f) ?_
  ext i
  simp [Finsupp.equivMapDomain_apply, Equiv.Perm.mul_apply]

/-- Coordinate-permutation $R$-algebra automorphism `permSeries g : MvPowerSeries ι R ≃ₐ[R] ...`.
-/
@[expose] def permSeries {R : Type*} [CommRing R] {ι : Type*} (g : Equiv.Perm ι) :
    MvPowerSeries ι R ≃ₐ[R] MvPowerSeries ι R :=
  AlgEquiv.ofAlgHom (permSeriesHom g) (permSeriesHom g⁻¹)
    (by rw [permSeriesHom_comp, mul_inv_cancel, permSeriesHom_one])
    (by rw [permSeriesHom_comp, inv_mul_cancel, permSeriesHom_one])

/-- Coefficient formula for `permSeries`. -/
@[simp]
theorem coeff_permSeries {R : Type*} [CommRing R] {ι : Type*}
    (g : Equiv.Perm ι) (f : MvPowerSeries ι R) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (permSeries g f) =
      MvPowerSeries.coeff (m.equivMapDomain g.symm) f :=
  coeff_permSeriesHom g f m

/-- Exact identification of `jetCoeffs (permSeries g f)` with `SerreTateMetric.permJet g` over `ℂ`.
-/
theorem jetCoeffs_permSeries_eq_permJet {ι : Type*} [Fintype ι]
    (g : Equiv.Perm ι) (f : MvPowerSeries ι ℂ) :
    jetCoeffs (permSeries g f) = permJet g (jetCoeffs f) := by
  ext α
  change MvPowerSeries.coeff ((Finsupp.equivFunOnFinite.symm α).equivMapDomain g.symm) f =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (α ∘ g)) f
  refine congrArg (fun d ↦ MvPowerSeries.coeff d f) ?_
  ext i
  simp [Finsupp.equivMapDomain_apply]

private lemma degree_equivMapDomain {ι : Type*} (g : Equiv.Perm ι) (m : ι →₀ ℕ) :
    (m.equivMapDomain g).degree = m.degree := by
  change (m.equivMapDomain g).sum (fun _ k ↦ k) = m.sum (fun _ k ↦ k)
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl)]

/-- `permSeries g` preserves `jetOrderIdeal R ι K` identically. -/
theorem permSeries_mem_jetOrderIdeal_iff {R : Type*} [CommRing R] {ι : Type*} {K : ℕ}
    (g : Equiv.Perm ι) (f : MvPowerSeries ι R) :
    permSeries g f ∈ jetOrderIdeal R ι K ↔ f ∈ jetOrderIdeal R ι K := by
  constructor
  · intro hf m hm
    have hdeg : (m.equivMapDomain g).degree < K := by
      rw [degree_equivMapDomain]
      exact hm
    have h := hf (m.equivMapDomain g) hdeg
    have hback : (m.equivMapDomain g).equivMapDomain g.symm = m := by
      ext i; simp [Finsupp.equivMapDomain_apply]
    simpa [permSeries, coeff_permSeriesHom, hback] using h
  · intro hf m hm
    have hdeg : (m.equivMapDomain g.symm).degree < K := by
      rw [degree_equivMapDomain]
      exact hm
    exact hf (m.equivMapDomain g.symm) hdeg

/-- Induced coordinate-permutation $R$-algebra automorphism on `TruncJetAlgebra R ι K`. -/
@[expose] def permTruncJet {R : Type*} [CommRing R] {ι : Type*} (K : ℕ) (g : Equiv.Perm ι) :
    TruncJetAlgebra R ι K ≃ₐ[R] TruncJetAlgebra R ι K :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (jetOrderIdeal R ι K) ((jetTruncHom R ι K).comp (permSeriesHom g))
      (fun f hf ↦ by
        rw [AlgHom.comp_apply, jetTruncHom, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact (permSeries_mem_jetOrderIdeal_iff g f).mpr hf))
    (Ideal.Quotient.liftₐ (jetOrderIdeal R ι K) ((jetTruncHom R ι K).comp (permSeriesHom g⁻¹))
      (fun f hf ↦ by
        rw [AlgHom.comp_apply, jetTruncHom, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact (permSeries_mem_jetOrderIdeal_iff g⁻¹ f).mpr hf))
    (by
      ext x
      obtain ⟨f, rfl⟩ := jetTruncHom_surjective R ι K x
      change jetTruncHom R ι K (permSeriesHom g (permSeriesHom g⁻¹ f)) = jetTruncHom R ι K f
      have hc := AlgHom.congr_fun (permSeriesHom_comp (R := R) g g⁻¹) f
      rw [mul_inv_cancel, permSeriesHom_one] at hc
      simpa using congrArg (jetTruncHom R ι K) hc)
    (by
      ext x
      obtain ⟨f, rfl⟩ := jetTruncHom_surjective R ι K x
      change jetTruncHom R ι K (permSeriesHom g⁻¹ (permSeriesHom g f)) = jetTruncHom R ι K f
      have hc := AlgHom.congr_fun (permSeriesHom_comp (R := R) g⁻¹ g) f
      rw [inv_mul_cancel, permSeriesHom_one] at hc
      simpa using congrArg (jetTruncHom R ι K) hc)

/-- Intertwining of `permTruncJet` with `jetTruncHom`. -/
@[simp]
theorem permTruncJet_jetTruncHom {R : Type*} [CommRing R] {ι : Type*} (K : ℕ)
    (g : Equiv.Perm ι) (f : MvPowerSeries ι R) :
    permTruncJet K g (jetTruncHom R ι K f) = jetTruncHom R ι K (permSeries g f) :=
  rfl

/-- Combined CM reflex automorphism on formal Serre–Tate power series over
`cmInflatedSubgroup ιK`, composing left reflex translation `cmReflexLeftPerm ιK τ` with a unit
diagonal reflex scaling `u`. -/
@[expose] def cmReflexSeriesEquiv {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (τ : cmInflatedSubgroup ιK)
    (u : cmInflatedSubgroup ιK → ℂˣ) :
    MvPowerSeries (cmInflatedSubgroup ιK) ℂ ≃ₐ[ℂ] MvPowerSeries (cmInflatedSubgroup ιK) ℂ :=
  let _instFT : Fintype (cmInflatedSubgroup ιK) := Fintype.ofFinite _
  (permSeries (cmReflexLeftPerm ιK τ)).trans (diagScaleSeriesEquiv u)

/-- Induced CM reflex $ℂ$-algebra automorphism on the truncated jet algebra
`TruncJetAlgebra ℂ (cmInflatedSubgroup ιK) K_ord`. -/
@[expose] def cmReflexTruncJetEquiv {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (K_ord : ℕ) (τ : cmInflatedSubgroup ιK)
    (u : cmInflatedSubgroup ιK → ℂˣ) :
    TruncJetAlgebra ℂ (cmInflatedSubgroup ιK) K_ord ≃ₐ[ℂ]
      TruncJetAlgebra ℂ (cmInflatedSubgroup ιK) K_ord :=
  let _instFT : Fintype (cmInflatedSubgroup ιK) := Fintype.ofFinite _
  (permTruncJet K_ord (cmReflexLeftPerm ιK τ)).trans
    (AlgEquiv.ofAlgHom
      (diagScaleTruncJet K_ord (fun σ ↦ (u σ : ℂ)))
      (diagScaleTruncJet K_ord (fun σ ↦ ((u σ)⁻¹ : ℂ)))
      (by
        ext x
        obtain ⟨f, rfl⟩ := jetTruncHom_surjective ℂ (cmInflatedSubgroup ιK) K_ord x
        change jetTruncHom ℂ _ K_ord
            (diagScaleSeries (fun σ ↦ (u σ : ℂ)) (diagScaleSeries (fun σ ↦ ((u σ)⁻¹ : ℂ)) f)) =
          jetTruncHom ℂ _ K_ord f
        have h1 : (fun σ ↦ (u σ : ℂ)) * (fun σ ↦ ((u σ)⁻¹ : ℂ)) = 1 := by ext σ; simp
        have hc := AlgHom.congr_fun
          (diagScaleSeries_comp (fun σ ↦ (u σ : ℂ)) (fun σ ↦ ((u σ)⁻¹ : ℂ))) f
        rw [h1, diagScaleSeries_one] at hc
        simpa using congrArg (jetTruncHom ℂ _ K_ord) hc)
      (by
        ext x
        obtain ⟨f, rfl⟩ := jetTruncHom_surjective ℂ (cmInflatedSubgroup ιK) K_ord x
        change jetTruncHom ℂ _ K_ord
            (diagScaleSeries (fun σ ↦ ((u σ)⁻¹ : ℂ)) (diagScaleSeries (fun σ ↦ (u σ : ℂ)) f)) =
          jetTruncHom ℂ _ K_ord f
        have h1 : (fun σ ↦ ((u σ)⁻¹ : ℂ)) * (fun σ ↦ (u σ : ℂ)) = 1 := by ext σ; simp
        have hc := AlgHom.congr_fun
          (diagScaleSeries_comp (fun σ ↦ ((u σ)⁻¹ : ℂ)) (fun σ ↦ (u σ : ℂ))) f
        rw [h1, diagScaleSeries_one] at hc
        simpa using congrArg (jetTruncHom ℂ _ K_ord) hc))

/-- Intertwining of `cmReflexTruncJetEquiv` with `jetTruncHom` and `cmReflexSeriesEquiv`. -/
@[simp]
theorem cmReflexTruncJetEquiv_jetTruncHom {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (K_ord : ℕ) (τ : cmInflatedSubgroup ιK)
    (u : cmInflatedSubgroup ιK → ℂˣ) (f : MvPowerSeries (cmInflatedSubgroup ιK) ℂ) :
    cmReflexTruncJetEquiv ιK K_ord τ u (jetTruncHom ℂ _ K_ord f) =
      jetTruncHom ℂ _ K_ord (cmReflexSeriesEquiv ιK τ u f) :=
  rfl

/-- **Exact Evaluation Equivariance Under CM Reflex Automorphisms**: on the truncated jet space
`J^(<K_ord)`, `cmReflexSeriesEquiv ιK τ u` acts on `evalJet` by diagonal scaling `z ↦ u · z`
followed by left reflex coordinate translation `σ ↦ τ * σ`. -/
theorem evalJet_cmReflexSeriesEquiv {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (K_ord : ℕ) (τ : cmInflatedSubgroup ιK)
    (u : cmInflatedSubgroup ιK → ℂˣ) (f : MvPowerSeries (cmInflatedSubgroup ιK) ℂ)
    (z : cmInflatedSubgroup ιK → ℂ) :
    let _instFT : Fintype (cmInflatedSubgroup ιK) := Fintype.ofFinite _
    let _instDec : DecidableEq (cmInflatedSubgroup ιK) := Classical.decEq _
    evalJet K_ord (jetCoeffs (cmReflexSeriesEquiv ιK τ u f)) z =
      evalJet K_ord (jetCoeffs f) (fun σ ↦ (u (τ * σ) : ℂ) * z (τ * σ)) := by
  intro _instFT _instDec
  have h1 : jetCoeffs (cmReflexSeriesEquiv ιK τ u f) =
      diagScaleJet (fun σ ↦ (u σ : ℂ)) (permJet (cmReflexLeftPerm ιK τ) (jetCoeffs f)) := by
    rw [cmReflexSeriesEquiv, AlgEquiv.trans_apply]
    change jetCoeffs (diagScaleSeries (fun σ ↦ (u σ : ℂ))
      (permSeries (cmReflexLeftPerm ιK τ) f)) = _
    rw [jetCoeffs_diagScaleSeries_eq_diagScaleJet, jetCoeffs_permSeries_eq_permJet]
  rw [h1, evalJet_diagScaleJet, evalJet_permJet]
  rfl

/-- **Exact Hermitian Serre–Tate Metric Isometry Under CM Reflex Automorphisms**: whenever the
diagonal reflex phases `u σ` lie on the unit circle (`‖(u σ : ℂ)‖ = 1`) and the polydisc radius
and Bergman weight profiles are `τ`-invariant, `cmReflexSeriesEquiv ιK τ u` is an exact Hermitian
isometry of `serreTateJetInner` and `serreTateJetNormSq` on `J^(<K_ord)`. -/
theorem serreTateJetInner_cmReflexSeries_isometry {K E : Type*} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (K_ord : ℕ)
    (τ : cmInflatedSubgroup ιK) (u : cmInflatedSubgroup ιK → ℂˣ)
    (hu : ∀ σ, ‖(u σ : ℂ)‖ = 1) (rad w : cmInflatedSubgroup ιK → ℝ)
    (hrad : ∀ σ, rad (τ * σ) = rad σ) (hw : ∀ σ, w (τ * σ) = w σ)
    (f₁ f₂ : MvPowerSeries (cmInflatedSubgroup ιK) ℂ) :
    let _instFT : Fintype (cmInflatedSubgroup ιK) := Fintype.ofFinite _
    let _instDec : DecidableEq (cmInflatedSubgroup ιK) := Classical.decEq _
    serreTateJetInner K_ord rad w
        (jetCoeffs (cmReflexSeriesEquiv ιK τ u f₁))
        (jetCoeffs (cmReflexSeriesEquiv ιK τ u f₂)) =
      serreTateJetInner K_ord rad w (jetCoeffs f₁) (jetCoeffs f₂) ∧
    serreTateJetNormSq K_ord rad w (jetCoeffs (cmReflexSeriesEquiv ιK τ u f₁)) =
      serreTateJetNormSq K_ord rad w (jetCoeffs f₁) := by
  intro _instFT _instDec
  have hcoef : ∀ f : MvPowerSeries (cmInflatedSubgroup ιK) ℂ,
      jetCoeffs (cmReflexSeriesEquiv ιK τ u f) =
        diagScaleJet (fun σ ↦ (u σ : ℂ)) (permJet (cmReflexLeftPerm ιK τ) (jetCoeffs f)) :=
    fun f ↦ by
      rw [cmReflexSeriesEquiv, AlgEquiv.trans_apply]
      change jetCoeffs (diagScaleSeries (fun σ ↦ (u σ : ℂ))
        (permSeries (cmReflexLeftPerm ιK τ) f)) = _
      rw [jetCoeffs_diagScaleSeries_eq_diagScaleJet, jetCoeffs_permSeries_eq_permJet]
  have hinner : serreTateJetInner K_ord rad w
      (jetCoeffs (cmReflexSeriesEquiv ιK τ u f₁))
      (jetCoeffs (cmReflexSeriesEquiv ιK τ u f₂)) =
      serreTateJetInner K_ord rad w (jetCoeffs f₁) (jetCoeffs f₂) := by
    rw [hcoef f₁, hcoef f₂, serreTateJetInner_torus_isometry K_ord rad w hu]
    exact serreTateJetInner_cmReflex_isometry ιK K_ord τ rad w hrad hw (jetCoeffs f₁)
      (jetCoeffs f₂)
  have hnorm : serreTateJetNormSq K_ord rad w (jetCoeffs (cmReflexSeriesEquiv ιK τ u f₁)) =
      serreTateJetNormSq K_ord rad w (jetCoeffs f₁) := by
    rw [hcoef f₁, serreTateJetNormSq_torus_isometry K_ord rad w hu]
    exact serreTateJetNormSq_permJet_isometry K_ord (cmReflexLeftPerm ιK τ)
      (funext fun σ ↦ hrad σ) (funext fun σ ↦ hw σ) (jetCoeffs f₁)
  exact ⟨hinner, hnorm⟩

/-- **Exact Radius Transport and Bounded Distortion of Formal Diagonal Scaling**: on `J^(<K)`
(`1 ≤ K`), `diagScaleSeries lam` transports `serreTateJetNormSq` by Jacobian
`∏ i, (‖lam i‖²)⁻¹` and obeys the sharp `m^(2(K-1)) / M^(2(K-1))` distortion bounds when
`0 < m ≤ ‖lam i‖ ≤ M` (`m ≤ 1 ≤ M`). -/
theorem serreTateJetNormSq_diagScaleSeries_distortion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : 1 ≤ K) {rad w : ι → ℝ} (hrad : ∀ i, 0 ≤ rad i) (hw : ∀ i, 0 < w i)
    {lam : ι → ℂ} {m M : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (h1M : 1 ≤ M)
    (hlam : ∀ i, m ≤ ‖lam i‖ ∧ ‖lam i‖ ≤ M) (f : MvPowerSeries ι ℂ) :
    serreTateJetNormSq K rad w (jetCoeffs (diagScaleSeries lam f)) =
        (∏ i : ι, (‖lam i‖ ^ 2)⁻¹) *
          serreTateJetNormSq K (fun i ↦ ‖lam i‖ * rad i) w (jetCoeffs f) ∧
      m ^ (2 * (K - 1)) * serreTateJetNormSq K rad w (jetCoeffs f) ≤
        serreTateJetNormSq K rad w (jetCoeffs (diagScaleSeries lam f)) ∧
      serreTateJetNormSq K rad w (jetCoeffs (diagScaleSeries lam f)) ≤
        M ^ (2 * (K - 1)) * serreTateJetNormSq K rad w (jetCoeffs f) := by
  have hne : ∀ i, lam i ≠ 0 := fun i ↦
    norm_pos_iff.mp (lt_of_lt_of_le hm0 (hlam i).1)
  rw [jetCoeffs_diagScaleSeries_eq_diagScaleJet]
  have hdist := serreTateJetNormSq_diagScale_distortion hK hrad hw hm0 hm1 h1M hlam (jetCoeffs f)
  exact ⟨serreTateJetNormSq_diagScale K rad w hne (jetCoeffs f), hdist.1, hdist.2⟩

end ReflexAutomorphisms

/-! ### Section 4: Closed Ground Non-Vacuity and Sharpness Realizations -/

section GroundRealizations

/-- **Closed `0`-Binder Ground Realization on `B₂`**: around the interior CM point
`z_cm = (1/2, 0) ∈ B₂` with polydisc radii `(1/2, 1/2)`:
1. `unitaryBallBoost z_cm` lies in `U(2, 1)` and sends `0 ↦ z_cm`;
2. `cmChartEmbed` lands inside `B₂` and is left-inverted by `cmChartCoord` at `(1/2, 1/2)`;
3. on `J^(<3)(ℂ, Fin 2)`, `jetTruncHom` is multiplicative on `(1 + X₀, 1 + X₁)`, extracts the
   exact cross-term coefficient `1` for `X₀ X₁`, and annihilates the degree-`3` monomial
   `X₀² X₁`. -/
theorem cmFormalChart_fin2_ground_realization :
    let z_cm : Fin 2 → ℂ := ![(1 / 2 : ℂ), 0]
    let rad : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let w : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let f : MvPowerSeries (Fin 2) ℂ := 1 + MvPowerSeries.X 0
    let g : MvPowerSeries (Fin 2) ℂ := 1 + MvPowerSeries.X 1
    let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    InUnitBall z_cm ∧
      IsUnitarySig 2 (unitaryBallBoost z_cm) ∧
      cmChartEmbed z_cm rad 0 = z_cm ∧
      InUnitBall (cmChartEmbed z_cm rad w) ∧
      cmChartCoord z_cm rad (cmChartEmbed z_cm rad w) = w ∧
      jetTruncHom ℂ (Fin 2) 3 (f * g) = jetTruncHom ℂ (Fin 2) 3 f * jetTruncHom ℂ (Fin 2) 3 g ∧
      truncJetCoeff m11 (by simp [m11]) (jetTruncHom ℂ (Fin 2) 3 (f * g)) = 1 ∧
      jetTruncHom ℂ (Fin 2) 3 (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1) = 0 := by
  intro z_cm rad w f g m11
  have hz : InUnitBall z_cm := by
    change ballNormSq z_cm < 1
    rw [ballNormSq_def, Fin.sum_univ_two]
    simp only [z_cm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_zero]
    norm_num
  have hrad_pos : ∀ i : Fin 2, 0 < rad i := fun _ ↦ by norm_num [rad]
  have hrad_sum : ∑ i : Fin 2, rad i ^ 2 ≤ 1 := by
    rw [Fin.sum_univ_two]
    norm_num [rad]
  have hw : InPolydisc (fun _ ↦ 1) w := fun _ ↦ by
    change ‖(1 / 2 : ℂ)‖ < 1
    norm_num
  have hcoeff11 : truncJetCoeff m11 (by simp [m11]) (jetTruncHom ℂ (Fin 2) 3 (f * g)) = 1 := by
    rw [truncJetCoeff_jetTruncHom]
    have hfg : f * g = 1 + MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
      simp only [f, g]; ring
    have hX : MvPowerSeries.X (R := ℂ) (0 : Fin 2) * MvPowerSeries.X 1 =
        MvPowerSeries.monomial m11 (1 : ℂ) := by
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one]
    have hm11_ne0 : m11 ≠ 0 := by
      intro h0
      have := congrFun (congrArg DFunLike.coe h0) 0
      simp [m11] at this
    have hm11_ne_s0 : m11 ≠ Finsupp.single 0 1 := by
      intro h0
      have := congrFun (congrArg DFunLike.coe h0) 1
      simp [m11] at this
    have hm11_ne_s1 : m11 ≠ Finsupp.single 1 1 := by
      intro h0
      have := congrFun (congrArg DFunLike.coe h0) 0
      simp [m11] at this
    rw [hfg, hX, map_add, map_add, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
      MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]
    simp [hm11_ne0, hm11_ne_s0, hm11_ne_s1]
  have hdeg3 : jetTruncHom ℂ (Fin 2) 3 (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1) = 0 := by
    rw [jetTruncHom_eq_zero_iff_le_order]
    have hmon : MvPowerSeries.X (R := ℂ) (0 : Fin 2) ^ 2 * MvPowerSeries.X 1 =
        MvPowerSeries.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (1 : ℂ) := by
      rw [sq, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.monomial_mul_monomial, mul_one, mul_one, ← Finsupp.single_add]
    rw [hmon, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]
    simp
  exact ⟨hz, unitaryBallBoost_isUnitarySig hz, cmChartEmbed_zero hz rad,
    (cmChartEmbed_mem_unitBall (by decide) hz (fun i ↦ (hrad_pos i).le) hrad_sum hw).1,
    cmChartCoord_cmChartEmbed (by decide) hz hrad_pos hrad_sum hw,
    map_mul (jetTruncHom ℂ (Fin 2) 3) f g, hcoeff11, hdeg3⟩

private lemma evalJet_fin2_deg2_linear (a b c : ℂ) :
    evalJet 2
        (jetCoeffs (MvPowerSeries.C a + b • MvPowerSeries.X (0 : Fin 2) +
          c • MvPowerSeries.X (1 : Fin 2)))
        (fun _ ↦ 1) = a + b + c := by
  have hJ2 : jetIndexSet (Fin 2) 2 = {![0, 0], ![1, 0], ![0, 1]} := by
    ext α
    simp only [mem_jetIndexSet_iff, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : α 0 = 0 ∨ α 0 = 1 := by omega
      rcases h0 with h0 | h0
      · have h1 : α 1 = 0 ∨ α 1 = 1 := by omega
        rcases h1 with h1 | h1
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · have h1 : α 1 = 0 := by omega
        right; left; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl) <;> decide
  have hs0 : Finsupp.equivFunOnFinite.symm (![0, 0] : Fin 2 → ℕ) = 0 := by
    ext i; fin_cases i <;> rfl
  have hs1 : Finsupp.equivFunOnFinite.symm (![1, 0] : Fin 2 → ℕ) = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp
  have hs2 : Finsupp.equivFunOnFinite.symm (![0, 1] : Fin 2 → ℕ) = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) ≠ 0 := by simp
  have h10 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) ≠ 0 := by simp
  have h01' : (Finsupp.single (0 : Fin 2) (1 : ℕ)) ≠ Finsupp.single 1 1 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp at this
  rw [evalJet_def, hJ2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [polydiscMonomial_def, one_pow, Finset.prod_const_one, mul_one, jetCoeffs_apply,
    hs0, hs1, hs2, map_add, map_smul, smul_eq_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    h01, h01.symm, h10, h10.symm, h01', h01'.symm, ↓reduceIte, mul_zero, add_zero, zero_add]
  ring

/-- **Truncation-Order Sharpness Realization (`0`-binder)**: at truncation order `K = 2`, the
degree-`2` cross term `X₀ X₁` in `(1 + X₀)(1 + X₁)` lies in `jetOrderIdeal ℂ (Fin 2) 2`, so
pointwise `evalJet 2` at `(1, 1)` evaluates to `3 ≠ 4 = evalJet 2 (1 + X₀) * evalJet 2 (1 + X₁)`.
-/
theorem cmFormalChart_truncation_sharpness :
    let f : MvPowerSeries (Fin 2) ℂ := 1 + MvPowerSeries.X 0
    let g : MvPowerSeries (Fin 2) ℂ := 1 + MvPowerSeries.X 1
    let z : Fin 2 → ℂ := fun _ ↦ 1
    MvPowerSeries.X (R := ℂ) (0 : Fin 2) * MvPowerSeries.X 1 ∈ jetOrderIdeal ℂ (Fin 2) 2 ∧
      evalJet 2 (jetCoeffs (f * g)) z = 3 ∧
      evalJet 2 (jetCoeffs f) z * evalJet 2 (jetCoeffs g) z = 4 ∧
      evalJet 2 (jetCoeffs (f * g)) z ≠ evalJet 2 (jetCoeffs f) z * evalJet 2 (jetCoeffs g) z := by
  intro f g z
  have hmem : MvPowerSeries.X (R := ℂ) (0 : Fin 2) * MvPowerSeries.X 1 ∈
      jetOrderIdeal ℂ (Fin 2) 2 := by
    rw [mem_jetOrderIdeal_iff_le_order]
    have hmon : MvPowerSeries.X (R := ℂ) (0 : Fin 2) * MvPowerSeries.X 1 =
        MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℂ) := by
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [hmon, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]
    simp
  have hfg_eq : jetTruncHom ℂ (Fin 2) 2 (f * g) =
      jetTruncHom ℂ (Fin 2) 2 (MvPowerSeries.C 1 + (1 : ℂ) • MvPowerSeries.X 0 +
        (1 : ℂ) • MvPowerSeries.X 1) := by
    have hdiff : f * g - (MvPowerSeries.C 1 + (1 : ℂ) • MvPowerSeries.X 0 +
        (1 : ℂ) • MvPowerSeries.X 1) = MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
      simp only [f, g, map_one, one_smul]; ring
    rw [← sub_eq_zero, ← map_sub, hdiff, jetTruncHom, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hfg_coeff := jetTruncHom_eq_iff_jetIndexSet.mp hfg_eq
  have heval_fg : evalJet 2 (jetCoeffs (f * g)) z = 3 := by
    have heq : evalJet 2 (jetCoeffs (f * g)) z =
        evalJet 2 (jetCoeffs (MvPowerSeries.C 1 + (1 : ℂ) • MvPowerSeries.X 0 +
          (1 : ℂ) • MvPowerSeries.X 1)) z := by
      rw [evalJet_def, evalJet_def]
      exact Finset.sum_congr rfl fun α hα ↦ by rw [hfg_coeff α hα]
    rw [heq, evalJet_fin2_deg2_linear]
    norm_num
  have heval_f : evalJet 2 (jetCoeffs f) z = 2 := by
    have hf : f = MvPowerSeries.C 1 + (1 : ℂ) • MvPowerSeries.X 0 +
        (0 : ℂ) • MvPowerSeries.X 1 := by simp [f]
    rw [hf, evalJet_fin2_deg2_linear]
    norm_num
  have heval_g : evalJet 2 (jetCoeffs g) z = 2 := by
    have hg : g = MvPowerSeries.C 1 + (0 : ℂ) • MvPowerSeries.X 0 +
        (1 : ℂ) • MvPowerSeries.X 1 := by simp [g]
    rw [hg, evalJet_fin2_deg2_linear]
    norm_num
  have hprod : evalJet 2 (jetCoeffs f) z * evalJet 2 (jetCoeffs g) z = 4 := by
    rw [heval_f, heval_g]; norm_num
  exact ⟨hmem, heval_fg, hprod, by rw [heval_fg, hprod]; norm_num⟩

end GroundRealizations

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CmFormalChart
