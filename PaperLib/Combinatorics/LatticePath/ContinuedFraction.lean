module

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.Enumerative.WeightedLatticePath.WeightSum
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Formal Continued Fractions and Weighted Lattice-Path Generating Series

This module connects formal generalized continued fractions in `A⟦X⟧`
(`PaperLib.RingTheory.PowerSeries.ContinuedFraction`) with weighted and labelled Motzkin, Dyck,
and `0`-Schröder lattice paths (`PaperLib.Combinatorics.LatticePath.Motzkin`,
`PaperLib.Combinatorics.Enumerative.WeightedLatticePath.WeightSum`) over an arbitrary
commutative ring `A`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.PowerSeries.sFraction`, `PaperLib.PowerSeries.tFraction`,
  `PaperLib.PowerSeries.jFraction`: formal Stieltjes (`S`-), Thron (`T`-), and Jacobi (`J`-)
  continued fractions in `A⟦X⟧`.
* `PaperLib.Combinatorics.motzkinGeneratingSeries`,
  `PaperLib.Combinatorics.dyckGeneratingSeries`: weighted generating series of excursion Motzkin
  and Dyck paths in `A⟦X⟧`.

## Main results

* `PaperLib.PowerSeries.sFraction_mul_one_sub`, `PaperLib.PowerSeries.tFraction_mul_one_sub`,
  `PaperLib.PowerSeries.jFraction_mul_one_sub`, `PaperLib.PowerSeries.sFraction_eq`,
  `PaperLib.PowerSeries.tFraction_eq`, `PaperLib.PowerSeries.jFraction_eq`: shift equations and
  direct inverse unfoldings for S-, T-, and J-fractions.
* `PaperLib.PowerSeries.jFraction_of_zero_zero`, `PaperLib.PowerSeries.jFraction_of_one_zero`,
  `PaperLib.PowerSeries.jFraction_of_two_zero`, `PaperLib.PowerSeries.sFraction_of_zero_zero`,
  `PaperLib.PowerSeries.sFraction_of_one_zero`, `PaperLib.PowerSeries.sFraction_of_two_zero`,
  `PaperLib.PowerSeries.sFraction_of_three_zero`, `PaperLib.PowerSeries.tFraction_of_zero_zero`,
  `PaperLib.PowerSeries.tFraction_of_one_zero`, `PaperLib.PowerSeries.tFraction_of_two_zero`,
  `PaperLib.PowerSeries.tFraction_of_two_zero_of_one_two_zero`,
  `PaperLib.PowerSeries.tFraction_ite_zero_of_two_zero`: finite-depth rational truncations when a
  partial numerator vanishes.
* `PaperLib.PowerSeries.eq_sFraction_of_shift`, `PaperLib.PowerSeries.eq_tFraction_of_shift`,
  `PaperLib.PowerSeries.eq_jFraction_of_shift`: tail-sequence uniqueness characterizations.
* `PaperLib.PowerSeries.map_sFraction`, `PaperLib.PowerSeries.map_tFraction`,
  `PaperLib.PowerSeries.map_jFraction`: functoriality under `PowerSeries.map`.
* `PaperLib.PowerSeries.tFraction_zero_eq_sFraction`,
  `PaperLib.PowerSeries.tFraction_eq_inv_sub_sFraction`,
  `PaperLib.PowerSeries.coeff_jFraction_zero_even`,
  `PaperLib.PowerSeries.coeff_jFraction_zero_odd`,
  `PaperLib.PowerSeries.tFraction_eq_jFraction_of_odd_zero`: T-to-S specialization, zero-diagonal
  J-fraction parity identification, and even contraction of T-fractions into J-fractions.
* `PaperLib.Combinatorics.motzkinGeneratingSeries_eq_jFraction`,
  `PaperLib.Combinatorics.dyckGeneratingSeries_eq_sFraction`,
  `PaperLib.Combinatorics.tFraction_eq_inv_sub_dyckGeneratingSeries`,
  `PaperLib.Combinatorics.eq_tFraction_of_mul_one_sub_dyckGeneratingSeries`: Flajolet's
  continued-fraction theorems for `Combinatorics.motzkinWeightSum`.
* `PaperLib.WeightedLatticePath.motzkinWeightSeries_eq_jFraction`,
  `PaperLib.WeightedLatticePath.dyckWeightSeries_eq_sFraction`,
  `PaperLib.WeightedLatticePath.zeroSchroderWeightSeries_eq_tFraction`: Flajolet's three-weight
  Motzkin, Dyck, and `0`-Schröder continued-fraction theorems.
* `PaperLib.WeightedLatticePath.labelledMotzkinWeightSeries_eq_jFraction`,
  `PaperLib.WeightedLatticePath.card_labelledMotzkinSeries_eq_jFraction`,
  `PaperLib.WeightedLatticePath.labelledDyckWeightSeries_eq_sFraction`,
  `PaperLib.WeightedLatticePath.card_labelledDyckSeries_eq_sFraction`,
  `PaperLib.WeightedLatticePath.labelledZeroSchroderWeightSeries_eq_tFraction`,
  `PaperLib.WeightedLatticePath.card_labelledZeroSchroderSeries_eq_tFraction`: labelled weighted
  and cardinality generating-series corollaries.

## References

* P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Math. 32 (1980),
  125--161, `doi:10.1016/0012-365x(80)90050-3`.
* G. X. Viennot, *Une théorie combinatoire des polynômes orthogonaux généraux*, Lecture Notes,
  UQAM, Montreal, 1983.
* J. Françon and G. Viennot, *Permutations selon leurs pics, creux, doubles montées et double
  descentes, nombres d'Euler et nombres de Genocchi*, Discrete Math. 28 (1979), 21--35,
  `doi:10.1016/0012-365x(79)90182-1`.
* L. J. Rogers, *On the representation of certain asymptotic series as convergent continued
  fractions*, Proc. London Math. Soc. (2) 4 (1907), 72--89, `doi:10.1112/plms/s2-4.1.72`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511609589`.
-/

public section

section PowerSeriesSection

open _root_.PowerSeries
open scoped _root_.PowerSeries

namespace PaperLib.PowerSeries

section STJFractions

variable {A : Type*} [CommRing A]

/-! ### Formal S-, T-, and J-fractions in `A⟦X⟧` -/

/-- The formal **S-fraction** (Stieltjes continued fraction) in `A⟦X⟧` associated with the
coefficient sequence `α : ℕ → A`:
`sFraction α = 1 / (1 - α 0 * X / (1 - α 1 * X / (1 - ...)))`. -/
@[expose] noncomputable def sFraction (α : ℕ → A) : A⟦X⟧ :=
  Ring.inverse (cfLimit (fun _ ↦ (1 : A⟦X⟧)) (fun k ↦ -(C (α k) * X)))

/-- The formal **T-fraction** (Thron continued fraction) in `A⟦X⟧` associated with the
coefficient sequences `α δ : ℕ → A`:
`tFraction α δ = 1 / (1 - δ 0 * X - α 0 * X / (1 - δ 1 * X - α 1 * X / (1 - ...)))`. -/
@[expose] noncomputable def tFraction (α δ : ℕ → A) : A⟦X⟧ :=
  Ring.inverse (cfLimit (fun k ↦ 1 - C (δ k) * X) (fun k ↦ -(C (α k) * X)))

/-- The formal **J-fraction** (Jacobi continued fraction) in `A⟦X⟧` associated with the
coefficient sequences `γ β : ℕ → A`:
`jFraction γ β = 1 / (1 - γ 0 * X - β 0 * X ^ 2 / (1 - γ 1 * X - β 1 * X ^ 2 / (1 - ...)))`. -/
@[expose] noncomputable def jFraction (γ β : ℕ → A) : A⟦X⟧ :=
  Ring.inverse (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -(C (β k) * X ^ 2)))

/-- Definitional expansion of `PaperLib.PowerSeries.sFraction`. -/
theorem sFraction_def (α : ℕ → A) :
    sFraction α = Ring.inverse (cfLimit (fun _ ↦ (1 : A⟦X⟧)) (fun k ↦ -(C (α k) * X))) := rfl

/-- Definitional expansion of `PaperLib.PowerSeries.tFraction`. -/
theorem tFraction_def (α δ : ℕ → A) :
    tFraction α δ =
      Ring.inverse (cfLimit (fun k ↦ 1 - C (δ k) * X) (fun k ↦ -(C (α k) * X))) := rfl

/-- Definitional expansion of `PaperLib.PowerSeries.jFraction`. -/
theorem jFraction_def (γ β : ℕ → A) :
    jFraction γ β =
      Ring.inverse (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -(C (β k) * X ^ 2))) := rfl

private lemma constantCoeff_one_sub_C_mul_X (c : A) :
    constantCoeff (1 - C c * X) = 1 := by
  simp

private lemma isUnit_constantCoeff_one_sub_C_mul_X (c : A) :
    IsUnit (constantCoeff (1 - C c * X)) := by
  rw [constantCoeff_one_sub_C_mul_X]
  exact isUnit_one

private lemma constantCoeff_neg_C_mul_X (c : A) :
    constantCoeff (-(C c * X)) = 0 := by
  simp

private lemma constantCoeff_neg_C_mul_X_sq (c : A) :
    constantCoeff (-(C c * X ^ 2)) = 0 := by
  simp

private lemma isUnit_cfLimit_s (α : ℕ → A) :
    IsUnit (cfLimit (fun _ ↦ (1 : A⟦X⟧)) (fun k ↦ -(C (α k) * X))) :=
  isUnit_cfLimit (by simp) (constantCoeff_neg_C_mul_X (α 0))

private lemma isUnit_cfLimit_t (α δ : ℕ → A) :
    IsUnit (cfLimit (fun k ↦ 1 - C (δ k) * X) (fun k ↦ -(C (α k) * X))) :=
  isUnit_cfLimit (isUnit_constantCoeff_one_sub_C_mul_X (δ 0)) (constantCoeff_neg_C_mul_X (α 0))

private lemma isUnit_cfLimit_j (γ β : ℕ → A) :
    IsUnit (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -(C (β k) * X ^ 2))) :=
  isUnit_cfLimit (isUnit_constantCoeff_one_sub_C_mul_X (γ 0))
    (constantCoeff_neg_C_mul_X_sq (β 0))

private lemma constantCoeff_ringInverse_eq_one {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    constantCoeff (Ring.inverse f) = 1 := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
  have hmul : constantCoeff (Ring.inverse f) * constantCoeff f = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel f hu, map_one]
  rwa [hf, mul_one] at hmul

private lemma ringInverse_eq_of_mul_eq_one {u v : A⟦X⟧} (h : u * v = 1) :
    Ring.inverse u = v := by
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, h⟩
  calc
    Ring.inverse u = Ring.inverse u * (u * v) := by rw [h, mul_one]
    _ = (Ring.inverse u * u) * v := by rw [mul_assoc]
    _ = v := by rw [Ring.inverse_mul_cancel u hu, one_mul]

/-- The constant coefficient of `PaperLib.PowerSeries.sFraction α` is `1`. -/
@[simp, grind =]
theorem constantCoeff_sFraction (α : ℕ → A) : constantCoeff (sFraction α) = 1 :=
  constantCoeff_ringInverse_eq_one <| by
    rw [constantCoeff_cfLimit (constantCoeff_neg_C_mul_X (α 0)), constantCoeff_one]

/-- The constant coefficient of `PaperLib.PowerSeries.tFraction α δ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_tFraction (α δ : ℕ → A) : constantCoeff (tFraction α δ) = 1 :=
  constantCoeff_ringInverse_eq_one <| by
    rw [constantCoeff_cfLimit (constantCoeff_neg_C_mul_X (α 0)), constantCoeff_one_sub_C_mul_X]

/-- The constant coefficient of `PaperLib.PowerSeries.jFraction γ β` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jFraction (γ β : ℕ → A) : constantCoeff (jFraction γ β) = 1 :=
  constantCoeff_ringInverse_eq_one <| by
    rw [constantCoeff_cfLimit (constantCoeff_neg_C_mul_X_sq (β 0)), constantCoeff_one_sub_C_mul_X]

/-- Every formal S-fraction is a unit in `A⟦X⟧`. -/
theorem isUnit_sFraction (α : ℕ → A) : IsUnit (sFraction α) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_sFraction]
  exact isUnit_one

/-- Every formal T-fraction is a unit in `A⟦X⟧`. -/
theorem isUnit_tFraction (α δ : ℕ → A) : IsUnit (tFraction α δ) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_tFraction]
  exact isUnit_one

/-- Every formal J-fraction is a unit in `A⟦X⟧`. -/
theorem isUnit_jFraction (γ β : ℕ → A) : IsUnit (jFraction γ β) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_jFraction]
  exact isUnit_one

/-- A T-fraction with `δ = 0` coincides with the S-fraction `sFraction α`. -/
@[simp, grind =]
theorem tFraction_zero_eq_sFraction (α : ℕ → A) : tFraction α 0 = sFraction α := by
  simp [tFraction_def, sFraction_def]

/-- Shift equation for formal S-fractions:
`sFraction α * (1 - C (α 0) * X * sFraction (α ∘ succ)) = 1`. -/
theorem sFraction_mul_one_sub (α : ℕ → A) :
    sFraction α * (1 - C (α 0) * X * sFraction (fun k ↦ α (k + 1))) = 1 := by
  have hshift := cfLimit_eq_add_mul_inv (a := fun _ ↦ (1 : A⟦X⟧))
    (b := fun k ↦ -(C (α k) * X)) (fun _ ↦ by simp) (fun k ↦ constantCoeff_neg_C_mul_X (α k))
  have hsub : 1 - C (α 0) * X * sFraction (fun k ↦ α (k + 1)) =
      cfLimit (fun _ ↦ (1 : A⟦X⟧)) (fun k ↦ -(C (α k) * X)) := by
    rw [hshift, sFraction_def]
    ring
  rw [hsub, sFraction_def, Ring.inverse_mul_cancel _ (isUnit_cfLimit_s α)]

/-- Shift equation for formal T-fractions:
`tFraction α δ * (1 - C (δ 0) * X - C (α 0) * X * tFraction (α ∘ succ) (δ ∘ succ)) = 1`. -/
theorem tFraction_mul_one_sub (α δ : ℕ → A) :
    tFraction α δ *
        (1 - C (δ 0) * X - C (α 0) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) =
      1 := by
  have hshift := cfLimit_eq_add_mul_inv (a := fun k ↦ 1 - C (δ k) * X)
    (b := fun k ↦ -(C (α k) * X)) (fun k ↦ isUnit_constantCoeff_one_sub_C_mul_X (δ k))
    (fun k ↦ constantCoeff_neg_C_mul_X (α k))
  have hsub : 1 - C (δ 0) * X -
        C (α 0) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1)) =
      cfLimit (fun k ↦ 1 - C (δ k) * X) (fun k ↦ -(C (α k) * X)) := by
    rw [hshift, tFraction_def]
    ring
  rw [hsub, tFraction_def, Ring.inverse_mul_cancel _ (isUnit_cfLimit_t α δ)]

/-- Shift equation for formal J-fractions:
`jFraction γ β * (1 - C (γ 0) * X - C (β 0) * X ^ 2 * jFraction (γ ∘ succ) (β ∘ succ)) = 1`. -/
theorem jFraction_mul_one_sub (γ β : ℕ → A) :
    jFraction γ β *
        (1 - C (γ 0) * X -
          C (β 0) * X ^ 2 * jFraction (fun k ↦ γ (k + 1)) (fun k ↦ β (k + 1))) =
      1 := by
  have hshift := cfLimit_eq_add_mul_inv (a := fun k ↦ 1 - C (γ k) * X)
    (b := fun k ↦ -(C (β k) * X ^ 2)) (fun k ↦ isUnit_constantCoeff_one_sub_C_mul_X (γ k))
    (fun k ↦ constantCoeff_neg_C_mul_X_sq (β k))
  have hsub : 1 - C (γ 0) * X -
        C (β 0) * X ^ 2 * jFraction (fun k ↦ γ (k + 1)) (fun k ↦ β (k + 1)) =
      cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -(C (β k) * X ^ 2)) := by
    rw [hshift, jFraction_def]
    ring
  rw [hsub, jFraction_def, Ring.inverse_mul_cancel _ (isUnit_cfLimit_j γ β)]

/-- Direct one-step inverse unfolding of `PaperLib.PowerSeries.sFraction`. -/
theorem sFraction_eq (α : ℕ → A) :
    sFraction α =
      Ring.inverse (1 - C (α 0) * X * sFraction (fun k ↦ α (k + 1))) := by
  have hmul := sFraction_mul_one_sub α
  rw [mul_comm] at hmul
  exact (ringInverse_eq_of_mul_eq_one hmul).symm

/-- Direct one-step inverse unfolding of `PaperLib.PowerSeries.tFraction`. -/
theorem tFraction_eq (α δ : ℕ → A) :
    tFraction α δ =
      Ring.inverse
        (1 - C (δ 0) * X - C (α 0) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) := by
  have hmul := tFraction_mul_one_sub α δ
  rw [mul_comm] at hmul
  exact (ringInverse_eq_of_mul_eq_one hmul).symm

/-- Direct one-step inverse unfolding of `PaperLib.PowerSeries.jFraction`. -/
theorem jFraction_eq (γ β : ℕ → A) :
    jFraction γ β =
      Ring.inverse
        (1 - C (γ 0) * X -
          C (β 0) * X ^ 2 * jFraction (fun k ↦ γ (k + 1)) (fun k ↦ β (k + 1))) := by
  have hmul := jFraction_mul_one_sub γ β
  rw [mul_comm] at hmul
  exact (ringInverse_eq_of_mul_eq_one hmul).symm

/-- When `δ (k + 1) = 0` for all `k`, `tFraction α δ` reduces to the inverse of
`1 - C (δ 0) * X - C (α 0) * X * sFraction (α ∘ succ)`. -/
theorem tFraction_eq_inv_sub_sFraction {α δ : ℕ → A} (hδ : ∀ k, δ (k + 1) = 0) :
    tFraction α δ =
      Ring.inverse (1 - C (δ 0) * X - C (α 0) * X * sFraction (fun k ↦ α (k + 1))) := by
  have hδ' : (fun k ↦ δ (k + 1)) = (0 : ℕ → A) := funext hδ
  rw [tFraction_eq, hδ', tFraction_zero_eq_sFraction]

/-- Depth-`0` truncation of `PaperLib.PowerSeries.jFraction` when `β 0 = 0`. -/
theorem jFraction_of_zero_zero {γ β : ℕ → A} (h0 : β 0 = 0) :
    jFraction γ β = Ring.inverse (1 - C (γ 0) * X) := by
  rw [jFraction_eq, h0, map_zero, zero_mul, zero_mul, sub_zero]

/-- Depth-`1` truncation of `PaperLib.PowerSeries.jFraction` when `β 1 = 0`. -/
theorem jFraction_of_one_zero {γ β : ℕ → A} (h1 : β 1 = 0) :
    jFraction γ β =
      Ring.inverse
        (1 - C (γ 0) * X - C (β 0) * X ^ 2 * Ring.inverse (1 - C (γ 1) * X)) := by
  rw [jFraction_eq, jFraction_of_zero_zero (γ := fun k ↦ γ (k + 1)) (β := fun k ↦ β (k + 1)) h1]

/-- Depth-`2` truncation of `PaperLib.PowerSeries.jFraction` when `β 2 = 0`. -/
theorem jFraction_of_two_zero {γ β : ℕ → A} (h2 : β 2 = 0) :
    jFraction γ β =
      Ring.inverse
        (1 - C (γ 0) * X -
          C (β 0) * X ^ 2 *
            Ring.inverse
              (1 - C (γ 1) * X - C (β 1) * X ^ 2 * Ring.inverse (1 - C (γ 2) * X))) := by
  rw [jFraction_eq, jFraction_of_one_zero (γ := fun k ↦ γ (k + 1)) (β := fun k ↦ β (k + 1)) h2]

/-- Depth-`0` truncation of `PaperLib.PowerSeries.sFraction` when `α 0 = 0`. -/
theorem sFraction_of_zero_zero {α : ℕ → A} (h0 : α 0 = 0) :
    sFraction α = 1 := by
  rw [sFraction_eq, h0, map_zero, zero_mul, zero_mul, sub_zero, Ring.inverse_one]

/-- Depth-`1` truncation of `PaperLib.PowerSeries.sFraction` when `α 1 = 0`. -/
theorem sFraction_of_one_zero {α : ℕ → A} (h1 : α 1 = 0) :
    sFraction α = Ring.inverse (1 - C (α 0) * X) := by
  rw [sFraction_eq, sFraction_of_zero_zero (α := fun k ↦ α (k + 1)) h1, mul_one]

/-- Depth-`2` truncation of `PaperLib.PowerSeries.sFraction` when `α 2 = 0`. -/
theorem sFraction_of_two_zero {α : ℕ → A} (h2 : α 2 = 0) :
    sFraction α = Ring.inverse (1 - C (α 0) * X * Ring.inverse (1 - C (α 1) * X)) := by
  rw [sFraction_eq, sFraction_of_one_zero (α := fun k ↦ α (k + 1)) h2]

/-- Depth-`3` truncation of `PaperLib.PowerSeries.sFraction` when `α 3 = 0`. -/
theorem sFraction_of_three_zero {α : ℕ → A} (h3 : α 3 = 0) :
    sFraction α =
      Ring.inverse
        (1 - C (α 0) * X * Ring.inverse (1 - C (α 1) * X * Ring.inverse (1 - C (α 2) * X))) := by
  rw [sFraction_eq, sFraction_of_two_zero (α := fun k ↦ α (k + 1)) h3]

/-- Depth-`0` truncation of `PaperLib.PowerSeries.tFraction` when `α 0 = 0`. -/
theorem tFraction_of_zero_zero {α δ : ℕ → A} (h0 : α 0 = 0) :
    tFraction α δ = Ring.inverse (1 - C (δ 0) * X) := by
  rw [tFraction_eq, h0, map_zero, zero_mul, zero_mul, sub_zero]

/-- Depth-`1` truncation of `PaperLib.PowerSeries.tFraction` when `α 1 = 0`. -/
theorem tFraction_of_one_zero {α δ : ℕ → A} (h1 : α 1 = 0) :
    tFraction α δ =
      Ring.inverse
        (1 - C (δ 0) * X - C (α 0) * X * Ring.inverse (1 - C (δ 1) * X)) := by
  rw [tFraction_eq, tFraction_of_zero_zero (α := fun k ↦ α (k + 1)) (δ := fun k ↦ δ (k + 1)) h1]

/-- Depth-`2` truncation of `PaperLib.PowerSeries.tFraction` when `α 2 = 0`. -/
theorem tFraction_of_two_zero {α δ : ℕ → A} (h2 : α 2 = 0) :
    tFraction α δ =
      Ring.inverse
        (1 - C (δ 0) * X -
          C (α 0) * X *
            Ring.inverse
              (1 - C (δ 1) * X - C (α 1) * X * Ring.inverse (1 - C (δ 2) * X))) := by
  rw [tFraction_eq, tFraction_of_one_zero (α := fun k ↦ α (k + 1)) (δ := fun k ↦ δ (k + 1)) h2]

/-- Specialized depth-`2` truncation of `PaperLib.PowerSeries.tFraction` when `δ 1 = 0`,
`δ 2 = 0`, and `α 2 = 0`. -/
theorem tFraction_of_two_zero_of_one_two_zero {α δ : ℕ → A}
    (hδ1 : δ 1 = 0) (hδ2 : δ 2 = 0) (hα2 : α 2 = 0) :
    tFraction α δ =
      Ring.inverse
        (1 - C (δ 0) * X - C (α 0) * X * Ring.inverse (1 - C (α 1) * X)) := by
  rw [tFraction_of_two_zero hα2, hδ1, hδ2]
  simp

/-- Specialized depth-`2` truncation of a height-`0` T-fraction when `α 2 = 0`. -/
theorem tFraction_ite_zero_of_two_zero (c0 : A) {α : ℕ → A} (hα2 : α 2 = 0) :
    tFraction α (fun k ↦ if k = 0 then c0 else 0) =
      Ring.inverse (1 - C c0 * X - C (α 0) * X * Ring.inverse (1 - C (α 1) * X)) := by
  simpa using tFraction_of_two_zero_of_one_two_zero
    (δ := fun k ↦ if k = 0 then c0 else 0) (by simp) (by simp) hα2

/-- Tail-sequence uniqueness for formal S-fractions: if `g : ℕ → A⟦X⟧` satisfies
`g k * (1 - C (α k) * X * g (k + 1)) = 1` for all `k`, then `g 0 = sFraction α`. -/
theorem eq_sFraction_of_shift {α : ℕ → A} {g : ℕ → A⟦X⟧}
    (hg : ∀ k, g k * (1 - C (α k) * X * g (k + 1)) = 1) :
    g 0 = sFraction α := by
  have hgu : ∀ k, IsUnit (g k) := fun k ↦ isUnit_iff_exists_inv.mpr ⟨_, hg k⟩
  have hinv : ∀ k, Ring.inverse (g k) =
      (1 : A⟦X⟧) + (-(C (α k) * X)) * Ring.inverse (Ring.inverse (g (k + 1))) := fun k ↦ by
    rw [ringInverse_eq_of_mul_eq_one (hg k), Ring.inverse_inverse (hgu (k + 1))]
    ring
  have hlim : Ring.inverse (g 0) =
      cfLimit (fun _ ↦ (1 : A⟦X⟧)) (fun k ↦ -(C (α k) * X)) :=
    eq_cfLimit_of_shift (fun _ ↦ by simp) (fun k ↦ constantCoeff_neg_C_mul_X (α k)) hinv
  rw [sFraction_def, ← hlim, Ring.inverse_inverse (hgu 0)]

/-- Tail-sequence uniqueness for formal T-fractions: if `g : ℕ → A⟦X⟧` satisfies
`g k * (1 - C (δ k) * X - C (α k) * X * g (k + 1)) = 1` for all `k`, then `g 0 = tFraction α δ`. -/
theorem eq_tFraction_of_shift {α δ : ℕ → A} {g : ℕ → A⟦X⟧}
    (hg : ∀ k, g k * (1 - C (δ k) * X - C (α k) * X * g (k + 1)) = 1) :
    g 0 = tFraction α δ := by
  have hgu : ∀ k, IsUnit (g k) := fun k ↦ isUnit_iff_exists_inv.mpr ⟨_, hg k⟩
  have hinv : ∀ k, Ring.inverse (g k) =
      (1 - C (δ k) * X) + (-(C (α k) * X)) * Ring.inverse (Ring.inverse (g (k + 1))) := fun k ↦ by
    rw [ringInverse_eq_of_mul_eq_one (hg k), Ring.inverse_inverse (hgu (k + 1))]
    ring
  have hlim : Ring.inverse (g 0) =
      cfLimit (fun k ↦ 1 - C (δ k) * X) (fun k ↦ -(C (α k) * X)) :=
    eq_cfLimit_of_shift (fun k ↦ isUnit_constantCoeff_one_sub_C_mul_X (δ k))
      (fun k ↦ constantCoeff_neg_C_mul_X (α k)) hinv
  rw [tFraction_def, ← hlim, Ring.inverse_inverse (hgu 0)]

/-- Tail-sequence uniqueness for formal J-fractions: if `g : ℕ → A⟦X⟧` satisfies
`g k * (1 - C (γ k) * X - C (β k) * X ^ 2 * g (k + 1)) = 1` for all `k`, then
`g 0 = jFraction γ β`. -/
theorem eq_jFraction_of_shift {γ β : ℕ → A} {g : ℕ → A⟦X⟧}
    (hg : ∀ k, g k * (1 - C (γ k) * X - C (β k) * X ^ 2 * g (k + 1)) = 1) :
    g 0 = jFraction γ β := by
  have hgu : ∀ k, IsUnit (g k) := fun k ↦ isUnit_iff_exists_inv.mpr ⟨_, hg k⟩
  have hinv : ∀ k, Ring.inverse (g k) =
      (1 - C (γ k) * X) + (-(C (β k) * X ^ 2)) * Ring.inverse (Ring.inverse (g (k + 1))) :=
    fun k ↦ by
      rw [ringInverse_eq_of_mul_eq_one (hg k), Ring.inverse_inverse (hgu (k + 1))]
      ring
  have hlim : Ring.inverse (g 0) =
      cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -(C (β k) * X ^ 2)) :=
    eq_cfLimit_of_shift (fun k ↦ isUnit_constantCoeff_one_sub_C_mul_X (γ k))
      (fun k ↦ constantCoeff_neg_C_mul_X_sq (β k)) hinv
  rw [jFraction_def, ← hlim, Ring.inverse_inverse (hgu 0)]

/-- Functoriality of `PaperLib.PowerSeries.sFraction` under `PowerSeries.map f`. -/
theorem map_sFraction {B : Type*} [CommRing B] (f : A →+* B) (α : ℕ → A) :
    map f (sFraction α) = sFraction (fun k ↦ f (α k)) := by
  rw [sFraction_def, sFraction_def, (isUnit_cfLimit_s α).map_ringInverse (map f),
    map_cfLimit f (fun _ ↦ by simp) (fun k ↦ constantCoeff_neg_C_mul_X (α k))]
  simp

/-- Functoriality of `PaperLib.PowerSeries.tFraction` under `PowerSeries.map f`. -/
theorem map_tFraction {B : Type*} [CommRing B] (f : A →+* B) (α δ : ℕ → A) :
    map f (tFraction α δ) = tFraction (fun k ↦ f (α k)) (fun k ↦ f (δ k)) := by
  rw [tFraction_def, tFraction_def, (isUnit_cfLimit_t α δ).map_ringInverse (map f),
    map_cfLimit f (fun k ↦ isUnit_constantCoeff_one_sub_C_mul_X (δ k))
      (fun k ↦ constantCoeff_neg_C_mul_X (α k))]
  simp

/-- Functoriality of `PaperLib.PowerSeries.jFraction` under `PowerSeries.map f`. -/
theorem map_jFraction {B : Type*} [CommRing B] (f : A →+* B) (γ β : ℕ → A) :
    map f (jFraction γ β) = jFraction (fun k ↦ f (γ k)) (fun k ↦ f (β k)) := by
  rw [jFraction_def, jFraction_def, (isUnit_cfLimit_j γ β).map_ringInverse (map f),
    map_cfLimit f (fun k ↦ isUnit_constantCoeff_one_sub_C_mul_X (γ k))
      (fun k ↦ constantCoeff_neg_C_mul_X_sq (β k))]
  simp

private lemma jFraction_zero_eq_expand_two (β : ℕ → A) :
    jFraction 0 β = expand 2 (by decide) (sFraction β) := by
  let g : ℕ → A⟦X⟧ := fun k ↦ expand 2 (by decide) (sFraction (fun j ↦ β (k + j)))
  have hg : ∀ k, g k * (1 - C ((0 : ℕ → A) k) * X - C (β k) * X ^ 2 * g (k + 1)) = 1 := fun k ↦ by
    have hshift := sFraction_mul_one_sub (fun j ↦ β (k + j))
    have hexp := congrArg (expand 2 (by decide)) hshift
    simp only [map_mul, map_sub, map_one, expand_C, expand_X, Nat.add_zero] at hexp
    have htail : (fun j ↦ β (k + (j + 1))) = (fun j ↦ β (k + 1 + j)) :=
      funext fun j ↦ congrArg β (by omega)
    rw [htail] at hexp
    simpa [g] using hexp
  have h0 := eq_jFraction_of_shift hg
  simpa [g] using h0.symm

/-- Even coefficients of a zero-diagonal J-fraction `jFraction 0 β` equal the coefficients of
`sFraction β`. -/
@[simp, grind =]
theorem coeff_jFraction_zero_even (β : ℕ → A) (n : ℕ) :
    coeff (2 * n) (jFraction 0 β) = coeff n (sFraction β) := by
  rw [jFraction_zero_eq_expand_two, coeff_expand_mul]

/-- Odd coefficients of a zero-diagonal J-fraction `jFraction 0 β` vanish. -/
@[simp, grind =]
theorem coeff_jFraction_zero_odd (β : ℕ → A) (n : ℕ) :
    coeff (2 * n + 1) (jFraction 0 β) = 0 := by
  rw [jFraction_zero_eq_expand_two]
  exact coeff_expand_of_not_dvd 2 (by decide) (sFraction β) (fun ⟨_m, _hm⟩ ↦ by omega)

/-! ### Even contraction of T-fractions -/

/-- **Even contraction of T-fractions**: if every odd-indexed linear coefficient `δ (2 * k + 1)`
vanishes, then `tFraction α δ` equals `jFraction γ β` with
`γ 0 = δ 0 + α 0`, `γ (k + 1) = δ (2 * (k + 1)) + α (2 * k + 1) + α (2 * k + 2)`, and
`β k = α (2 * k) * α (2 * k + 1)`. -/
theorem tFraction_eq_jFraction_of_odd_zero {α δ : ℕ → A} (hδ : ∀ k, δ (2 * k + 1) = 0) :
    tFraction α δ =
      jFraction
        (fun k ↦ match k with
          | 0 => δ 0 + α 0
          | k' + 1 => δ (2 * (k' + 1)) + α (2 * k' + 1) + α (2 * k' + 2))
        (fun k ↦ α (2 * k) * α (2 * k + 1)) := by
  let T : ℕ → A⟦X⟧ := fun m ↦ tFraction (fun j ↦ α (m + j)) (fun j ↦ δ (m + j))
  have hT_unit : ∀ m, IsUnit (T m) := fun m ↦ isUnit_tFraction _ _
  have hT_cc : ∀ m, constantCoeff (T m) = 1 := fun m ↦ constantCoeff_tFraction _ _
  have hT_inv : ∀ m, Ring.inverse (T m) = 1 - C (δ m) * X - C (α m) * X * T (m + 1) := fun m ↦ by
    have hmul := tFraction_mul_one_sub (fun j ↦ α (m + j)) (fun j ↦ δ (m + j))
    have hα : (fun j ↦ α (m + (j + 1))) = (fun j ↦ α (m + 1 + j)) :=
      funext fun j ↦ congrArg α (by omega)
    have hδ' : (fun j ↦ δ (m + (j + 1))) = (fun j ↦ δ (m + 1 + j)) :=
      funext fun j ↦ congrArg δ (by omega)
    rw [hα, hδ', Nat.add_zero, Nat.add_zero] at hmul
    exact ringInverse_eq_of_mul_eq_one hmul
  let U : ℕ → A⟦X⟧ := fun k ↦ Ring.inverse (T (2 * (k + 1))) - C (α (2 * k + 1)) * X
  have hU_unit : ∀ k, IsUnit (U k) := fun k ↦ by
    rw [isUnit_iff_constantCoeff]
    have hcc : constantCoeff (Ring.inverse (T (2 * (k + 1)))) = 1 :=
      constantCoeff_ringInverse_eq_one (hT_cc (2 * (k + 1)))
    simp only [U, map_sub, hcc, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, sub_zero]
    exact isUnit_one
  have hT_odd : ∀ k, T (2 * k + 1) = 1 + C (α (2 * k + 1)) * X * Ring.inverse (U k) := fun k ↦ by
    have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have hinv_odd : Ring.inverse (T (2 * k + 1)) =
        1 - C (α (2 * k + 1)) * X * T (2 * (k + 1)) := by
      rw [hT_inv (2 * k + 1), hδ k, map_zero, zero_mul, sub_zero, h2k2]
    have hprod : Ring.inverse (T (2 * k + 1)) * (1 + C (α (2 * k + 1)) * X * Ring.inverse (U k)) =
        1 := by
      have hUT : U k * T (2 * (k + 1)) = 1 - C (α (2 * k + 1)) * X * T (2 * (k + 1)) := by
        calc
          U k * T (2 * (k + 1))
            = Ring.inverse (T (2 * (k + 1))) * T (2 * (k + 1)) -
                C (α (2 * k + 1)) * X * T (2 * (k + 1)) := by
              simp only [U]; ring
          _ = 1 - C (α (2 * k + 1)) * X * T (2 * (k + 1)) := by
              rw [Ring.inverse_mul_cancel _ (hT_unit (2 * (k + 1)))]
      have hT_U : T (2 * (k + 1)) =
          Ring.inverse (U k) * (1 - C (α (2 * k + 1)) * X * T (2 * (k + 1))) := by
        calc
          T (2 * (k + 1)) = (Ring.inverse (U k) * U k) * T (2 * (k + 1)) := by
            rw [Ring.inverse_mul_cancel _ (hU_unit k), one_mul]
          _ = Ring.inverse (U k) * (U k * T (2 * (k + 1))) := by rw [mul_assoc]
          _ = Ring.inverse (U k) * (1 - C (α (2 * k + 1)) * X * T (2 * (k + 1))) := by rw [hUT]
      have hT_inv_eq : Ring.inverse (T (2 * k + 1)) * Ring.inverse (U k) = T (2 * (k + 1)) := by
        rw [hinv_odd, mul_comm, ← hT_U]
      calc
        Ring.inverse (T (2 * k + 1)) * (1 + C (α (2 * k + 1)) * X * Ring.inverse (U k))
          = Ring.inverse (T (2 * k + 1)) +
              C (α (2 * k + 1)) * X * (Ring.inverse (T (2 * k + 1)) * Ring.inverse (U k)) := by
            ring
        _ = (1 - C (α (2 * k + 1)) * X * T (2 * (k + 1))) +
              C (α (2 * k + 1)) * X * T (2 * (k + 1)) := by rw [hT_inv_eq, hinv_odd]
        _ = 1 := by ring
    calc
      T (2 * k + 1) = Ring.inverse (Ring.inverse (T (2 * k + 1))) :=
        (Ring.inverse_inverse (hT_unit (2 * k + 1))).symm
      _ = 1 + C (α (2 * k + 1)) * X * Ring.inverse (U k) := ringInverse_eq_of_mul_eq_one hprod
  let g : ℕ → A⟦X⟧ := fun k ↦ match k with
    | 0 => T 0
    | k' + 1 => Ring.inverse (U k')
  have hg : ∀ k, g k *
      (1 - C (match k with
        | 0 => δ 0 + α 0
        | k' + 1 => δ (2 * (k' + 1)) + α (2 * k' + 1) + α (2 * k' + 2)) * X -
        C (α (2 * k) * α (2 * k + 1)) * X ^ 2 * g (k + 1)) = 1 := by
    intro k
    cases k with
    | zero =>
      have hinv0 : Ring.inverse (T 0) =
          1 - C (δ 0 + α 0) * X - C (α 0 * α 1) * X ^ 2 * Ring.inverse (U 0) := by
        rw [hT_inv 0, hT_odd 0, map_add, map_mul]
        ring
      have hmul := Ring.mul_inverse_cancel (T 0) (hT_unit 0)
      simpa [g, hinv0] using hmul
    | succ k' =>
      have hU_expand : U k' =
          1 - C (δ (2 * (k' + 1)) + α (2 * k' + 1) + α (2 * k' + 2)) * X -
            C (α (2 * (k' + 1)) * α (2 * (k' + 1) + 1)) * X ^ 2 * Ring.inverse (U (k' + 1)) := by
        have hidx : 2 * (k' + 1) = 2 * k' + 2 := by omega
        calc
          U k' = Ring.inverse (T (2 * (k' + 1))) - C (α (2 * k' + 1)) * X := rfl
          _ = 1 - C (δ (2 * (k' + 1))) * X - C (α (2 * (k' + 1))) * X * T (2 * (k' + 1) + 1) -
                C (α (2 * k' + 1)) * X := by rw [hT_inv (2 * (k' + 1))]
          _ = 1 - C (δ (2 * (k' + 1))) * X -
                C (α (2 * (k' + 1))) * X *
                  (1 + C (α (2 * (k' + 1) + 1)) * X * Ring.inverse (U (k' + 1))) -
                C (α (2 * k' + 1)) * X := by rw [hT_odd (k' + 1)]
          _ = 1 - C (δ (2 * (k' + 1)) + α (2 * k' + 1) + α (2 * k' + 2)) * X -
                C (α (2 * (k' + 1)) * α (2 * (k' + 1) + 1)) * X ^ 2 *
                  Ring.inverse (U (k' + 1)) := by
              rw [hidx, map_add, map_add, map_mul]
              ring
      have hmul := Ring.inverse_mul_cancel (U k') (hU_unit k')
      simpa [g, hU_expand] using hmul
  have h0 := eq_jFraction_of_shift hg
  simpa [g, T] using h0

end STJFractions

/-! ### Concrete Catalan, Motzkin, and even-contraction witnesses -/

section Witnesses

/-- Concrete Catalan S-fraction witness over `ℤ⟦X⟧`: for `α = fun _ ↦ 1`, the formal S-fraction
satisfies `s * (1 - X * s) = 1` and has initial Catalan coefficients `1, 1, 2, 5`. -/
private theorem sFraction_catalan_initial_coeffs :
    let s : ℤ⟦X⟧ := sFraction (fun _ ↦ (1 : ℤ))
    coeff 0 s = 1 ∧ coeff 1 s = 1 ∧ coeff 2 s = 2 ∧ coeff 3 s = 5 := by
  intro s
  have hshift : s * (1 - X * s) = 1 := by
    simpa [s] using sFraction_mul_one_sub (fun _ : ℕ ↦ (1 : ℤ))
  have hrec : s = 1 + X * (s * s) := by
    linear_combination hshift
  have hc0 : coeff 0 s = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sFraction]
  have hc1 : coeff 1 s = 1 := by
    have h := congrArg (coeff 1) hrec
    rw [map_add, coeff_one, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [hc0] using h
  have hc2 : coeff 2 s = 2 := by
    have h := congrArg (coeff 2) hrec
    rw [map_add, coeff_one, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [Finset.sum_range_succ, hc0, hc1] using h
  have hc3 : coeff 3 s = 5 := by
    have h := congrArg (coeff 3) hrec
    rw [map_add, coeff_one, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [Finset.sum_range_succ, hc0, hc1, hc2] using h
  exact ⟨hc0, hc1, hc2, hc3⟩

/-- Concrete Motzkin J-fraction witness over `ℤ⟦X⟧`: for `γ = fun _ ↦ 1` and `β = fun _ ↦ 1`,
the formal J-fraction satisfies `m * (1 - X - X ^ 2 * m) = 1` and has initial Motzkin
coefficients `1, 1, 2, 4`. -/
private theorem jFraction_motzkin_initial_coeffs :
    let m : ℤ⟦X⟧ := jFraction (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ))
    coeff 0 m = 1 ∧ coeff 1 m = 1 ∧ coeff 2 m = 2 ∧ coeff 3 m = 4 := by
  intro m
  have hshift : m * (1 - X - X ^ 2 * m) = 1 := by
    simpa [m] using jFraction_mul_one_sub (fun _ : ℕ ↦ (1 : ℤ)) (fun _ : ℕ ↦ (1 : ℤ))
  have hrec : m = 1 + X * m + X ^ 2 * (m * m) := by
    linear_combination hshift
  have hc0 : coeff 0 m = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jFraction]
  have hc1 : coeff 1 m = 1 := by
    have h := congrArg (coeff 1) hrec
    rw [map_add, map_add, coeff_one, coeff_succ_X_mul, mul_comm (X ^ 2) (m * m),
      coeff_mul_X_pow'] at h
    simpa [hc0] using h
  have hc2 : coeff 2 m = 2 := by
    have h := congrArg (coeff 2) hrec
    rw [map_add, map_add, coeff_one, coeff_succ_X_mul, mul_comm (X ^ 2) (m * m),
      coeff_mul_X_pow'] at h
    simpa [coeff_mul, hc0, hc1] using h
  have hc3 : coeff 3 m = 4 := by
    have h := congrArg (coeff 3) hrec
    rw [map_add, map_add, coeff_one, coeff_succ_X_mul, mul_comm (X ^ 2) (m * m),
      coeff_mul_X_pow'] at h
    simpa [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      hc0, hc1, hc2] using h
  exact ⟨hc0, hc1, hc2, hc3⟩

/-- Concrete even-contraction witness over `ℤ⟦X⟧`: for `α _ = 1` and
`δ k = if Even k then 1 else 0`, even contraction identifies `tFraction α δ` with the J-fraction
having `γ 0 = 2`, `γ (k + 1) = 3`, `β k = 1`, whose initial coefficients are `1, 2, 5, 15`. -/
private theorem tFraction_even_contraction_witness :
    let α : ℕ → ℤ := fun _ ↦ 1
    let δ : ℕ → ℤ := fun k ↦ if Even k then 1 else 0
    let γ : ℕ → ℤ := fun k ↦ if k = 0 then 2 else 3
    let β : ℕ → ℤ := fun _ ↦ 1
    tFraction α δ = jFraction γ β ∧
      coeff 0 (tFraction α δ) = 1 ∧
      coeff 1 (tFraction α δ) = 2 ∧
      coeff 2 (tFraction α δ) = 5 ∧
      coeff 3 (tFraction α δ) = 15 := by
  intro α δ γ β
  have hδ_odd : ∀ k, δ (2 * k + 1) = 0 := fun k ↦ by
    simp [δ]
  have hγ_eq : (fun k ↦ match k with
      | 0 => δ 0 + α 0
      | k' + 1 => δ (2 * (k' + 1)) + α (2 * k' + 1) + α (2 * k' + 2)) = γ := by
    funext k
    cases k with
    | zero => simp [α, δ, γ]
    | succ k' =>
      have hev : Even (2 * (k' + 1)) := ⟨k' + 1, by ring⟩
      simp [α, δ, γ, hev]
  have hβ_eq : (fun k ↦ α (2 * k) * α (2 * k + 1)) = β := by
    funext k
    simp [α, β]
  have heq : tFraction α δ = jFraction γ β := by
    rw [tFraction_eq_jFraction_of_odd_zero hδ_odd, hγ_eq, hβ_eq]
  let g1 : ℤ⟦X⟧ := jFraction (fun _ ↦ (3 : ℤ)) (fun _ ↦ (1 : ℤ))
  have hg1_shift : g1 * (1 - C 3 * X - X ^ 2 * g1) = 1 := by
    simpa [g1] using jFraction_mul_one_sub (fun _ : ℕ ↦ (3 : ℤ)) (fun _ : ℕ ↦ (1 : ℤ))
  have hg1_rec : g1 = 1 + C 3 * X * g1 + X ^ 2 * (g1 * g1) := by
    linear_combination hg1_shift
  have hg1_0 : coeff 0 g1 = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jFraction]
  have hg1_1 : coeff 1 g1 = 3 := by
    have h := congrArg (coeff 1) hg1_rec
    rw [map_add, map_add, coeff_one, mul_assoc (C 3) X g1, coeff_C_mul, coeff_succ_X_mul,
      mul_comm (X ^ 2) (g1 * g1), coeff_mul_X_pow'] at h
    simpa [hg1_0] using h
  have htail_γ : (fun k ↦ γ (k + 1)) = (fun _ ↦ (3 : ℤ)) := funext fun _ ↦ rfl
  have htail_β : (fun k ↦ β (k + 1)) = (fun _ ↦ (1 : ℤ)) := funext fun _ ↦ rfl
  let f : ℤ⟦X⟧ := jFraction γ β
  have hf_shift : f * (1 - C 2 * X - X ^ 2 * g1) = 1 := by
    have h := jFraction_mul_one_sub γ β
    simpa [f, γ, β, htail_γ, htail_β, g1] using h
  have hf_rec : f = 1 + C 2 * X * f + X ^ 2 * (g1 * f) := by
    linear_combination hf_shift
  have hf0 : coeff 0 f = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jFraction]
  have hf1 : coeff 1 f = 2 := by
    have h := congrArg (coeff 1) hf_rec
    rw [map_add, map_add, coeff_one, mul_assoc (C 2) X f, coeff_C_mul, coeff_succ_X_mul,
      mul_comm (X ^ 2) (g1 * f), coeff_mul_X_pow'] at h
    simpa [hf0] using h
  have hf2 : coeff 2 f = 5 := by
    have h := congrArg (coeff 2) hf_rec
    rw [map_add, map_add, coeff_one, mul_assoc (C 2) X f, coeff_C_mul, coeff_succ_X_mul,
      mul_comm (X ^ 2) (g1 * f), coeff_mul_X_pow'] at h
    simpa [coeff_mul, hf0, hf1, hg1_0] using h
  have hf3 : coeff 3 f = 15 := by
    have h := congrArg (coeff 3) hf_rec
    rw [map_add, map_add, coeff_one, mul_assoc (C 2) X f, coeff_C_mul, coeff_succ_X_mul,
      mul_comm (X ^ 2) (g1 * f), coeff_mul_X_pow'] at h
    simpa [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      hf0, hf1, hf2, hg1_0, hg1_1] using h
  rw [heq]
  exact ⟨rfl, hf0, hf1, hf2, hf3⟩

end Witnesses

end PaperLib.PowerSeries

end PowerSeriesSection

section CombinatoricsSection

open _root_.Combinatorics _root_.PowerSeries PaperLib.PowerSeries
open scoped _root_.PowerSeries

namespace PaperLib.Combinatorics

section GeneratingSeries

variable {A : Type*} [CommRing A]

/-! ### Weighted Motzkin and Dyck path generating series and Flajolet's theorems -/

private def jDownWeight (β : ℕ → A) : ℕ → A
  | 0 => 0
  | y' + 1 => β y'

@[simp]
private lemma jDownWeight_zero (β : ℕ → A) : jDownWeight β 0 = 0 := rfl

@[simp]
private lemma jDownWeight_succ (β : ℕ → A) (y : ℕ) : jDownWeight β (y + 1) = β y := rfl

/-- Weighted generating series of Motzkin paths from height `0` to height `0`, with level-step
weights `γ` and down-step weight `β y'` at height `y' + 1`. -/
@[expose] noncomputable def motzkinGeneratingSeries (γ β : ℕ → A) : A⟦X⟧ :=
  mk fun n ↦ motzkinWeightSum γ (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') n 0 0

/-- Definitional expansion of `PaperLib.Combinatorics.motzkinGeneratingSeries`. -/
theorem motzkinGeneratingSeries_def (γ β : ℕ → A) :
    motzkinGeneratingSeries γ β =
      mk fun n ↦ motzkinWeightSum γ (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') n 0 0 := rfl

/-- Coefficient extraction for `PaperLib.Combinatorics.motzkinGeneratingSeries`. -/
@[simp, grind =]
theorem coeff_motzkinGeneratingSeries (γ β : ℕ → A) (n : ℕ) :
    coeff n (motzkinGeneratingSeries γ β) =
      motzkinWeightSum γ (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') n 0 0 :=
  coeff_mk n _

/-- Constant coefficient of `PaperLib.Combinatorics.motzkinGeneratingSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_motzkinGeneratingSeries (γ β : ℕ → A) :
    constantCoeff (motzkinGeneratingSeries γ β) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motzkinGeneratingSeries, motzkinWeightSum_zero]
  simp

/-- Weighted generating series of Dyck paths from height `0` to height `0` indexed by half-length,
with down-step weight `β y'` at height `y' + 1`. -/
@[expose] noncomputable def dyckGeneratingSeries (β : ℕ → A) : A⟦X⟧ :=
  mk fun n ↦
    motzkinWeightSum (fun _ ↦ 0) (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') (2 * n) 0 0

/-- Definitional expansion of `PaperLib.Combinatorics.dyckGeneratingSeries`. -/
theorem dyckGeneratingSeries_def (β : ℕ → A) :
    dyckGeneratingSeries β =
      mk fun n ↦
        motzkinWeightSum (fun _ ↦ 0)
          (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') (2 * n) 0 0 := rfl

/-- Coefficient extraction for `PaperLib.Combinatorics.dyckGeneratingSeries`. -/
@[simp, grind =]
theorem coeff_dyckGeneratingSeries (β : ℕ → A) (n : ℕ) :
    coeff n (dyckGeneratingSeries β) =
      motzkinWeightSum (fun _ ↦ 0)
        (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') (2 * n) 0 0 :=
  coeff_mk n _

/-- Constant coefficient of `PaperLib.Combinatorics.dyckGeneratingSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_dyckGeneratingSeries (β : ℕ → A) :
    constantCoeff (dyckGeneratingSeries β) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dyckGeneratingSeries, mul_zero,
    motzkinWeightSum_zero]
  simp

private lemma jDownWeight_eq (β : ℕ → A) :
    (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') = jDownWeight β := by
  funext y
  cases y <;> rfl

private lemma motzkinWeightSum_hit_zero (γ β : ℕ → A) :
    ∀ (p j : ℕ),
      motzkinWeightSum γ (jDownWeight β) (p + 1) (j + 1) 0 =
        ∑ ab ∈ Finset.antidiagonal p,
          motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1))) ab.1 j 0 *
            (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0) := by
  intro p
  induction p with
  | zero =>
    intro j
    rw [motzkinWeightSum_succ_left]
    cases j <;> simp [jDownWeight]
  | succ p ih =>
    intro j
    rw [motzkinWeightSum_succ_left]
    cases j with
    | zero =>
      have hsum :
          ∑ ab ∈ Finset.antidiagonal (p + 1),
              motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1))) ab.1 0 0 *
                (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0) =
            β 0 * motzkinWeightSum γ (jDownWeight β) (p + 1) 0 0 +
              ∑ ab ∈ Finset.antidiagonal p,
                motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1)))
                    (ab.1 + 1) 0 0 *
                  (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0) := by
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp
      rw [hsum, ih 1, ih 0]
      simp only [jDownWeight_succ, motzkinWeightSum_succ_left, Nat.zero_add, add_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm :
          ∑ ab ∈ Finset.antidiagonal p,
              ((motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1))) ab.1 1 0 +
                γ 1 * motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1)))
                  ab.1 0 0) * (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0)) =
            ∑ ab ∈ Finset.antidiagonal p,
              (motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1))) ab.1 1 0 *
                  (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0) +
                γ 1 * (motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1)))
                  ab.1 0 0 * (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0))) :=
        Finset.sum_congr rfl fun ab _ ↦ by ring
      rw [hterm]
      ring
    | succ j' =>
      have hsum :
          ∑ ab ∈ Finset.antidiagonal (p + 1),
              motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1)))
                  ab.1 (j' + 1) 0 *
                (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0) =
            ∑ ab ∈ Finset.antidiagonal p,
              motzkinWeightSum (fun k ↦ γ (k + 1)) (jDownWeight (fun k ↦ β (k + 1)))
                  (ab.1 + 1) (j' + 1) 0 *
                (β 0 * motzkinWeightSum γ (jDownWeight β) ab.2 0 0) := by
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp
      change motzkinWeightSum γ (jDownWeight β) (p + 1) (j' + 2 + 1) 0 +
          γ (j' + 2) * motzkinWeightSum γ (jDownWeight β) (p + 1) (j' + 1 + 1) 0 +
          β (j' + 1) * motzkinWeightSum γ (jDownWeight β) (p + 1) (j' + 1) 0 = _
      rw [hsum, ih (j' + 2), ih (j' + 1), ih j']
      simp only [jDownWeight_succ, motzkinWeightSum_succ_left, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ab _ ↦ by ring

/-- **Flajolet's Motzkin-path J-fraction theorem**: the weighted generating series of Motzkin
paths from height `0` to height `0` with level weights `γ` and down-step weights `β` equals the
formal J-fraction `PaperLib.PowerSeries.jFraction γ β`. -/
theorem motzkinGeneratingSeries_eq_jFraction (γ β : ℕ → A) :
    motzkinGeneratingSeries γ β = jFraction γ β := by
  let g : ℕ → A⟦X⟧ := fun k ↦
    motzkinGeneratingSeries (fun j ↦ γ (k + j)) (fun j ↦ β (k + j))
  have hshift_any : ∀ (γ' β' : ℕ → A),
      motzkinGeneratingSeries γ' β' *
          (1 - C (γ' 0) * X -
            C (β' 0) * X ^ 2 *
              motzkinGeneratingSeries (fun j ↦ γ' (j + 1)) (fun j ↦ β' (j + 1))) = 1 := by
    intro γ' β'
    let M : A⟦X⟧ := motzkinGeneratingSeries γ' β'
    let M' : A⟦X⟧ := motzkinGeneratingSeries (fun j ↦ γ' (j + 1)) (fun j ↦ β' (j + 1))
    have hcoeff_M : ∀ n, coeff n M = motzkinWeightSum γ' (jDownWeight β') n 0 0 := fun n ↦ by
      rw [coeff_motzkinGeneratingSeries, jDownWeight_eq]
    have hcoeff_M' : ∀ n, coeff n M' =
        motzkinWeightSum (fun j ↦ γ' (j + 1)) (jDownWeight (fun j ↦ β' (j + 1))) n 0 0 :=
      fun n ↦ by
        rw [coeff_motzkinGeneratingSeries, jDownWeight_eq]
    have hcoeff : ∀ n, coeff n M =
        (if n = 0 then 1 else 0) +
          coeff n (C (γ' 0) * X * M) +
          coeff n (C (β' 0) * X ^ 2 * (M' * M)) := by
      intro n
      cases n with
      | zero =>
        simp [M, M', coeff_zero_eq_constantCoeff]
      | succ n =>
        cases n with
        | zero =>
          have h0 : motzkinWeightSum γ' (jDownWeight β') 1 0 0 = γ' 0 := by
            rw [motzkinWeightSum_succ_left]
            simp
          have h1 : coeff 1 (C (γ' 0) * X * M) = γ' 0 := by
            rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
              constantCoeff_motzkinGeneratingSeries, mul_one]
          have h2 : coeff 1 (C (β' 0) * X ^ 2 * (M' * M)) = 0 := by
            rw [mul_assoc, coeff_C_mul, mul_comm (X ^ 2) (M' * M), coeff_mul_X_pow']
            simp
          rw [hcoeff_M 1, h0, h1, h2]
          simp
        | succ p =>
          have hrec : motzkinWeightSum γ' (jDownWeight β') (p + 2) 0 0 =
              motzkinWeightSum γ' (jDownWeight β') (p + 1) 1 0 +
                γ' 0 * motzkinWeightSum γ' (jDownWeight β') (p + 1) 0 0 := by
            rw [motzkinWeightSum_succ_left]
            simp
          have hhit := motzkinWeightSum_hit_zero γ' β' p 0
          have h1 : coeff (p + 2) (C (γ' 0) * X * M) =
              γ' 0 * motzkinWeightSum γ' (jDownWeight β') (p + 1) 0 0 := by
            rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, hcoeff_M]
          have h2 :
              coeff (p + 2) (C (β' 0) * X ^ 2 * (M' * M)) =
                β' 0 * ∑ ab ∈ Finset.antidiagonal p,
                  motzkinWeightSum (fun j ↦ γ' (j + 1)) (jDownWeight (fun j ↦ β' (j + 1)))
                      ab.1 0 0 *
                    motzkinWeightSum γ' (jDownWeight β') ab.2 0 0 := by
            rw [mul_assoc, coeff_C_mul, mul_comm (X ^ 2) (M' * M), coeff_mul_X_pow, coeff_mul]
            refine congrArg (β' 0 * ·) (Finset.sum_congr rfl fun ab _ ↦ ?_)
            rw [hcoeff_M', hcoeff_M]
          have hconv :
              motzkinWeightSum γ' (jDownWeight β') (p + 1) 1 0 =
                β' 0 * ∑ ab ∈ Finset.antidiagonal p,
                  motzkinWeightSum (fun j ↦ γ' (j + 1)) (jDownWeight (fun j ↦ β' (j + 1)))
                      ab.1 0 0 *
                    motzkinWeightSum γ' (jDownWeight β') ab.2 0 0 := by
            rw [hhit, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ab _ ↦ by ring
          rw [hcoeff_M (p + 2), hrec, hconv, h1, h2]
          simp [add_comm]
    have hseries : M = 1 + C (γ' 0) * X * M + C (β' 0) * X ^ 2 * (M' * M) := by
      ext n
      rw [map_add, map_add, coeff_one]
      exact hcoeff n
    have hgoal : M * (1 - C (γ' 0) * X - C (β' 0) * X ^ 2 * M') = 1 := by
      linear_combination hseries
    exact hgoal
  have hg : ∀ k, g k * (1 - C (γ k) * X - C (β k) * X ^ 2 * g (k + 1)) = 1 := fun k ↦ by
    have h := hshift_any (fun j ↦ γ (k + j)) (fun j ↦ β (k + j))
    have hγ : (fun j ↦ γ (k + (j + 1))) = (fun j ↦ γ (k + 1 + j)) :=
      funext fun j ↦ congrArg γ (by omega)
    have hβ : (fun j ↦ β (k + (j + 1))) = (fun j ↦ β (k + 1 + j)) :=
      funext fun j ↦ congrArg β (by omega)
    simpa only [g, Nat.add_zero, hγ, hβ] using h
  have h0 := eq_jFraction_of_shift hg
  simpa [g] using h0

/-- **Flajolet's Dyck-path S-fraction theorem**: the weighted generating series of Dyck paths
from height `0` to height `0` (indexed by half-length) equals the formal S-fraction
`PaperLib.PowerSeries.sFraction β`. -/
theorem dyckGeneratingSeries_eq_sFraction (β : ℕ → A) :
    dyckGeneratingSeries β = sFraction β := by
  ext n
  rw [coeff_dyckGeneratingSeries, ← coeff_jFraction_zero_even β n,
    ← motzkinGeneratingSeries_eq_jFraction (0 : ℕ → A) β, coeff_motzkinGeneratingSeries]
  rfl

/-- When `δ (k + 1) = 0` for all `k`, `PaperLib.PowerSeries.tFraction α δ` equals the inverse of
`1 - C (δ 0) * X - C (α 0) * X * dyckGeneratingSeries (α ∘ succ)`. -/
theorem tFraction_eq_inv_sub_dyckGeneratingSeries {α δ : ℕ → A} (hδ : ∀ k, δ (k + 1) = 0) :
    tFraction α δ =
      Ring.inverse
        (1 - C (δ 0) * X - C (α 0) * X * dyckGeneratingSeries (fun k ↦ α (k + 1))) := by
  rw [dyckGeneratingSeries_eq_sFraction, tFraction_eq_inv_sub_sFraction hδ]

/-- Characterization of a one-level-parameter T-fraction via `dyckGeneratingSeries`: if
`F * (1 - C d * X - C (α 0) * X * dyckGeneratingSeries (α ∘ succ)) = 1`, then
`F = tFraction α (fun k ↦ if k = 0 then d else 0)`. -/
theorem eq_tFraction_of_mul_one_sub_dyckGeneratingSeries {α : ℕ → A} {d : A} {F : A⟦X⟧}
    (hF : F * (1 - C d * X - C (α 0) * X * dyckGeneratingSeries (fun k ↦ α (k + 1))) = 1) :
    F = tFraction α (fun k ↦ if k = 0 then d else 0) := by
  let U : A⟦X⟧ := 1 - C d * X - C (α 0) * X * dyckGeneratingSeries (fun k ↦ α (k + 1))
  have hδ : ∀ k, (fun k ↦ if k = 0 then d else 0) (k + 1) = 0 := fun _ ↦ rfl
  rw [tFraction_eq_inv_sub_dyckGeneratingSeries hδ]
  simp only [↓reduceIte]
  change F = Ring.inverse U
  have hu : IsUnit U := isUnit_iff_exists_inv'.mpr ⟨F, hF⟩
  calc
    F = F * (U * Ring.inverse U) := by rw [Ring.mul_inverse_cancel U hu, mul_one]
    _ = (F * U) * Ring.inverse U := by rw [← mul_assoc]
    _ = Ring.inverse U := by rw [hF, one_mul]

end GeneratingSeries

end PaperLib.Combinatorics

end CombinatoricsSection

section WeightedLatticePathSection

open _root_.PowerSeries PaperLib.PowerSeries
open scoped _root_.PowerSeries

namespace PaperLib.WeightedLatticePath

universe u₁ u₂ u₃

/-! ### Flajolet's three-weight and labelled lattice-path theorems -/

section ThreeWeightFlajolet

variable {R : Type*} [CommRing R]

private lemma motzkinWeightSeries_functional_eq (a b c : ℕ → R) :
    let M : R⟦X⟧ := mk (fun n ↦ motzkinWeightSum a b c n)
    let M' : R⟦X⟧ := mk (fun n ↦
      motzkinWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) n)
    M = 1 + C (c 0) * X * M + C (a 0 * b 1) * X ^ 2 * M' * M := by
  intro M M'
  ext n
  cases n with
  | zero =>
    simp [M, sq]
  | succ n =>
    have hlin : coeff (n + 1) (C (c 0) * X * M) = c 0 * motzkinWeightSum a b c n := by
      rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      simp [M]
    cases n with
    | zero =>
      have hquad : coeff 1 (C (a 0 * b 1) * X ^ 2 * M' * M) = 0 := by
        rw [show C (a 0 * b 1) * X ^ 2 * M' * M = X * (X * (C (a 0 * b 1) * M' * M)) by ring]
        rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      simp only [map_add, coeff_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add, hlin, hquad, add_zero]
      simp [M, motzkinWeightSum_succ]
    | succ m =>
      have hquad : coeff (m + 2) (C (a 0 * b 1) * X ^ 2 * M' * M) =
          a 0 * b 1 * ∑ k ∈ Finset.range (m + 1),
            motzkinWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) k *
              motzkinWeightSum a b c (m - k) := by
        rw [show C (a 0 * b 1) * X ^ 2 * M' * M = C (a 0 * b 1) * (X * (X * (M' * M))) by ring]
        rw [coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [M, M']
      simp only [map_add, coeff_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add, hlin, hquad]
      simp [M, motzkinWeightSum_succ]

/-- **Flajolet's Motzkin J-fraction theorem (three-weight form)**: the ordinary generating series
of weighted Motzkin path sums `motzkinWeightSum a b c n` equals the formal J-fraction
`jFraction c (fun k ↦ a k * b (k + 1))`. -/
theorem motzkinWeightSeries_eq_jFraction (a b c : ℕ → R) :
    mk (fun n ↦ motzkinWeightSum a b c n) = jFraction c (fun k ↦ a k * b (k + 1)) := by
  let M : ℕ → R⟦X⟧ := fun k ↦ mk (fun n ↦
    motzkinWeightSum (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k)) n)
  have hg : ∀ k, M k * (1 - C (c k) * X - C (a k * b (k + 1)) * X ^ 2 * M (k + 1)) = 1 := by
    intro k
    have hshiftM : M (k + 1) = mk (fun n ↦
        motzkinWeightSum (fun h ↦ a (h + 1 + k)) (fun h ↦ b (h + 1 + k))
          (fun h ↦ c (h + 1 + k)) n) := by
      ext n
      simp only [M, coeff_mk]
      congr 1 <;> funext h <;> congr 1 <;> omega
    have hfeq := motzkinWeightSeries_functional_eq
      (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k))
    dsimp only at hfeq
    rw [← hshiftM, zero_add, Nat.add_comm 1 k] at hfeq
    linear_combination hfeq
  have h0 := eq_jFraction_of_shift hg
  have hM0 : M 0 = mk (fun n ↦ motzkinWeightSum a b c n) := by
    ext n; simp [M]
  rw [← hM0, h0]

private lemma dyckWeightSeries_functional_eq (a b : ℕ → R) :
    let D : R⟦X⟧ := mk (fun n ↦ dyckWeightSum a b n)
    let D' : R⟦X⟧ := mk (fun n ↦
      dyckWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) n)
    D = 1 + C (a 0 * b 1) * X * D' * D := by
  intro D D'
  ext n
  cases n with
  | zero => simp [D]
  | succ n =>
    simp only [map_add, coeff_one]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
      show C (a 0 * b 1) * X * D' * D = C (a 0 * b 1) * (X * (D' * D)) by ring,
      coeff_C_mul, coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [D, D', dyckWeightSum_succ]

/-- **Flajolet's Dyck S-fraction theorem (two-weight form)**: the ordinary generating series of
weighted Dyck path sums `dyckWeightSum a b n` equals the formal S-fraction
`sFraction (fun k ↦ a k * b (k + 1))`. -/
theorem dyckWeightSeries_eq_sFraction (a b : ℕ → R) :
    mk (fun n ↦ dyckWeightSum a b n) = sFraction (fun k ↦ a k * b (k + 1)) := by
  let D : ℕ → R⟦X⟧ := fun k ↦ mk (fun n ↦
    dyckWeightSum (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) n)
  have hg : ∀ k, D k * (1 - C (a k * b (k + 1)) * X * D (k + 1)) = 1 := by
    intro k
    have hshiftD : D (k + 1) = mk (fun n ↦
        dyckWeightSum (fun h ↦ a (h + 1 + k)) (fun h ↦ b (h + 1 + k)) n) := by
      ext n
      simp only [D, coeff_mk]
      congr 1 <;> funext h <;> congr 1 <;> omega
    have hfeq := dyckWeightSeries_functional_eq (fun h ↦ a (h + k)) (fun h ↦ b (h + k))
    dsimp only at hfeq
    rw [← hshiftD, zero_add, Nat.add_comm 1 k] at hfeq
    linear_combination hfeq
  have h0 := eq_sFraction_of_shift hg
  have hD0 : D 0 = mk (fun n ↦ dyckWeightSum a b n) := by
    ext n; simp [D]
  rw [← hD0, h0]

/-- **Flajolet's `0`-Schröder T-fraction theorem**: the ordinary generating series of weighted
`0`-Schröder path sums `zeroSchroderWeightSum a b c0 n` equals the formal T-fraction
`tFraction (fun k ↦ a k * b (k + 1)) (fun k ↦ if k = 0 then c0 else 0)`. -/
theorem zeroSchroderWeightSeries_eq_tFraction (a b : ℕ → R) (c0 : R) :
    mk (fun n ↦ zeroSchroderWeightSum a b c0 n) =
      tFraction (fun k ↦ a k * b (k + 1)) (fun k ↦ if k = 0 then c0 else 0) := by
  let Z : R⟦X⟧ := mk (fun n ↦ zeroSchroderWeightSum a b c0 n)
  let D' : R⟦X⟧ := mk (fun n ↦
    dyckWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) n)
  have hZeq : Z = 1 + C c0 * X * Z + C (a 0 * b 1) * X * D' * Z := by
    ext n
    cases n with
    | zero => simp [Z]
    | succ n =>
      simp only [map_add, coeff_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
        show C c0 * X * Z = C c0 * (X * Z) by ring,
        show C (a 0 * b 1) * X * D' * Z = C (a 0 * b 1) * (X * (D' * Z)) by ring,
        coeff_C_mul, coeff_succ_X_mul, coeff_C_mul, coeff_succ_X_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Z, D', zeroSchroderWeightSum_succ_eq_dyckWeightSum]
  let U : R⟦X⟧ := 1 - C c0 * X - C (a 0 * b 1) * X * D'
  have hmul : Z * U = 1 := by
    dsimp only [U]
    linear_combination hZeq
  have hu : IsUnit U := isUnit_iff_exists_inv'.mpr ⟨Z, hmul⟩
  have hZinv : Z = Ring.inverse U := by
    calc
      Z = Z * (U * Ring.inverse U) := by rw [Ring.mul_inverse_cancel U hu, mul_one]
      _ = (Z * U) * Ring.inverse U := by rw [← mul_assoc]
      _ = Ring.inverse U := by rw [hmul, one_mul]
  have hD' : D' = sFraction (fun k ↦ a (k + 1) * b (k + 2)) :=
    dyckWeightSeries_eq_sFraction (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1))
  change Z = _
  rw [hZinv, tFraction_eq_inv_sub_sFraction (fun _ ↦ rfl)]
  dsimp only [U]
  rw [hD']
  simp

/-- Generating series of weighted `(A, B, C)`-labelled Motzkin paths as a J-fraction. -/
theorem labelledMotzkinWeightSeries_eq_jFraction
    {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R) :
    mk (fun n ↦ ∑ L : LabelledMotzkinPath A B C n, labelledMotzkinPathWeight wA wB wC L) =
      jFraction (fun h ↦ ∑ x : C h, wC h x)
        (fun k ↦ (∑ x : A k, wA k x) * (∑ x : B (k + 1), wB (k + 1) x)) := by
  simp_rw [sum_labelledMotzkinPath_weight]
  exact motzkinWeightSeries_eq_jFraction _ _ _

/-- Cardinality generating series of `(A, B, C)`-labelled Motzkin paths in `R⟦X⟧` as a
J-fraction. -/
theorem card_labelledMotzkinSeries_eq_jFraction
    (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃)
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] :
    mk (fun n ↦ (Fintype.card (LabelledMotzkinPath A B C n) : R)) =
      jFraction (fun h ↦ (Fintype.card (C h) : R))
        (fun k ↦ (Fintype.card (A k) : R) * (Fintype.card (B (k + 1)) : R)) := by
  have hcast : ∀ n, (Fintype.card (LabelledMotzkinPath A B C n) : R) =
      motzkinWeightSum (fun h ↦ (Fintype.card (A h) : R)) (fun h ↦ (Fintype.card (B h) : R))
        (fun h ↦ (Fintype.card (C h) : R)) n := fun n ↦ by
    rw [card_labelledMotzkinPath]
    exact map_motzkinWeightSum (Nat.castRingHom R) _ _ _ n
  simp_rw [hcast]
  exact motzkinWeightSeries_eq_jFraction _ _ _

/-- Generating series of weighted `(A, B)`-labelled Dyck paths as an S-fraction. -/
theorem labelledDyckWeightSeries_eq_sFraction
    {A : ℕ → Type u₁} {B : ℕ → Type u₂} [∀ h, Fintype (A h)] [∀ h, Fintype (B h)]
    (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) :
    mk (fun n ↦ ∑ L : LabelledDyckPath A B n, labelledDyckPathWeight wA wB L) =
      sFraction (fun k ↦ (∑ x : A k, wA k x) * (∑ x : B (k + 1), wB (k + 1) x)) := by
  simp_rw [sum_labelledDyckPath_weight]
  exact dyckWeightSeries_eq_sFraction _ _

/-- Cardinality generating series of `(A, B)`-labelled Dyck paths in `R⟦X⟧` as an S-fraction. -/
theorem card_labelledDyckSeries_eq_sFraction
    (A : ℕ → Type u₁) (B : ℕ → Type u₂) [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] :
    mk (fun n ↦ (Fintype.card (LabelledDyckPath A B n) : R)) =
      sFraction (fun k ↦ (Fintype.card (A k) : R) * (Fintype.card (B (k + 1)) : R)) := by
  have hcast : ∀ n, (Fintype.card (LabelledDyckPath A B n) : R) =
      dyckWeightSum (fun h ↦ (Fintype.card (A h) : R)) (fun h ↦ (Fintype.card (B h) : R)) n :=
    fun n ↦ by
      rw [card_labelledDyckPath]
      exact map_dyckWeightSum (Nat.castRingHom R) _ _ n
  simp_rw [hcast]
  exact dyckWeightSeries_eq_sFraction _ _

/-- Generating series of weighted `(A, B; C0)`-labelled `0`-Schröder paths as a T-fraction. -/
theorem labelledZeroSchroderWeightSeries_eq_tFraction
    {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [Fintype C0]
    (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC0 : C0 → R) :
    mk (fun n ↦ ∑ L : LabelledZeroSchroderPath A B C0 n,
        labelledZeroSchroderPathWeight wA wB wC0 L) =
      tFraction (fun k ↦ (∑ x : A k, wA k x) * (∑ x : B (k + 1), wB (k + 1) x))
        (fun k ↦ if k = 0 then ∑ x : C0, wC0 x else 0) := by
  simp_rw [sum_labelledZeroSchroderPath_weight]
  exact zeroSchroderWeightSeries_eq_tFraction _ _ _

/-- Cardinality generating series of `(A, B; C0)`-labelled `0`-Schröder paths in `R⟦X⟧` as a
T-fraction. -/
theorem card_labelledZeroSchroderSeries_eq_tFraction
    (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C0 : Type u₃)
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [Fintype C0] :
    mk (fun n ↦ (Fintype.card (LabelledZeroSchroderPath A B C0 n) : R)) =
      tFraction (fun k ↦ (Fintype.card (A k) : R) * (Fintype.card (B (k + 1)) : R))
        (fun k ↦ if k = 0 then (Fintype.card C0 : R) else 0) := by
  have hcast : ∀ n, (Fintype.card (LabelledZeroSchroderPath A B C0 n) : R) =
      zeroSchroderWeightSum (fun h ↦ (Fintype.card (A h) : R))
        (fun h ↦ (Fintype.card (B h) : R)) (Fintype.card C0 : R) n := fun n ↦ by
    rw [card_labelledZeroSchroderPath]
    exact map_zeroSchroderWeightSum (Nat.castRingHom R) _ _ _ n
  simp_rw [hcast]
  exact zeroSchroderWeightSeries_eq_tFraction _ _ _

end ThreeWeightFlajolet

/-! ### Weighted benchmarks and `0`-Schröder sharpness witness -/

section WeightedWitnesses

/-- Catalan S-fraction benchmark in `ℤ⟦X⟧`: for `α k = 1`, the initial coefficients of
`sFraction α` are `1, 1, 2` at `n = 0, 1, 2`. -/
private theorem catalan_sFraction_coeffs_int :
    let F : ℤ⟦X⟧ := sFraction (fun _ ↦ 1)
    coeff 0 F = 1 ∧ coeff 1 F = 1 ∧ coeff 2 F = 2 := by
  have hF : sFraction (fun _ : ℕ ↦ (1 : ℤ)) =
      mk (fun n ↦ dyckWeightSum (fun _ ↦ 1) (fun _ ↦ 1) n) := by
    simpa using (dyckWeightSeries_eq_sFraction (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1)).symm
  intro F
  change coeff 0 (sFraction _) = 1 ∧ coeff 1 (sFraction _) = 1 ∧ coeff 2 (sFraction _) = 2
  rw [hF]
  simp [dyckWeightSum_succ, Finset.sum_range_succ]

/-- Motzkin J-fraction benchmark in `ℤ⟦X⟧`: for `γ k = 1` and `β k = 1`, the initial
coefficients of `jFraction γ β` are `1, 1, 2, 4` at `n = 0, 1, 2, 3`. -/
private theorem motzkin_jFraction_coeffs_int :
    let F : ℤ⟦X⟧ := jFraction (fun _ ↦ 1) (fun _ ↦ 1)
    coeff 0 F = 1 ∧ coeff 1 F = 1 ∧ coeff 2 F = 2 ∧ coeff 3 F = 4 := by
  have hF : jFraction (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1) =
      mk (fun n ↦ motzkinWeightSum (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) n) := by
    simpa using
      (motzkinWeightSeries_eq_jFraction (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1)).symm
  intro F
  change coeff 0 (jFraction _ _) = 1 ∧ coeff 1 (jFraction _ _) = 1 ∧
    coeff 2 (jFraction _ _) = 2 ∧ coeff 3 (jFraction _ _) = 4
  rw [hF]
  simp [motzkinWeightSum_succ, Finset.sum_range_succ]

/-- Sharpness witness for the height-`0` restriction in `zeroSchroderWeightSeries_eq_tFraction`:
at `n = 2` with unit step weights in `ℤ`, full Schröder paths have weight sum `6` (including the
elevated long-level path `[rise, longLevel, fall]`), whereas `0`-Schröder paths and their
T-fraction evaluate to `5`. -/
private theorem schroder_ne_zeroSchroder_tFraction_int :
    let T : ℤ⟦X⟧ := tFraction (fun _ ↦ 1) (fun k ↦ if k = 0 then 1 else 0)
    coeff 2 T = 5 ∧
      schroderWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1) 2 = 6 ∧
      schroderWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1) 2 ≠ coeff 2 T := by
  have hT : tFraction (fun _ : ℕ ↦ (1 : ℤ)) (fun k ↦ if k = 0 then 1 else 0) =
      mk (fun n ↦ zeroSchroderWeightSum (fun _ ↦ 1) (fun _ ↦ 1) 1 n) := by
    simpa using (zeroSchroderWeightSeries_eq_tFraction (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1) 1).symm
  intro T
  have hc2 : coeff 2 T = 5 := by
    change coeff 2 (tFraction _ _) = 5
    rw [hT]
    simp [zeroSchroderWeightSum_succ, Finset.sum_range_succ]
  have hs2 : schroderWeightSum (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1) 2 = 6 := by
    simp [schroderWeightSum_succ, Finset.sum_range_succ]
  exact ⟨hc2, hs2, by rw [hc2, hs2]; decide⟩

end WeightedWitnesses

end PaperLib.WeightedLatticePath

end WeightedLatticePathSection
