/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Data.Matrix.BirkhoffContraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Hilbert Projective Metric on Positive Cones, Birkhoff Contraction, and Carleman–Hardy–Copson

This module develops Hilbert's projective pseudometric on nonnegative real vectors `Fin n → ℝ≥0`,
Birkhoff's projective contraction theorem for strictly positive matrices, geometric convergence to
the normalized Perron eigenvector, Carleman's geometric mean inequality with Pólya's telescoping
proof and sharpness of `Real.exp 1`, and Redheffer–Hardy–Copson discrete weighted inequalities,
proved from standard Lean axioms.

## Main definitions

* `PaperLib.Data.NNReal.hilbertProjectiveDistNNRealVec`: Hilbert's projective pseudometric on
  `Fin n → ℝ≥0`, defined via `TauCeti.hilbertProjectiveDist`.
* `PaperLib.Data.NNReal.nnrealProjectiveDiameter`: Birkhoff's projective diameter of
  `A : Matrix (Fin n) (Fin n) ℝ≥0`, defined via `Matrix.projectiveDiameter`.

## Main results

* `PaperLib.Data.NNReal.hilbertProjectiveDistNNRealVec_eq_log_sup_mul_sup` and
  `PaperLib.Data.NNReal.hilbertProjectiveDistNNRealVec_eq_log_sup_div_inf`: exact max-ratio and
  `max / min` formulas on strictly positive vectors.
* `PaperLib.Data.NNReal.birkhoff_positiveMatrix_projectiveContraction`: Birkhoff's contraction
  inequality with contraction factor `Real.tanh (nnrealProjectiveDiameter A / 4) < 1`.
* `PaperLib.Data.NNReal.perron_normalized_eigenvector_exists_unique` and
  `PaperLib.Data.NNReal.perron_normalized_iterate_tendsto`: existence, uniqueness, and geometric
  convergence of normalized matrix iterates to the Perron eigenvector.
* `PaperLib.Data.NNReal.nnreal_carleman_geometricMeanSum_lt_exp` and
  `PaperLib.Data.NNReal.nnreal_carleman_constant_sharp`: Carleman's inequality with strictness and
  sharpness of `Real.exp 1`.
* `PaperLib.Data.NNReal.nnreal_redheffer_hardyCopson_bound`,
  `PaperLib.Data.NNReal.redheffer_carleman_recurrentStep`, and
  `PaperLib.Data.NNReal.nnreal_weighted_carlemanCopson_bound`: Copson's weighted Hardy `ℓ^p`
  inequality, Redheffer's recurrent steps, and the weighted Carleman–Copson bound.

## References

* G. Birkhoff, *Extensions of Jentzsch's Theorem*, Trans. Amer. Math. Soc. **85** (1957), no. 1,
  219–227, doi:10.1090/s0002-9947-1957-0087058-6.
* P. J. Bushell, *Hilbert's metric and positive contraction mappings in a Banach space*, Arch.
  Rational Mech. Anal. **52** (1973), 330–338, doi:10.1007/bf00247467.
* E. T. Copson, *Note on Series of Positive Terms*, J. London Math. Soc. **s1-2** (1927), no. 1,
  9–12, doi:10.1112/jlms/s1-2.1.9.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, ISBN 978-0-521-35880-4.
* B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in
  Mathematics 189, Cambridge University Press, 2012, doi:10.1017/cbo9781139026079.
* R. M. Redheffer, *Recurrent Inequalities*, Proc. London Math. Soc. **s3-17** (1967), no. 4,
  683–699, doi:10.1112/plms/s3-17.4.683.
-/

public section

noncomputable section

open scoped Matrix Nat NNReal Topology

namespace PaperLib.Data.NNReal

/-! ### Hilbert Projective Pseudometric on `ℝ≥0` Vectors -/

/-- Hilbert's projective pseudometric on `x y : Fin n → ℝ≥0`, via `TauCeti.hilbertProjectiveDist`.
-/
def hilbertProjectiveDistNNRealVec {n : ℕ} (x y : Fin n → ℝ≥0) : ℝ :=
  TauCeti.hilbertProjectiveDist (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))

/-- Bridge between `hilbertProjectiveDistNNRealVec` and `TauCeti.hilbertProjectiveDist`. -/
theorem hilbertProjectiveDistNNRealVec_def {n : ℕ} (x y : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec x y =
      TauCeti.hilbertProjectiveDist (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) :=
  (rfl)

/-- Double-supremum logarithmic cross-ratio formula for `hilbertProjectiveDistNNRealVec`. -/
theorem hilbertProjectiveDistNNRealVec_eq_iSup {n : ℕ} (x y : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec x y =
      ⨆ i, ⨆ j, Real.log ((x i : ℝ) * (y j : ℝ) / ((y i : ℝ) * (x j : ℝ))) :=
  TauCeti.hilbertProjectiveDist_def _ _

/-- Each logarithmic cross ratio is at most `hilbertProjectiveDistNNRealVec x y`. -/
theorem log_le_hilbertProjectiveDistNNRealVec {n : ℕ} (x y : Fin n → ℝ≥0) (i j : Fin n) :
    Real.log ((x i : ℝ) * (y j : ℝ) / ((y i : ℝ) * (x j : ℝ))) ≤
      hilbertProjectiveDistNNRealVec x y :=
  TauCeti.log_le_hilbertProjectiveDist (fun k ↦ (x k : ℝ)) (fun k ↦ (y k : ℝ)) i j

/-- `hilbertProjectiveDistNNRealVec` is bounded by any nonnegative uniform cross-ratio bound. -/
theorem hilbertProjectiveDistNNRealVec_le {n : ℕ} {x y : Fin n → ℝ≥0} {C : ℝ}
    (h : ∀ i j, Real.log ((x i : ℝ) * (y j : ℝ) / ((y i : ℝ) * (x j : ℝ))) ≤ C)
    (hC : 0 ≤ C) :
    hilbertProjectiveDistNNRealVec x y ≤ C :=
  TauCeti.hilbertProjectiveDist_le h hC

/-- `hilbertProjectiveDistNNRealVec` is nonnegative. -/
theorem hilbertProjectiveDistNNRealVec_nonneg {n : ℕ} (x y : Fin n → ℝ≥0) :
    0 ≤ hilbertProjectiveDistNNRealVec x y :=
  TauCeti.hilbertProjectiveDist_nonneg _ _

/-- Every nonnegative vector is at Hilbert projective distance `0` from itself. -/
@[simp]
theorem hilbertProjectiveDistNNRealVec_self {n : ℕ} (x : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec x x = 0 :=
  TauCeti.hilbertProjectiveDist_self _

/-- Symmetry of `hilbertProjectiveDistNNRealVec`. -/
theorem hilbertProjectiveDistNNRealVec_comm {n : ℕ} (x y : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec x y = hilbertProjectiveDistNNRealVec y x :=
  TauCeti.hilbertProjectiveDist_comm _ _

/-- Triangle inequality for `hilbertProjectiveDistNNRealVec` through a strictly positive midpoint.
-/
theorem hilbertProjectiveDistNNRealVec_triangle {n : ℕ} (x z : Fin n → ℝ≥0)
    {y : Fin n → ℝ≥0} (hy : ∀ i, 0 < y i) :
    hilbertProjectiveDistNNRealVec x z ≤
      hilbertProjectiveDistNNRealVec x y + hilbertProjectiveDistNNRealVec y z :=
  TauCeti.hilbertProjectiveDist_triangle (fun i ↦ (x i : ℝ)) (fun i ↦ (z i : ℝ))
    fun i ↦ (NNReal.coe_pos.mpr (hy i)).ne'

/-- Left positive scalar invariance of `hilbertProjectiveDistNNRealVec`. -/
@[simp]
theorem hilbertProjectiveDistNNRealVec_smul_left {n : ℕ} {c : ℝ≥0} (hc : 0 < c)
    (x y : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec (c • x) y = hilbertProjectiveDistNNRealVec x y := by
  have hfn : (fun i ↦ ((c • x) i : ℝ)) = (c : ℝ) • (fun i ↦ (x i : ℝ)) := by
    ext i; simp [NNReal.coe_mul]
  rw [hilbertProjectiveDistNNRealVec_def, hfn,
    TauCeti.hilbertProjectiveDist_smul_left (NNReal.coe_pos.mpr hc).ne']
  rfl

/-- Right positive scalar invariance of `hilbertProjectiveDistNNRealVec`. -/
@[simp]
theorem hilbertProjectiveDistNNRealVec_smul_right {n : ℕ} {c : ℝ≥0} (hc : 0 < c)
    (x y : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec x (c • y) = hilbertProjectiveDistNNRealVec x y := by
  have hfn : (fun i ↦ ((c • y) i : ℝ)) = (c : ℝ) • (fun i ↦ (y i : ℝ)) := by
    ext i; simp [NNReal.coe_mul]
  rw [hilbertProjectiveDistNNRealVec_def, hfn,
    TauCeti.hilbertProjectiveDist_smul_right (NNReal.coe_pos.mpr hc).ne']
  rfl

/-- Ray-equality characterization for `hilbertProjectiveDistNNRealVec` on strictly positive
vectors. -/
theorem hilbertProjectiveDistNNRealVec_eq_zero_iff {n : ℕ} {x y : Fin n → ℝ≥0}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertProjectiveDistNNRealVec x y = 0 ↔ ∃ c : ℝ≥0, 0 < c ∧ x = c • y := by
  rw [hilbertProjectiveDistNNRealVec_def,
    TauCeti.hilbertProjectiveDist_eq_zero_iff (fun i ↦ NNReal.coe_pos.mpr (hx i))
      (fun i ↦ NNReal.coe_pos.mpr (hy i))]
  constructor
  · rintro ⟨c, hc, hxy⟩
    refine ⟨c.toNNReal, Real.toNNReal_pos.mpr hc, funext fun i ↦ NNReal.coe_injective ?_⟩
    simpa [Real.coe_toNNReal c hc.le] using congrFun hxy i
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(c : ℝ), NNReal.coe_pos.mpr hc, funext fun i ↦ by simp [NNReal.coe_mul]⟩

/-- Exact supremum-product formula for `hilbertProjectiveDistNNRealVec` on strictly positive
vectors. -/
theorem hilbertProjectiveDistNNRealVec_eq_log_sup_mul_sup {n : ℕ} [NeZero n]
    {x y : Fin n → ℝ≥0} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertProjectiveDistNNRealVec x y =
      Real.log
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((x i / y i : ℝ≥0) : ℝ)) *
          (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((y j / x j : ℝ≥0) : ℝ))) := by
  set M₁ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((x i / y i : ℝ≥0) : ℝ)
  set M₂ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((y j / x j : ℝ≥0) : ℝ)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i ↦ ((x i / y i : ℝ≥0) : ℝ)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j ↦ ((y j / x j : ℝ≥0) : ℝ)
  have hM₁_eq : M₁ = ((x i₀ / y i₀ : ℝ≥0) : ℝ) := hi₀
  have hM₂_eq : M₂ = ((y j₀ / x j₀ : ℝ≥0) : ℝ) := hj₀
  have hM₁_pos : 0 < M₁ := by
    rw [hM₁_eq]; exact NNReal.coe_pos.mpr (div_pos (hx i₀) (hy i₀))
  have hone : 1 ≤ M₁ * M₂ := by
    have h0₁ := Finset.le_sup' (fun i ↦ ((x i / y i : ℝ≥0) : ℝ)) (Finset.mem_univ (0 : Fin n))
    have h0₂ := Finset.le_sup' (fun j ↦ ((y j / x j : ℝ≥0) : ℝ)) (Finset.mem_univ (0 : Fin n))
    have hprod1 : ((x 0 / y 0 : ℝ≥0) : ℝ) * ((y 0 / x 0 : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_div, NNReal.coe_div]
      have hx0 := (NNReal.coe_pos.mpr (hx 0)).ne'
      have hy0 := (NNReal.coe_pos.mpr (hy 0)).ne'
      field_simp
    calc (1 : ℝ) = ((x 0 / y 0 : ℝ≥0) : ℝ) * ((y 0 / x 0 : ℝ≥0) : ℝ) := hprod1.symm
      _ ≤ M₁ * M₂ := mul_le_mul h0₁ h0₂ (NNReal.coe_nonneg _) hM₁_pos.le
  refine le_antisymm ?_ ?_
  · refine hilbertProjectiveDistNNRealVec_le (fun i j ↦ ?_) (Real.log_nonneg hone)
    have hxi : 0 < (x i : ℝ) := NNReal.coe_pos.mpr (hx i)
    have hyi : 0 < (y i : ℝ) := NNReal.coe_pos.mpr (hy i)
    have hxj : 0 < (x j : ℝ) := NNReal.coe_pos.mpr (hx j)
    have hyj : 0 < (y j : ℝ) := NNReal.coe_pos.mpr (hy j)
    have hratio : (x i : ℝ) * (y j : ℝ) / ((y i : ℝ) * (x j : ℝ)) =
        ((x i / y i : ℝ≥0) : ℝ) * ((y j / x j : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_div, NNReal.coe_div]; ring
    rw [hratio]
    exact Real.log_le_log (by rw [← hratio]; positivity) <| mul_le_mul
      (Finset.le_sup' (fun k ↦ ((x k / y k : ℝ≥0) : ℝ)) (Finset.mem_univ i))
      (Finset.le_sup' (fun k ↦ ((y k / x k : ℝ≥0) : ℝ)) (Finset.mem_univ j))
      (NNReal.coe_nonneg _) hM₁_pos.le
  · have hMprod : M₁ * M₂ = (x i₀ : ℝ) * (y j₀ : ℝ) / ((y i₀ : ℝ) * (x j₀ : ℝ)) := by
      rw [hM₁_eq, hM₂_eq, NNReal.coe_div, NNReal.coe_div]; ring
    rw [hMprod]
    exact log_le_hilbertProjectiveDistNNRealVec x y i₀ j₀

/-- Exact `max / min` ratio formula for `hilbertProjectiveDistNNRealVec` on strictly positive
vectors. -/
theorem hilbertProjectiveDistNNRealVec_eq_log_sup_div_inf {n : ℕ} [NeZero n]
    {x y : Fin n → ℝ≥0} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertProjectiveDistNNRealVec x y =
      Real.log
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((x i / y i : ℝ≥0) : ℝ)) /
          (Finset.univ.inf' Finset.univ_nonempty fun j ↦ ((x j / y j : ℝ≥0) : ℝ))) := by
  rw [hilbertProjectiveDistNNRealVec_eq_log_sup_mul_sup hx hy]
  set M₂ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((y j / x j : ℝ≥0) : ℝ)
  set m₁ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ ((x j / y j : ℝ≥0) : ℝ)
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    NNReal.coe_pos.mpr (div_pos (hx j) (hy j))
  have hM₂_eq : M₂ = m₁⁻¹ := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj_pos : 0 < ((x j / y j : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (div_pos (hx j) (hy j))
      rw [NNReal.coe_div, ← inv_div (x j : ℝ) (y j : ℝ), ← NNReal.coe_div,
        inv_le_inv₀ hj_pos hm₁_pos]
      exact Finset.inf'_le (fun k ↦ ((x k / y k : ℝ≥0) : ℝ)) (Finset.mem_univ j)
    · obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun j ↦ ((x j / y j : ℝ≥0) : ℝ)
      have hm₁_eq : m₁ = ((x j₁ / y j₁ : ℝ≥0) : ℝ) := hj₁
      have hinv : m₁⁻¹ = ((y j₁ / x j₁ : ℝ≥0) : ℝ) := by
        rw [hm₁_eq, NNReal.coe_div, NNReal.coe_div, inv_div]
      rw [hinv]
      exact Finset.le_sup' (fun j ↦ ((y j / x j : ℝ≥0) : ℝ)) (Finset.mem_univ j₁)
  rw [hM₂_eq, div_eq_mul_inv]

/-! ### Projective Diameter, Birkhoff Contraction, and Perron Convergence -/

/-- Birkhoff's projective diameter of a nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ≥0`. -/
def nnrealProjectiveDiameter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ≥0) : ℝ :=
  Matrix.projectiveDiameter (A.map NNReal.toReal)

/-- Bridge between `nnrealProjectiveDiameter` and `Matrix.projectiveDiameter`. -/
theorem nnrealProjectiveDiameter_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ≥0) :
    nnrealProjectiveDiameter A = Matrix.projectiveDiameter (A.map NNReal.toReal) :=
  (rfl)

/-- The projective diameter of a nonnegative matrix is nonnegative. -/
theorem nnrealProjectiveDiameter_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ≥0) :
    0 ≤ nnrealProjectiveDiameter A :=
  Matrix.projectiveDiameter_nonneg _

/-- Birkhoff's contraction factor `Real.tanh (nnrealProjectiveDiameter A / 4)` is nonnegative. -/
theorem tanh_nnrealProjectiveDiameter_div_four_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ≥0) :
    0 ≤ Real.tanh (nnrealProjectiveDiameter A / 4) :=
  Matrix.tanh_projectiveDiameter_div_four_nonneg _

/-- Birkhoff's contraction factor `Real.tanh (nnrealProjectiveDiameter A / 4)` is strictly less
than `1`. -/
theorem tanh_nnrealProjectiveDiameter_div_four_lt_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ≥0) :
    Real.tanh (nnrealProjectiveDiameter A / 4) < 1 :=
  Real.tanh_lt_one _

/-- Entry-ratio bound on Birkhoff's contraction factor via
`Matrix.tanh_projectiveDiameter_div_four_le`. -/
theorem tanh_nnrealProjectiveDiameter_div_four_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ≥0}
    {m M : ℝ≥0} (hm : 0 < m) (hmM : m ≤ M) (hmA : ∀ i j, m ≤ A i j)
    (hAM : ∀ i j, A i j ≤ M) :
    Real.tanh (nnrealProjectiveDiameter A / 4) ≤ ((M : ℝ) - (m : ℝ)) / ((M : ℝ) + (m : ℝ)) :=
  Matrix.tanh_projectiveDiameter_div_four_le (NNReal.coe_pos.mpr hm)
    (NNReal.coe_le_coe.mpr hmM) (fun i j ↦ NNReal.coe_le_coe.mpr (hmA i j))
    (fun i j ↦ NNReal.coe_le_coe.mpr (hAM i j))

private theorem coe_mulVec_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ≥0) (x : Fin n → ℝ≥0) :
    (fun i ↦ ((A *ᵥ x) i : ℝ)) = (A.map NNReal.toReal) *ᵥ (fun j ↦ (x j : ℝ)) := by
  ext i; simp [Matrix.mulVec, dotProduct, NNReal.coe_sum, NNReal.coe_mul]

private theorem mulVec_pos_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ≥0}
    (hA : ∀ i j, 0 < A i j) {x : Fin n → ℝ≥0} (hx : ∀ j, 0 < x j) :
    ∀ i, 0 < (A *ᵥ x) i := fun i ↦
  Finset.sum_pos (fun j _ ↦ mul_pos (hA i j) (hx j)) ⟨i, Finset.mem_univ i⟩

private theorem pow_mulVec_pos_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ≥0}
    (hA : ∀ i j, 0 < A i j) {x : Fin n → ℝ≥0} (hx : ∀ j, 0 < x j) :
    ∀ k : ℕ, ∀ i, 0 < ((A ^ k) *ᵥ x) i
  | 0 => by simpa using hx
  | k + 1 => fun i ↦ by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact mulVec_pos_of_pos hA (pow_mulVec_pos_of_pos hA hx k) i

/-- **Birkhoff's contraction theorem** on `ℝ≥0` vectors: a strictly positive matrix `A`
contracts `hilbertProjectiveDistNNRealVec` by `Real.tanh (nnrealProjectiveDiameter A / 4) < 1`.
-/
theorem birkhoff_positiveMatrix_projectiveContraction {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ≥0} (hA : ∀ i j, 0 < A i j)
    {x y : Fin n → ℝ≥0} (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    hilbertProjectiveDistNNRealVec (A *ᵥ x) (A *ᵥ y) ≤
      Real.tanh (nnrealProjectiveDiameter A / 4) * hilbertProjectiveDistNNRealVec x y ∧
    Real.tanh (nnrealProjectiveDiameter A / 4) < 1 := by
  refine ⟨?_, tanh_nnrealProjectiveDiameter_div_four_lt_one A⟩
  rw [hilbertProjectiveDistNNRealVec_def, coe_mulVec_eq, coe_mulVec_eq,
    nnrealProjectiveDiameter_def, hilbertProjectiveDistNNRealVec_def]
  exact Matrix.hilbertProjectiveDist_mulVec_le (fun i j ↦ NNReal.coe_pos.mpr (hA i j))
    (fun j ↦ NNReal.coe_pos.mpr (hx j)) (fun j ↦ NNReal.coe_pos.mpr (hy j))

/-- Images of any two nonnegative vectors under a strictly positive matrix lie within its
projective diameter of each other. -/
theorem hilbertProjectiveDistNNRealVec_mulVec_le_diameter {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ≥0} (hA : ∀ i j, 0 < A i j) (u v : Fin n → ℝ≥0) :
    hilbertProjectiveDistNNRealVec (A *ᵥ u) (A *ᵥ v) ≤ nnrealProjectiveDiameter A := by
  rw [hilbertProjectiveDistNNRealVec_def, coe_mulVec_eq, coe_mulVec_eq,
    nnrealProjectiveDiameter_def]
  exact Matrix.hilbertProjectiveDist_mulVec_le_projectiveDiameter
    (fun i j ↦ NNReal.coe_pos.mpr (hA i j)) (fun _ ↦ NNReal.coe_nonneg _)
    (fun _ ↦ NNReal.coe_nonneg _)

/-- Iterated Birkhoff contraction for matrix powers `(A ^ k) *ᵥ x` and `(A ^ k) *ᵥ y`. -/
theorem hilbertProjectiveDistNNRealVec_pow_mulVec_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ≥0} (hA : ∀ i j, 0 < A i j)
    {x y : Fin n → ℝ≥0} (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (k : ℕ) :
    hilbertProjectiveDistNNRealVec ((A ^ k) *ᵥ x) ((A ^ k) *ᵥ y) ≤
      Real.tanh (nnrealProjectiveDiameter A / 4) ^ k * hilbertProjectiveDistNNRealVec x y := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
      exact (birkhoff_positiveMatrix_projectiveContraction hA
        (pow_mulVec_pos_of_pos hA hx k) (pow_mulVec_pos_of_pos hA hy k)).1.trans
        (mul_le_mul_of_nonneg_left ih (tanh_nnrealProjectiveDiameter_div_four_nonneg A))

/-- Quantitative `ℓ¹` bound by Hilbert's projective distance on the positive simplex:
`∑ i, |u i - v i| ≤ Real.exp (hilbertProjectiveDistNNRealVec u v) - 1`. -/
theorem sum_abs_sub_le_exp_hilbertProjectiveDist_sub_one {n : ℕ} [NeZero n]
    {u v : Fin n → ℝ≥0} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hsu : ∑ i, u i = 1) (hsv : ∑ i, v i = 1) :
    ∑ i, |(u i : ℝ) - (v i : ℝ)| ≤ Real.exp (hilbertProjectiveDistNNRealVec u v) - 1 := by
  set d := hilbertProjectiveDistNNRealVec u v
  have hexp_sub_nonneg : 0 ≤ Real.exp d - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (hilbertProjectiveDistNNRealVec_nonneg u v))
  have hexists_le : ∀ {p q : Fin n → ℝ≥0}, ∑ i, p i = 1 → ∑ i, q i = 1 →
      ∃ j : Fin n, p j ≤ q j := fun hp hq ↦ by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j
    rw [hp, hq] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨j₀, hj₀⟩ := hexists_le hsu hsv
  obtain ⟨j₁, hj₁⟩ := hexists_le hsv hsu
  have hcross_le : ∀ (a b : Fin n → ℝ≥0), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      hilbertProjectiveDistNNRealVec a b = d →
      ∀ i j, (a i : ℝ) * (b j : ℝ) ≤ Real.exp d * ((b i : ℝ) * (a j : ℝ)) := by
    intro a b ha hb hab i j
    have hai : 0 < (a i : ℝ) := NNReal.coe_pos.mpr (ha i)
    have hbi : 0 < (b i : ℝ) := NNReal.coe_pos.mpr (hb i)
    have haj : 0 < (a j : ℝ) := NNReal.coe_pos.mpr (ha j)
    have hbj : 0 < (b j : ℝ) := NNReal.coe_pos.mpr (hb j)
    exact (div_le_iff₀ (mul_pos hbi haj)).mp ((Real.log_le_iff_le_exp (by positivity)).mp
      (hab ▸ log_le_hilbertProjectiveDistNNRealVec a b i j))
  have hbound₁ : ∀ i, (u i : ℝ) ≤ Real.exp d * (v i : ℝ) := fun i ↦ by
    have hc := hcross_le u v hu hv rfl i j₀
    have hc' : (u i : ℝ) * (v j₀ : ℝ) ≤ Real.exp d * (v i : ℝ) * (v j₀ : ℝ) :=
      hc.trans (by rw [mul_assoc (Real.exp d)]; gcongr)
    exact le_of_mul_le_mul_right hc' (NNReal.coe_pos.mpr (hv j₀))
  have hbound₂ : ∀ i, (v i : ℝ) ≤ Real.exp d * (u i : ℝ) := fun i ↦ by
    have hc := hcross_le v u hv hu (hilbertProjectiveDistNNRealVec_comm v u) i j₁
    have hc' : (v i : ℝ) * (u j₁ : ℝ) ≤ Real.exp d * (u i : ℝ) * (u j₁ : ℝ) :=
      hc.trans (by rw [mul_assoc (Real.exp d)]; gcongr)
    exact le_of_mul_le_mul_right hc' (NNReal.coe_pos.mpr (hu j₁))
  have hterm : ∀ i, |(u i : ℝ) - (v i : ℝ)| ≤ (Real.exp d - 1) * (v i : ℝ) := fun i ↦ by
    rcases le_total (u i : ℝ) (v i : ℝ) with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact (by linarith [hbound₂ i] : (v i : ℝ) - (u i : ℝ) ≤ (Real.exp d - 1) * (u i : ℝ)).trans
        (mul_le_mul_of_nonneg_left huv hexp_sub_nonneg)
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      linarith [hbound₁ i]
  calc ∑ i, |(u i : ℝ) - (v i : ℝ)|
      ≤ ∑ i, (Real.exp d - 1) * (v i : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Real.exp d - 1) * ∑ i, (v i : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = Real.exp d - 1 := by rw [← NNReal.coe_sum, hsv, NNReal.coe_one, mul_one]

/-- Uniqueness up to positive scaling for strictly positive eigenvectors of a strictly positive
matrix. -/
theorem perron_eigenvector_unique_up_to_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ≥0}
    (hA : ∀ i j, 0 < A i j) {v w : Fin n → ℝ≥0} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    {lam mu : ℝ≥0} (hlam : 0 < lam) (hmu : 0 < mu)
    (hAv : A *ᵥ v = lam • v) (hAw : A *ᵥ w = mu • w) :
    ∃ c : ℝ≥0, 0 < c ∧ w = c • v := by
  have hcon := birkhoff_positiveMatrix_projectiveContraction hA hw hv
  have hle : hilbertProjectiveDistNNRealVec w v ≤
      Real.tanh (nnrealProjectiveDiameter A / 4) * hilbertProjectiveDistNNRealVec w v := by
    have h1 := hcon.1
    rwa [hAw, hAv, hilbertProjectiveDistNNRealVec_smul_left hmu,
      hilbertProjectiveDistNNRealVec_smul_right hlam] at h1
  have hzero : hilbertProjectiveDistNNRealVec w v = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hcon.2))
      (hilbertProjectiveDistNNRealVec_nonneg w v)
  exact (hilbertProjectiveDistNNRealVec_eq_zero_iff hw hv).mp hzero

private def nnrealNormalize {n : ℕ} (x : Fin n → ℝ≥0) : Fin n → ℝ≥0 :=
  (∑ i, x i)⁻¹ • x

private theorem nnrealNormalize_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ≥0}
    (hx : ∀ i, 0 < x i) : ∀ i, 0 < nnrealNormalize x i := fun i ↦
  mul_pos (inv_pos.mpr (Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty)) (hx i)

private theorem sum_nnrealNormalize {n : ℕ} [NeZero n] {x : Fin n → ℝ≥0}
    (hx : ∀ i, 0 < x i) : ∑ i, nnrealNormalize x i = 1 := by
  simp only [nnrealNormalize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty).ne'

private theorem nnrealNormalize_mulVec_nnrealNormalize {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ≥0) {x : Fin n → ℝ≥0} (hx : ∀ i, 0 < x i) :
    nnrealNormalize (A *ᵥ nnrealNormalize x) = nnrealNormalize (A *ᵥ x) := by
  have hs_pos : 0 < ∑ j, x j := Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty
  ext i
  simp only [nnrealNormalize, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, ← Finset.mul_sum]
  rw [mul_inv, inv_inv, ← mul_assoc, mul_comm (∑ j, x j) (∑ j, (A *ᵥ x) j)⁻¹,
    mul_assoc (∑ j, (A *ᵥ x) j)⁻¹, mul_inv_cancel₀ hs_pos.ne', mul_one]

private theorem exp_sub_one_le_mul_exp {t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    Real.exp t - 1 ≤ Real.exp R * t := by
  have hadd : 1 - t ≤ Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hmul : (1 - t) * Real.exp t ≤ 1 :=
    (mul_le_mul_of_nonneg_right hadd hexp_pos.le).trans_eq
      (by rw [Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne'])
  have h1 : Real.exp t - 1 ≤ t * Real.exp t := by linarith
  exact h1.trans (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htR) ht)

/-- Existence and uniqueness of the positive normalized Perron eigenvector of any strictly
positive square matrix `A : Matrix (Fin n) (Fin n) ℝ≥0` (`0 < n`). -/
theorem perron_normalized_eigenvector_exists_unique {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ≥0} (hA : ∀ i j, 0 < A i j) :
    ∃! v : Fin n → ℝ≥0,
      (∀ i, 0 < v i) ∧ ∑ i, v i = 1 ∧ ∃ lam : ℝ≥0, 0 < lam ∧ A *ᵥ v = lam • v := by
  let x₀ : Fin n → ℝ≥0 := fun _ ↦ 1
  have hx₀ : ∀ i, 0 < x₀ i := fun _ ↦ one_pos
  let u : ℕ → Fin n → ℝ≥0 := fun k ↦ nnrealNormalize ((A ^ k) *ᵥ x₀)
  have hu_pos : ∀ k i, 0 < u k i := fun k ↦ nnrealNormalize_pos (pow_mulVec_pos_of_pos hA hx₀ k)
  have hu_sum : ∀ k, ∑ i, u k i = 1 := fun k ↦ sum_nnrealNormalize (pow_mulVec_pos_of_pos hA hx₀ k)
  have hu_step : ∀ k, u (k + 1) = nnrealNormalize (A *ᵥ u k) := fun k ↦ by
    dsimp [u]
    rw [pow_succ', ← Matrix.mulVec_mulVec,
      nnrealNormalize_mulVec_nnrealNormalize A (pow_mulVec_pos_of_pos hA hx₀ k)]
  set κ := Real.tanh (nnrealProjectiveDiameter A / 4)
  have hκ_nonneg : 0 ≤ κ := tanh_nnrealProjectiveDiameter_div_four_nonneg A
  have hκ_lt : κ < 1 := tanh_nnrealProjectiveDiameter_div_four_lt_one A
  set Δ := nnrealProjectiveDiameter A
  have hΔ_nonneg : 0 ≤ Δ := nnrealProjectiveDiameter_nonneg A
  have hdist_uk_um : ∀ {k m : ℕ}, 1 ≤ k → k ≤ m →
      hilbertProjectiveDistNNRealVec (u k) (u m) ≤ κ ^ (k - 1) * Δ := fun {k m} hk hkm ↦ by
    have hs_k := Finset.sum_pos (fun j _ ↦ pow_mulVec_pos_of_pos hA hx₀ k j) Finset.univ_nonempty
    have hs_m := Finset.sum_pos (fun j _ ↦ pow_mulVec_pos_of_pos hA hx₀ m j) Finset.univ_nonempty
    have hd_eq : hilbertProjectiveDistNNRealVec (u k) (u m) =
        hilbertProjectiveDistNNRealVec ((A ^ k) *ᵥ x₀) ((A ^ m) *ᵥ x₀) := by
      dsimp [u, nnrealNormalize]
      rw [hilbertProjectiveDistNNRealVec_smul_left (inv_pos.mpr hs_k),
        hilbertProjectiveDistNNRealVec_smul_right (inv_pos.mpr hs_m)]
    have hAk : (A ^ k) *ᵥ x₀ = (A ^ (k - 1)) *ᵥ (A *ᵥ x₀) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_add, pow_one, ← Matrix.mulVec_mulVec]
    have hAm : (A ^ m) *ᵥ x₀ = (A ^ (k - 1)) *ᵥ (A *ᵥ ((A ^ (m - k)) *ᵥ x₀)) := by
      conv_lhs => rw [show m = (k - 1) + (1 + (m - k)) by omega, pow_add, pow_add, pow_one,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hd_eq, hAk, hAm]
    exact (hilbertProjectiveDistNNRealVec_pow_mulVec_le hA (mulVec_pos_of_pos hA hx₀)
      (mulVec_pos_of_pos hA (pow_mulVec_pos_of_pos hA hx₀ (m - k))) (k - 1)).trans
      (mul_le_mul_of_nonneg_left
        (hilbertProjectiveDistNNRealVec_mulVec_le_diameter hA x₀ _) (pow_nonneg hκ_nonneg _))
  set amin := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ A p.1 p.2)
  set amax := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ A p.1 p.2)
  have hamin_pos : 0 < amin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hA p.1 p.2
  have hamax_pos : 0 < amax := hamin_pos.trans_le
    ((Finset.inf'_le (fun p : Fin n × Fin n ↦ A p.1 p.2)
        (Finset.mem_univ ((0 : Fin n), (0 : Fin n)))).trans
      (Finset.le_sup' (fun p : Fin n × Fin n ↦ A p.1 p.2)
        (Finset.mem_univ ((0 : Fin n), (0 : Fin n)))))
  set δ : ℝ≥0 := amin / ((n : ℝ≥0) * amax)
  have hδ_pos : 0 < δ := div_pos hamin_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hamax_pos)
  have hu_lower : ∀ k i, δ ≤ u (k + 1) i := fun k i ↦ by
    rw [hu_step k]
    have hnum : amin ≤ (A *ᵥ u k) i := calc
      amin = ∑ j, amin * u k j := by rw [← Finset.mul_sum, hu_sum k, mul_one]
      _ ≤ ∑ j, A i j * u k j := Finset.sum_le_sum fun j _ ↦ by
          gcongr; exact Finset.inf'_le (fun p : Fin n × Fin n ↦ A p.1 p.2) (Finset.mem_univ (i, j))
    have hden : ∑ r : Fin n, (A *ᵥ u k) r ≤ (n : ℝ≥0) * amax := calc
      ∑ r : Fin n, (A *ᵥ u k) r ≤ ∑ _r : Fin n, amax := Finset.sum_le_sum fun r _ ↦ calc
          ∑ j, A r j * u k j ≤ ∑ j, amax * u k j := Finset.sum_le_sum fun j _ ↦ by
            gcongr; exact Finset.le_sup' (fun p : Fin n × Fin n ↦ A p.1 p.2) (Finset.mem_univ (r,
              j))
          _ = amax := by rw [← Finset.mul_sum, hu_sum k, mul_one]
      _ = (n : ℝ≥0) * amax := by simp [Finset.card_univ]
    simp only [nnrealNormalize, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div₀ (hamin_pos.le.trans hnum) hnum
      (Finset.sum_pos (fun r _ ↦ mulVec_pos_of_pos hA (hu_pos k) r) Finset.univ_nonempty) hden
  let b : ℕ → ℝ := fun N ↦ if N = 0 then 2 else Real.exp (κ ^ (N - 1) * Δ) - 1
  have hb_tendsto : Filter.Tendsto b Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun N : ℕ ↦ κ ^ (N - 1) * Δ) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt).comp
        (Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun m hm ↦ by omega⟩)).mul_const Δ
    have hexp_lim : Filter.Tendsto (fun N ↦ Real.exp (κ ^ (N - 1) * Δ) - 1) Filter.atTop (𝓝 0) :=
      by simpa [Function.comp_def] using
        (Real.continuous_exp.continuousAt.tendsto.comp hmul).sub_const 1
    exact hexp_lim.congr'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; simp [b, Nat.ne_of_gt hN])
  have hcauchy : ∀ i : Fin n, CauchySeq (fun k ↦ (u k i : ℝ)) := fun i ↦ by
    refine cauchySeq_of_le_tendsto_0 b (fun k m N hNk hNm ↦ ?_) hb_tendsto
    rcases eq_or_ne N 0 with rfl | hN
    · have hle1 : ∀ t, (u t i : ℝ) ≤ 1 := fun t ↦ by
        rw [← NNReal.coe_one, ← hu_sum t, NNReal.coe_sum]
        exact Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)
      simp only [b, ↓reduceIte, Real.dist_eq, abs_le]
      constructor <;> linarith [hle1 k, hle1 m, NNReal.coe_nonneg (u k i),
        NNReal.coe_nonneg (u m i)]
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      simp only [b, hN, ↓reduceIte]
      have haux : ∀ {a c : ℕ}, N ≤ a → a ≤ c →
          dist (u a i : ℝ) (u c i : ℝ) ≤ Real.exp (κ ^ (N - 1) * Δ) - 1 := fun {a c} ha hac ↦ by
        have h1 : dist (u a i : ℝ) (u c i : ℝ) ≤ ∑ j, |(u a j : ℝ) - (u c j : ℝ)| := by
          rw [Real.dist_eq]
          exact Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ |(u a j : ℝ) - (u c j : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 := sum_abs_sub_le_exp_hilbertProjectiveDist_sub_one (hu_pos a) (hu_pos c)
          (hu_sum a) (hu_sum c)
        have h4 := (hdist_uk_um (hN1.trans ha) hac).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hκ_nonneg hκ_lt.le (Nat.sub_le_sub_right ha 1)) hΔ_nonneg)
        exact h1.trans (h2.trans (sub_le_sub_right (Real.exp_le_exp.mpr h4) 1))
      rcases le_total k m with hkm | hmk
      · exact haux hNk hkm
      · rw [dist_comm]; exact haux hNm hmk
  choose v_real hv_lim using fun i : Fin n ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  have hv_ge : ∀ i, (δ : ℝ) ≤ v_real i := fun i ↦
    ge_of_tendsto ((hv_lim i).comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun k ↦ NNReal.coe_le_coe.mpr (hu_lower k i))
  let v : Fin n → ℝ≥0 := fun i ↦ (v_real i).toNNReal
  have hv_pos : ∀ i, 0 < v i := fun i ↦
    Real.toNNReal_pos.mpr (lt_of_lt_of_le (NNReal.coe_pos.mpr hδ_pos) (hv_ge i))
  have hv_coe : ∀ i, (v i : ℝ) = v_real i := fun i ↦
    Real.coe_toNNReal (v_real i) ((NNReal.coe_nonneg δ).trans (hv_ge i))
  have hv_sum : ∑ i, v i = 1 := NNReal.coe_injective <| by
    have hsum_lim := tendsto_finsetSum Finset.univ fun i _ ↦ hv_lim i
    rw [show (fun k ↦ ∑ i, (u k i : ℝ)) = fun _ ↦ (1 : ℝ) from
      funext fun k ↦ by rw [← NNReal.coe_sum, hu_sum k, NNReal.coe_one]] at hsum_lim
    rw [NNReal.coe_sum, NNReal.coe_one]; simp_rw [hv_coe]
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  let lam : ℝ≥0 := ∑ i, (A *ᵥ v) i
  have hlam_pos : 0 < lam :=
    Finset.sum_pos (fun i _ ↦ mulVec_pos_of_pos hA hv_pos i) Finset.univ_nonempty
  have hAv_coe : ∀ i, Filter.Tendsto (fun k ↦ ((A *ᵥ u k) i : ℝ)) Filter.atTop
      (𝓝 ((A *ᵥ v) i : ℝ)) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, NNReal.coe_sum, NNReal.coe_mul]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ by
      simpa [hv_coe j] using tendsto_const_nhds.mul (hv_lim j)
  have hlam_lim : Filter.Tendsto (fun k ↦ (∑ i, (A *ᵥ u k) i : ℝ)) Filter.atTop (𝓝 (lam : ℝ)) :=
    by dsimp [lam]; rw [NNReal.coe_sum]; exact tendsto_finsetSum Finset.univ fun i _ ↦ hAv_coe i
  have hAv : A *ᵥ v = lam • v := by
    ext i
    have hshift : Filter.Tendsto (fun k ↦ (u (k + 1) i : ℝ)) Filter.atTop (𝓝 (v i : ℝ)) := by
      rw [hv_coe i]; exact (hv_lim i).comp (Filter.tendsto_add_atTop_nat 1)
    have hquot : Filter.Tendsto (fun k ↦ (u (k + 1) i : ℝ)) Filter.atTop
        (𝓝 ((lam : ℝ)⁻¹ * ((A *ᵥ v) i : ℝ))) := by
      rw [show (fun k ↦ (u (k + 1) i : ℝ)) =
          fun k ↦ (∑ r, (A *ᵥ u k) r : ℝ)⁻¹ * ((A *ᵥ u k) i : ℝ) from
        funext fun k ↦ by rw [hu_step k]; simp [nnrealNormalize, NNReal.coe_mul, NNReal.coe_inv]]
      exact (hlam_lim.inv₀ (NNReal.coe_pos.mpr hlam_pos).ne').mul (hAv_coe i)
    have hmul := congrArg ((lam : ℝ) * ·) (tendsto_nhds_unique hshift hquot)
    rw [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_pos.mpr hlam_pos).ne', one_mul] at hmul
    simpa [NNReal.coe_mul] using hmul.symm
  refine ⟨v, ⟨hv_pos, hv_sum, lam, hlam_pos, hAv⟩, ?_⟩
  rintro w ⟨hw_pos, hw_sum, mu, hmu_pos, hAw⟩
  obtain ⟨c, -, hwc⟩ :=
    perron_eigenvector_unique_up_to_smul hA hv_pos hw_pos hlam_pos hmu_pos hAv hAw
  have hc1 : c = 1 := by
    have hsum_w := congrArg (Finset.sum Finset.univ) hwc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw_sum, hv_sum, mul_one] at hsum_w
    exact hsum_w.symm
  rw [hwc, hc1, one_smul]

private theorem pow_mulVec_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ≥0)
    {v : Fin n → ℝ≥0} {lam : ℝ≥0} (hAv : A *ᵥ v = lam • v) :
    ∀ k : ℕ, (A ^ k) *ᵥ v = (lam ^ k) • v
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_eigenvector A hAv k, Matrix.mulVec_smul,
        hAv, smul_smul, pow_succ', mul_comm (lam ^ k)]

/-- Geometric convergence in Hilbert projective distance, `ℓ¹` norm, and every coordinate of
normalized iterates `(∑ i, ((A ^ k) *ᵥ x) i)⁻¹ • ((A ^ k) *ᵥ x)` toward the positive normalized
Perron eigenvector `v`. -/
theorem perron_normalized_iterate_tendsto {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ≥0} (hA : ∀ i j, 0 < A i j)
    {v : Fin n → ℝ≥0} (hv : ∀ i, 0 < v i) (hsv : ∑ i, v i = 1)
    {lam : ℝ≥0} (hlam : 0 < lam) (hAv : A *ᵥ v = lam • v)
    {x : Fin n → ℝ≥0} (hx : ∀ i, 0 < x i) :
    (∀ k : ℕ,
      hilbertProjectiveDistNNRealVec ((∑ i, ((A ^ k) *ᵥ x) i)⁻¹ • ((A ^ k) *ᵥ x)) v ≤
        Real.tanh (nnrealProjectiveDiameter A / 4) ^ k * hilbertProjectiveDistNNRealVec x v) ∧
    (∀ k : ℕ,
      ∑ i, |(((∑ j, ((A ^ k) *ᵥ x) j)⁻¹ • ((A ^ k) *ᵥ x)) i : ℝ) - (v i : ℝ)| ≤
        Real.exp (hilbertProjectiveDistNNRealVec x v) *
          hilbertProjectiveDistNNRealVec x v * Real.tanh (nnrealProjectiveDiameter A / 4) ^ k) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ ∑ i, |(((∑ j, ((A ^ k) *ᵥ x) j)⁻¹ • ((A ^ k) *ᵥ x)) i : ℝ) - (v i : ℝ)|)
      Filter.atTop (𝓝 0) ∧
    (∀ i : Fin n, Filter.Tendsto
      (fun k : ℕ ↦ ((∑ j, ((A ^ k) *ᵥ x) j)⁻¹ • ((A ^ k) *ᵥ x)) i) Filter.atTop (𝓝 (v i))) := by
  let u : ℕ → Fin n → ℝ≥0 := fun k ↦ (∑ i, ((A ^ k) *ᵥ x) i)⁻¹ • ((A ^ k) *ᵥ x)
  have hu_pos : ∀ k i, 0 < u k i := fun k ↦ nnrealNormalize_pos (pow_mulVec_pos_of_pos hA hx k)
  have hu_sum : ∀ k, ∑ i, u k i = 1 := fun k ↦ sum_nnrealNormalize (pow_mulVec_pos_of_pos hA hx k)
  set κ := Real.tanh (nnrealProjectiveDiameter A / 4)
  have hκ_nonneg : 0 ≤ κ := tanh_nnrealProjectiveDiameter_div_four_nonneg A
  have hκ_lt : κ < 1 := tanh_nnrealProjectiveDiameter_div_four_lt_one A
  have hd_bound : ∀ k : ℕ,
      hilbertProjectiveDistNNRealVec (u k) v ≤ κ ^ k * hilbertProjectiveDistNNRealVec x v :=
        fun k ↦ by
    have hs_pos := Finset.sum_pos (fun i _ ↦ pow_mulVec_pos_of_pos hA hx k i) Finset.univ_nonempty
    calc hilbertProjectiveDistNNRealVec (u k) v
        = hilbertProjectiveDistNNRealVec ((A ^ k) *ᵥ x) v :=
          hilbertProjectiveDistNNRealVec_smul_left (inv_pos.mpr hs_pos) _ _
      _ = hilbertProjectiveDistNNRealVec ((A ^ k) *ᵥ x) ((A ^ k) *ᵥ v) := by
          rw [pow_mulVec_eigenvector A hAv k, hilbertProjectiveDistNNRealVec_smul_right
            (pow_pos hlam k)]
      _ ≤ κ ^ k * hilbertProjectiveDistNNRealVec x v :=
          hilbertProjectiveDistNNRealVec_pow_mulVec_le hA hx hv k
  have hl1_bound : ∀ k : ℕ,
      ∑ i, |(u k i : ℝ) - (v i : ℝ)| ≤
        Real.exp (hilbertProjectiveDistNNRealVec x v) *
          hilbertProjectiveDistNNRealVec x v * κ ^ k := fun k ↦ by
    have hle_R := (hd_bound k).trans (mul_le_of_le_one_left
      (hilbertProjectiveDistNNRealVec_nonneg x v) (pow_le_one₀ hκ_nonneg hκ_lt.le))
    calc ∑ i, |(u k i : ℝ) - (v i : ℝ)|
        ≤ Real.exp (hilbertProjectiveDistNNRealVec (u k) v) - 1 :=
          sum_abs_sub_le_exp_hilbertProjectiveDist_sub_one (hu_pos k) hv (hu_sum k) hsv
      _ ≤ Real.exp (hilbertProjectiveDistNNRealVec x v) *
            hilbertProjectiveDistNNRealVec (u k) v :=
          exp_sub_one_le_mul_exp (hilbertProjectiveDistNNRealVec_nonneg (u k) v) hle_R
      _ ≤ Real.exp (hilbertProjectiveDistNNRealVec x v) *
            (κ ^ k * hilbertProjectiveDistNNRealVec x v) :=
          mul_le_mul_of_nonneg_left (hd_bound k) (Real.exp_pos _).le
      _ = Real.exp (hilbertProjectiveDistNNRealVec x v) *
            hilbertProjectiveDistNNRealVec x v * κ ^ k := by ring
  have hl1_tendsto : Filter.Tendsto (fun k : ℕ ↦ ∑ i, |(u k i : ℝ) - (v i : ℝ)|)
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1_bound
      (by simpa using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt))
  have hcoord : ∀ i : Fin n, Filter.Tendsto (fun k ↦ u k i) Filter.atTop (𝓝 (v i)) := fun i ↦ by
    rw [← NNReal.tendsto_coe]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simpa [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun k ↦ Finset.single_le_sum (s := Finset.univ)
        (f := fun j ↦ |(u k j : ℝ) - (v j : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      hl1_tendsto
  exact ⟨hd_bound, hl1_bound, hl1_tendsto, hcoord⟩

/-! ### Carleman's Inequality and Redheffer–Hardy–Copson Bounds -/

private def polyaWeight (j : ℕ) : ℝ :=
  ((j : ℝ) + 2) ^ (j + 1) / ((j : ℝ) + 1) ^ j

private theorem polyaWeight_pos (j : ℕ) : 0 < polyaWeight j := by
  dsimp [polyaWeight]; positivity

private theorem prod_polyaWeight (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), polyaWeight j = ((k : ℝ) + 2) ^ (k + 1) := by
  induction k with
  | zero => simp [polyaWeight]
  | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      dsimp [polyaWeight]
      have hne : ((k : ℝ) + 2) ^ (k + 1) ≠ 0 := by positivity
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      field_simp

private theorem sum_range_ite_telescope (j N : ℕ) (hjN : j ≤ N) :
    ∑ k ∈ Finset.range N,
      (if j ≤ k then (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) else 0) =
      1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [Nat.eq_zero_of_le_zero hjN]
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rcases eq_or_lt_of_le hjN with heq | hjlt
      · subst heq
        have h0 : ∑ k ∈ Finset.range N,
            (if N + 1 ≤ k then (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hk; omega)
        have h1 : (if N + 1 ≤ N then (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2)) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        rw [h0, h1, add_zero, sub_self]
      · have hjN' : j ≤ N := Nat.le_of_lt_succ hjlt
        rw [ih hjN', ite_eq_left_iff.mpr fun h ↦ (h hjN').elim]; push_cast; ring

private theorem polyaWeight_mul_telescope_lt_exp (j N : ℕ) (_hjN : j < N) :
    polyaWeight j * (1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + 1)) < Real.exp 1 := by
  have hsub_lt : 1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + 1) < 1 / ((j : ℝ) + 1) := by
    have : 0 < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hlt := mul_lt_mul_of_pos_left hsub_lt (polyaWeight_pos j)
  have heq : polyaWeight j * (1 / ((j : ℝ) + 1)) = (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) := by
    dsimp [polyaWeight]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_one_div, div_div, ← pow_succ, Nat.cast_add, Nat.cast_one,
      (show 1 + 1 / ((j : ℝ) + 1) = ((j : ℝ) + 2) / ((j : ℝ) + 1) from by field_simp; ring),
      div_pow]
  exact hlt.trans_le (heq ▸ Real.one_add_div_pow_le_exp (by linarith))

private theorem carleman_polya_weightedSum_le (N : ℕ) (a : ℕ → ℝ≥0) :
    ∑ k ∈ Finset.range N, (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / ((k : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range N,
        (polyaWeight j * (1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + 1))) * (a j : ℝ) := by
  have hterm : ∀ k ∈ Finset.range N,
      (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / ((k : ℝ) + 1)) ≤
        ∑ j ∈ Finset.range N,
          (if j ≤ k then (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (polyaWeight j * (a j : ℝ))
            else 0) := fun k hk ↦ by
    have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    have hamgm : ∏ j ∈ Finset.range (k + 1),
          (polyaWeight j * (a j : ℝ)) ^ (1 / ((k : ℝ) + 1)) ≤
        ∑ j ∈ Finset.range (k + 1), (1 / ((k : ℝ) + 1)) * (polyaWeight j * (a j : ℝ)) := by
      refine Real.geom_mean_le_arith_mean_weighted (Finset.range (k + 1))
        (fun _ ↦ 1 / ((k : ℝ) + 1)) (fun j ↦ polyaWeight j * (a j : ℝ))
        (fun _ _ ↦ by positivity) ?_ (fun j _ ↦ mul_nonneg (polyaWeight_pos j).le
          (NNReal.coe_nonneg _))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_one_div_cancel (by positivity : (k : ℝ) + 1 ≠ 0)
    have hprod_eq : ∏ j ∈ Finset.range (k + 1), (polyaWeight j * (a j : ℝ)) ^ (1 / ((k : ℝ) + 1)) =
        ((k : ℝ) + 2) * (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by
      rw [Real.finsetProd_rpow _ _
          (fun j _ ↦ mul_nonneg (polyaWeight_pos j).le (NNReal.coe_nonneg _)),
        Finset.prod_mul_distrib, prod_polyaWeight k,
        Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _),
        ← Real.rpow_natCast ((k : ℝ) + 2) (k + 1), ← Real.rpow_mul hk2_pos.le,
        show ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 by push_cast; field_simp, Real.rpow_one]
    have hdiv := (le_div_iff₀' hk2_pos).mpr (hprod_eq ▸ hamgm)
    rw [div_eq_mul_inv _ ((k : ℝ) + 2), Finset.sum_mul] at hdiv
    have hle_sum : (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / ((k : ℝ) + 1)) ≤
        ∑ j ∈ Finset.range (k + 1),
          (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (polyaWeight j * (a j : ℝ)) :=
      hdiv.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        have : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp)
    refine hle_sum.trans_eq ?_
    have hkN := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  calc ∑ k ∈ Finset.range N, (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / ((k : ℝ) + 1))
      ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (if j ≤ k then (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (polyaWeight j * (a j : ℝ))
            else 0) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (if j ≤ k then (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) else 0) *
            (polyaWeight j * (a j : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · have : (k : ℝ) + 1 ≠ 0 := by positivity
            have : (k : ℝ) + 2 ≠ 0 := by positivity
            field_simp; ring
          · ring
    _ = ∑ j ∈ Finset.range N,
          (polyaWeight j * (1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + 1))) * (a j : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_mul, sum_range_ite_telescope j N (Finset.mem_range.mp hj).le]; ring

/-- Non-strict **Carleman inequality** via Pólya's telescoping weights. -/
theorem nnreal_carleman_geometricMeanSum_le_exp (N : ℕ) (a : ℕ → ℝ≥0) :
    ∑ k ∈ Finset.range N,
        (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / (k + 1 : ℝ)) ≤
      Real.exp 1 * ∑ k ∈ Finset.range N, (a k : ℝ) := by
  refine (carleman_polya_weightedSum_le N a).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
    (polyaWeight_mul_telescope_lt_exp j N (Finset.mem_range.mp hj)).le (NNReal.coe_nonneg (a j))

/-- **Carleman's inequality** (strict form): whenever at least one term `a k` (`k < N`) is
strictly positive, the sum of geometric means is strictly less than `Real.exp 1 * ∑ a`. -/
theorem nnreal_carleman_geometricMeanSum_lt_exp {N : ℕ} {a : ℕ → ℝ≥0}
    (ha : ∃ k ∈ Finset.range N, 0 < a k) :
    ∑ k ∈ Finset.range N,
        (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / (k + 1 : ℝ)) <
      Real.exp 1 * ∑ k ∈ Finset.range N, (a k : ℝ) := by
  refine (carleman_polya_weightedSum_le N a).trans_lt ?_
  rw [Finset.mul_sum]
  obtain ⟨k₀, hk₀, hak₀⟩ := ha
  exact Finset.sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_right
    (polyaWeight_mul_telescope_lt_exp j N (Finset.mem_range.mp hj)).le (NNReal.coe_nonneg (a j)))
    ⟨k₀, hk₀, mul_lt_mul_of_pos_right
      (polyaWeight_mul_telescope_lt_exp k₀ N (Finset.mem_range.mp hk₀)) (NNReal.coe_pos.mpr hak₀)⟩

private def carlemanRatio (m : ℕ) : ℝ :=
  (m : ℝ) ^ m / (m ! : ℝ)

private theorem carlemanRatio_pos (m : ℕ) : 0 < carlemanRatio m := by
  cases m <;> dsimp [carlemanRatio] <;> positivity

private theorem carlemanRatio_succ {m : ℕ} (hm : 0 < m) :
    carlemanRatio (m + 1) = (1 + 1 / (m : ℝ)) ^ m * carlemanRatio m := by
  dsimp [carlemanRatio]
  rw [Nat.factorial_succ]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (1 + 1 / (m : ℝ)) ^ m = ((m : ℝ) + 1) ^ m / (m : ℝ) ^ m := by
    rw [show 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by field_simp, div_pow]
  push_cast; rw [h1, pow_succ]; field_simp

private theorem prod_natCast_succ (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), ((1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ) = ((k + 1)! : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
      push_cast; rw [mul_inv]; ring

/-- Sharpness of Carleman's constant `Real.exp 1`: for every `C < Real.exp 1`, there exist `N` and
`a : ℕ → ℝ≥0` witnessing `C * ∑ a < ∑ geomMean`. -/
theorem nnreal_carleman_constant_sharp :
    ∀ C : ℝ, C < Real.exp 1 →
      ∃ (N : ℕ) (a : ℕ → ℝ≥0),
        C * ∑ k ∈ Finset.range N, (a k : ℝ) <
          ∑ k ∈ Finset.range N,
            (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / (k + 1 : ℝ)) := by
  intro C hC
  set C₀ := max C 0
  set C₁ := (C₀ + Real.exp 1) / 2
  set C₂ := (C₀ + C₁) / 2
  have hC₀_lt : C₀ < Real.exp 1 := max_lt hC (Real.exp_pos 1)
  have hC₀_lt_C₂ : C₀ < C₂ := by dsimp [C₂, C₁]; linarith
  have hC₂_lt_C₁ : C₂ < C₁ := by dsimp [C₂, C₁]; linarith
  have hC₁_lt_exp : C₁ < Real.exp 1 := by dsimp [C₁]; linarith
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith [le_max_right C 0]
  have hC₂_pos : 0 < C₂ := by dsimp [C₂, C₁]; linarith [le_max_right C 0]
  have hlim_euler : Filter.Tendsto (fun m : ℕ ↦ (1 + 1 / (m : ℝ)) ^ m)
      Filter.atTop (𝓝 (Real.exp 1)) := by simpa using Real.tendsto_one_add_div_pow_exp 1
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hlim_euler.eventually (Ici_mem_nhds hC₁_lt_exp))
  set J₁ := max J 1
  have hratio_lb : ∀ m : ℕ, J₁ ≤ m →
      (carlemanRatio J₁ / C₁ ^ J₁) * C₁ ^ m ≤ carlemanRatio m := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp only [Nat.add_zero]; rw [div_mul_cancel₀ _ (pow_pos hC₁_pos J₁).ne']
    | succ d ih =>
        have hstep := hJ _ ((le_max_left J 1).trans (Nat.le_add_right J₁ d))
        rw [← Nat.add_assoc, carlemanRatio_succ (lt_of_lt_of_le (le_max_right J 1)
          (Nat.le_add_right J₁ d)), pow_succ']
        have hnonneg : 0 ≤ carlemanRatio J₁ / C₁ ^ J₁ * C₁ ^ (J₁ + d) :=
          mul_nonneg (div_nonneg (carlemanRatio_pos _).le (by positivity)) (by positivity)
        calc carlemanRatio J₁ / C₁ ^ J₁ * (C₁ * C₁ ^ (J₁ + d))
            = C₁ * (carlemanRatio J₁ / C₁ ^ J₁ * C₁ ^ (J₁ + d)) := by ring
          _ ≤ (1 + 1 / ((J₁ + d : ℕ) : ℝ)) ^ (J₁ + d) * carlemanRatio (J₁ + d) :=
              mul_le_mul hstep (ih (Nat.le_add_right J₁ d)) hnonneg (by positivity)
  set α : ℝ := carlemanRatio J₁ / C₁ ^ J₁
  have hα_pos : 0 < α := div_pos (carlemanRatio_pos J₁) (pow_pos hC₁_pos J₁)
  have hroot_lim : Filter.Tendsto (fun k : ℕ ↦ α ^ (1 / ((k : ℝ) + 1))) Filter.atTop (𝓝 1) := by
    have hmul : Filter.Tendsto (fun k : ℕ ↦ Real.log α * (1 / ((k : ℝ) + 1)))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.log α)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hexp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (Real.log α * (1 / ((k : ℝ) + 1))))
        Filter.atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hmul
    exact hexp.congr fun k ↦ (Real.rpow_def_of_pos hα_pos _).symm
  have hscaled_lim : Filter.Tendsto (fun k : ℕ ↦ C₁ * α ^ (1 / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 C₁) := by simpa using tendsto_const_nhds.mul hroot_lim
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hscaled_lim.eventually (Ici_mem_nhds hC₂_lt_C₁))
  set K := max K₁ J₁
  have hterm_lb : ∀ k : ℕ, K ≤ k →
      C₂ / ((k : ℝ) + 1) ≤ (((k + 1)! : ℝ)⁻¹) ^ (1 / ((k : ℝ) + 1)) := fun k hk ↦ by
    have hk1_pos : 0 < ((k : ℝ) + 1) := by positivity
    have hdiv : C₂ / C₁ ≤ α ^ (1 / ((k : ℝ) + 1)) :=
      (div_le_iff₀' hC₁_pos).mpr (hK₁ k ((le_max_left K₁ J₁).trans hk))
    have hpow := pow_le_pow_left₀ (div_nonneg hC₂_pos.le hC₁_pos.le) hdiv (k + 1)
    rw [← Real.rpow_natCast (α ^ (1 / ((k : ℝ) + 1))) (k + 1), ← Real.rpow_mul hα_pos.le,
      show (1 / ((k : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one,
      div_pow, div_le_iff₀ (pow_pos hC₁_pos (k + 1))] at hpow
    have hratio_ge : C₂ ^ (k + 1) ≤ carlemanRatio (k + 1) :=
      hpow.trans (hratio_lb (k + 1) ((le_max_right K₁ J₁).trans (hk.trans (Nat.le_succ k))))
    have hfac_inv : C₂ ^ (k + 1) / ((k : ℝ) + 1) ^ (k + 1) ≤ ((k + 1)! : ℝ)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hk1_pos (k + 1)), inv_mul_eq_div]
      simpa [carlemanRatio, Nat.cast_add, Nat.cast_one] using hratio_ge
    have hrpow := Real.rpow_le_rpow (by positivity) hfac_inv (by positivity : (0 : ℝ) ≤
      1 / ((k : ℝ) + 1))
    rwa [← div_pow, ← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul (by positivity),
      show ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) =
        1 by push_cast; field_simp, Real.rpow_one] at hrpow
  let a : ℕ → ℝ≥0 := fun j ↦ 1 / ((j : ℝ≥0) + 1)
  let H : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, (a k : ℝ)
  have hH_eq : ∀ N, H N = ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := fun N ↦
    Finset.sum_congr rfl fun k _ ↦ by simp [a]
  have hH_atTop : Filter.Tendsto H Filter.atTop Filter.atTop := by
    rw [show H = fun N ↦ ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) from funext hH_eq]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hdiff_pos : 0 < C₂ - C₀ := sub_pos.mpr hC₀_lt_C₂
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hH_atTop.eventually (Filter.eventually_gt_atTop ((C₂ * H K) / (C₂ - C₀))))
  set N := max N₁ K
  refine ⟨N, a, ?_⟩
  have hsplit : H N - H K = ∑ k ∈ Finset.Ico K N, (1 / ((k : ℝ) + 1)) := by
    rw [hH_eq N, hH_eq K, ← Finset.sum_range_add_sum_Ico (fun k ↦ 1 / ((k : ℝ) + 1))
      (le_max_right N₁ K)]; ring
  have hgeom_sum : C₂ * (H N - H K) ≤ ∑ k ∈ Finset.range N,
      (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / (k + 1 : ℝ)) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico K N)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      (fun _ _ _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _) _))
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [prod_natCast_succ k]
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hterm_lb k (Finset.mem_Ico.mp hk).1
  have hmul : C₂ * H K < (C₂ - C₀) * H N := by
    linarith [(div_lt_iff₀ hdiff_pos).mp (hN₁ N (le_max_left N₁ K))]
  calc C * ∑ k ∈ Finset.range N, (a k : ℝ) = C * H N := rfl
    _ ≤ C₀ * H N := mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Finset.sum_nonneg fun k _ ↦ NNReal.coe_nonneg (a k))
    _ < C₂ * (H N - H K) := by linarith
    _ ≤ ∑ k ∈ Finset.range N, (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / (k + 1 : ℝ)) :=
        hgeom_sum

private def wPartialSum (w : ℕ → ℝ≥0) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (w j : ℝ)

private def wWeightedAvg (w a : ℕ → ℝ≥0) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (m + 1), (w j : ℝ) * (a j : ℝ)) / wPartialSum w m

private def wGeomMean (w a : ℕ → ℝ≥0) (m : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (m + 1), (a j : ℝ) ^ (w j : ℝ)) ^ (1 / wPartialSum w m)

private theorem wPartialSum_pos {w : ℕ → ℝ≥0} (hw : ∀ k, 0 < w k) (m : ℕ) :
    0 < wPartialSum w m :=
  Finset.sum_pos (fun j _ ↦ NNReal.coe_pos.mpr (hw j)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩

private theorem wWeightedAvg_nonneg {w a : ℕ → ℝ≥0} (hw : ∀ k, 0 < w k) (m : ℕ) :
    0 ≤ wWeightedAvg w a m :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
    (wPartialSum_pos hw m).le

private theorem wGeomMean_nonneg (w a : ℕ → ℝ≥0) (m : ℕ) : 0 ≤ wGeomMean w a m :=
  Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) _

private theorem wPartialSum_step (w : ℕ → ℝ≥0) (k : ℕ) :
    (if k = 0 then 0 else wPartialSum w (k - 1)) + (w k : ℝ) = wPartialSum w k := by
  rcases k with _ | m
  · simp [wPartialSum]
  · simpa [wPartialSum] using (Finset.sum_range_succ (fun j ↦ (w j : ℝ)) (m + 1)).symm

private theorem sum_weighted_step_telescope {w : ℕ → ℝ≥0} {g d r : ℕ → ℝ}
    (hw : ∀ k, 0 < w k) (hg : ∀ m, 0 ≤ g m)
    (hstep : ∀ k, (wPartialSum w k * g k -
        (if k = 0 then 0 else wPartialSum w (k - 1)) * (if k = 0 then 0 else g (k - 1))) +
        d k ≤ r k)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, d k ≤ ∑ k ∈ Finset.range N, r k := by
  let F : ℕ → ℝ := fun m ↦ if m = 0 then 0 else wPartialSum w (m - 1) * g (m - 1)
  have hF_nonneg : 0 ≤ F N := by
    dsimp [F]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (wPartialSum_pos hw _).le (hg _)
  have hF_step : ∀ k, (F (k + 1) - F k) + d k ≤ r k := fun k ↦ by
    have h := hstep k
    rcases k with _ | m <;> simpa [F] using h
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hF_step k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub F N] at hsum
  have hF0 : F 0 = 0 := by simp [F]
  linarith

private theorem redheffer_hardy_recurrentStep_aux {p : ℝ} (hp : 1 < p) {w a : ℕ → ℝ≥0}
    (hw : ∀ k, 0 < w k) (k : ℕ) :
    ((if k = 0 then 0 else wPartialSum w (k - 1)) + p * (w k : ℝ)) * (wWeightedAvg w a k) ^ p -
        (if k = 0 then 0 else wPartialSum w (k - 1)) *
          (if k = 0 then 0 else wWeightedAvg w a (k - 1)) ^ p ≤
      p * (w k : ℝ) * (a k : ℝ) * (wWeightedAvg w a k) ^ (p - 1) := by
  set Wprev : ℝ := if k = 0 then 0 else wPartialSum w (k - 1)
  set Aprev : ℝ := if k = 0 then 0 else wWeightedAvg w a (k - 1)
  set Ak : ℝ := wWeightedAvg w a k
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hW_pos := wPartialSum_pos hw
  have hAk_nonneg : 0 ≤ Ak := wWeightedAvg_nonneg hw k
  have hWprev_nonneg : 0 ≤ Wprev := by
    dsimp [Wprev]; split_ifs <;> [exact le_rfl; exact (hW_pos _).le]
  have hAprev_nonneg : 0 ≤ Aprev := by
    dsimp [Aprev]; split_ifs <;> [exact le_rfl; exact wWeightedAvg_nonneg hw _]
  have hW_step : Wprev + (w k : ℝ) = wPartialSum w k := wPartialSum_step w k
  have hS_step : Wprev * Aprev + (w k : ℝ) * (a k : ℝ) = wPartialSum w k * Ak := by
    dsimp [Wprev, Aprev, Ak, wWeightedAvg]
    rcases k with _ | m
    · simp only [↓reduceIte, zero_mul, zero_add]
      rw [mul_div_cancel₀ _ (hW_pos 0).ne']; simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rw [mul_div_cancel₀ _ (hW_pos m).ne', mul_div_cancel₀ _ (hW_pos (m + 1)).ne']
      exact (Finset.sum_range_succ (fun j ↦ (w j : ℝ) * (a j : ℝ)) (m + 1)).symm
  have hyoung : Aprev * Ak ^ (p - 1) ≤ (1 / p) * Aprev ^ p + ((p - 1) / p) * Ak ^ p := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / p)
      (by positivity : 0 ≤ (p - 1) / p) (Real.rpow_nonneg hAprev_nonneg p)
      (Real.rpow_nonneg hAk_nonneg p) (by field_simp; ring)
    rwa [← Real.rpow_mul hAprev_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hAk_nonneg, show p * ((p - 1) / p) = p - 1 by field_simp] at hgm
  have hyoung_mul : p * Ak ^ (p - 1) * Aprev ≤ Aprev ^ p + (p - 1) * Ak ^ p := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hp_pos.le
    calc p * Ak ^ (p - 1) * Aprev = p * (Aprev * Ak ^ (p - 1)) := by ring
      _ ≤ p * ((1 / p) * Aprev ^ p + ((p - 1) / p) * Ak ^ p) := hmul
      _ = Aprev ^ p + (p - 1) * Ak ^ p := by field_simp
  have hAk_mul : Ak ^ (p - 1) * Ak = Ak ^ p := by
    conv_lhs => rhs; rw [← Real.rpow_one Ak]
    rw [← Real.rpow_add' hAk_nonneg (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
  have hconv : Ak ^ p - Aprev ^ p ≤ p * Ak ^ (p - 1) * (Ak - Aprev) := by
    calc Ak ^ p - Aprev ^ p = p * Ak ^ p - (Aprev ^ p + (p - 1) * Ak ^ p) := by ring
      _ ≤ p * Ak ^ p - p * Ak ^ (p - 1) * Aprev := sub_le_sub_left hyoung_mul _
      _ = p * (Ak ^ (p - 1) * Ak) - p * Ak ^ (p - 1) * Aprev := by rw [hAk_mul]
      _ = p * Ak ^ (p - 1) * (Ak - Aprev) := by ring
  have hdiff : Wprev * (Ak - Aprev) = (w k : ℝ) * (a k : ℝ) - (w k : ℝ) * Ak := by
    linear_combination (Ak) * hW_step - hS_step
  calc (Wprev + p * (w k : ℝ)) * Ak ^ p - Wprev * Aprev ^ p
      = Wprev * (Ak ^ p - Aprev ^ p) + p * (w k : ℝ) * Ak ^ p := by ring
    _ ≤ Wprev * (p * Ak ^ (p - 1) * (Ak - Aprev)) + p * (w k : ℝ) * Ak ^ p :=
        add_le_add (mul_le_mul_of_nonneg_left hconv hWprev_nonneg) le_rfl
    _ = p * Ak ^ (p - 1) * (Wprev * (Ak - Aprev)) + p * (w k : ℝ) * Ak ^ p := by ring
    _ = p * Ak ^ (p - 1) * ((w k : ℝ) * (a k : ℝ) - (w k : ℝ) * Ak) +
          p * (w k : ℝ) * Ak ^ p := by rw [hdiff]
    _ = p * (w k : ℝ) * (a k : ℝ) * Ak ^ (p - 1) -
          p * (w k : ℝ) * (Ak ^ (p - 1) * Ak) + p * (w k : ℝ) * Ak ^ p := by ring
    _ = p * (w k : ℝ) * (a k : ℝ) * Ak ^ (p - 1) := by rw [hAk_mul]; ring

/-- **Redheffer's recurrent inequality** for weighted averages:
`(W_{k-1} + p w_k) A_k^p - W_{k-1} A_{k-1}^p ≤ p w_k a_k A_k^(p-1)`. -/
theorem redheffer_hardy_recurrentStep {p : ℝ} (hp : 1 < p) {w a : ℕ → ℝ≥0}
    (hw : ∀ k, 0 < w k) (k : ℕ) :
    let W : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), (w j : ℝ)
    let A : ℕ → ℝ := fun m ↦ (∑ j ∈ Finset.range (m + 1), (w j : ℝ) * (a j : ℝ)) / W m
    let Wprev : ℝ := if k = 0 then 0 else W (k - 1)
    let Aprev : ℝ := if k = 0 then 0 else A (k - 1)
    (Wprev + p * (w k : ℝ)) * (A k) ^ p - Wprev * Aprev ^ p ≤
      p * (w k : ℝ) * (a k : ℝ) * (A k) ^ (p - 1) :=
  redheffer_hardy_recurrentStep_aux hp hw k

/-- **Copson's weighted Hardy `ℓ^p` inequality** on `ℝ≥0` sequences, proved via Redheffer's
telescoping step and Hölder's inequality. -/
theorem nnreal_redheffer_hardyCopson_bound {p : ℝ} (hp : 1 < p)
    {w a : ℕ → ℝ≥0} (hw : ∀ k, 0 < w k) (N : ℕ) :
    ∑ k ∈ Finset.range N, (w k : ℝ) *
      ((∑ j ∈ Finset.range (k + 1), (w j : ℝ) * (a j : ℝ)) /
        ((∑ j ∈ Finset.range (k + 1), w j : ℝ≥0) : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) ^ p := by
  have hW_coe : ∀ m, ((∑ j ∈ Finset.range (m + 1), w j : ℝ≥0) : ℝ) = wPartialSum w m := fun m ↦
    by simp [wPartialSum, NNReal.coe_sum]
  simp_rw [hW_coe]
  change ∑ k ∈ Finset.range N, (w k : ℝ) * (wWeightedAvg w a k) ^ p ≤
    (p / (p - 1)) ^ p * ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) ^ p
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hA_nonneg := @wWeightedAvg_nonneg w a hw
  have hsum_step : (p - 1) * ∑ k ∈ Finset.range N, (w k : ℝ) * (wWeightedAvg w a k) ^ p ≤
      p * ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) * (wWeightedAvg w a k) ^ (p - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_weighted_step_telescope (g := fun m ↦ (wWeightedAvg w a m) ^ p) hw
      (fun m ↦ Real.rpow_nonneg (hA_nonneg m) p) (fun k ↦ ?_) N
    have hred := redheffer_hardy_recurrentStep_aux (w := w) (a := a) hp hw k
    have hW_step := wPartialSum_step w k
    have hzero_pow : (if k = 0 then (0 : ℝ) else wWeightedAvg w a (k - 1)) ^ p =
        if k = 0 then 0 else (wWeightedAvg w a (k - 1)) ^ p := by
      split_ifs <;> simp [Real.zero_rpow hp_pos.ne']
    rw [hzero_pow] at hred
    linear_combination hred - (wWeightedAvg w a k) ^ p * hW_step
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < q := hpq.symm.pos
  let f : ℕ → ℝ := fun k ↦ (w k : ℝ) ^ (1 / p) * (a k : ℝ)
  let g : ℕ → ℝ := fun k ↦ (w k : ℝ) ^ (1 / q) * (wWeightedAvg w a k) ^ (p - 1)
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) (f := f) (g := g) hpq
    (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (NNReal.coe_nonneg _))
    (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (Real.rpow_nonneg (hA_nonneg k) _))
  have hfg : ∑ k ∈ Finset.range N, f k * g k =
      ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) * (wWeightedAvg w a k) ^ (p - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
      dsimp [f, g]
      rw [mul_mul_mul_comm, ← Real.rpow_add (NNReal.coe_pos.mpr (hw k)), hinv, Real.rpow_one]
      ring
  have hfp : ∑ k ∈ Finset.range N, (f k) ^ p = ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) ^ p :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [f]
      rw [Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (NNReal.coe_nonneg _),
        ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hgq : ∑ k ∈ Finset.range N, (g k) ^ q =
      ∑ k ∈ Finset.range N, (w k : ℝ) * (wWeightedAvg w a k) ^ p :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [g]
      rw [Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
          (Real.rpow_nonneg (hA_nonneg k) _),
        ← Real.rpow_mul (NNReal.coe_nonneg _), ← Real.rpow_mul (hA_nonneg k),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one, hpq.sub_one_mul_conj]
  set L := ∑ k ∈ Finset.range N, (w k : ℝ) * (wWeightedAvg w a k) ^ p
  set R := ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) ^ p
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (hA_nonneg k) p)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (NNReal.coe_nonneg _) p)
  rw [hfg, hfp, hgq] at hholder
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
  · rw [← hL0]; exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp_pos.le hp1_pos.le) p) hR_nonneg
  · have hcomb : (p - 1) * L ≤ p * (R ^ (1 / p) * L ^ (1 / q)) :=
      hsum_step.trans (mul_le_mul_of_nonneg_left hholder hp_pos.le)
    have hdiv_L : L / L ^ (1 / q) = L ^ (1 / p) := by
      have hexp : (1 : ℝ) - 1 / q = 1 / p := by
        have := hpq.inv_add_inv_eq_one; linarith [one_div p, one_div q]
      calc L / L ^ (1 / q) = L ^ (1 : ℝ) / L ^ (1 / q) := by rw [Real.rpow_one]
        _ = L ^ (1 - 1 / q) := (Real.rpow_sub hL_pos 1 (1 / q)).symm
        _ = L ^ (1 / p) := by rw [hexp]
    have hroot : L ^ (1 / p) ≤ (p / (p - 1)) * R ^ (1 / p) := by
      have h1 : (p - 1) * (L / L ^ (1 / q)) ≤ p * R ^ (1 / p) := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hL_pos (1 / q))).mpr (by linarith)
      rw [hdiv_L] at h1
      exact ((le_div_iff₀' hp1_pos).mpr h1).trans_eq (by ring)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hL_nonneg _) hroot hp_pos.le
    rwa [← Real.rpow_mul hL_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hp_pos.le hp1_pos.le) (Real.rpow_nonneg hR_nonneg _),
      ← Real.rpow_mul hR_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hrpow

private theorem redheffer_carleman_recurrentStep_aux {w a : ℕ → ℝ≥0}
    (hw : ∀ j, 0 < w j) (k : ℕ) :
    (wPartialSum w k + (w k : ℝ)) * wGeomMean w a k -
        (if k = 0 then 0 else wPartialSum w (k - 1)) *
          (if k = 0 then 0 else wGeomMean w a (k - 1)) ≤
      Real.exp 1 * (w k : ℝ) * (a k : ℝ) := by
  have hW_pos := wPartialSum_pos hw
  rcases eq_or_ne k 0 with rfl | hk
  · have hW0 : wPartialSum w 0 = (w 0 : ℝ) := by simp [wPartialSum]
    have hG0 : wGeomMean w a 0 = (a 0 : ℝ) := by
      dsimp [wGeomMean]
      simp only [Finset.prod_singleton, hW0, one_div, ← Real.rpow_mul (NNReal.coe_nonneg (a 0))]
      rw [mul_inv_cancel₀ (NNReal.coe_pos.mpr (hw 0)).ne', Real.rpow_one]
    simp only [↓reduceIte, zero_mul, sub_zero, hW0, hG0]
    calc ((w 0 : ℝ) + (w 0 : ℝ)) * (a 0 : ℝ) = 2 * ((w 0 : ℝ) * (a 0 : ℝ)) := by ring
      _ ≤ Real.exp 1 * ((w 0 : ℝ) * (a 0 : ℝ)) := mul_le_mul_of_nonneg_right
          Real.exp_one_gt_two.le (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
      _ = Real.exp 1 * (w 0 : ℝ) * (a 0 : ℝ) := by ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hW_step : wPartialSum w m + (w (m + 1) : ℝ) = wPartialSum w (m + 1) := by
      simpa [wPartialSum] using (Finset.sum_range_succ (fun j ↦ (w j : ℝ)) (m + 1)).symm
    have hw_pos : 0 < (w (m + 1) : ℝ) := NNReal.coe_pos.mpr (hw (m + 1))
    have hWm_pos : 0 < wPartialSum w m := hW_pos m
    have hWm1_pos : 0 < wPartialSum w (m + 1) := hW_pos (m + 1)
    have hG_rel : wGeomMean w a (m + 1) =
        (wGeomMean w a m) ^ (wPartialSum w m / wPartialSum w (m + 1)) *
          (a (m + 1) : ℝ) ^ ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) := by
      dsimp [wGeomMean]
      rw [Finset.prod_range_succ, Real.mul_rpow
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
        ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _),
        ← Real.rpow_mul (NNReal.coe_nonneg _)]
      congr 2 <;> field_simp
    have hexp_amgm : Real.exp ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) * wGeomMean w a (m + 1) ≤
        (wPartialSum w m / wPartialSum w (m + 1)) * wGeomMean w a m +
          ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) * (Real.exp 1 * (a (m + 1) : ℝ)) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted
        (div_nonneg hWm_pos.le hWm1_pos.le) (div_nonneg hw_pos.le hWm1_pos.le)
        (wGeomMean_nonneg w a m) (mul_nonneg (Real.exp_pos 1).le (NNReal.coe_nonneg (a (m + 1))))
        (by rw [← add_div, hW_step, div_self hWm1_pos.ne'])
      rw [Real.mul_rpow (Real.exp_pos 1).le (NNReal.coe_nonneg (a (m + 1))), Real.exp_one_rpow]
        at hgm
      calc Real.exp ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) * wGeomMean w a (m + 1)
          = (wGeomMean w a m) ^ (wPartialSum w m / wPartialSum w (m + 1)) *
              (Real.exp ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) *
                (a (m + 1) : ℝ) ^ ((w (m + 1) : ℝ) / wPartialSum w (m + 1))) := by
            rw [hG_rel]; ring
        _ ≤ _ := hgm
    have hexp_bound : wPartialSum w (m + 1) + (w (m + 1) : ℝ) ≤
        wPartialSum w (m + 1) * Real.exp ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp ((w (m + 1) : ℝ) / wPartialSum w (m + 1))) hWm1_pos.le
      calc wPartialSum w (m + 1) + (w (m + 1) : ℝ)
          = wPartialSum w (m + 1) * ((w (m + 1) : ℝ) / wPartialSum w (m + 1) + 1) := by
            field_simp; ring
        _ ≤ _ := hmul
    have h1 := (mul_le_mul_of_nonneg_right hexp_bound (wGeomMean_nonneg w a (m + 1))).trans_eq
      (mul_assoc _ _ _)
    have h2 := mul_le_mul_of_nonneg_left hexp_amgm hWm1_pos.le
    calc (wPartialSum w (m + 1) + (w (m + 1) : ℝ)) * wGeomMean w a (m + 1) -
          wPartialSum w m * wGeomMean w a m
        ≤ wPartialSum w (m + 1) * ((wPartialSum w m / wPartialSum w (m + 1)) * wGeomMean w a m +
            ((w (m + 1) : ℝ) / wPartialSum w (m + 1)) * (Real.exp 1 * (a (m + 1) : ℝ))) -
            wPartialSum w m * wGeomMean w a m := sub_le_sub_right (h1.trans h2) _
      _ = Real.exp 1 * (w (m + 1) : ℝ) * (a (m + 1) : ℝ) := by field_simp; ring

/-- **Redheffer's recurrent inequality** for weighted geometric means:
`(W_k + w_k) G_k - W_{k-1} G_{k-1} ≤ Real.exp 1 * w_k * a_k`. -/
theorem redheffer_carleman_recurrentStep {w a : ℕ → ℝ≥0} (hw : ∀ j, 0 < w j) (k : ℕ) :
    let W : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), (w j : ℝ)
    let G : ℕ → ℝ := fun m ↦
      (∏ j ∈ Finset.range (m + 1), (a j : ℝ) ^ (w j : ℝ)) ^ (1 / W m)
    let Wprev : ℝ := if k = 0 then 0 else W (k - 1)
    let Gprev : ℝ := if k = 0 then 0 else G (k - 1)
    (W k + (w k : ℝ)) * G k - Wprev * Gprev ≤ Real.exp 1 * (w k : ℝ) * (a k : ℝ) :=
  redheffer_carleman_recurrentStep_aux hw k

/-- **Weighted Carleman–Copson bound**: for positive weights `w : ℕ → ℝ≥0`,
`∑ k < N, w_k (∏ j ≤ k, a_j^{w_j})^{1/W_k} ≤ Real.exp 1 * ∑ k < N, w_k a_k`. -/
theorem nnreal_weighted_carlemanCopson_bound {w a : ℕ → ℝ≥0} (hw : ∀ j, 0 < w j) (N : ℕ) :
    ∑ k ∈ Finset.range N, (w k : ℝ) *
      (∏ j ∈ Finset.range (k + 1), (a j : ℝ) ^ (w j : ℝ)) ^
        (1 / ((∑ j ∈ Finset.range (k + 1), w j : ℝ≥0) : ℝ)) ≤
      Real.exp 1 * ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ) := by
  have hW_coe : ∀ m, ((∑ j ∈ Finset.range (m + 1), w j : ℝ≥0) : ℝ) = wPartialSum w m := fun m ↦
    by simp [wPartialSum, NNReal.coe_sum]
  simp_rw [hW_coe]
  change ∑ k ∈ Finset.range N, (w k : ℝ) * wGeomMean w a k ≤
    Real.exp 1 * ∑ k ∈ Finset.range N, (w k : ℝ) * (a k : ℝ)
  rw [Finset.mul_sum]
  refine sum_weighted_step_telescope (g := wGeomMean w a) hw (wGeomMean_nonneg w a) (fun k ↦ ?_) N
  have hred := redheffer_carleman_recurrentStep_aux (w := w) (a := a) hw k
  linarith

/-! ### Concrete Positive Matrix and Sharpness/Positivity Witnesses -/

private def birkhoffFinTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ≥0 :=
  ![![2, 1], ![1, 2]]

private theorem birkhoff_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ≥0 := birkhoffFinTwoMatrix
    let v : Fin 2 → ℝ≥0 := ![1 / 2, 1 / 2]
    let x : Fin 2 → ℝ≥0 := ![3, 1]
    let y : Fin 2 → ℝ≥0 := ![1, 2]
    (∀ i j, 0 < A i j) ∧
    nnrealProjectiveDiameter A = Real.log 4 ∧
    Real.tanh (nnrealProjectiveDiameter A / 4) = 1 / 3 ∧
    (∀ i, 0 < v i) ∧ ∑ i, v i = 1 ∧ A *ᵥ v = (3 : ℝ≥0) • v ∧
    hilbertProjectiveDistNNRealVec (A *ᵥ x) (A *ᵥ y) ≤
      (1 / 3 : ℝ) * hilbertProjectiveDistNNRealVec x y := by
  intro A v x y
  have hA : ∀ i j, 0 < A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, birkhoffFinTwoMatrix]
  have hdiam : nnrealProjectiveDiameter A = Real.log 4 := by
    rw [nnrealProjectiveDiameter_def, Matrix.projectiveDiameter_fin_two]
    have hmat : ∀ i j : Fin 2, (A.map NNReal.toReal) i j = if i = j then 2 else 1 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> (rw [Matrix.map_apply]; simp [A, birkhoffFinTwoMatrix])
    simp only [hmat]
    norm_num
    exact Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have htanh : Real.tanh (nnrealProjectiveDiameter A / 4) = 1 / 3 := by
    rw [hdiam, show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
    rw [Real.tanh_eq, show (2 * Real.log 2) / 4 = Real.log 2 / 2 by ring, Real.exp_neg]
    set s := Real.exp (Real.log 2 / 2)
    have hs_pos : 0 < s := Real.exp_pos _
    have hss : s * s = 2 := by
      dsimp [s]; rw [← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
    field_simp; nlinarith [hss]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> simp [v]
  have hv_sum : ∑ i, v i = 1 := by rw [Fin.sum_univ_two]; norm_num [v]
  have hAv : A *ᵥ v = (3 : ℝ≥0) • v := by
    ext i; fin_cases i <;> simp [A, birkhoffFinTwoMatrix, v, Matrix.mulVec, dotProduct] <;> ring
  have hx : ∀ j, 0 < x j := fun j ↦ by fin_cases j <;> simp [x]
  have hy : ∀ j, 0 < y j := fun j ↦ by fin_cases j <;> simp [y]
  have hcon := (birkhoff_positiveMatrix_projectiveContraction hA hx hy).1
  rw [htanh] at hcon
  exact ⟨hA, hdiam, htanh, hv_pos, hv_sum, hAv, hcon⟩

private theorem carleman_positivity_witness :
    let a : ℕ → ℝ≥0 := fun k ↦ if k < 2 then 1 else 0
    (∃ k ∈ Finset.range 2, 0 < a k) ∧
      ∑ k ∈ Finset.range 2,
        (∏ j ∈ Finset.range (k + 1), (a j : ℝ)) ^ (1 / (k + 1 : ℝ)) <
      Real.exp 1 * ∑ k ∈ Finset.range 2, (a k : ℝ) := by
  intro a
  have ha : ∃ k ∈ Finset.range 2, 0 < a k := ⟨0, Finset.mem_range.mpr (by omega), by simp [a]⟩
  exact ⟨ha, nnreal_carleman_geometricMeanSum_lt_exp ha⟩

private theorem hardyCopson_positivity_witness :
    let w : ℕ → ℝ≥0 := fun _ ↦ 1
    let a : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 1 else 0
    (∀ k, 0 < w k) ∧
      ∑ k ∈ Finset.range 2, (w k : ℝ) *
        ((∑ j ∈ Finset.range (k + 1), (w j : ℝ) * (a j : ℝ)) /
          ((∑ j ∈ Finset.range (k + 1), w j : ℝ≥0) : ℝ)) ^ (2 : ℝ) ≤
        ((2 : ℝ) / ((2 : ℝ) - 1)) ^ (2 : ℝ) *
          ∑ k ∈ Finset.range 2, (w k : ℝ) * (a k : ℝ) ^ (2 : ℝ) := by
  intro w a
  have hw : ∀ k, 0 < w k := fun _ ↦ one_pos
  exact ⟨hw, nnreal_redheffer_hardyCopson_bound (p := 2) (by norm_num) hw 2⟩

end PaperLib.Data.NNReal

end
