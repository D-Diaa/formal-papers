/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.GraphicalModel.HueslerReissPareto
public import PaperLib.Statistics.HighDimensional.EmpiricalVariogram

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Uniform Marginal Exceedance Probabilities and Second-Order Regular Variation for Hüsler–Reiss Laws

This module derives the symmetry and tail-asymptotic consequences of the `1 / |V|` canonical
mean normalization for Hüsler–Reiss multivariate Pareto distributions:

1. **Root-independence of conditional Gaussian parameters and slice constants**:
   - `ProbabilityTheory.hueslerReissCondMean_apply`:
     `hueslerReissCondMean Γ m j = -(1 / 2) * Γ j.1 m`.
   - `ProbabilityTheory.card_mul_det_submatrix_compl_hueslerReissPrecision`:
     `|V| * det(Θ_{-m,-m}) = det(Θ + |V|⁻¹ • 1)`, so `(hueslerReissCondCov Γ m).det` is
     independent of the root `m`.
   - `ProbabilityTheory.hueslerReissSliceConst_exponent_eq` and `hueslerReissSliceConst_eq`:
     the slice constant `hueslerReissSliceConst Γ m` is independent of `m`.
2. **Marginal exceedance symmetry and square-integrability**:
   - `ProbabilityTheory.hueslerReissExpMeasure_exceedance_eq`:
     `(hueslerReissExpMeasure Γ).real {y | 1 < y i} =`
     `(hueslerReissExpMeasure Γ).real {y | 1 < y j}`.
   - `ProbabilityTheory.hueslerReissExpMeasure_exceedance_pos`,
     `ProbabilityTheory.ae_pos_hueslerReissExpMeasure`, and
     `ProbabilityTheory.memLp_log_sub_hueslerReissExpMeasure`.
3. **Second-order regular variation**:
   - `ProbabilityTheory.continuous_cdf_hueslerReissExpMeasure`: continuity of every marginal CDF.
   - `ProbabilityTheory.isSecondOrderRegularVariation_hueslerReissExpMeasure` and
     `ProbabilityTheory.exists_iid_isSecondOrderRegularVariation_hueslerReissExpMeasure`:
     every Hüsler–Reiss multivariate Pareto law and its i.i.d. sample process satisfy
   - `PaperLib.Statistics.IsSecondOrderRegularVariation` with `ξ = 1`.

## Main declarations

- `ProbabilityTheory.hueslerReissCondMean_apply`
- `ProbabilityTheory.card_mul_det_submatrix_compl_hueslerReissPrecision`
- `ProbabilityTheory.det_hueslerReissCondCov_eq`
- `ProbabilityTheory.hueslerReissSliceConst_exponent_eq`
- `ProbabilityTheory.hueslerReissSliceConst_eq`
- `ProbabilityTheory.hueslerReissExpMeasure_exceedance_eq`
- `ProbabilityTheory.hueslerReissExpMeasure_exceedance_pos`
- `ProbabilityTheory.ae_pos_hueslerReissExpMeasure`
- `ProbabilityTheory.memLp_log_sub_hueslerReissExpMeasure`
- `ProbabilityTheory.continuous_cdf_hueslerReissExpMeasure`
- `ProbabilityTheory.isSecondOrderRegularVariation_hueslerReissExpMeasure`
- `ProbabilityTheory.exists_iid_isSecondOrderRegularVariation_hueslerReissExpMeasure`
-/

public section

noncomputable section

open MeasureTheory PaperLib.Statistics ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Matrix ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Conditional Mean, Rooted Determinant Invariance, and Slice Constants -/

section SliceInvariance

variable {V : Type*} [Fintype V] [DecidableEq V]

private def rootShiftEquiv (m : V) : Unit ⊕ {j : V // j ≠ m} ≃ V where
  toFun | Sum.inl () => m | Sum.inr j => j.1
  invFun v := if h : v = m then Sum.inl () else Sum.inr ⟨v, h⟩
  left_inv | Sum.inl () => by simp | Sum.inr j => by simp [j.2]
  right_inv v := by by_cases h : v = m <;> simp [h]

private lemma sum_eq_add_subtype_compl (m : V) (f : V → ℝ) :
    ∑ i : V, f i = f m + ∑ j : {j : V // j ≠ m}, f j.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m)]
  congr 1
  exact (Finset.sum_nbij (fun k : {j : V // j ≠ m} ↦ k.1)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma card_subtype_ne (m : V) :
    Fintype.card {j : V // j ≠ m} = Fintype.card V - 1 := by
  simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun v : V ↦ v = m)

private lemma sum_const_subtype_ne_inv [Nonempty V] (m : V) :
    ∑ _x : {j : V // j ≠ m}, (Fintype.card V : ℝ)⁻¹ =
      ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ)⁻¹ := by
  rw [Finset.sum_const, Finset.card_univ, card_subtype_ne m, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private lemma toEuclideanLin_ofLp {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (v : EuclideanSpace ℝ W) :
    (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma inner_toEuclideanLin_eq_sum {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (u v : EuclideanSpace ℝ W) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : W, ∑ j : W, A i j * u i * v j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A.toEuclideanLin v).ofLp i * u.ofLp i = _
  rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_subtype_compl_hueslerReissPrecision {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m v : V) :
    ∑ j : {j : V // j ≠ m}, hueslerReissPrecision Γ j.1 v = -hueslerReissPrecision Γ m v := by
  have hrow : ∑ j : V, hueslerReissPrecision Γ j v = 0 := by
    have hcol := congrFun (hueslerReissPrecision_mulVec_ones Γ) v
    have hsymm : (hueslerReissPrecision Γ).IsSymm := isSymm_hueslerReissPrecision hΓ.symm
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hcol
    rw [← hcol]
    refine Finset.sum_congr rfl fun j _ ↦ hsymm.apply v j
  have hsplit : ∑ j : V, hueslerReissPrecision Γ j v =
      hueslerReissPrecision Γ m v +
        ∑ j : {j : V // j ≠ m}, hueslerReissPrecision Γ j.1 v :=
    sum_eq_add_subtype_compl m fun j ↦ hueslerReissPrecision Γ j v
  linarith

/-- Explicit coordinate formula for `ProbabilityTheory.hueslerReissCondMean`: for every `j ≠ m`,
`hueslerReissCondMean Γ m j = -(1 / 2) * Γ j.1 m`. -/
theorem hueslerReissCondMean_apply {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V)
    (j : {k : V // k ≠ m}) :
    hueslerReissCondMean Γ m j = -(1 / 2 : ℝ) * Γ j.1 m := by
  have hm_sum : (∑ k : {k : V // k ≠ m},
      (1 / 2 : ℝ) * (Γ j.1 m + Γ k.1 m - Γ j.1 k.1) * (Fintype.card V : ℝ)⁻¹) =
      (1 / 2 : ℝ) * Γ j.1 m +
        (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * ∑ k : V, Γ m k -
        (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * ∑ k : V, Γ j.1 k := by
    have hall : ∑ k : V, (1 / 2 : ℝ) * (Γ j.1 m + Γ k m - Γ j.1 k) * (Fintype.card V : ℝ)⁻¹ =
        ∑ k : {k : V // k ≠ m},
          (1 / 2 : ℝ) * (Γ j.1 m + Γ k.1 m - Γ j.1 k.1) * (Fintype.card V : ℝ)⁻¹ := by
      rw [sum_eq_add_subtype_compl m
        (fun k ↦ (1 / 2 : ℝ) * (Γ j.1 m + Γ k m - Γ j.1 k) * (Fintype.card V : ℝ)⁻¹)]
      simp [hΓ.diag_eq_zero m]
    rw [← hall]
    have hsum1 : ∑ _k : V, (1 / 2 : ℝ) * Γ j.1 m * (Fintype.card V : ℝ)⁻¹ =
        (1 / 2 : ℝ) * Γ j.1 m := by
      by_cases hV : IsEmpty V
      · exact (hV.false j.1).elim
      · rw [not_isEmpty_iff] at hV
        have hd : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hd]
    have hsym : ∀ k : V, Γ k m = Γ m k := fun k ↦ hΓ.symm.apply m k
    calc ∑ k : V, (1 / 2 : ℝ) * (Γ j.1 m + Γ k m - Γ j.1 k) * (Fintype.card V : ℝ)⁻¹
        = ∑ k : V, ((1 / 2 : ℝ) * Γ j.1 m * (Fintype.card V : ℝ)⁻¹ +
            (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * Γ m k -
            (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * Γ j.1 k) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hsym k]; ring
      _ = (∑ _k : V, (1 / 2 : ℝ) * Γ j.1 m * (Fintype.card V : ℝ)⁻¹) +
          (∑ k : V, (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * Γ m k) -
          (∑ k : V, (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * Γ j.1 k) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * Γ j.1 m +
            (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * ∑ k : V, Γ m k -
            (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * ∑ k : V, Γ j.1 k := by
          rw [hsum1, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hueslerReissCondMean_def, PiLp.sub_apply, WithLp.ofLp_toLp, hueslerReissMean_apply,
    hueslerReissMean_apply]
  change (-(1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ *
      (∑ k : V, Γ j.1 k - (Fintype.card V : ℝ)⁻¹ * ∑ u : V, ∑ v : V, Γ u v) -
      -(1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ *
      (∑ k : V, Γ m k - (Fintype.card V : ℝ)⁻¹ * ∑ u : V, ∑ v : V, Γ u v)) -
      ((hueslerReissCondCov Γ m).mulVec (fun _ ↦ (Fintype.card V : ℝ)⁻¹)) j = _
  have hcov : ((hueslerReissCondCov Γ m).mulVec (fun _ ↦ (Fintype.card V : ℝ)⁻¹)) j =
      ∑ k : {k : V // k ≠ m},
        (1 / 2 : ℝ) * (Γ j.1 m + Γ k.1 m - Γ j.1 k.1) * (Fintype.card V : ℝ)⁻¹ := by
    simp only [Matrix.mulVec, dotProduct, hueslerReissCondCov_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [submatrix_compl_inv_apply hΓ m j k]
  rw [hcov, hm_sum]
  ring

/-- Determinant identity relating every single-vertex-deleted precision minor `Θ_{-m,-m}` to the
root-independent determinant `(Θ + |V|⁻¹ • 1).det`. -/
theorem card_mul_det_submatrix_compl_hueslerReissPrecision [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) :
    (Fintype.card V : ℝ) *
        ((hueslerReissPrecision Γ).submatrix (Subtype.val : {k : V // k ≠ m} → V)
          Subtype.val).det =
      (hueslerReissPrecision Γ + (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ : V ↦ (1 : ℝ)).det := by
  let d : ℝ := (Fintype.card V : ℝ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Θ := hueslerReissPrecision Γ
  let M : Matrix V V ℝ := Θ + d⁻¹ • Matrix.of fun _ _ : V ↦ (1 : ℝ)
  let e := rootShiftEquiv m
  let Mblk := M.submatrix e e
  let Q : Matrix (Unit ⊕ {j : V // j ≠ m}) (Unit ⊕ {j : V // j ≠ m}) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
      (Matrix.of fun (_ : {j : V // j ≠ m}) (_ : Unit) ↦ (1 : ℝ)) 1
  let R : Matrix (Unit ⊕ {j : V // j ≠ m}) (Unit ⊕ {j : V // j ≠ m}) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
      (Matrix.of fun (_ : Unit) (_ : {j : V // j ≠ m}) ↦ -d⁻¹) 0 1
  have hQdet : Q.det = 1 := by
    dsimp only [Q]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hRdet : R.det = 1 := by
    dsimp only [R]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hΘsymm : ∀ u v : V, Θ u v = Θ v u :=
    fun u v ↦ (isSymm_hueslerReissPrecision hΓ.symm).apply v u
  have hQM : Qᵀ * Mblk * Q =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ d)
        (Matrix.of fun (_ : Unit) (_ : {j : V // j ≠ m}) ↦ (1 : ℝ))
        (Matrix.of fun (_ : {j : V // j ≠ m}) (_ : Unit) ↦ (1 : ℝ))
        (Θ.submatrix Subtype.val Subtype.val + d⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
    have hMQ : Mblk * Q = Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ (1 : ℝ))
        (Matrix.of fun (_ : Unit) (b : {j : V // j ≠ m}) ↦ Θ m b.1 + d⁻¹)
        (Matrix.of fun (_ : {j : V // j ≠ m}) (_ : Unit) ↦ (1 : ℝ))
        (Θ.submatrix Subtype.val Subtype.val + d⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
      ext i j
      rcases i with ⟨⟩ | a <;> rcases j with ⟨⟩ | b
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          Finset.sum_singleton, Mblk, M, e, rootShiftEquiv, Matrix.submatrix_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
          Q, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq,
          add_mul]
        have hs : ∑ j : {j : V // j ≠ m}, Θ j.1 m = -Θ m m :=
          sum_subtype_compl_hueslerReissPrecision hΓ m m
        have hc : ∑ _x : {j : V // j ≠ m}, d⁻¹ = (d - 1) * d⁻¹ := sum_const_subtype_ne_inv m
        calc (Θ m m + d⁻¹) + ∑ x : {j : V // j ≠ m}, (Θ m x.1 + d⁻¹)
            = (Θ m m + ∑ x : {j : V // j ≠ m}, Θ x.1 m) +
                (d⁻¹ + ∑ _x : {j : V // j ≠ m}, d⁻¹) := by
              rw [Finset.sum_add_distrib]
              simp_rw [hΘsymm m]
              ring
          _ = 0 + (d⁻¹ + (d - 1) * d⁻¹) := by rw [hs, hc]; ring
          _ = 1 := by field_simp [hd]; ring
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Mblk, M, e, rootShiftEquiv, Q,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          Finset.sum_singleton, Mblk, M, e, rootShiftEquiv, Matrix.submatrix_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
          Q, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq]
        have hs : ∑ j : {j : V // j ≠ m}, Θ j.1 a.1 = -Θ m a.1 :=
          sum_subtype_compl_hueslerReissPrecision hΓ m a.1
        have hc : ∑ _x : {j : V // j ≠ m}, d⁻¹ = (d - 1) * d⁻¹ := sum_const_subtype_ne_inv m
        calc (Θ a.1 m + d⁻¹) + ∑ x : {j : V // j ≠ m}, (Θ a.1 x.1 + d⁻¹)
            = (Θ m a.1 + ∑ x : {j : V // j ≠ m}, Θ x.1 a.1) +
                (d⁻¹ + ∑ _x : {j : V // j ≠ m}, d⁻¹) := by
              rw [Finset.sum_add_distrib, hΘsymm a.1 m]
              simp_rw [hΘsymm a.1]
              ring
          _ = 0 + (d⁻¹ + (d - 1) * d⁻¹) := by rw [hs, hc]; ring
          _ = 1 := by field_simp [hd]; ring
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Mblk, M, e, rootShiftEquiv, Q,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [Matrix.mul_assoc, hMQ]
    ext i j
    rcases i with ⟨⟩ | a <;> rcases j with ⟨⟩ | b
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Matrix.transpose_apply, Q, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq, Matrix.of_apply, one_mul]
      rw [Finset.sum_const, Finset.card_univ, card_subtype_ne m, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Matrix.transpose_apply, Q, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply_eq, Matrix.of_apply, one_mul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.submatrix_apply, smul_eq_mul, mul_one]
      have hs : ∑ j : {j : V // j ≠ m}, Θ j.1 b.1 = -Θ m b.1 :=
        sum_subtype_compl_hueslerReissPrecision hΓ m b.1
      have hc : ∑ _x : {j : V // j ≠ m}, d⁻¹ = (d - 1) * d⁻¹ := sum_const_subtype_ne_inv m
      calc (Θ m b.1 + d⁻¹) + ∑ x : {j : V // j ≠ m}, (Θ x.1 b.1 + d⁻¹)
          = (Θ m b.1 + ∑ x : {j : V // j ≠ m}, Θ x.1 b.1) +
              (d⁻¹ + ∑ _x : {j : V // j ≠ m}, d⁻¹) := by
            rw [Finset.sum_add_distrib]; ring
        _ = 1 := by rw [hs, hc]; field_simp [hd]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Q, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Q, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hRQM : Rᵀ * (Qᵀ * Mblk * Q) * R =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ d) 0 0
        (Θ.submatrix Subtype.val Subtype.val) := by
    rw [hQM]
    have h1 : Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ d)
          (Matrix.of fun (_ : Unit) (_ : {j : V // j ≠ m}) ↦ (1 : ℝ))
          (Matrix.of fun (_ : {j : V // j ≠ m}) (_ : Unit) ↦ (1 : ℝ))
          (Θ.submatrix Subtype.val Subtype.val + d⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)) * R =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ d) 0
          (Matrix.of fun (_ : {j : V // j ≠ m}) (_ : Unit) ↦ (1 : ℝ))
          (Θ.submatrix Subtype.val Subtype.val) := by
      ext i j
      rcases i with ⟨⟩ | a <;> rcases j with ⟨⟩ | b
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          mul_inv_cancel₀ hd]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [Matrix.mul_assoc, h1]
    ext i j
    rcases i with ⟨⟩ | a <;> rcases j with ⟨⟩ | b
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        inv_mul_cancel₀ hd]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hdet_blk : (Rᵀ * (Qᵀ * Mblk * Q) * R).det =
      d * (Θ.submatrix (Subtype.val : {k : V // k ≠ m} → V) Subtype.val).det := by
    rw [hRQM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp
  have hdet_M : M.det = (Rᵀ * (Qᵀ * Mblk * Q) * R).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_transpose, hRdet, hQdet,
      Matrix.det_submatrix_equiv_self e M]
    ring
  exact (hdet_M.trans hdet_blk).symm

/-- The determinant of the conditional covariance matrix `hueslerReissCondCov Γ m` is independent
of the root vertex `m`. -/
theorem det_hueslerReissCondCov_eq [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    (m₁ m₂ : V) :
    (hueslerReissCondCov Γ m₁).det = (hueslerReissCondCov Γ m₂).det := by
  have hd : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdet_sub :
      ((hueslerReissPrecision Γ).submatrix (Subtype.val : {k : V // k ≠ m₁} → V) Subtype.val).det =
        ((hueslerReissPrecision Γ).submatrix (Subtype.val : {k : V // k ≠ m₂} → V)
          Subtype.val).det :=
    mul_left_cancel₀ hd
      ((card_mul_det_submatrix_compl_hueslerReissPrecision hΓ m₁).trans
        (card_mul_det_submatrix_compl_hueslerReissPrecision hΓ m₂).symm)
  simp only [hueslerReissCondCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet_sub]

/-- Closed-form formula for the exponential exponent in `ProbabilityTheory.hueslerReissSliceConst`,
showing it depends only on the total entry sum of `Γ`. -/
theorem hueslerReissSliceConst_exponent_eq {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V) :
    let a : EuclideanSpace ℝ {j : V // j ≠ m} := WithLp.toLp 2 fun _ ↦ (Fintype.card V : ℝ)⁻¹;
    let μs : EuclideanSpace ℝ {j : V // j ≠ m} :=
      WithLp.toLp 2 fun j ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m;
    let S := hueslerReissCondCov Γ m;
    -⟪a, μs⟫ + (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫ =
      (4 * (Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, Γ i j := by
  intro a μs S
  by_cases hV : IsEmpty V
  · have hm : False := hV.false m; exact hm.elim
  rw [not_isEmpty_iff] at hV
  have hd : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have haμ : -⟪a, μs⟫ = hueslerReissMean Γ m := by
    rw [PiLp.inner_apply]
    simp only [a, μs, RCLike.inner_apply, conj_trivial]
    have hsplit : ∑ j : V, (hueslerReissMean Γ j - hueslerReissMean Γ m) * (Fintype.card V : ℝ)⁻¹ =
        ∑ j : {j : V // j ≠ m},
          (hueslerReissMean Γ j.1 - hueslerReissMean Γ m) * (Fintype.card V : ℝ)⁻¹ := by
      rw [sum_eq_add_subtype_compl m
        fun j ↦ (hueslerReissMean Γ j - hueslerReissMean Γ m) * (Fintype.card V : ℝ)⁻¹]
      simp
    rw [← hsplit, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_hueslerReissMean, zero_sub,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hd]
  have haSa : (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫ =
      (2 * (Fintype.card V : ℝ))⁻¹ * ∑ r : V, Γ m r -
        (4 * (Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, Γ i j := by
    rw [inner_toEuclideanLin_eq_sum]
    simp only [a]
    have hS_entry : ∀ i j : {k : V // k ≠ m},
        S i j = (1 / 2 : ℝ) * (Γ i.1 m + Γ j.1 m - Γ i.1 j.1) :=
      fun i j ↦ submatrix_compl_inv_apply hΓ m i j
    have hfull : ∑ i : V, ∑ j : V,
          (1 / 2 : ℝ) * (Γ i m + Γ j m - Γ i j) * (Fintype.card V : ℝ)⁻¹ *
            (Fintype.card V : ℝ)⁻¹ =
        ∑ i : {k : V // k ≠ m}, ∑ j : {k : V // k ≠ m},
          S i j * (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ := by
      rw [sum_eq_add_subtype_compl m]
      have hm0 : ∑ j : V, (1 / 2 : ℝ) * (Γ m m + Γ j m - Γ m j) * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hΓ.diag_eq_zero m, hΓ.symm.apply j m]; ring
      rw [hm0, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_eq_add_subtype_compl m]
      simp only [hΓ.diag_eq_zero m, add_zero, sub_self, mul_zero, zero_mul, zero_add, hS_entry]
    rw [← hfull]
    have h1 : ∑ i : V, ∑ j : V, (1 / 2 : ℝ) * Γ i m * (Fintype.card V : ℝ)⁻¹ *
        (Fintype.card V : ℝ)⁻¹ =
        (2 * (Fintype.card V : ℝ))⁻¹ * ∑ r : V, Γ m r := by
      have hcon : ∀ i : V, ∑ _j : V, (1 / 2 : ℝ) * Γ i m * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹ = (2 * (Fintype.card V : ℝ))⁻¹ * Γ m i := fun i ↦ by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hΓ.symm.apply m i]
        field_simp [hd]
      simp_rw [hcon, ← Finset.mul_sum]
    have h2 : ∑ i : V, ∑ j : V, (1 / 2 : ℝ) * Γ j m * (Fintype.card V : ℝ)⁻¹ *
        (Fintype.card V : ℝ)⁻¹ =
        (2 * (Fintype.card V : ℝ))⁻¹ * ∑ r : V, Γ m r := by
      rw [Finset.sum_comm]
      have hcon : ∀ j : V, ∑ _i : V, (1 / 2 : ℝ) * Γ j m * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹ = (2 * (Fintype.card V : ℝ))⁻¹ * Γ m j := fun j ↦ by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hΓ.symm.apply m j]
        field_simp [hd]
      simp_rw [hcon, ← Finset.mul_sum]
    have h3 : ∑ i : V, ∑ j : V, (1 / 2 : ℝ) * Γ i j * (Fintype.card V : ℝ)⁻¹ *
        (Fintype.card V : ℝ)⁻¹ =
        (2 * (Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, Γ i j := by
      simp_rw [show ∀ i j : V, (1 / 2 : ℝ) * Γ i j * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹ = (2 * (Fintype.card V : ℝ) ^ 2)⁻¹ * Γ i j from
        fun i j ↦ by field_simp [hd], ← Finset.mul_sum]
    have hsum_split : ∑ i : V, ∑ j : V,
        (1 / 2 : ℝ) * (Γ i m + Γ j m - Γ i j) * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹ =
        (∑ i : V, ∑ j : V, (1 / 2 : ℝ) * Γ i m * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹) +
        (∑ i : V, ∑ j : V, (1 / 2 : ℝ) * Γ j m * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹) -
        (∑ i : V, ∑ j : V, (1 / 2 : ℝ) * Γ i j * (Fintype.card V : ℝ)⁻¹ *
          (Fintype.card V : ℝ)⁻¹) := by
      simp_rw [show ∀ i j : V,
          (1 / 2 : ℝ) * (Γ i m + Γ j m - Γ i j) * (Fintype.card V : ℝ)⁻¹ *
            (Fintype.card V : ℝ)⁻¹ =
          (1 / 2 : ℝ) * Γ i m * (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ +
            (1 / 2 : ℝ) * Γ j m * (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ -
            (1 / 2 : ℝ) * Γ i j * (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ from
        fun i j ↦ by ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum_split, h1, h2, h3]
    field_simp [hd]
    ring
  rw [haμ, haSa, hueslerReissMean_apply]
  field_simp [hd]
  ring

/-- The half-space slice constant `ProbabilityTheory.hueslerReissSliceConst Γ m` is independent
of the root vertex `m`. -/
theorem hueslerReissSliceConst_eq [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    (m₁ m₂ : V) :
    hueslerReissSliceConst Γ m₁ = hueslerReissSliceConst Γ m₂ := by
  rw [hueslerReissSliceConst_def, hueslerReissSliceConst_def]
  dsimp only
  rw [hueslerReissSliceConst_exponent_eq hΓ m₁, hueslerReissSliceConst_exponent_eq hΓ m₂,
    det_hueslerReissCondCov_eq hΓ m₁ m₂]
  simp only [card_subtype_ne]

end SliceInvariance

/-! ### 2. Uniform Marginal Exceedance Masses and Conditional L² Integrability -/

section ExceedanceAndLp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a conditionally negative definite variogram matrix `Γ`, all univariate exceedance
probabilities `(hueslerReissExpMeasure Γ).real {y | 1 < y i}` are equal across coordinates. -/
theorem hueslerReissExpMeasure_exceedance_eq [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (i j : V) :
    (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y i} =
      (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y j} := by
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y v ↦ Real.exp (y v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
  have hmass : ∀ m : V, (hueslerReissExpMeasure Γ) {y : V → ℝ | 1 < y m} =
      ENNReal.ofReal ((hueslerReissNormConst Γ)⁻¹ * hueslerReissSliceConst Γ m) := fun m ↦ by
    have hs : MeasurableSet {y : V → ℝ | 1 < y m} :=
      measurableSet_lt measurable_const (measurable_pi_apply m)
    have hpre : φ ⁻¹' {y : V → ℝ | 1 < y m} = {y : EuclideanSpace ℝ V | 0 < y m} := by
      ext y; simp [φ, Real.one_lt_exp_iff]
    rw [hueslerReissExpMeasure_def, Measure.map_apply hφ hs, hpre,
      hueslerReissMeasure_halfspace_eq hΓ m le_rfl]
    simp
  simp only [Measure.real, hmass, hueslerReissSliceConst_eq hΓ i j]

/-- Positivity of `(hueslerReissExpMeasure Γ).real {y | 1 < y i}` for every coordinate `i`. -/
theorem hueslerReissExpMeasure_exceedance_pos [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (i : V) :
    0 < (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y i} := by
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y v ↦ Real.exp (y v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
  have hs : MeasurableSet {y : V → ℝ | 1 < y i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have hpre : φ ⁻¹' {y : V → ℝ | 1 < y i} = {y : EuclideanSpace ℝ V | 0 < y i} := by
    ext y; simp [φ, Real.one_lt_exp_iff]
  have hpos := hueslerReissMeasure_halfspace_pos hΓ i le_rfl
  rw [Measure.real, hueslerReissExpMeasure_def, Measure.map_apply hφ hs, hpre]
  exact ENNReal.toReal_pos hpos.1.ne' hpos.2.ne

/-- Every coordinate under `hueslerReissExpMeasure Γ` is strictly positive almost surely. -/
theorem ae_pos_hueslerReissExpMeasure (Γ : Matrix V V ℝ) :
    ∀ᵐ y ∂(hueslerReissExpMeasure Γ), ∀ i : V, 0 < y i := by
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y v ↦ Real.exp (y v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
  have hm : MeasurableSet {y : V → ℝ | ∀ i : V, 0 < y i} := by
    rw [show {y : V → ℝ | ∀ i : V, 0 < y i} = ⋂ i : V, {y : V → ℝ | 0 < y i} from by
      ext y; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  rw [hueslerReissExpMeasure_def, ae_map_iff hφ.aemeasurable hm]
  exact Filter.Eventually.of_forall fun y i ↦ Real.exp_pos (y i)

/-- Under `hueslerReissExpMeasure Γ` conditioned on `{y | 1 < y m}`, every log-difference
`fun y ↦ Real.log (y i) - Real.log (y j)` is square-integrable (`MemLp _ 2`). -/
theorem memLp_log_sub_hueslerReissExpMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (i j m : V) :
    MemLp (fun y : V → ℝ ↦ Real.log (y i) - Real.log (y j)) 2
      ((hueslerReissExpMeasure Γ)[| {y : V → ℝ | 1 < y m}]) := by
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y v ↦ Real.exp (y v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
  have hs : MeasurableSet {u : V → ℝ | 1 < u m} :=
    measurableSet_lt measurable_const (measurable_pi_apply m)
  have hpre : φ ⁻¹' {u : V → ℝ | 1 < u m} = {y : EuclideanSpace ℝ V | 0 < y m} := by
    ext y; simp [φ, Real.one_lt_exp_iff]
  have hcond : (hueslerReissExpMeasure Γ)[| {u : V → ℝ | 1 < u m}] =
      ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | 0 < y m}]).map φ := by
    ext t ht
    rw [hueslerReissExpMeasure_def, ProbabilityTheory.cond_apply hs, Measure.map_apply hφ ht,
      ← hpre, ProbabilityTheory.cond_apply (hφ hs), Measure.map_apply hφ hs,
      Measure.map_apply hφ (hs.inter ht), Set.preimage_inter]
  have hlog : Measurable fun u : V → ℝ ↦ Real.log (u i) - Real.log (u j) :=
    (Real.measurable_log.comp (measurable_pi_apply i)).sub
      (Real.measurable_log.comp (measurable_pi_apply j))
  rw [hcond, memLp_map_measure_iff hlog.aestronglyMeasurable hφ.aemeasurable]
  let γ := multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)
  let ψ : EuclideanSpace ℝ {k : V // k ≠ m} → ℝ := fun z ↦
    (if h : i = m then 0 else z ⟨i, h⟩) - (if h : j = m then 0 else z ⟨j, h⟩)
  have hψ_meas : Measurable ψ := by refine Measurable.sub ?_ ?_ <;> split_ifs <;> fun_prop
  have hsnd : ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | 0 < y m}]).map
      (Prod.snd ∘ hueslerReissShiftEquiv m) = γ := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have : IsProbabilityMeasure ((expMeasure 1)[| Set.Ioi 0]) := cond_isProbabilityMeasure (by
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos 0]
      split_ifs <;> exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    rw [← Measure.map_map measurable_snd (hueslerReissShiftEquiv m).measurable,
      map_shiftEquiv_cond_hueslerReissMeasure hΓ m le_rfl, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hcomp : (fun u : V → ℝ ↦ Real.log (u i) - Real.log (u j)) ∘ φ =
      ψ ∘ (Prod.snd ∘ hueslerReissShiftEquiv m) := funext fun y ↦ by
    dsimp [φ, ψ]
    by_cases hi : i = m <;> by_cases hj : j = m <;> simp [hi, hj, Real.log_exp]
  rw [hcomp, ← memLp_map_measure_iff hψ_meas.aestronglyMeasurable
    (measurable_snd.comp (hueslerReissShiftEquiv m).measurable).aemeasurable, hsnd]
  have hmem : ∀ a : {k : V // k ≠ m},
      MemLp (fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦ z a) 2 γ :=
    fun a ↦ IsGaussian.memLp_dual γ (EuclideanSpace.proj (𝕜 := ℝ) a) 2 (by simp)
  have hmem1 : MemLp (fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦
      if h : i = m then 0 else z ⟨i, h⟩) 2 γ := by
    by_cases hi : i = m
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; exact hmem ⟨i, hi⟩
  have hmem2 : MemLp (fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦
      if h : j = m then 0 else z ⟨j, h⟩) 2 γ := by
    by_cases hj : j = m
    · simp [hj]
    · simp only [hj, ↓reduceDIte]; exact hmem ⟨j, hj⟩
  exact hmem1.sub hmem2

end ExceedanceAndLp

/-! ### 3. Marginal CDF Continuity and Second-Order Regular Variation -/

section SecondOrderRegularVariation

section SingleLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every univariate marginal cumulative distribution function of `hueslerReissExpMeasure Γ` is
continuous on `ℝ`. -/
theorem continuous_cdf_hueslerReissExpMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (i : V) :
    Continuous (fun x : ℝ ↦ (hueslerReissExpMeasure Γ).real {y : V → ℝ | y i ≤ x}) := by
  let μi : Measure ℝ := (hueslerReissExpMeasure Γ).map (fun y ↦ y i)
  have : IsProbabilityMeasure (hueslerReissExpMeasure Γ) :=
    isProbabilityMeasure_hueslerReissExpMeasure hΓ
  have : IsProbabilityMeasure μi :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have : NullSingletonClass μi := ⟨fun x ↦ by
    let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y v ↦ Real.exp (y v)
    have hφ : Measurable φ := Measurable.of_eval fun v ↦
      Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton x),
      hueslerReissExpMeasure_def,
      Measure.map_apply hφ ((measurable_pi_apply i) (measurableSet_singleton x))]
    by_cases hx : 0 < x
    · have hpre : φ ⁻¹' ((fun y : V → ℝ ↦ y i) ⁻¹' {x}) =
          {z : EuclideanSpace ℝ V | z i = Real.log x} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hx]⟩
      rw [hpre]
      have hvol : (volume : Measure (EuclideanSpace ℝ V))
          {z : EuclideanSpace ℝ V | z i = Real.log x} = 0 := by
        have hpre2 : (hueslerReissShiftEquiv i) ⁻¹' ({Real.log x} ×ˢ Set.univ) =
            {z : EuclideanSpace ℝ V | z i = Real.log x} := by
          ext z; simp [hueslerReissShiftEquiv_apply]
        have hmset : MeasurableSet ({Real.log x} ×ˢ
            (Set.univ : Set (EuclideanSpace ℝ {j : V // j ≠ i}))) :=
          (measurableSet_singleton _).prod MeasurableSet.univ
        rw [← hpre2, (volume_preserving_hueslerReissShiftEquiv i).measure_preimage
            hmset.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_singleton, zero_mul]
      exact withDensity_absolutelyContinuous _ _ hvol
    · have hpre : φ ⁻¹' ((fun y : V → ℝ ↦ y i) ⁻¹' {x}) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, φ]
        exact fun h ↦ hx (h ▸ Real.exp_pos _)
      simp [hpre]⟩
  have hcdf : (fun x : ℝ ↦ (hueslerReissExpMeasure Γ).real {y : V → ℝ | y i ≤ x}) = cdf μi := by
    ext x
    exact (Measure.cdf_map _ _ (measurable_pi_apply i).aemeasurable x).symm
  rw [hcdf]
  exact Measure.continuous_cdf_of_noAtoms μi

private lemma hueslerReissMeasure_tail_lt_one [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) {i j : V} (hij : i ≠ j) :
    (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y i} < 1 := by
  have : IsProbabilityMeasure (hueslerReissExpMeasure Γ) :=
    isProbabilityMeasure_hueslerReissExpMeasure hΓ
  have : IsProbabilityMeasure (hueslerReissMeasure Γ) :=
    isProbabilityMeasure_hueslerReissMeasure hΓ
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y v ↦ Real.exp (y v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
  have hcompl : (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y i} =
      1 - (hueslerReissExpMeasure Γ).real {y : V → ℝ | y i ≤ 1} := by
    have hs : MeasurableSet {y : V → ℝ | y i ≤ 1} :=
      measurableSet_le (measurable_pi_apply i) measurable_const
    rw [show {y : V → ℝ | 1 < y i} = {y : V → ℝ | y i ≤ 1}ᶜ from by ext y; simp]
    rw [measureReal_compl hs, Measure.real, measure_univ, ENNReal.toReal_one]
  rw [hcompl]
  suffices hpos : 0 < (hueslerReissExpMeasure Γ).real {y : V → ℝ | y i ≤ 1} by linarith
  have hs_le : MeasurableSet {y : V → ℝ | y i ≤ 1} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  have hpre : φ ⁻¹' {y : V → ℝ | y i ≤ 1} = {z : EuclideanSpace ℝ V | z i ≤ 0} := by
    ext z; simp [φ, Real.exp_le_one_iff]
  rw [Measure.real, hueslerReissExpMeasure_def, Measure.map_apply hφ hs_le, hpre]
  let U : Set (EuclideanSpace ℝ V) := {z : EuclideanSpace ℝ V | z i < 0 ∧ 0 < z j}
  have hU_open : IsOpen U :=
    (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j))
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 fun k ↦ if k = j then 1 else -1, ?_⟩
    simp [U, hij]
  have hU_sub : U ⊆ {z : EuclideanSpace ℝ V | z i ≤ 0} := fun z hz ↦ hz.1.le
  have hU_supp : U ⊆ multivariateParetoSupport V := fun z hz ↦ ⟨j, hz.2⟩
  have hpos_U : 0 < hueslerReissMeasure Γ U := by
    by_contra h0
    have h0' : hueslerReissMeasure Γ U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hueslerReissMeasure_def, withDensity_apply _ hU_open.measurableSet,
      setLIntegral_eq_zero_iff hU_open.measurableSet (measurable_hueslerReissPDF Γ)] at h0'
    have hvol0 : volume U = 0 := by
      rw [ae_iff] at h0'
      refine measure_mono_null (fun z hz ↦ ?_) h0'
      simp only [Set.mem_ofPred_eq, not_imp]
      refine ⟨hz, ?_⟩
      rw [hueslerReissPDF_def, ENNReal.ofReal_eq_zero, not_le]
      exact hueslerReissPDFReal_pos_of_mem hΓ (hU_supp hz)
    exact hU_open.measure_ne_zero volume hU_ne hvol0
  have hle_le : hueslerReissMeasure Γ U ≤ hueslerReissMeasure Γ {z : EuclideanSpace ℝ V | z i ≤
    0} :=
    measure_mono hU_sub
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos_U hle_le).ne' (measure_ne_top _ _)

private lemma hueslerReissPDFReal_add_const [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) {c : ℝ} (hc : 0 ≤ c) {z : EuclideanSpace ℝ V}
    (hz : z ∈ multivariateParetoSupport V) :
    hueslerReissPDFReal Γ (z + WithLp.toLp 2 fun _ ↦ c) =
      Real.exp (-c) * hueslerReissPDFReal Γ z := by
  let cVec : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ c
  have hz' : z + cVec ∈ multivariateParetoSupport V := by
    rcases mem_multivariateParetoSupport.mp hz with ⟨k, hk⟩
    exact mem_multivariateParetoSupport.mpr ⟨k, by
      change 0 < z k + c; linarith⟩
  let Θ := hueslerReissPrecision Γ
  let μ := WithLp.toLp 2 (hueslerReissMean Γ)
  have hΘc : Θ.toEuclideanLin cVec = 0 := by
    ext v
    change (Θ.toEuclideanLin cVec).ofLp v = 0
    rw [toEuclideanLin_ofLp]
    change (Θ *ᵥ (fun _ ↦ c)) v = 0
    rw [show (fun _ : V ↦ c) = c • (fun _ : V ↦ (1 : ℝ)) from funext fun _ ↦ (mul_one c).symm,
      Matrix.mulVec_smul, hueslerReissPrecision_mulVec_ones, smul_zero, Pi.zero_apply]
  have hΘsymm : (Θ.toEuclideanLin).IsSymmetric := fun u w ↦ by
    rw [real_inner_comm, inner_toEuclideanLin_eq_sum, Finset.sum_comm, inner_toEuclideanLin_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Θ]
    rw [(isSymm_hueslerReissPrecision hΓ.symm).apply i j]
    ring
  have hquad : ⟪(z + cVec) - μ, Θ.toEuclideanLin ((z + cVec) - μ)⟫ =
      ⟪z - μ, Θ.toEuclideanLin (z - μ)⟫ := by
    have hsub : (z + cVec) - μ = (z - μ) + cVec := by abel
    rw [hsub, map_add, hΘc, add_zero, inner_add_left,
      show ⟪cVec, Θ.toEuclideanLin (z - μ)⟫ = ⟪Θ.toEuclideanLin cVec, z - μ⟫ from
        (hΘsymm cVec (z - μ)).symm, hΘc, inner_zero_left, add_zero]
  have hd : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, (z + cVec) i =
      ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, z i + c := by
    have hadd : ∑ i : V, (z + cVec) i = (∑ i : V, z i) + (Fintype.card V : ℝ) * c := by
      simp only [PiLp.add_apply, cVec, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [hadd, mul_add, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [hueslerReissPDFReal_def, hueslerReissPDFReal_def, hueslerReissUnnormDensity_def,
    hueslerReissUnnormDensity_def, Set.indicator_of_mem hz', Set.indicator_of_mem hz, hquad, hsum]
  rw [show -(1 / 2 : ℝ) * ⟪z - μ, Θ.toEuclideanLin (z - μ)⟫ -
      (((Fintype.card V : ℝ)⁻¹) * ∑ i : V, z i + c) =
      (-c) + (-(1 / 2 : ℝ) * ⟪z - μ, Θ.toEuclideanLin (z - μ)⟫ -
        ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, z i) by ring, Real.exp_add]
  ring

private lemma hueslerReissMeasure_shift_add_const [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) {c : ℝ} (hc : 0 ≤ c) {A : Set (EuclideanSpace ℝ V)}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ multivariateParetoSupport V) :
    hueslerReissMeasure Γ ((fun z : EuclideanSpace ℝ V ↦ z - WithLp.toLp 2 fun _ ↦ c) ⁻¹' A) =
      ENNReal.ofReal (Real.exp (-c)) * hueslerReissMeasure Γ A := by
  let cVec : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ c
  let B : Set (EuclideanSpace ℝ V) := (fun z ↦ z - cVec) ⁻¹' A
  have hB_meas : MeasurableSet B := hA_meas.preimage (measurable_id.sub measurable_const)
  rw [hueslerReissMeasure_def, withDensity_apply _ hB_meas, withDensity_apply _ hA_meas,
    ← lintegral_indicator hB_meas, ← lintegral_indicator hA_meas,
    ← lintegral_const_mul _ ((measurable_hueslerReissPDF Γ).indicator hA_meas)]
  have hpres : MeasurePreserving (fun z : EuclideanSpace ℝ V ↦ z + cVec) volume volume :=
    measurePreserving_add_right volume cVec
  conv_lhs =>
    rw [← hpres.map_eq, lintegral_map ((measurable_hueslerReissPDF Γ).indicator hB_meas)
      hpres.measurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A
  · have hzB : z + cVec ∈ B := by simp [B, cVec, hz]
    rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hz, hueslerReissPDF_def,
      hueslerReissPDF_def, show z + cVec = z + WithLp.toLp 2 fun _ ↦ c from rfl,
      hueslerReissPDFReal_add_const hΓ hc (hA_sub hz), ENNReal.ofReal_mul (Real.exp_pos _).le]
  · have hzB : z + cVec ∉ B := by simp [B, cVec, hz]
    simp only [Set.indicator_of_notMem hzB, Set.indicator_of_notMem hz, mul_zero]

private lemma hueslerReissMeasure_coord_le_neg_and_gt [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) {k m : V} (hkm : k ≠ m) {a b : ℝ} (hb : 0 ≤ b) :
    (hueslerReissMeasure Γ).real {z : EuclideanSpace ℝ V | z k ≤ a ∧ b < z m} ≤
      (hueslerReissMeasure Γ).real {z : EuclideanSpace ℝ V | b < z m} *
        Real.exp (a - b) * Real.exp (Γ k m) := by
  have : IsProbabilityMeasure (hueslerReissMeasure Γ) :=
    isProbabilityMeasure_hueslerReissMeasure hΓ
  let s : Set (EuclideanSpace ℝ V) := {z | b < z m}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ m).measurable
  let P : Measure (EuclideanSpace ℝ V) := (hueslerReissMeasure Γ)[| s]
  have hS_pos : (hueslerReissCondCov Γ m).PosDef := posDef_hueslerReissCondCov hΓ m
  let γ := multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)
  have hsnd : P.map (Prod.snd ∘ hueslerReissShiftEquiv m) = γ := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have : IsProbabilityMeasure ((expMeasure 1)[| Set.Ioi b]) := cond_isProbabilityMeasure (by
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos b]
      split_ifs; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    rw [← Measure.map_map measurable_snd (hueslerReissShiftEquiv m).measurable,
      map_shiftEquiv_cond_hueslerReissMeasure hΓ m hb, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hk_law : HasLaw (fun z : EuclideanSpace ℝ V ↦ z k - z m)
      (gaussianReal (-(1 / 2 : ℝ) * Γ k m)
        (hueslerReissCondCov Γ m ⟨k, hkm⟩ ⟨k, hkm⟩).toNNReal) P := by
    have hcomp : (fun z : EuclideanSpace ℝ V ↦ z k - z m) =
        (fun w : EuclideanSpace ℝ {j : V // j ≠ m} ↦ w ⟨k, hkm⟩) ∘
          (Prod.snd ∘ hueslerReissShiftEquiv m) := funext fun z ↦ by
      simp [hueslerReissShiftEquiv_apply]
    have hmp := (measurePreserving_eval_multivariateGaussian (μ := hueslerReissCondMean Γ m)
      hS_pos.posSemidef (i := ⟨k, hkm⟩)).comp
      (MeasurePreserving.mk (measurable_snd.comp (hueslerReissShiftEquiv m).measurable) hsnd)
    rw [← hcomp, hueslerReissCondMean_apply hΓ m ⟨k, hkm⟩] at hmp
    exact hmp.hasLaw
  have hneg_law : HasLaw (fun z : EuclideanSpace ℝ V ↦ -(z k - z m))
      (gaussianReal ((1 / 2 : ℝ) * Γ k m)
        (hueslerReissCondCov Γ m ⟨k, hkm⟩ ⟨k, hkm⟩).toNNReal) P := by
    have h1 := gaussianReal_neg hk_law
    rwa [neg_mul, neg_neg] at h1
  have hsub : {z : EuclideanSpace ℝ V | z k ≤ a ∧ b < z m} ⊆
      {z : EuclideanSpace ℝ V | z k - z m ≤ a - b} ∩ s := fun z ⟨hza, hzb⟩ ↦
    ⟨sub_le_sub hza hzb.le, hzb⟩
  have hcond_eq : (hueslerReissMeasure Γ).real ({z : EuclideanSpace ℝ V | z k - z m ≤ a - b} ∩ s) =
      (hueslerReissMeasure Γ).real s * P.real {z : EuclideanSpace ℝ V | z k - z m ≤ a - b} := by
    rw [Measure.real, Measure.real, Measure.real, Set.inter_comm,
      ← cond_mul_eq_inter hs {z : EuclideanSpace ℝ V | z k - z m ≤ a - b} (hueslerReissMeasure Γ),
      ENNReal.toReal_mul, mul_comm]
  have hmono : (hueslerReissMeasure Γ).real {z | z k ≤ a ∧ b < z m} ≤
      (hueslerReissMeasure Γ).real ({z | z k - z m ≤ a - b} ∩ s) :=
    measureReal_mono hsub
  have : IsProbabilityMeasure P :=
    cond_isProbabilityMeasure (hueslerReissMeasure_halfspace_pos hΓ m hb).1.ne'
  have hS_val : hueslerReissCondCov Γ m ⟨k, hkm⟩ ⟨k, hkm⟩ = Γ k m := by
    rw [hueslerReissCondCov_def, submatrix_compl_inv_apply hΓ m ⟨k, hkm⟩ ⟨k, hkm⟩,
      hΓ.diag_eq_zero k, sub_zero]
    dsimp only; ring
  have hS_nn : 0 ≤ hueslerReissCondCov Γ m ⟨k, hkm⟩ ⟨k, hkm⟩ :=
    hS_val ▸ hΓ.nonneg k m
  have h_int : Integrable (fun z : EuclideanSpace ℝ V ↦
      Real.exp (1 * (-(z k - z m)))) P := by
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (1 * x))
        (P.map (fun z : EuclideanSpace ℝ V ↦ -(z k - z m))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    refine (integrable_map_measure hg hneg_law.aemeasurable).mp ?_
    rw [hneg_law.map_eq]
    exact integrable_exp_mul_gaussianReal 1
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := fun z ↦ -(z k - z m))
    (b - a) zero_le_one h_int
  have hset_eq : {z : EuclideanSpace ℝ V | b - a ≤ -(z k - z m)} =
      {z : EuclideanSpace ℝ V | z k - z m ≤ a - b} := by
    ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset_eq, mgf_gaussianReal hneg_law 1] at hchernoff
  have hS_coe : ((hueslerReissCondCov Γ m ⟨k, hkm⟩ ⟨k, hkm⟩).toNNReal : ℝ) = Γ k m := by
    rw [Real.coe_toNNReal _ hS_nn, hS_val]
  rw [hS_coe] at hchernoff
  have hexp_eq : Real.exp (-1 * (b - a)) *
      Real.exp ((1 / 2 : ℝ) * Γ k m * 1 + Γ k m * 1 ^ 2 / 2) =
      Real.exp (a - b) * Real.exp (Γ k m) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_eq] at hchernoff
  have hmul := mul_le_mul_of_nonneg_left hchernoff
    (measureReal_nonneg (μ := hueslerReissMeasure Γ) (s := s))
  calc (hueslerReissMeasure Γ).real {z | z k ≤ a ∧ b < z m}
      ≤ (hueslerReissMeasure Γ).real ({z | z k - z m ≤ a - b} ∩ s) := hmono
    _ = (hueslerReissMeasure Γ).real s * P.real {z | z k - z m ≤ a - b} := hcond_eq
    _ ≤ (hueslerReissMeasure Γ).real s * (Real.exp (a - b) * Real.exp (Γ k m)) := hmul
    _ = (hueslerReissMeasure Γ).real s * Real.exp (a - b) * Real.exp (Γ k m) := by ring

/-- Every exponential-scale Hüsler–Reiss multivariate Pareto distribution `hueslerReissExpMeasure Γ`
satisfies `PaperLib.Statistics.IsSecondOrderRegularVariation` with exponent `ξ = 1`. -/
theorem isSecondOrderRegularVariation_hueslerReissExpMeasure [Nonempty V]
    {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    ∃ K : ℝ, 0 ≤ K ∧
      IsSecondOrderRegularVariation (hueslerReissExpMeasure Γ) id
        (fun i x ↦ (hueslerReissExpMeasure Γ).real {y : V → ℝ | y i ≤ x})
        (hueslerReissExpMeasure Γ) 1 K := by
  let ν := hueslerReissExpMeasure Γ
  let F : V → ℝ → ℝ := fun i x ↦ ν.real {y : V → ℝ | y i ≤ x}
  let v₀ : V := Classical.arbitrary V
  let p₀ : ℝ := ν.real {y : V → ℝ | 1 < y v₀}
  have hp₀_pos : 0 < p₀ := hueslerReissExpMeasure_exceedance_pos hΓ v₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_hueslerReissExpMeasure hΓ
  have hp₀_le : p₀ ≤ 1 := measureReal_le_one
  let K : ℝ := max (p₀⁻¹ ^ 2) (4 * Real.exp (∑ u : V, ∑ v : V, Γ u v) / p₀)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K, hK_nn, zero_lt_one, hK_nn, fun i ↦ continuous_cdf_hueslerReissExpMeasure hΓ i,
    fun _ _ ↦ rfl, fun i ↦ hueslerReissExpMeasure_exceedance_pos hΓ i, ?_⟩
  intro m S hm hS q hq x hx_nonroot hxm
  classical
  have hq_pos : 0 < q := hq.1
  rw [Real.rpow_one]
  change |q⁻¹ * ν.real {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} -
    tailLimitRatio ν m S x| ≤ K * q
  have hp₀_eq : ∀ u : V, ν.real {y : V → ℝ | 1 < y u} = p₀ := fun u ↦
    hueslerReissExpMeasure_exceedance_eq hΓ u v₀
  have hF_le_one : ∀ u : V, ∀ t : ℝ, F u t ≤ 1 := fun u t ↦ measureReal_le_one
  have hx_nn : ∀ v ∈ S, 0 ≤ x v := fun v hv ↦ by
    by_cases hvm : v = m
    · subst hvm; exact hxm.1
    · exact (hx_nonroot v hv hvm).1
  by_cases hzero : ∃ v ∈ S, x v = 0
  · rcases hzero with ⟨v₀', hv₀', hxv₀⟩
    have hA_empty : {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨v₀', hv₀', by simpa [hxv₀] using hF_le_one v₀' (y v₀')⟩
    rw [hA_empty, measureReal_empty, mul_zero,
      tailLimitRatio_of_nonpos ν m S ⟨v₀', hv₀', hxv₀.le⟩, sub_zero, abs_zero]
    positivity
  push Not at hzero
  have hx_pos : ∀ v ∈ S, 0 < x v := fun v hv ↦ lt_of_le_of_ne (hx_nn v hv) (hzero v hv).symm
  by_cases hq_gt : p₀ < q
  · have hlhs_nn : 0 ≤ q⁻¹ * ν.real {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} := by
      positivity
    have hlhs_le : q⁻¹ * ν.real {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} ≤ p₀⁻¹ := by
      calc q⁻¹ * ν.real _ ≤ q⁻¹ * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
        _ = q⁻¹ := mul_one _
        _ ≤ p₀⁻¹ := inv_anti₀ hp₀_pos hq_gt.le
    have hrhs_nn : 0 ≤ tailLimitRatio ν m S x := tailLimitRatio_nonneg ν m S x
    have hrhs_le : tailLimitRatio ν m S x ≤ p₀⁻¹ := by
      have h1 : tailLimitRatio ν m S x ≤ 1 :=
        tailLimitRatio_le_one ν m S x hm hxm.2 (measure_ne_top _ _)
      exact h1.trans ((one_le_inv₀ hp₀_pos).mpr hp₀_le)
    have habs : |q⁻¹ * ν.real {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} -
        tailLimitRatio ν m S x| ≤ p₀⁻¹ := by
      rw [abs_le]; constructor <;> linarith
    have hp₀_q : p₀⁻¹ ≤ p₀⁻¹ ^ 2 * q := by
      calc p₀⁻¹ = p₀⁻¹ * 1 := (mul_one _).symm
        _ = p₀⁻¹ * (p₀⁻¹ * p₀) := by rw [inv_mul_cancel₀ hp₀_pos.ne']
        _ ≤ p₀⁻¹ * (p₀⁻¹ * q) := by gcongr
        _ = p₀⁻¹ ^ 2 * q := by ring
    exact habs.trans (hp₀_q.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.1.le))
  have hq_le : q ≤ p₀ := not_lt.mp hq_gt
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun z v ↦ Real.exp (z v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable
  have hF_compl_tail : ∀ (u : V) {t : ℝ}, 1 ≤ t →
      F u t = 1 - p₀ / t := fun u {t} ht ↦ by
    have hpre : φ ⁻¹' {y : V → ℝ | t < y u} = {z : EuclideanSpace ℝ V | Real.log t < z u} := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ]
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      exact (Real.log_lt_iff_lt_exp ht_pos).symm
    have hs_gt : MeasurableSet {y : V → ℝ | t < y u} :=
      measurableSet_lt measurable_const (measurable_pi_apply u)
    have htail : ν.real {y : V → ℝ | t < y u} = p₀ / t := by
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
      rw [Measure.real, show ν = hueslerReissExpMeasure Γ from rfl, hueslerReissExpMeasure_def,
        Measure.map_apply hφ hs_gt, hpre, hueslerReissMeasure_halfspace_eq hΓ u hlog_nn]
      have hp0_eq_c : p₀ = (hueslerReissNormConst Γ)⁻¹ * hueslerReissSliceConst Γ u := by
        have hpre0 : φ ⁻¹' {y : V → ℝ | 1 < y u} = {z : EuclideanSpace ℝ V | 0 < z u} := by
          ext z; simp [φ, Real.one_lt_exp_iff]
        have hs0 : MeasurableSet {y : V → ℝ | 1 < y u} :=
          measurableSet_lt measurable_const (measurable_pi_apply u)
        rw [← hp₀_eq u, Measure.real, show ν = hueslerReissExpMeasure Γ from rfl,
          hueslerReissExpMeasure_def, Measure.map_apply hφ hs0, hpre0,
          hueslerReissMeasure_halfspace_eq hΓ u le_rfl]
        have hZ := hueslerReissNormConst_pos hΓ; have hC := hueslerReissSliceConst_pos hΓ u
        rw [neg_zero, Real.exp_zero, mul_one, ENNReal.toReal_ofReal (by positivity)]
      have hZ := hueslerReissNormConst_pos hΓ; have hC := hueslerReissSliceConst_pos hΓ u
      rw [ENNReal.toReal_ofReal (by positivity), Real.exp_neg, Real.exp_log ht_pos, hp0_eq_c]
      ring
    have hset : {y : V → ℝ | y u ≤ t} = {y : V → ℝ | t < y u}ᶜ := by ext y; simp
    rw [show F u t = ν.real {y : V → ℝ | y u ≤ t} from rfl, hset, measureReal_compl hs_gt,
      Measure.real, measure_univ, ENNReal.toReal_one, htail]
  have hF_gt_iff : ∀ (u : V) {r : ℝ}, 0 < r → r ≤ p₀ →
      {y : V → ℝ | 1 - r < F u (y u)} = {y : V → ℝ | p₀ / r < y u} := fun u {r} hr0 hrp ↦ by
    ext y
    simp only [Set.mem_ofPred_eq]
    have hF1 : F u 1 = 1 - p₀ := (hF_compl_tail u le_rfl).trans (by ring)
    have hmono : Monotone (F u) := by
      intro a b hab
      exact measureReal_mono (fun y hy ↦ le_trans hy hab)
    constructor
    · intro hlt
      have hy1 : 1 < y u := by
        by_contra hle
        have hFle : F u (y u) ≤ 1 - p₀ := (hmono (not_lt.mp hle)).trans_eq hF1
        linarith
      rw [hF_compl_tail u hy1.le] at hlt
      have hdiv : p₀ / y u < r := by linarith
      rw [div_lt_iff₀ hr0, mul_comm]
      exact (div_lt_iff₀ (zero_lt_one.trans hy1)).mp hdiv
    · intro hy_gt
      have h1_lt : 1 < y u := lt_of_le_of_lt ((one_le_div hr0).mpr hrp) hy_gt
      rw [hF_compl_tail u h1_lt.le]
      have hy_pos : 0 < y u := zero_lt_one.trans h1_lt
      have hmul : p₀ < r * y u := mul_comm (y u) r ▸ (div_lt_iff₀ hr0).mp hy_gt
      have hdiv : p₀ / y u < r := (div_lt_iff₀ hy_pos).mpr hmul
      linarith
  let b : V → Prop := fun v ↦ q * x v ≤ p₀
  let E1 : Set (V → ℝ) := {y | ∀ v ∈ S, 1 - q * x v < F v (y v)}
  let E1' : Set (V → ℝ) :=
    {y | (∀ v ∈ S.erase m, b v → 1 - q * x v < F v (y v)) ∧ 1 - q * x m < F m (y m)}
  let E2 : Set (V → ℝ) := {y | ∀ v ∈ S, (x v)⁻¹ < y v}
  let E2' : Set (V → ℝ) :=
    {y | (∀ v ∈ S.erase m, b v → (x v)⁻¹ < y v) ∧ (x m)⁻¹ < y m}
  have hscale : q⁻¹ * ν.real E1' = p₀⁻¹ * ν.real E2' := by
    let c : ℝ := Real.log (p₀ / q)
    have hc : 0 ≤ c := Real.log_nonneg ((one_le_div hq.1).mpr hq_le)
    have hexp_c : Real.exp c = p₀ / q := Real.exp_log (div_pos hp₀_pos hq.1)
    have hexp_neg_c : Real.exp (-c) = q / p₀ := by
      rw [Real.exp_neg, hexp_c, inv_div]
    let A : Set (EuclideanSpace ℝ V) :=
      {z | (∀ v ∈ S.erase m, b v → (x v)⁻¹ < Real.exp (z v)) ∧ (x m)⁻¹ < Real.exp (z m)}
    have hA_meas : MeasurableSet A := by
      change MeasurableSet (({z : EuclideanSpace ℝ V |
        ∀ v ∈ S.erase m, b v → (x v)⁻¹ < Real.exp (z v)}) ∩
          {z : EuclideanSpace ℝ V | (x m)⁻¹ < Real.exp (z m)})
      refine MeasurableSet.inter ?_ ?_
      · have hset : {z : EuclideanSpace ℝ V | ∀ v ∈ S.erase m, b v → (x v)⁻¹ < Real.exp (z v)} =
            ⋂ v ∈ S.erase m, {z : EuclideanSpace ℝ V | b v → (x v)⁻¹ < Real.exp (z v)} := by
          ext z; simp
        rw [hset]
        refine MeasurableSet.biInter (S.erase m).countable_toSet fun v _ ↦ ?_
        exact MeasurableSet.imp (MeasurableSet.const (b v))
          (measurableSet_lt measurable_const
            (Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ v).measurable))
      · exact measurableSet_lt measurable_const
          (Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ m).measurable)
    have hA_sub : A ⊆ multivariateParetoSupport V := fun z hz ↦ by
      refine mem_multivariateParetoSupport.mpr ⟨m, ?_⟩
      have h1_le : 1 ≤ (x m)⁻¹ := (one_le_inv₀ (hx_pos m hm)).mpr hxm.2
      exact Real.one_lt_exp_iff.mp (lt_of_le_of_lt h1_le hz.2)
    have hm_set : ∀ (u : V) {x_u : ℝ}, 0 < x_u → q * x_u ≤ p₀ →
        {y : V → ℝ | 1 - q * x_u < F u (y u)} = {y : V → ℝ | p₀ / (q * x_u) < y u} :=
      fun u {x_u} hxp hle ↦ hF_gt_iff u (mul_pos hq.1 hxp) hle
    have hE1'_pre : φ ⁻¹' E1' =
        (fun z : EuclideanSpace ℝ V ↦ z - WithLp.toLp 2 fun _ ↦ c) ⁻¹' A := by
      ext z
      have hq2 : q * x m ≤ p₀ := (mul_le_of_le_one_right hq.1.le hxm.2).trans hq_le
      have hFv : ∀ v ∈ S.erase m,
          b v → (1 - q * x v < F v (Real.exp (z v)) ↔ p₀ / (q * x v) < Real.exp (z v)) :=
        fun v hv hbv ↦ by
          have hvS : v ∈ S := Finset.mem_of_mem_erase hv
          simpa only [Set.mem_ofPred_eq, φ] using
            Set.ext_iff.mp (hm_set v (hx_pos v hvS) hbv) (φ z)
      have hFm : 1 - q * x m < F m (Real.exp (z m)) ↔ p₀ / (q * x m) < Real.exp (z m) := by
        simpa only [Set.mem_ofPred_eq, φ] using Set.ext_iff.mp (hm_set m (hx_pos m hm) hq2) (φ z)
      have hexp_shift : ∀ (v : V) (r : ℝ),
          (r⁻¹ < Real.exp (z v - c) ↔ p₀ / (q * r) < Real.exp (z v)) := fun v r ↦ by
        rw [Real.exp_sub, hexp_c, lt_div_iff₀ (div_pos hp₀_pos hq.1)]
        have hr_eq : r⁻¹ * (p₀ / q) = p₀ / (q * r) := by ring
        rw [hr_eq]
      simp only [Set.mem_preimage, E1', A, Set.mem_ofPred_eq, φ, PiLp.sub_apply]
      refine ⟨fun ⟨h0, hm0⟩ ↦ ⟨fun v hv hbv ↦
          (hexp_shift v (x v)).mpr ((hFv v hv hbv).mp (h0 v hv hbv)),
          (hexp_shift m (x m)).mpr (hFm.mp hm0)⟩,
        fun ⟨h0, hm0⟩ ↦ ⟨fun v hv hbv ↦
          (hFv v hv hbv).mpr ((hexp_shift v (x v)).mp (h0 v hv hbv)),
          hFm.mpr ((hexp_shift m (x m)).mp hm0)⟩⟩
    have hE2'_pre : φ ⁻¹' E2' = A := rfl
    have hE1'_meas : MeasurableSet E1' := by
      change MeasurableSet (({y : V → ℝ |
        ∀ v ∈ S.erase m, b v → 1 - q * x v < F v (y v)}) ∩
          {y : V → ℝ | 1 - q * x m < F m (y m)})
      refine MeasurableSet.inter ?_ ?_
      · have hset : {y : V → ℝ | ∀ v ∈ S.erase m, b v → 1 - q * x v < F v (y v)} =
            ⋂ v ∈ S.erase m, {y : V → ℝ | b v → 1 - q * x v < F v (y v)} := by
          ext y; simp
        rw [hset]
        refine MeasurableSet.biInter (S.erase m).countable_toSet fun v _ ↦ ?_
        exact MeasurableSet.imp (MeasurableSet.const (b v))
          (measurableSet_lt measurable_const
            ((continuous_cdf_hueslerReissExpMeasure hΓ v).measurable.comp (measurable_pi_apply v)))
      · exact measurableSet_lt measurable_const
          ((continuous_cdf_hueslerReissExpMeasure hΓ m).measurable.comp (measurable_pi_apply m))
    have hE2'_meas : MeasurableSet E2' := by
      change MeasurableSet (({y : V → ℝ | ∀ v ∈ S.erase m, b v → (x v)⁻¹ < y v}) ∩
          {y : V → ℝ | (x m)⁻¹ < y m})
      refine MeasurableSet.inter ?_ ?_
      · have hset : {y : V → ℝ | ∀ v ∈ S.erase m, b v → (x v)⁻¹ < y v} =
            ⋂ v ∈ S.erase m, {y : V → ℝ | b v → (x v)⁻¹ < y v} := by
          ext y; simp
        rw [hset]
        refine MeasurableSet.biInter (S.erase m).countable_toSet fun v _ ↦ ?_
        exact MeasurableSet.imp (MeasurableSet.const (b v))
          (measurableSet_lt measurable_const (measurable_pi_apply v))
      · exact measurableSet_lt measurable_const (measurable_pi_apply m)
    have hE1'_eq : ν E1' = ENNReal.ofReal (q / p₀) * ν E2' := by
      rw [show ν = hueslerReissExpMeasure Γ from rfl, hueslerReissExpMeasure_def,
        Measure.map_apply hφ hE1'_meas, Measure.map_apply hφ hE2'_meas, hE1'_pre, hE2'_pre,
        hueslerReissMeasure_shift_add_const hΓ hc hA_meas hA_sub, hexp_neg_c]
    have hreal : ν.real E1' = (q / p₀) * ν.real E2' := by
      rw [Measure.real, Measure.real, hE1'_eq, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_pos hq.1 hp₀_pos).le]
    rw [hreal]; field_simp [hq.1.ne', hp₀_pos.ne']
  let S_sum : ℝ := ∑ u : V, ∑ v : V, Γ u v
  have hΓ_le_sum : ∀ u v : V, Γ u v ≤ S_sum := fun u v ↦ by
    have hrow : Γ u v ≤ ∑ w : V, Γ u w :=
      Finset.single_le_sum (fun w _ ↦ hΓ.nonneg u w) (Finset.mem_univ v)
    have hcol : (∑ w : V, Γ u w) ≤ ∑ a : V, ∑ w : V, Γ a w :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun w _ ↦ hΓ.nonneg a w)
        (Finset.mem_univ u)
    exact hrow.trans hcol
  have hc_nn : 0 ≤ Real.log (p₀ / q) := Real.log_nonneg ((one_le_div hq.1).mpr hq_le)
  have hexp_c : Real.exp (Real.log (p₀ / q)) = p₀ / q := Real.exp_log (div_pos hp₀_pos hq.1)
  have hexp_neg_c : Real.exp (-Real.log (p₀ / q)) = q / p₀ := by
    rw [Real.exp_neg, hexp_c, inv_div]
  have hlog_tail : (hueslerReissMeasure Γ).real {z : EuclideanSpace ℝ V | Real.log (p₀ / q) < z m} =
      q := by
    have hZ := hueslerReissNormConst_pos hΓ; have hC := hueslerReissSliceConst_pos hΓ m
    have hp0_eq_c : p₀ = (hueslerReissNormConst Γ)⁻¹ * hueslerReissSliceConst Γ m := by
      have hpre0 : φ ⁻¹' {y : V → ℝ | 1 < y m} = {z : EuclideanSpace ℝ V | 0 < z m} := by
        ext z; simp [φ, Real.one_lt_exp_iff]
      have hs0 : MeasurableSet {y : V → ℝ | 1 < y m} :=
        measurableSet_lt measurable_const (measurable_pi_apply m)
      rw [← hp₀_eq m, Measure.real, show ν = hueslerReissExpMeasure Γ from rfl,
        hueslerReissExpMeasure_def, Measure.map_apply hφ hs0, hpre0,
        hueslerReissMeasure_halfspace_eq hΓ m le_rfl]
      rw [neg_zero, Real.exp_zero, mul_one, ENNReal.toReal_ofReal (by positivity)]
    rw [Measure.real, hueslerReissMeasure_halfspace_eq hΓ m hc_nn,
      ENNReal.toReal_ofReal (by positivity), hexp_neg_c, ← mul_assoc, ← hp0_eq_c]
    field_simp [hp₀_pos.ne']
  have hE1_tail_bound : ∀ (u : V), u ≠ m →
      q⁻¹ * ν.real {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} ≤
        Real.exp S_sum / p₀ * q := fun u hum ↦ by
    have hpre : φ ⁻¹' {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} =
        {z : EuclideanSpace ℝ V | z u ≤ 0 ∧ Real.log (p₀ / q) < z m} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Real.exp_le_one_iff]
      exact and_congr_right fun _ ↦ (Real.log_lt_iff_lt_exp (div_pos hp₀_pos hq.1)).symm
    have hs_meas : MeasurableSet {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} :=
      (measurableSet_le (measurable_pi_apply u) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_pi_apply m))
    have hreal_eq : ν.real {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} =
        (hueslerReissMeasure Γ).real {z : EuclideanSpace ℝ V | z u ≤ 0 ∧
          Real.log (p₀ / q) < z m} := by
      rw [Measure.real, Measure.real, show ν = hueslerReissExpMeasure Γ from rfl,
        hueslerReissExpMeasure_def, Measure.map_apply hφ hs_meas, hpre]
    have hbound := hueslerReissMeasure_coord_le_neg_and_gt hΓ hum (a := 0) hc_nn
    rw [zero_sub, hexp_neg_c, hlog_tail] at hbound
    rw [hreal_eq]
    have hexp_le : Real.exp (Γ u m) ≤ Real.exp S_sum := Real.exp_le_exp.mpr (hΓ_le_sum u m)
    calc q⁻¹ * (hueslerReissMeasure Γ).real {z | z u ≤ 0 ∧ Real.log (p₀ / q) < z m}
        ≤ q⁻¹ * (q * (q / p₀) * Real.exp (Γ u m)) := by gcongr
      _ = Real.exp (Γ u m) / p₀ * q := by field_simp [hq.1.ne', hp₀_pos.ne']
      _ ≤ Real.exp S_sum / p₀ * q := by gcongr
  have hreal_biUnion_le : ∀ (T : Finset V) (g : V → Set (V → ℝ)),
      ν.real (⋃ u ∈ T, g u) ≤ ∑ u ∈ T, ν.real (g u) := fun T g ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
  have hcard_erase : ((S.erase m).card : ℝ) ≤ 2 := by
    have hle : (S.erase m).card ≤ 2 := by
      have hc := Finset.card_erase_of_mem hm
      omega
    exact_mod_cast hle
  have hE1_diff : |q⁻¹ * ν.real E1 - q⁻¹ * ν.real E1'| ≤
      2 * (Real.exp S_sum / p₀) * q := by
    have hsub : E1 ⊆ E1' := fun y hy ↦
      ⟨fun v hv _ ↦ hy v (Finset.mem_of_mem_erase hv), hy m hm⟩
    have hle : ν.real E1 ≤ ν.real E1' := measureReal_mono hsub
    have hdiff_sub : E1' \ E1 ⊆
        ⋃ u ∈ S.erase m, if ¬ b u then {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} else ∅ := by
      intro y ⟨⟨h0', hm'⟩, hnot⟩
      have hqm : p₀ / q < y m := by
        have hq2 : q * x m ≤ p₀ := (mul_le_of_le_one_right hq.1.le hxm.2).trans hq_le
        have h2y := (Set.ext_iff.mp (hF_gt_iff m (mul_pos hq.1 (hx_pos m hm)) hq2) y).mp hm'
        have hdiv : p₀ / q ≤ p₀ / (q * x m) :=
          div_le_div_of_nonneg_left hp₀_pos.le (mul_pos hq.1 (hx_pos m hm))
            (mul_le_of_le_one_right hq.1.le hxm.2)
        exact lt_of_le_of_lt hdiv h2y
      simp only [E1, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      rcases hnot with ⟨u, huS, hF_le⟩
      have hum : u ≠ m := fun h ↦ by subst h; exact not_le_of_gt hm' hF_le
      have hu_er : u ∈ S.erase m := Finset.mem_erase.mpr ⟨hum, huS⟩
      have hbu : ¬ b u := fun hbu ↦ not_le_of_gt (h0' u hu_er hbu) hF_le
      refine Set.mem_iUnion₂.mpr ⟨u, hu_er, ?_⟩
      simp only [hbu, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      have hFu_le : F u (y u) ≤ 1 - p₀ := by
        have : p₀ < q * x u := not_le.mp hbu
        linarith
      have hyu : y u ≤ 1 := by
        by_contra hy_gt
        rw [hF_compl_tail u (not_le.mp hy_gt).le] at hFu_le
        have : p₀ / y u < p₀ := div_lt_self hp₀_pos (not_le.mp hy_gt)
        linarith
      exact ⟨hyu, hqm⟩
    have hdiff_le : ν.real E1' - ν.real E1 ≤ ν.real (E1' \ E1) := by
      have h1 : E1' ⊆ E1 ∪ (E1' \ E1) := fun y hy ↦ by
        by_cases h : y ∈ E1
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      linarith [measureReal_mono (μ := ν) h1, measureReal_union_le (μ := ν) E1 (E1' \ E1)]
    have hterm : ∀ u ∈ S.erase m,
        q⁻¹ * ν.real (if ¬ b u then {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} else ∅) ≤
          Real.exp S_sum / p₀ * q := fun u hu ↦ by
      by_cases hbu : b u
      · simp only [hbu, not_true_eq_false, ↓reduceIte, measureReal_empty, mul_zero]; positivity
      · simp only [hbu, not_false_eq_true, ↓reduceIte]
        exact hE1_tail_bound u (Finset.ne_of_mem_erase hu)
    have hsum_le :
        q⁻¹ * ∑ u ∈ S.erase m,
            ν.real (if ¬ b u then {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} else ∅) ≤
          2 * (Real.exp S_sum / p₀) * q := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ S.erase m,
              q⁻¹ * ν.real (if ¬ b u then {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} else ∅)
          ≤ ∑ _u ∈ S.erase m, (Real.exp S_sum / p₀ * q) := Finset.sum_le_sum hterm
        _ = ((S.erase m).card : ℝ) * (Real.exp S_sum / p₀ * q) := by simp
        _ ≤ 2 * (Real.exp S_sum / p₀ * q) := by
          exact mul_le_mul_of_nonneg_right hcard_erase (by positivity)
        _ = 2 * (Real.exp S_sum / p₀) * q := by ring
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle (by positivity))), neg_sub]
    calc q⁻¹ * ν.real E1' - q⁻¹ * ν.real E1
        = q⁻¹ * (ν.real E1' - ν.real E1) := by ring
      _ ≤ q⁻¹ * ν.real (E1' \ E1) := by gcongr
      _ ≤ q⁻¹ * ν.real
            (⋃ u ∈ S.erase m, if ¬ b u then {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} else ∅) := by
          exact mul_le_mul_of_nonneg_left
            (measureReal_mono hdiff_sub (measure_ne_top ν _)) (by positivity)
      _ ≤ q⁻¹ * ∑ u ∈ S.erase m,
            ν.real (if ¬ b u then {y : V → ℝ | y u ≤ 1 ∧ p₀ / q < y m} else ∅) := by
          gcongr; exact hreal_biUnion_le (S.erase m) _
      _ ≤ 2 * (Real.exp S_sum / p₀) * q := hsum_le
  have hE2_tail_bound : ∀ (u : V), u ≠ m →
      p₀⁻¹ * ν.real {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} ≤
        Real.exp S_sum / p₀ * q := fun u hum ↦ by
    have hpre : φ ⁻¹' {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} =
        {z : EuclideanSpace ℝ V | z u ≤ -Real.log (p₀ / q) ∧ 0 < z m} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Real.one_lt_exp_iff]
      refine and_congr_left fun _ ↦ ?_
      rw [← hexp_neg_c, Real.exp_le_exp]
    have hs_meas : MeasurableSet {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} :=
      (measurableSet_le (measurable_pi_apply u) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_pi_apply m))
    have hreal_eq : ν.real {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} =
        (hueslerReissMeasure Γ).real
          {z : EuclideanSpace ℝ V | z u ≤ -Real.log (p₀ / q) ∧ 0 < z m} := by
      rw [Measure.real, Measure.real, show ν = hueslerReissExpMeasure Γ from rfl,
        hueslerReissExpMeasure_def, Measure.map_apply hφ hs_meas, hpre]
    have hlog_0 : (hueslerReissMeasure Γ).real {z : EuclideanSpace ℝ V | 0 < z m} = p₀ := by
      have hpre0 : φ ⁻¹' {y : V → ℝ | 1 < y m} = {z : EuclideanSpace ℝ V | 0 < z m} := by
        ext z; simp [φ, Real.one_lt_exp_iff]
      have hs0 : MeasurableSet {y : V → ℝ | 1 < y m} :=
        measurableSet_lt measurable_const (measurable_pi_apply m)
      rw [← hp₀_eq m, Measure.real, Measure.real, show ν = hueslerReissExpMeasure Γ from rfl,
        hueslerReissExpMeasure_def, Measure.map_apply hφ hs0, hpre0]
    have hbound := hueslerReissMeasure_coord_le_neg_and_gt hΓ hum (a := -Real.log (p₀ / q)) le_rfl
    rw [sub_zero, hexp_neg_c, hlog_0] at hbound
    rw [hreal_eq]
    have hexp_le : Real.exp (Γ u m) ≤ Real.exp S_sum := Real.exp_le_exp.mpr (hΓ_le_sum u m)
    calc p₀⁻¹ * (hueslerReissMeasure Γ).real {z | z u ≤ -Real.log (p₀ / q) ∧ 0 < z m}
        ≤ p₀⁻¹ * (p₀ * (q / p₀) * Real.exp (Γ u m)) := by gcongr
      _ = Real.exp (Γ u m) / p₀ * q := by field_simp [hp₀_pos.ne']
      _ ≤ Real.exp S_sum / p₀ * q := by gcongr
  have hE2_diff : |p₀⁻¹ * ν.real E2' - p₀⁻¹ * ν.real E2| ≤
      2 * (Real.exp S_sum / p₀) * q := by
    have hsub : E2 ⊆ E2' := fun y hy ↦
      ⟨fun v hv _ ↦ hy v (Finset.mem_of_mem_erase hv), hy m hm⟩
    have hle : ν.real E2 ≤ ν.real E2' := measureReal_mono hsub
    have hdiff_sub : E2' \ E2 ⊆
        ⋃ u ∈ S.erase m, if ¬ b u then {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} else ∅ := by
      intro y ⟨⟨h0', hm'⟩, hnot⟩
      have hym : 1 < y m := lt_of_le_of_lt ((one_le_inv₀ (hx_pos m hm)).mpr hxm.2) hm'
      simp only [E2, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      rcases hnot with ⟨u, huS, hyu_le⟩
      have hum : u ≠ m := fun h ↦ by subst h; exact not_le_of_gt hm' hyu_le
      have hu_er : u ∈ S.erase m := Finset.mem_erase.mpr ⟨hum, huS⟩
      have hbu : ¬ b u := fun hbu ↦ not_le_of_gt (h0' u hu_er hbu) hyu_le
      refine Set.mem_iUnion₂.mpr ⟨u, hu_er, ?_⟩
      simp only [hbu, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      have hlt : p₀ < q * x u := not_le.mp hbu
      have hinv : (x u)⁻¹ ≤ q / p₀ := by
        rw [inv_le_iff_one_le_mul₀ (hx_pos u huS)]
        calc (1 : ℝ) ≤ (q * x u) / p₀ := ((one_lt_div hp₀_pos).mpr hlt).le
          _ = q / p₀ * x u := by ring
      exact ⟨hyu_le.trans hinv, hym⟩
    have hdiff_le : ν.real E2' - ν.real E2 ≤ ν.real (E2' \ E2) := by
      have h1 : E2' ⊆ E2 ∪ (E2' \ E2) := fun y hy ↦ by
        by_cases h : y ∈ E2
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      linarith [measureReal_mono (μ := ν) h1, measureReal_union_le (μ := ν) E2 (E2' \ E2)]
    have hterm : ∀ u ∈ S.erase m,
        p₀⁻¹ * ν.real (if ¬ b u then {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} else ∅) ≤
          Real.exp S_sum / p₀ * q := fun u hu ↦ by
      by_cases hbu : b u
      · simp only [hbu, not_true_eq_false, ↓reduceIte, measureReal_empty, mul_zero]; positivity
      · simp only [hbu, not_false_eq_true, ↓reduceIte]
        exact hE2_tail_bound u (Finset.ne_of_mem_erase hu)
    have hsum_le :
        p₀⁻¹ * ∑ u ∈ S.erase m,
            ν.real (if ¬ b u then {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} else ∅) ≤
          2 * (Real.exp S_sum / p₀) * q := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ S.erase m,
              p₀⁻¹ * ν.real (if ¬ b u then {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} else ∅)
          ≤ ∑ _u ∈ S.erase m, (Real.exp S_sum / p₀ * q) := Finset.sum_le_sum hterm
        _ = ((S.erase m).card : ℝ) * (Real.exp S_sum / p₀ * q) := by simp
        _ ≤ 2 * (Real.exp S_sum / p₀ * q) :=
          mul_le_mul_of_nonneg_right hcard_erase (by positivity)
        _ = 2 * (Real.exp S_sum / p₀) * q := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle (by positivity)))]
    calc p₀⁻¹ * ν.real E2' - p₀⁻¹ * ν.real E2
        = p₀⁻¹ * (ν.real E2' - ν.real E2) := by ring
      _ ≤ p₀⁻¹ * ν.real (E2' \ E2) := by gcongr
      _ ≤ p₀⁻¹ * ν.real
            (⋃ u ∈ S.erase m, if ¬ b u then {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} else ∅) := by
          exact mul_le_mul_of_nonneg_left
            (measureReal_mono hdiff_sub (measure_ne_top ν _)) (by positivity)
      _ ≤ p₀⁻¹ * ∑ u ∈ S.erase m,
            ν.real (if ¬ b u then {y : V → ℝ | y u ≤ q / p₀ ∧ 1 < y m} else ∅) := by
          gcongr; exact hreal_biUnion_le (S.erase m) _
      _ ≤ 2 * (Real.exp S_sum / p₀) * q := hsum_le
  have htail_eq : tailLimitRatio ν m S x = p₀⁻¹ * ν.real E2 := by
    rw [tailLimitRatio_of_pos ν m S hx_pos, hp₀_eq m, div_eq_inv_mul, mul_comm]
  rw [htail_eq]
  have htri : |q⁻¹ * ν.real E1 - p₀⁻¹ * ν.real E2| ≤
      |q⁻¹ * ν.real E1 - q⁻¹ * ν.real E1'| + |p₀⁻¹ * ν.real E2' - p₀⁻¹ * ν.real E2| := by
    calc |q⁻¹ * ν.real E1 - p₀⁻¹ * ν.real E2|
        = |(q⁻¹ * ν.real E1 - q⁻¹ * ν.real E1') + (p₀⁻¹ * ν.real E2' - p₀⁻¹ * ν.real E2)| := by
          congr 1; rw [hscale]; ring
      _ ≤ |q⁻¹ * ν.real E1 - q⁻¹ * ν.real E1'| + |p₀⁻¹ * ν.real E2' - p₀⁻¹ * ν.real E2| :=
          abs_add_le _ _
  calc |q⁻¹ * ν.real E1 - p₀⁻¹ * ν.real E2|
      ≤ 2 * (Real.exp S_sum / p₀) * q + 2 * (Real.exp S_sum / p₀) * q :=
        htri.trans (add_le_add hE1_diff hE2_diff)
    _ = (4 * Real.exp S_sum / p₀) * q := by ring
    _ ≤ K * q := mul_le_mul_of_nonneg_right (le_max_right _ _) hq.1.le

end SingleLaw

section IidProcess

universe u

/-- Existence of a genuine i.i.d. stochastic process `(Ω, μ, X)` distributed as
`hueslerReissExpMeasure Γ` satisfying all population and second-order regular variation assumptions
(`IsProbabilityMeasure`, `Measurable`, `iIndepFun`, identical distributions,
`IsSecondOrderRegularVariation` with `ξ = 1`, positive support, uniform marginal exceedance
probabilities, square-integrable conditional log-differences, and population variogram `Γ`). -/
theorem exists_iid_isSecondOrderRegularVariation_hueslerReissExpMeasure
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → V → ℝ)
      (F : V → ℝ → ℝ) (K : ℝ),
      IsProbabilityMeasure μ ∧
      (∀ t : ℕ, Measurable (X t)) ∧
      iIndepFun X μ ∧
      (∀ t : ℕ, μ.map (X t) = μ.map (X 0)) ∧
      0 ≤ K ∧
      IsSecondOrderRegularVariation μ (X 0) F (hueslerReissExpMeasure Γ) 1 K ∧
      (∀ᵐ y ∂(hueslerReissExpMeasure Γ), ∀ i : V, 0 < y i) ∧
      (∀ i j : V, (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y i} =
        (hueslerReissExpMeasure Γ).real {y : V → ℝ | 1 < y j}) ∧
      (∀ i j m : V, MemLp (fun y : V → ℝ ↦ Real.log (y i) - Real.log (y j)) 2
        ((hueslerReissExpMeasure Γ)[| {y : V → ℝ | 1 < y m}])) ∧
      Γ = extremalVariogram (hueslerReissExpMeasure Γ) := by
  let ν := hueslerReissExpMeasure Γ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_hueslerReissExpMeasure hΓ
  let Ω : Type u := ℕ → (V → ℝ)
  let mΩ : MeasurableSpace Ω := MeasurableSpace.pi
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → Ω → V → ℝ := fun t ω ↦ ω t
  let F : V → ℝ → ℝ := fun i x ↦ ν.real {y : V → ℝ | y i ≤ x}
  obtain ⟨K, hK_nn, hsorv_ν⟩ := isSecondOrderRegularVariation_hueslerReissExpMeasure hΓ
  have hX_meas : ∀ t : ℕ, Measurable (X t) := fun t ↦ measurable_pi_apply t
  have hind : iIndepFun X μ := ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hmap : ∀ t : ℕ, μ.map (X t) = ν := fun t ↦ Measure.infinitePi_map_eval _ t
  have hident : ∀ t : ℕ, μ.map (X t) = μ.map (X 0) := fun t ↦ (hmap t).trans (hmap 0).symm
  have hsorv_X : IsSecondOrderRegularVariation μ (X 0) F ν 1 K := by
    rcases hsorv_ν with ⟨hξ, hK, hcont, _hF, hν, hbound⟩
    refine ⟨hξ, hK, hcont, fun i x ↦ ?_, hν, fun m S hm hS q hq x hx_nonroot hxm ↦ ?_⟩
    · rw [show F i x = ν.real {y : V → ℝ | y i ≤ x} from rfl,
        show {ω : Ω | X 0 ω i ≤ x} = (X 0) ⁻¹' {y : V → ℝ | y i ≤ x} from rfl,
        Measure.real, Measure.real, ← hmap 0,
        Measure.map_apply (hX_meas 0) (measurableSet_le (measurable_pi_apply i) measurable_const)]
    · have hs : MeasurableSet {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} := by
        have hset : {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} =
            ⋂ v ∈ S, {y : V → ℝ | 1 - q * x v < F v (y v)} := by
          ext y; simp
        rw [hset]
        exact MeasurableSet.biInter S.countable_toSet fun v _ ↦
          measurableSet_lt measurable_const ((hcont v).measurable.comp (measurable_pi_apply v))
      have hev : {ω : Ω | ∀ v ∈ S, 1 - q * x v < F v (X 0 ω v)} =
          (X 0) ⁻¹' {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} := rfl
      have hm_eq : μ.real {ω : Ω | ∀ v ∈ S, 1 - q * x v < F v (X 0 ω v)} =
          ν.real {y : V → ℝ | ∀ v ∈ S, 1 - q * x v < F v (y v)} := by
        rw [hev, Measure.real, Measure.real, ← hmap 0, Measure.map_apply (hX_meas 0) hs]
      rw [hm_eq]
      exact hbound m S hm hS q hq x hx_nonroot hxm
  refine ⟨Ω, mΩ, μ, X, F, K, inferInstance, hX_meas, hind, hident, hK_nn, hsorv_X,
    ae_pos_hueslerReissExpMeasure Γ, hueslerReissExpMeasure_exceedance_eq hΓ,
    memLp_log_sub_hueslerReissExpMeasure hΓ, (extremalVariogram_hueslerReissExpMeasure hΓ).symm⟩

end IidProcess

end SecondOrderRegularVariation

end ProbabilityTheory

end
