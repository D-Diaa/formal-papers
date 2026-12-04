/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.OperatorScaling.BlowupRank
public import PaperLib.LinearAlgebra.OperatorScaling.CapacityContinuity

/-!
# Shrunk Subspaces, Integral Capacity Lower Bounds, Null-Cones, and Bit-Complexity Continuity

Unifies the algebraic theory of shrunk subspaces and bounded integer Kronecker blow-ups with the
analytic theory of operator capacity, left-right $\mathrm{SL}_n(\mathbb{C})$ null-cones, and
spectral perturbation stability:
- Equivalence between $c$-rank-decreasing completely positive maps and $c$-shrunk subspaces of both
  $A$ and $A^\dagger$ (`\label{thm:la-opscaling-rank-lift}(1)`).
- Exponential capacity lower bounds $\mathrm{cap}(T_A) \ge n^{-2 n}$ and
  $\mathrm{cap}(T_R) \ge \exp(-4 n \ln(M m n))$ for rank-non-decreasing integer Kraus operators
  (`\label{thm:la-opscaling-cap-lb}(2)`), together with dimension-controlled rational capacity lower
  bounds independent of the number of Kraus operators.
- Complete equivalence over $\mathbb{C}$ between rank-decreasing Kraus maps, shrunk subspaces,
  vanishing capacity $\mathrm{cap}(T_A) = 0$, membership in the left-right
  $\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$ null-cone, and vanishing of all
  Kronecker blow-up determinants (`\label{thm:la-opscaling-cap-lb}(3)`).
- Explicit polynomial continuity of operator capacity for bit-bounded rational Kraus tuples under
  arbitrary complex perturbations (`\label{thm:la-opscaling-stability}(3)`).

## Main declarations

- `isCRankDecreasingKraus_iff_hasCShrunkSubspace`, `hasCShrunkSubspace_dualKraus_iff`,
  `isCRankDecreasingKraus_iff_hasCShrunkSubspace_dualKraus`,
  `isRankDecreasingKraus_iff_hasShrunkSubspace`, `operatorCapacity_ge_of_intKraus`,
  `operatorCapacity_rightNormalize_ge_exp`,
  `operatorCapacity_eq_zero_iff_isRankDecreasingKraus`,
  `inLeftRightNullCone_iff_isRankDecreasingKraus`,
  `inLeftRightNullCone_iff_inAlgLeftRightNullCone`,
  `inAlgLeftRightNullCone_iff_hasShrunkSubspace`.
-/

@[expose] public section

open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section RankDecreasingAndShrunkSubspaces

/-- **Equivalence of `c`-Rank-Decreasing Kraus Maps and `c`-Shrunk Subspaces**: over `ℂ`, `T_A`
is `c`-rank-decreasing if and only if
`A` admits a `c`-shrunk subspace. -/
theorem isCRankDecreasingKraus_iff_hasCShrunkSubspace {ι n : Type*} [Fintype ι] [Fintype n]
    (c : ℕ) (A : ι → Matrix n n ℂ) :
    IsCRankDecreasingKraus c A ↔ HasCShrunkSubspace c A := by
  rw [isCRankDecreasingKraus_iff_exists_subspace, hasCShrunkSubspace_def]
  refine ⟨fun ⟨U, hdim⟩ ↦ ⟨U, (isCShrunkSubspace_def c A U).mpr
    ⟨⨆ i : ι, Submodule.map (A i).mulVecLin U,
      fun i ↦ le_iSup (fun j : ι ↦ Submodule.map (A j).mulVecLin U) i, hdim⟩⟩, ?_⟩
  rintro ⟨U, hU⟩
  obtain ⟨W, hUW, hdim⟩ := (isCShrunkSubspace_def c A U).mp hU
  have hmono : Module.finrank ℂ ↥(⨆ i : ι, Submodule.map (A i).mulVecLin U) ≤
      Module.finrank ℂ W := Submodule.finrank_mono (iSup_le hUW)
  exact ⟨U, by omega⟩

/-- Dual invariance of `c`-shrunk subspaces over `ℂ`:
`dualKraus A` admits a `c`-shrunk subspace if and only if `A` admits a `c`-shrunk subspace. -/
theorem hasCShrunkSubspace_dualKraus_iff {ι n : Type*} [Finite ι] [Fintype n]
    (c : ℕ) (A : ι → Matrix n n ℂ) :
    HasCShrunkSubspace c (dualKraus A) ↔ HasCShrunkSubspace c A := by
  cases nonempty_fintype ι
  rw [← isCRankDecreasingKraus_iff_hasCShrunkSubspace,
    ← isCRankDecreasingKraus_iff_hasCShrunkSubspace, isCRankDecreasingKraus_dualKraus_iff]

/-- Equivalence of `c`-rank-decreasing Kraus maps and `c`-shrunk subspaces of the dual tuple
`dualKraus A`. -/
theorem isCRankDecreasingKraus_iff_hasCShrunkSubspace_dualKraus {ι n : Type*}
    [Fintype ι] [Fintype n] (c : ℕ) (A : ι → Matrix n n ℂ) :
    IsCRankDecreasingKraus c A ↔ HasCShrunkSubspace c (dualKraus A) := by
  rw [isCRankDecreasingKraus_iff_hasCShrunkSubspace, hasCShrunkSubspace_dualKraus_iff]

/-- Over `ℂ`, `T_A` is rank-decreasing if and only if `A` admits a shrunk subspace. -/
theorem isRankDecreasingKraus_iff_hasShrunkSubspace {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℂ) :
    IsRankDecreasingKraus A ↔ HasShrunkSubspace A := by
  rw [isRankDecreasingKraus_iff_one, hasShrunkSubspace_def,
    isCRankDecreasingKraus_iff_hasCShrunkSubspace]

end RankDecreasingAndShrunkSubspaces

section IntegralCapacityAndNullCone

private lemma trace_re_nat_blowup {ι : Type*} [Fintype ι] {d : ℕ}
    (D : ι → Matrix (Fin d) (Fin d) ℕ) :
    ((∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) *
        ((D i).map (Nat.cast : ℕ → ℂ))ᴴ).trace).re =
      ∑ i : ι, ∑ k : Fin d, ∑ l : Fin d, (D i k l : ℝ) ^ 2 := by
  simp only [trace, diag_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    map_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  simp [sq]

/-- **Integral Operator Capacity Lower Bound**: if
`A_int : ι → Matrix n n ℤ` (`[Nonempty n]`) defines a rank-non-decreasing Kraus map over `ℂ`, then
`((Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹ ≤ operatorCapacity A`. -/
theorem operatorCapacity_ge_of_intKraus {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Nonempty n] {A_int : ι → Matrix n n ℤ}
    (hnrk : ¬ IsRankDecreasingKraus (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ))) :
    ((Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹ ≤
      operatorCapacity (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)) := by
  set A : ι → Matrix n n ℂ := fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)
  have hns : ¬ HasShrunkSubspace A := mt (isRankDecreasingKraus_iff_hasShrunkSubspace A).mpr hnrk
  obtain ⟨d, hd1, _, D, hdet, hD_sum⟩ := exists_nat_blowup_det_ne_zero_of_not_hasShrunkSubspace hns
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Z_int : Matrix (Fin d × n) (Fin d × n) ℤ :=
    ∑ i : ι, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A_int i
  have hZ_eq : (∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i) =
      Z_int.map (Int.castRingHom ℂ) := by
    refine Matrix.ext fun ⟨k, r⟩ ⟨l, s⟩ ↦ ?_
    simp [Z_int, A, Matrix.sum_apply, kroneckerMap_apply]
  have hZ_det_ne : Z_int.det ≠ 0 := fun h0 ↦ hdet <| by
    rw [hZ_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hdet_ge1 : (1 : ℝ) ≤ ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i).det‖ := by
    rw [hZ_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (1 : ℝ) ≤ ‖(Z_int.det : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hZ_det_ne)
  have hD_tr : ((∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) *
      ((D i).map (Nat.cast : ℕ → ℂ))ᴴ).trace).re ≤
      (Fintype.card n : ℝ) ^ 2 * (Fintype.card (Fin d) : ℝ) := by
    rw [trace_re_nat_blowup, Fintype.card_fin]
    exact_mod_cast hD_sum
  have hlb := operatorCapacity_ge_of_blowup_det_ne_zero hdet
    (B := (Fintype.card n : ℝ) ^ 2) (by positivity) hD_tr
  have hrpow_ge1 : (1 : ℝ) ≤
      ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i).det‖ ^ (2 / (Fintype.card (Fin d) : ℝ)) :=
    Real.one_le_rpow hdet_ge1 (by positivity)
  calc ((Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹
      = 1 / ((Fintype.card n : ℝ) ^ 2) ^ Fintype.card n := by rw [← pow_mul, one_div]
    _ ≤ ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i).det‖ ^
          (2 / (Fintype.card (Fin d) : ℝ)) /
          ((Fintype.card n : ℝ) ^ 2) ^ Fintype.card n :=
        div_le_div_of_nonneg_right hrpow_ge1 (by positivity)
    _ ≤ operatorCapacity A := hlb

/-- **Right-Normalized Integral Operator Capacity Lower Bound**: for `A_int : ι → Matrix n n ℤ`
(`[Nonempty ι]`,
`[Nonempty n]`) with `|A_int i k l| ≤ M` (`1 ≤ M`) and rank-non-decreasing `T_A`,
`exp(-4 n log(M m n)) ≤ operatorCapacity (rightNormalizeKraus A)`. -/
theorem operatorCapacity_rightNormalize_ge_exp {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Nonempty ι] [Nonempty n] {A_int : ι → Matrix n n ℤ} {M : ℕ}
    (hM1 : 1 ≤ M) (hbound : ∀ i k l, |A_int i k l| ≤ (M : ℤ))
    (hnrk : ¬ IsRankDecreasingKraus (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ))) :
    Real.exp (-4 * (Fintype.card n : ℝ) *
        Real.log ((M : ℝ) * Fintype.card ι * Fintype.card n)) ≤
      operatorCapacity (rightNormalizeKraus (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ))) := by
  set A : ι → Matrix n n ℂ := fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)
  have hpd2 : (krausApply (dualKraus A) 1).PosDef := by
    by_contra hnot
    exact hnrk (isRankDecreasingKraus_of_not_posDef (Or.inr hnot))
  have htr_le : ((krausApply (dualKraus A) 1).trace).re ≤
      (M : ℝ) ^ 2 * Fintype.card ι * (Fintype.card n : ℝ) ^ 2 := by
    rw [krausApply_def, dualKraus_def]
    simp only [Matrix.mul_one, trace, diag_apply, Matrix.sum_apply, Matrix.mul_apply,
      conjTranspose_apply, A, map_apply, Complex.re_sum, star_star]
    have hentry : ∀ (j : n) (i : ι) (k : n),
        ((star (A_int i k j : ℂ) * (A_int i k j : ℂ)).re) ≤ (M : ℝ) ^ 2 := fun j i k ↦ by
      have hsq : ((star (A_int i k j : ℂ) * (A_int i k j : ℂ)).re) = (A_int i k j : ℝ) ^ 2 := by
        simp [sq]
      rw [hsq]
      have habs : |(A_int i k j : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hbound i k j
      nlinarith [abs_le.mp habs]
    calc (∑ j : n, ∑ i : ι, ∑ k : n, (star (A_int i k j : ℂ) * (A_int i k j : ℂ)).re)
        ≤ ∑ _ : n, ∑ _ : ι, ∑ _ : n, (M : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun k _ ↦ hentry j i k
      _ = (M : ℝ) ^ 2 * Fintype.card ι * (Fintype.card n : ℝ) ^ 2 := by
          simp [Finset.sum_const]; ring
  have htr_nn : 0 ≤ ((krausApply (dualKraus A) 1).trace).re :=
    (RCLike.nonneg_iff.mp hpd2.posSemidef.trace_nonneg).1
  have hdet_pos : 0 < ((krausApply (dualKraus A) 1).det).re :=
    (RCLike.pos_iff.mp hpd2.det_pos).1
  have hdet_le : ((krausApply (dualKraus A) 1).det).re ≤
      ((M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n) ^ Fintype.card n := by
    have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : ((krausApply (dualKraus A) 1).trace).re / Fintype.card n ≤
        (M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n := by
      rw [div_le_iff₀ hn_pos]; exact htr_le.trans_eq (by ring)
    exact hpd2.posSemidef.det_re_le_trace_re_div_card_pow.trans
      (pow_le_pow_left₀ (div_nonneg htr_nn hn_pos.le) hdiv _)
  set B_prod : ℝ := (M : ℝ) * Fintype.card ι * Fintype.card n
  have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
  have hι_ge1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hB_pos : 0 < B_prod := by dsimp only [B_prod]; positivity
  have hprod_le : (Fintype.card n : ℝ) ^ (2 * Fintype.card n) *
      ((krausApply (dualKraus A) 1).det).re ≤ B_prod ^ (4 * Fintype.card n) := by
    have hextra : 1 ≤ (M : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 3 * (Fintype.card n : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM_ge1) (one_le_pow₀ hι_ge1)) hn_ge1
    have hbase : (Fintype.card n : ℝ) ^ 2 * ((M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n) ≤
        B_prod ^ 4 := by
      calc (Fintype.card n : ℝ) ^ 2 * ((M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n)
          ≤ (Fintype.card n : ℝ) ^ 2 * ((M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n) *
              ((M : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 3 * Fintype.card n) :=
            le_mul_of_one_le_right (by positivity) hextra
        _ = B_prod ^ 4 := by dsimp only [B_prod]; ring
    calc (Fintype.card n : ℝ) ^ (2 * Fintype.card n) * ((krausApply (dualKraus A) 1).det).re
        ≤ ((Fintype.card n : ℝ) ^ 2) ^ Fintype.card n *
            ((M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n) ^ Fintype.card n := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left hdet_le (by positivity)
      _ = ((Fintype.card n : ℝ) ^ 2 * ((M : ℝ) ^ 2 * Fintype.card ι * Fintype.card n)) ^
            Fintype.card n := (mul_pow _ _ _).symm
      _ ≤ (B_prod ^ 4) ^ Fintype.card n := pow_le_pow_left₀ (by positivity) hbase _
      _ = B_prod ^ (4 * Fintype.card n) := (pow_mul _ _ _).symm
  have hexp_eq : Real.exp (-4 * (Fintype.card n : ℝ) * Real.log B_prod) =
      (B_prod ^ (4 * Fintype.card n))⁻¹ := by
    rw [show -4 * (Fintype.card n : ℝ) * Real.log B_prod =
      -(Real.log B_prod * ((4 * Fintype.card n : ℕ) : ℝ)) by push_cast; ring,
      Real.exp_neg, Real.exp_mul, Real.exp_log hB_pos, Real.rpow_natCast]
  rw [operatorCapacity_rightNormalize hpd2, hexp_eq]
  have hcap_ge := operatorCapacity_ge_of_intKraus hnrk
  calc (B_prod ^ (4 * Fintype.card n))⁻¹
      ≤ ((Fintype.card n : ℝ) ^ (2 * Fintype.card n) *
          ((krausApply (dualKraus A) 1).det).re)⁻¹ :=
        inv_anti₀ (by positivity) hprod_le
    _ = ((Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹ /
          ((krausApply (dualKraus A) 1).det).re := by rw [mul_inv, div_eq_mul_inv]
    _ ≤ operatorCapacity A / ((krausApply (dualKraus A) 1).det).re :=
        div_le_div_of_nonneg_right hcap_ge hdet_pos.le

/-- **Null-Cone and Vanishing Capacity Characterization**:
over `ℂ` (`[Nonempty n]`), `operatorCapacity A = 0` if and only if `T_A` is rank-decreasing. -/
theorem operatorCapacity_eq_zero_iff_isRankDecreasingKraus {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    operatorCapacity A = 0 ↔ IsRankDecreasingKraus A := by
  refine ⟨fun h0 ↦ ?_, operatorCapacity_eq_zero_of_isRankDecreasingKraus⟩
  by_contra hnrk
  have hns : ¬ HasShrunkSubspace A := mt (isRankDecreasingKraus_iff_hasShrunkSubspace A).mpr hnrk
  obtain ⟨d, hd1, _, D, hdet, hD_sum⟩ := exists_nat_blowup_det_ne_zero_of_not_hasShrunkSubspace hns
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hD_tr : ((∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) *
      ((D i).map (Nat.cast : ℕ → ℂ))ᴴ).trace).re ≤
      (Fintype.card n : ℝ) ^ 2 * (Fintype.card (Fin d) : ℝ) := by
    rw [trace_re_nat_blowup, Fintype.card_fin]; exact_mod_cast hD_sum
  have hlb := operatorCapacity_ge_of_blowup_det_ne_zero hdet
    (B := (Fintype.card n : ℝ) ^ 2) (by positivity) hD_tr
  have hpos : 0 < ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i).det‖ ^
      (2 / (Fintype.card (Fin d) : ℝ)) / ((Fintype.card n : ℝ) ^ 2) ^ Fintype.card n :=
    div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hdet) _) (by positivity)
  linarith

/-- **Hilbert-Mumford Criterion for the Left-Right $\mathrm{SL}_n(\mathbb{C})$ Null-Cone**: `(0,
..., 0)` lies in the closure of the
$\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$-orbit of `A` if and only if `T_A` is
rank-decreasing. -/
theorem inLeftRightNullCone_iff_isRankDecreasingKraus {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    InLeftRightNullCone A ↔ IsRankDecreasingKraus A :=
  ⟨fun hnc ↦ (operatorCapacity_eq_zero_iff_isRankDecreasingKraus A).mp
    (operatorCapacity_eq_zero_of_inLeftRightNullCone hnc),
    inLeftRightNullCone_of_isRankDecreasingKraus⟩

/-- Membership in `InLeftRightNullCone` is equivalent to `HasShrunkSubspace`. -/
theorem inLeftRightNullCone_iff_hasShrunkSubspace {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    InLeftRightNullCone A ↔ HasShrunkSubspace A := by
  cases nonempty_fintype ι
  exact (inLeftRightNullCone_iff_isRankDecreasingKraus A).trans
    (isRankDecreasingKraus_iff_hasShrunkSubspace A)

/-- Invariant-ring characterization of `InLeftRightNullCone`: `A` lies in the left-right
$\mathrm{SL}_n(\mathbb{C})$ null-cone if and only if every Kronecker blow-up determinant
vanishes. -/
theorem inLeftRightNullCone_iff_forall_blowup_det_eq_zero {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    InLeftRightNullCone A ↔
      ∀ (d : ℕ), 1 ≤ d → ∀ D : ι → Matrix (Fin d) (Fin d) ℂ, (∑ i, D i ⊗ₖ A i).det = 0 := by
  refine ⟨fun hnc d hd D ↦ ?_, fun hall ↦ ?_⟩
  · have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact det_sum_kronecker_eq_zero_of_inLeftRightNullCone hnc D
  · rw [inLeftRightNullCone_iff_hasShrunkSubspace]
    by_contra hns
    obtain ⟨d, hd1, _, D, hdet, _⟩ := exists_nat_blowup_det_ne_zero_of_not_hasShrunkSubspace hns
    exact hdet (hall d hd1 fun i ↦ (D i).map (Nat.cast : ℕ → ℂ))

private lemma isHomogeneous_det_of_entries {m σ R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix m m (MvPolynomial σ R))
    (hM : ∀ r c : m, (M r c).IsHomogeneous 1) :
    M.det.IsHomogeneous (Fintype.card m) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ_perm _ ↦ ?_
  have hprod : (∏ i : m, M (σ_perm i) i).IsHomogeneous (Fintype.card m) := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : m ↦ M (σ_perm i) i)
        (fun _ ↦ 1) (fun i _ ↦ hM (σ_perm i) i)
  rw [Units.smul_def]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ_perm) with h1 | h1
  · simpa only [h1, Units.val_one, one_zsmul] using hprod
  · simpa only [h1, Units.val_neg, Units.val_one, neg_smul, one_zsmul] using hprod.neg

private lemma eval_eq_zero_of_inLeftRightNullCone {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℂ} (hnc : InLeftRightNullCone A) {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (ι × n × n) ℂ} (hP_hom : P.IsHomogeneous d)
    (hP_inv : IsLeftRightInvariantPoly P) :
    MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) P = 0 := by
  set z : ℂ := MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) P
  by_contra hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set C_sum : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖
  have hC_nonneg : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set ε : ℝ := min (1 / 2) (‖z‖ / (C_sum + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hz_pos (by linarith))
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨B, C, hB, hC, hentry⟩ := hnc ε hε_pos
  set y : ι × n × n → ℂ := fun q ↦ (B * A q.1 * C) q.2.1 q.2.2
  have heval : z = MvPolynomial.eval y P := (hP_inv B C hB hC A).symm
  have hnorm_le : ‖MvPolynomial.eval y P‖ ≤ C_sum * ε := by
    conv_lhs => rw [P.as_sum, map_sum]
    calc ‖∑ m ∈ P.support, (MvPolynomial.eval y) (MvPolynomial.monomial m (P.coeff m))‖
        ≤ ∑ m ∈ P.support, ‖(MvPolynomial.eval y) (MvPolynomial.monomial m (P.coeff m))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ P.support, ‖P.coeff m‖ * ε := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod, norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hmon : (∏ q ∈ m.support, ‖y q ^ m q‖) ≤ ε ^ d := by
            have hprod_le : ∀ s : Finset (ι × n × n),
                (∏ q ∈ s, ‖y q ^ m q‖) ≤ ∏ q ∈ s, ε ^ m q := fun s ↦ by
              refine Finset.cons_induction (by simp) (fun q t hqt ih ↦ ?_) s
              rw [Finset.prod_cons, Finset.prod_cons, norm_pow]
              exact mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg _) (hentry q.1 q.2.1 q.2.2).le _) ih
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
            calc (∏ q ∈ m.support, ‖y q ^ m q‖)
                ≤ ∏ q ∈ m.support, ε ^ m q := hprod_le m.support
              _ = ε ^ ∑ q ∈ m.support, m q := Finset.prod_pow_eq_pow_sum _ _ _
              _ = ε ^ d := by rw [← hP_hom.degree_eq_sum_deg_support hm]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          exact hmon.trans (by
            rw [pow_succ']
            exact mul_le_of_le_one_right hε_pos.le (pow_le_one₀ hε_pos.le hε_le1))
      _ = C_sum * ε := (Finset.sum_mul P.support (fun m ↦ ‖P.coeff m‖) ε).symm
  have hlt : C_sum * ε < ‖z‖ := by
    have hε_le_div : ε ≤ ‖z‖ / (C_sum + 1) := min_le_right _ _
    calc C_sum * ε ≤ C_sum * (‖z‖ / (C_sum + 1)) :=
          mul_le_mul_of_nonneg_left hε_le_div hC_nonneg
      _ < (C_sum + 1) * (‖z‖ / (C_sum + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hz_pos (by linarith))
      _ = ‖z‖ := mul_div_cancel₀ _ (by linarith)
  linarith [heval ▸ hnorm_le]

private lemma blowup_det_eq_zero_of_inAlgLeftRightNullCone {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ι → Matrix n n ℂ} (halg : InAlgLeftRightNullCone A)
    {k : ℕ} (hk : 1 ≤ k) (D : ι → Matrix (Fin k) (Fin k) ℂ) :
    (∑ i : ι, D i ⊗ₖ A i).det = 0 := by
  let M_poly : Matrix (Fin k × n) (Fin k × n) (MvPolynomial (ι × n × n) ℂ) :=
    ∑ i : ι, (D i).map MvPolynomial.C ⊗ₖ Matrix.of (fun r c : n ↦ MvPolynomial.X (i, r, c))
  have hent_hom : ∀ p q : Fin k × n, (M_poly p q).IsHomogeneous 1 := fun p q ↦ by
    simp only [M_poly, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.of_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (D i p.1 q.1) (i, p.2, q.2)
  have hev : ∀ Y : ι → Matrix n n ℂ,
      MvPolynomial.eval (fun q ↦ Y q.1 q.2.1 q.2.2) M_poly.det =
        (∑ i : ι, D i ⊗ₖ Y i).det := fun Y ↦ by
    let evY := MvPolynomial.eval (fun q : ι × n × n ↦ Y q.1 q.2.1 q.2.2)
    have hmap : M_poly.map evY = ∑ i : ι, D i ⊗ₖ Y i := by
      ext p q
      simp [M_poly, evY, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    change evY M_poly.det = (∑ i : ι, D i ⊗ₖ Y i).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hdet_inv : IsLeftRightInvariantPoly M_poly.det := fun B C hB hC Y ↦
    (hev (fun i ↦ B * Y i * C)).trans
      ((det_sum_kronecker_scaleKraus_eq D Y hB hC).trans (hev Y).symm)
  have hcard_pos : 1 ≤ Fintype.card (Fin k × n) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hk Fintype.card_pos
  have h0 := halg (Fintype.card (Fin k × n)) hcard_pos M_poly.det
    (isHomogeneous_det_of_entries M_poly hent_hom) hdet_inv
  rwa [hev A] at h0

/-- **Equivalence of Analytic and Algebraic Left-Right $\mathrm{SL}_n(\mathbb{C})$ Null-Cones**:
`(0, ..., 0)` lies in the Euclidean closure of the
$\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$-orbit of `A` if and only if every
positive-degree homogeneous $\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$-invariant
polynomial in the matrix entries vanishes at `A`. -/
theorem inLeftRightNullCone_iff_inAlgLeftRightNullCone {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] (A : ι → Matrix n n ℂ) :
    InLeftRightNullCone A ↔ InAlgLeftRightNullCone A := by
  cases nonempty_fintype ι
  refine ⟨fun hnc d hd P hP_hom hP_inv ↦ eval_eq_zero_of_inLeftRightNullCone hnc hd hP_hom hP_inv,
    fun halg ↦ ?_⟩
  by_cases hn : Nonempty n
  · exact (inLeftRightNullCone_iff_forall_blowup_det_eq_zero A).mpr fun k hk D ↦
      blowup_det_eq_zero_of_inAlgLeftRightNullCone halg hk D
  · have hemp : IsEmpty n := not_nonempty_iff.mp hn
    intro ε _
    exact ⟨1, 1, Matrix.det_one, Matrix.det_one, fun _ k _ ↦ hemp.elim k⟩

/-- Algebraic left-right $\mathrm{SL}_n(\mathbb{C})$ null-cone membership is equivalent to
`IsRankDecreasingKraus`. -/
theorem inAlgLeftRightNullCone_iff_isRankDecreasingKraus {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    InAlgLeftRightNullCone A ↔ IsRankDecreasingKraus A :=
  (inLeftRightNullCone_iff_inAlgLeftRightNullCone A).symm.trans
    (inLeftRightNullCone_iff_isRankDecreasingKraus A)

/-- Algebraic left-right $\mathrm{SL}_n(\mathbb{C})$ null-cone membership is equivalent to
`HasShrunkSubspace`. -/
theorem inAlgLeftRightNullCone_iff_hasShrunkSubspace {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    InAlgLeftRightNullCone A ↔ HasShrunkSubspace A := by
  cases nonempty_fintype ι
  exact (inLeftRightNullCone_iff_inAlgLeftRightNullCone A).symm.trans
    (inLeftRightNullCone_iff_hasShrunkSubspace A)

end IntegralCapacityAndNullCone

section BitComplexityCapacityAndContinuity

private lemma prod_two_pow_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ x ∈ s, 2 ^ f x) = 2 ^ ∑ x ∈ s, f x := by
  refine Finset.cons_induction (by simp) (fun a t ha ih ↦ ?_) s
  rw [Finset.prod_cons, Finset.sum_cons, pow_add, ih]

private lemma rat_blowup_det_norm_ge {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {b d : ℕ} {A : ι → Matrix n n ℚ} (hb : IsRatBitBounded b A)
    {D : ι → Matrix (Fin d) (Fin d) ℕ}
    (hdet : (∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i).det ≠ 0)
    (hD_sum : (∑ i : ι, ∑ k : Fin d, ∑ l : Fin d, (D i k l : ℤ) ^ 2) ≤
      (Fintype.card n : ℤ) ^ 2 * (d : ℤ)) :
    ((2 : ℝ) ^ (b * Fintype.card n ^ 4 * d))⁻¹ ≤
      ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i).det‖ := by
  classical
  have hb_pair := (isRatBitBounded_def b A).mp hb
  let S_col (l : Fin d) : Finset ι := Finset.univ.filter fun i : ι ↦ ∃ k : Fin d, D i k l ≠ 0
  let N_col (l : Fin d) : ℕ := ∑ i : ι, ∑ k : Fin d, D i k l ^ 2
  have hS_le_N : ∀ l : Fin d, (S_col l).card ≤ N_col l := fun l ↦ by
    have h1 : ∀ i ∈ S_col l, 1 ≤ ∑ k : Fin d, D i k l ^ 2 := fun i hi ↦ by
      obtain ⟨k₀, hk₀⟩ := (Finset.mem_filter.mp hi).2
      exact le_trans (by have := Nat.pos_of_ne_zero hk₀; nlinarith)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
    calc (S_col l).card = ∑ _ ∈ S_col l, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ i ∈ S_col l, ∑ k : Fin d, D i k l ^ 2 := Finset.sum_le_sum h1
      _ ≤ N_col l := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  let q_col (ls : Fin d × n) : ℕ := ∏ i ∈ S_col ls.1, ∏ r : n, (A i r ls.2).den
  have hq_pos : ∀ ls, 0 < q_col ls := fun ls ↦
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun r _ ↦ (A i r ls.2).pos
  have hq_le : ∀ ls : Fin d × n, q_col ls ≤ 2 ^ (b * Fintype.card n * N_col ls.1) := fun ls ↦ by
    have hinner : ∀ i ∈ S_col ls.1, ∏ r : n, (A i r ls.2).den ≤ 2 ^ (b * Fintype.card n) :=
      fun i _ ↦ (Finset.prod_le_pow_card Finset.univ (fun r ↦ (A i r ls.2).den) (2 ^ b)
        fun r _ ↦ (hb_pair i r ls.2).2).trans_eq (by rw [Finset.card_univ, ← pow_mul])
    calc q_col ls ≤ (2 ^ (b * Fintype.card n)) ^ (S_col ls.1).card :=
          Finset.prod_le_pow_card (S_col ls.1) _ _ hinner
      _ = 2 ^ (b * Fintype.card n * (S_col ls.1).card) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (b * Fintype.card n * N_col ls.1) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hS_le_N ls.1))
  let Z_int : Matrix (Fin d × n) (Fin d × n) ℤ := Matrix.of fun kr ls ↦
    ∑ i ∈ S_col ls.1, (D i kr.1 ls.1 : ℤ) * (A i kr.2 ls.2).num *
      ((q_col ls / (A i kr.2 ls.2).den : ℕ) : ℤ)
  let Z_C : Matrix (Fin d × n) (Fin d × n) ℂ :=
    ∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i
  have hZ_mul : Z_C * Matrix.diagonal (fun ls : Fin d × n ↦ (q_col ls : ℂ)) =
      Z_int.map (Int.castRingHom ℂ) := by
    refine Matrix.ext fun ⟨k, r⟩ ⟨l, s⟩ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.map_apply]
    have hZC_eq : Z_C (k, r) (l, s) * (q_col (l, s) : ℂ) =
        ∑ i ∈ S_col l, ((D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i)
          (k, r) (l, s) * (q_col (l, s) : ℂ) := by
      change (∑ i : ι, ((D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i)) (k, r) (l, s) *
        (q_col (l, s) : ℂ) = _
      rw [Matrix.sum_apply, Finset.sum_mul]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have h0 : D i k l = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hne⟩)
      simp [kroneckerMap_apply, h0]
    have hZint_eq : (Int.castRingHom ℂ) (Z_int (k, r) (l, s)) =
        ∑ i ∈ S_col l, (((D i k l : ℤ) * (A i r s).num *
          ((q_col (l, s) / (A i r s).den : ℕ) : ℤ) : ℤ) : ℂ) := by
      change ((∑ i ∈ S_col l, (D i k l : ℤ) * (A i r s).num *
        ((q_col (l, s) / (A i r s).den : ℕ) : ℤ) : ℤ) : ℂ) = _
      rw [Int.cast_sum]
    rw [hZC_eq, hZint_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdvd : (A i r s).den ∣ q_col (l, s) := dvd_trans
      (Finset.dvd_prod_of_mem (fun r' ↦ (A i r' s).den) (Finset.mem_univ r))
      (Finset.dvd_prod_of_mem (fun j ↦ ∏ r' : n, (A j r' s).den) hi)
    have hq_split : q_col (l, s) = (A i r s).den * (q_col (l, s) / (A i r s).den) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hrat_eq : algebraMap ℚ ℂ (A i r s) * (q_col (l, s) : ℂ) =
        ((A i r s).num : ℂ) * ((q_col (l, s) / (A i r s).den : ℕ) : ℂ) := by
      have hQ : A i r s * (q_col (l, s) : ℚ) =
          ((A i r s).num : ℚ) * ((q_col (l, s) / (A i r s).den : ℕ) : ℚ) := by
        conv_lhs => rw [hq_split, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
      simpa using congrArg (algebraMap ℚ ℂ) hQ
    rw [ratKrausToComplex_def]
    simp only [kroneckerMap_apply, map_apply, Int.cast_mul, Int.cast_natCast]
    rw [mul_assoc, hrat_eq, mul_assoc]
  have hZ_int_ne : Z_int.det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det hZ_mul
    rw [det_mul, det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at hd
    have hqC_ne : (∏ ls : Fin d × n, (q_col ls : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ls _ ↦ Nat.cast_ne_zero.mpr (hq_pos ls).ne'
    exact mul_ne_zero hdet hqC_ne hd
  have hZ_int_ge1 : (1 : ℝ) ≤ ‖(Z_int.det : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hZ_int_ne)
  have hprod_le : (∏ ls : Fin d × n, q_col ls) ≤ 2 ^ (b * Fintype.card n ^ 4 * d) := by
    have hN_sum : ∑ l : Fin d, N_col l ≤ Fintype.card n ^ 2 * d := by
      have hswap : (∑ l : Fin d, N_col l : ℤ) =
          ∑ i : ι, ∑ k : Fin d, ∑ l : Fin d, (D i k l : ℤ) ^ 2 := by
        simp only [N_col, Nat.cast_sum, Nat.cast_pow]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact_mod_cast hswap.trans_le hD_sum
    calc (∏ ls : Fin d × n, q_col ls)
        = ∏ l : Fin d, ∏ s : n, q_col (l, s) := Fintype.prod_prod_type q_col
      _ ≤ ∏ l : Fin d, (2 ^ (b * Fintype.card n * N_col l)) ^ Fintype.card n :=
          Finset.prod_le_prod fun l _ ↦
            (Finset.prod_le_pow_card Finset.univ _ _ fun s _ ↦ hq_le (l, s)).trans_eq
              (by rw [Finset.card_univ])
      _ = ∏ l : Fin d, 2 ^ (b * Fintype.card n ^ 2 * N_col l) :=
          Finset.prod_congr rfl fun l _ ↦ by rw [← pow_mul]; congr 1; ring
      _ = 2 ^ (b * Fintype.card n ^ 2 * ∑ l : Fin d, N_col l) := by
          rw [prod_two_pow_sum, Finset.mul_sum]
      _ ≤ 2 ^ (b * Fintype.card n ^ 4 * d) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          calc b * Fintype.card n ^ 2 * ∑ l : Fin d, N_col l
              ≤ b * Fintype.card n ^ 2 * (Fintype.card n ^ 2 * d) :=
                Nat.mul_le_mul_left _ hN_sum
            _ = b * Fintype.card n ^ 4 * d := by ring
  have hnorm_mul : (1 : ℝ) ≤
      (2 : ℝ) ^ (b * Fintype.card n ^ 4 * d) * ‖Z_C.det‖ := by
    have hn := congrArg Norm.norm (congrArg Matrix.det hZ_mul)
    rw [det_mul, det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      norm_mul, norm_prod] at hn
    have hq_norm : (∏ ls : Fin d × n, ‖(q_col ls : ℂ)‖) ≤
        (2 : ℝ) ^ (b * Fintype.card n ^ 4 * d) := by
      simp only [Complex.norm_natCast]
      exact_mod_cast hprod_le
    calc (1 : ℝ) ≤ ‖(Z_int.det : ℂ)‖ := hZ_int_ge1
      _ = ‖Z_C.det‖ * ∏ ls : Fin d × n, ‖(q_col ls : ℂ)‖ := by simpa using hn.symm
      _ ≤ (2 : ℝ) ^ (b * Fintype.card n ^ 4 * d) * ‖Z_C.det‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _)
  rwa [inv_le_iff_one_le_mul₀' (by positivity)]

/-- **Dimension-Controlled Rational Capacity Lower Bound**: for any bit-bounded rational Kraus
tuple `A : ι → Matrix n n ℚ` (`[Nonempty n]`, `IsRatBitBounded b A`) with rank-non-decreasing
`ratKrausToComplex A`, its capacity is bounded below independently of `Fintype.card ι`. -/
theorem operatorCapacity_ge_of_ratKraus {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Nonempty n] {b : ℕ} {A : ι → Matrix n n ℚ} (hb : IsRatBitBounded b A)
    (hnrk : ¬ IsRankDecreasingKraus (ratKrausToComplex A)) :
    ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 4) *
        (Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹ ≤
      operatorCapacity (ratKrausToComplex A) := by
  have hns : ¬ HasShrunkSubspace (ratKrausToComplex A) :=
    mt (isRankDecreasingKraus_iff_hasShrunkSubspace _).mpr hnrk
  obtain ⟨d, hd1, _, D, hdet, hD_sum⟩ := exists_nat_blowup_det_ne_zero_of_not_hasShrunkSubspace hns
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdet_lb := rat_blowup_det_norm_ge hb hdet hD_sum
  have hD_tr : ((∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) *
      ((D i).map (Nat.cast : ℕ → ℂ))ᴴ).trace).re ≤
      (Fintype.card n : ℝ) ^ 2 * (Fintype.card (Fin d) : ℝ) := by
    rw [trace_re_nat_blowup, Fintype.card_fin]; exact_mod_cast hD_sum
  have hlb := operatorCapacity_ge_of_blowup_det_ne_zero hdet
    (B := (Fintype.card n : ℝ) ^ 2) (by positivity) hD_tr
  have hrpow_lb : ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 4))⁻¹ ≤
      ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i).det‖ ^
        (2 / (Fintype.card (Fin d) : ℝ)) := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Fintype.card_fin]
    have hpow := Real.rpow_le_rpow (by positivity) hdet_lb (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
    have heq_rpow : (((2 : ℝ) ^ (b * Fintype.card n ^ 4 * d))⁻¹) ^ (2 / (d : ℝ)) =
        ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1; push_cast; field_simp [hd_ne]
    exact heq_rpow ▸ hpow
  calc ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 4) *
          (Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹
      = ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 4))⁻¹ /
          ((Fintype.card n : ℝ) ^ 2) ^ Fintype.card n := by
        rw [mul_inv, ← pow_mul, div_eq_mul_inv]
    _ ≤ ‖(∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ ratKrausToComplex A i).det‖ ^
          (2 / (Fintype.card (Fin d) : ℝ)) /
          ((Fintype.card n : ℝ) ^ 2) ^ Fintype.card n :=
        div_le_div_of_nonneg_right hrpow_lb (by positivity)
    _ ≤ operatorCapacity (ratKrausToComplex A) := hlb

/-- Explicit nonnegative-coefficient polynomial `P(x, y, z)` governing quantitative continuity of
operator capacity in dimension `x = n`, bit-complexity `y = b`, and `z = log m`. -/
def capacityContinuityPoly (x y z : ℝ) : ℝ :=
  (64 * x ^ 2 * (8 * y * x ^ 4 + 8 * x ^ 2 + 4 * x * z + 6 * y * x + 4) ^ 2) ^ 3

/-- Definitional expansion of `Matrix.capacityContinuityPoly`. -/
theorem capacityContinuityPoly_def (x y z : ℝ) :
    capacityContinuityPoly x y z =
      (64 * x ^ 2 * (8 * y * x ^ 4 + 8 * x ^ 2 + 4 * x * z + 6 * y * x + 4) ^ 2) ^ 3 :=
  rfl

private lemma ratKraus_norm_bounds {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Nonempty ι] [Nonempty n] {b : ℕ} {A : ι → Matrix n n ℚ}
    (hb : IsRatBitBounded b A) (hcap_pos : 0 < operatorCapacity (ratKrausToComplex A)) :
    let AC := ratKrausToComplex A
    let K_norm : ℝ := (Fintype.card n : ℝ) * (2 : ℝ) ^ b
    HasKrausSpectralEnvelope AC (ratKrausAlpha b (Fintype.card n) (Fintype.card ι)) ∧
      ¬ IsRankDecreasingKraus AC ∧ (krausApply (dualKraus AC) 1).PosDef ∧
      1 ≤ K_norm ∧ (∀ i, ‖AC i‖ ≤ K_norm) ∧ (∀ i, ‖dualKraus AC i‖ ≤ K_norm) ∧
      ∀ i k l, ‖AC i k l‖ ≤ (2 : ℝ) ^ b := by
  intro AC K_norm
  have hnrk : ¬ IsRankDecreasingKraus AC := fun hrk ↦
    hcap_pos.ne' (operatorCapacity_eq_zero_of_isRankDecreasingKraus hrk)
  have hpd1 : (krausApply AC 1).PosDef := by
    by_contra hnot; exact hnrk (isRankDecreasingKraus_of_not_posDef (Or.inl hnot))
  have hpd2 : (krausApply (dualKraus AC) 1).PosDef := by
    by_contra hnot; exact hnrk (isRankDecreasingKraus_of_not_posDef (Or.inr hnot))
  have hb_pair := (isRatBitBounded_def b A).mp hb
  have hentry_le : ∀ (i : ι) (k l : n), ‖AC i k l‖ ≤ (2 : ℝ) ^ b := fun i k l ↦ by
    rw [show AC i = (A i).map (algebraMap ℚ ℂ) from congrFun (ratKrausToComplex_def A) i,
      map_apply]
    change ‖((A i k l : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ b
    rw [Complex.norm_real, Real.norm_eq_abs, Rat.cast_def, abs_div, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_pos.mpr (A i k l).pos |> abs_of_pos]
    have hnum : ((A i k l).num.natAbs : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast (hb_pair i k l).1
    have hden : (1 : ℝ) ≤ ((A i k l).den : ℝ) := Nat.one_le_cast.mpr (A i k l).pos
    exact (div_le_self (by positivity) hden).trans hnum
  have hn1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  exact ⟨hasKrausSpectralEnvelope_ratKraus hb hpd1 hpd2, hnrk, hpd2,
    one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ (by norm_num)),
    fun i ↦ l2_opNorm_le_card_mul_of_norm_apply_le (by positivity) (hentry_le i),
    fun i ↦ l2_opNorm_le_card_mul_of_norm_apply_le (by positivity) fun k l ↦ by
      rw [dualKraus_apply, conjTranspose_apply, norm_star]; exact hentry_le i l k,
    hentry_le⟩

private lemma ratKraus_continuityParam_le {N M b : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    let K_norm : ℝ := (N : ℝ) * (2 : ℝ) ^ b
    let L_cap : ℝ := 2 * (b : ℝ) * (N : ℝ) ^ 4 + 3 * (N : ℝ) ^ 2 +
      2 * (b : ℝ) * (N : ℝ) + (N : ℝ) * Real.log M + 1
    let α := ratKrausAlpha b N M
    operatorContinuityParam N M α K_norm L_cap ≤ capacityContinuityPoly N b (Real.log M) := by
  intro K_norm L_cap α
  have hn1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hm1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hlog2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
      (Real.log_exp 1)
  have hlogn_le : Real.log N ≤ N :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlogm_nn : 0 ≤ Real.log M := Real.log_nonneg hm1
  have hL_nn : 0 ≤ 2 * (b : ℝ) * (N : ℝ) ^ 4 + 3 * (N : ℝ) ^ 2 + 2 * (b : ℝ) * (N : ℝ) := by
    positivity
  have hL1 : 1 ≤ L_cap := by
    dsimp only [L_cap]; linarith [mul_nonneg (Nat.cast_nonneg N) hlogm_nn]
  have hK1 : 1 ≤ K_norm := one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ (by norm_num))
  have hX1 : 1 ≤ ((M : ℝ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b)) ^ N * (2 : ℝ) ^ (2 * b * N ^ 3) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hn1)) (one_le_pow₀ (by norm_num))))
      (one_le_pow₀ (by norm_num))
  have hα1 : 1 ≤ α := by dsimp only [α]; rw [ratKrausAlpha_def]; exact le_max_left _ _
  have hlogα_le : Real.log α ≤ (N : ℝ) * Real.log M + 2 * (N : ℝ) ^ 2 +
      2 * (b : ℝ) * (N : ℝ) + 2 * (b : ℝ) * (N : ℝ) ^ 4 := by
    dsimp only [α]; rw [ratKrausAlpha_def, max_eq_right hX1]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]; push_cast
    have hn34 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by omega)
    have h1 : 2 * (N : ℝ) * Real.log N ≤ 2 * (N : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlogn_le (by positivity : (0 : ℝ) ≤ 2 * N)
      linarith [show 2 * (N : ℝ) * N = 2 * (N : ℝ) ^ 2 by ring]
    have h2 : 2 * (b : ℝ) * (N : ℝ) * Real.log 2 ≤ 2 * (b : ℝ) * (N : ℝ) :=
      mul_le_of_le_one_right (by positivity) hlog2_le1
    have h3 : 2 * (b : ℝ) * (N : ℝ) ^ 3 * Real.log 2 ≤ 2 * (b : ℝ) * (N : ℝ) ^ 4 :=
      (mul_le_of_le_one_right (by positivity) hlog2_le1).trans
        (mul_le_mul_of_nonneg_left hn34 (by positivity))
    linarith
  have hlogK_le : Real.log K_norm ≤ (N : ℝ) + (b : ℝ) := by
    dsimp only [K_norm]; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg b) hlog2_le1]
  rw [operatorContinuityParam_def, capacityContinuityPoly_def]
  have hS_le : L_cap + Real.log α + Real.log M + Real.log K_norm + (N : ℝ) + 1 ≤
      8 * (b : ℝ) * (N : ℝ) ^ 4 + 8 * (N : ℝ) ^ 2 + 4 * (N : ℝ) * Real.log M +
        6 * (b : ℝ) * (N : ℝ) + 4 := by
    dsimp only [L_cap]
    have hn_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hb_n : (b : ℝ) ≤ (b : ℝ) * (N : ℝ) := le_mul_of_one_le_right (by positivity) hn1
    have hlogm_n : Real.log M ≤ (N : ℝ) * Real.log M := le_mul_of_one_le_left hlogm_nn hn1
    have hp1 : 0 ≤ (b : ℝ) * (N : ℝ) ^ 4 := by positivity
    have hp2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
    have hp3 : 0 ≤ (N : ℝ) * Real.log M := mul_nonneg (by positivity) hlogm_nn
    have hp4 : 0 ≤ (b : ℝ) * (N : ℝ) := by positivity
    linarith [hlogα_le, hlogK_le]
  have hS_nn : 0 ≤ L_cap + Real.log α + Real.log M + Real.log K_norm + (N : ℝ) + 1 := by
    nlinarith [Real.log_nonneg hα1, Real.log_nonneg hK1]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS_nn hS_le 2) (by positivity)) 3

private lemma ratKraus_norm_and_cap_bounds {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Nonempty ι] [Nonempty n] {b : ℕ} {A : ι → Matrix n n ℚ}
    (hb : IsRatBitBounded b A) (hcap_pos : 0 < operatorCapacity (ratKrausToComplex A)) :
    let AC := ratKrausToComplex A
    let K_norm : ℝ := (Fintype.card n : ℝ) * (2 : ℝ) ^ b
    let L_cap : ℝ := 2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 + 3 * (Fintype.card n : ℝ) ^ 2 +
      2 * (b : ℝ) * (Fintype.card n : ℝ) + (Fintype.card n : ℝ) * Real.log (Fintype.card ι) + 1
    let α := ratKrausAlpha b (Fintype.card n) (Fintype.card ι)
    HasKrausSpectralEnvelope AC α ∧
      1 ≤ K_norm ∧ (∀ i, ‖AC i‖ ≤ K_norm) ∧ (∀ i, ‖dualKraus AC i‖ ≤ K_norm) ∧
      1 ≤ L_cap ∧ Real.exp (-L_cap) ≤ operatorCapacity (rightNormalizeKraus AC) ∧
      operatorContinuityParam (Fintype.card n) (Fintype.card ι) α K_norm L_cap ≤
        capacityContinuityPoly (Fintype.card n) b (Real.log (Fintype.card ι)) := by
  intro AC K_norm L_cap α
  obtain ⟨henv, hnrk, hpd2, hK1, hA_norm, hAd_norm, hentry_le⟩ :=
    ratKraus_norm_bounds hb hcap_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hm1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_log (by norm_num) h2e).trans_eq (Real.log_exp 1)
  have hlogn_le : Real.log (Fintype.card n) ≤ Fintype.card n :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlogm_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hm1
  have hL_nn : 0 ≤ 2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 + 3 * (Fintype.card n : ℝ) ^ 2 +
      2 * (b : ℝ) * (Fintype.card n : ℝ) := by positivity
  have hL1 : 1 ≤ L_cap := by
    dsimp only [L_cap]
    linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card n)) hlogm_nn]
  have htr_nn : 0 ≤ ((krausApply (dualKraus AC) 1).trace).re :=
    (RCLike.nonneg_iff.mp hpd2.posSemidef.trace_nonneg).1
  have hdet_pos : 0 < ((krausApply (dualKraus AC) 1).det).re :=
    (RCLike.pos_iff.mp hpd2.det_pos).1
  have hdet_le : ((krausApply (dualKraus AC) 1).det).re ≤
      Real.exp ((Fintype.card n : ℝ) * Real.log (Fintype.card ι) +
        (Fintype.card n : ℝ) ^ 2 + 2 * (b : ℝ) * (Fintype.card n : ℝ)) := by
    have htr_le : ((krausApply (dualKraus AC) 1).trace).re ≤
        (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b) := by
      rw [krausApply_def, dualKraus_def]
      simp only [Matrix.mul_one, trace, diag_apply, Matrix.sum_apply, Matrix.mul_apply,
        conjTranspose_apply, Complex.re_sum, star_star]
      have hterm : ∀ (j : n) (i : ι) (k : n),
          ((star (ratKrausToComplex A i k j) * ratKrausToComplex A i k j).re) ≤
            (2 : ℝ) ^ (2 * b) := fun j i k ↦ by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hentry_le i k j) 2).trans_eq
          (by rw [← pow_mul, mul_comm])
      calc (∑ j : n, ∑ i : ι, ∑ k : n, (star (AC i k j) * AC i k j).re)
          ≤ ∑ _ : n, ∑ _ : ι, ∑ _ : n, (2 : ℝ) ^ (2 * b) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun k _ ↦ hterm j i k
        _ = (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b) := by
            simp [Finset.sum_const]; ring
    have hdiv : ((krausApply (dualKraus AC) 1).trace).re / Fintype.card n ≤
        (Fintype.card ι : ℝ) * Fintype.card n * (2 : ℝ) ^ (2 * b) := by
      rw [div_le_iff₀ (by positivity)]; exact htr_le.trans_eq (by ring)
    refine hpd2.posSemidef.det_re_le_trace_re_div_card_pow.trans ?_
    refine (pow_le_pow_left₀ (div_nonneg htr_nn (by positivity)) hdiv _).trans ?_
    have hbase_pos : 0 < (Fintype.card ι : ℝ) * Fintype.card n * (2 : ℝ) ^ (2 * b) := by
      positivity
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]; refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]; push_cast
    have hn_logn : Real.log (Fintype.card n) * (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right hlogn_le (by positivity)).trans_eq (sq _).symm
    have hbn_log2 : 2 * (b : ℝ) * Real.log 2 * (Fintype.card n : ℝ) ≤
        2 * (b : ℝ) * (Fintype.card n : ℝ) := by
      have h1 : 2 * (b : ℝ) * Real.log 2 ≤ 2 * (b : ℝ) :=
        mul_le_of_le_one_right (by positivity) hlog2_le1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hcap_rn : Real.exp (-L_cap) ≤ operatorCapacity (rightNormalizeKraus AC) := by
    rw [operatorCapacity_rightNormalize hpd2]
    have hcap_lb := operatorCapacity_ge_of_ratKraus hb hnrk
    have hnum_exp : Real.exp (-(2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 +
        2 * (Fintype.card n : ℝ) ^ 2)) ≤
        ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 4) *
          (Fintype.card n : ℝ) ^ (2 * Fintype.card n))⁻¹ := by
      rw [Real.exp_neg]; refine inv_anti₀ (by positivity) ?_
      have hprod_pos : 0 < (2 : ℝ) ^ (2 * b * Fintype.card n ^ 4) *
          (Fintype.card n : ℝ) ^ (2 * Fintype.card n) := by positivity
      rw [← Real.exp_log hprod_pos]; refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      have h1 : 2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 * Real.log 2 ≤
          2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 :=
        mul_le_of_le_one_right (by positivity) hlog2_le1
      have h2 : 2 * (Fintype.card n : ℝ) * Real.log (Fintype.card n) ≤
          2 * (Fintype.card n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlogn_le (by positivity : (0 : ℝ) ≤ 2 * Fintype.card n)
        linarith [show 2 * (Fintype.card n : ℝ) * Fintype.card n = 2 * (Fintype.card n : ℝ) ^ 2 by
          ring]
      linarith
    have hL_split : Real.exp (-L_cap) ≤
        Real.exp (-(2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 + 2 * (Fintype.card n : ℝ) ^ 2)) /
          Real.exp ((Fintype.card n : ℝ) * Real.log (Fintype.card ι) +
            (Fintype.card n : ℝ) ^ 2 + 2 * (b : ℝ) * (Fintype.card n : ℝ)) := by
      rw [← Real.exp_sub]; refine Real.exp_le_exp.mpr ?_; dsimp only [L_cap]; linarith
    exact hL_split.trans ((div_le_div_of_nonneg_right hnum_exp (Real.exp_pos _).le).trans
      ((div_le_div_of_nonneg_left (by positivity) hdet_pos hdet_le).trans
        (div_le_div_of_nonneg_right hcap_lb hdet_pos.le)))
  exact ⟨henv, hK1, hA_norm, hAd_norm, hL1, hcap_rn,
    ratKraus_continuityParam_le Fintype.card_pos Fintype.card_pos⟩

/-- **Quantitative Continuity of Operator Capacity**:
for any rational Kraus tuple `A : ι → Matrix n n ℚ` (`[Nonempty ι]`, `[Nonempty n]`) of
bit-complexity `b ≥ 1`, any complex Kraus tuple `B : ι → Matrix n n ℂ` with
`‖ratKrausToComplex A i - B i‖ ≤ δ` and
`0 < δ ≤ exp(-capacityContinuityPoly (card n) b (log (card ι)))`, if
`0 < operatorCapacity (ratKrausToComplex A)`, then `0 < operatorCapacity B` and
`operatorCapacity (ratKrausToComplex A) / operatorCapacity B` lies within
`± capacityContinuityPoly (card n) b (log (card ι)) / (log (1 / δ)) ^ (1 / 3)` of `1`. -/
theorem operatorCapacity_continuity {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Nonempty ι] [Nonempty n] {b : ℕ} {A : ι → Matrix n n ℚ}
    {B : ι → Matrix n n ℂ} {δ : ℝ} (hb : IsRatBitBounded b A)
    (hδ_pos : 0 < δ)
    (hδ_exp : δ ≤ Real.exp (-capacityContinuityPoly (Fintype.card n) b
      (Real.log (Fintype.card ι))))
    (hAB : ∀ i, ‖ratKrausToComplex A i - B i‖ ≤ δ)
    (hcap_pos : 0 < operatorCapacity (ratKrausToComplex A)) :
    let P := capacityContinuityPoly (Fintype.card n) b (Real.log (Fintype.card ι))
    0 < operatorCapacity B ∧
      1 - P / (Real.log (1 / δ)) ^ (1 / 3 : ℝ) ≤
        operatorCapacity (ratKrausToComplex A) / operatorCapacity B ∧
      operatorCapacity (ratKrausToComplex A) / operatorCapacity B ≤
        1 + P / (Real.log (1 / δ)) ^ (1 / 3 : ℝ) := by
  intro P
  obtain ⟨henv, hK1, hA_norm, hAd_norm, hL1, hcap_rn, hP0_le⟩ :=
    ratKraus_norm_and_cap_bounds hb hcap_pos
  have hδ_exp0 : δ ≤ Real.exp (-operatorContinuityParam (Fintype.card n) (Fintype.card ι)
      (ratKrausAlpha b (Fintype.card n) (Fintype.card ι))
      ((Fintype.card n : ℝ) * (2 : ℝ) ^ b)
      (2 * (b : ℝ) * (Fintype.card n : ℝ) ^ 4 + 3 * (Fintype.card n : ℝ) ^ 2 +
        2 * (b : ℝ) * (Fintype.card n : ℝ) +
        (Fintype.card n : ℝ) * Real.log (Fintype.card ι) + 1)) :=
    hδ_exp.trans (Real.exp_le_exp.mpr (neg_le_neg hP0_le))
  obtain ⟨hB_pos, hlo, hhi⟩ := operatorCapacity_continuity_of_cap_ge henv hK1 hA_norm hAd_norm
    hL1 hcap_rn hδ_pos hδ_exp0 hAB
  have hP_pos : 0 < P := by
    dsimp only [P]; rw [capacityContinuityPoly_def]
    have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have hm1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
    have hlogm_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hm1
    positivity
  have hlog_pos : 0 < Real.log (1 / δ) := by
    have h1_lt : 1 < 1 / δ := by
      rw [one_lt_div hδ_pos]
      exact hδ_exp.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
    exact Real.log_pos h1_lt
  have hrpow_nn : 0 ≤ (Real.log (1 / δ)) ^ (1 / 3 : ℝ) :=
    (Real.rpow_pos_of_pos hlog_pos (1 / 3 : ℝ)).le
  have hdiv_le := div_le_div_of_nonneg_right hP0_le hrpow_nn
  exact ⟨hB_pos, (sub_le_sub_left hdiv_le 1).trans hlo, hhi.trans (add_le_add_right hdiv_le 1)⟩

end BitComplexityCapacityAndContinuity

end Matrix
