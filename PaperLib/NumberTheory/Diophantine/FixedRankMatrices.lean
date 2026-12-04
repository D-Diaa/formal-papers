module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Bounded Integer Matrices of Fixed Rank

This module defines the finite sets and counting functions for `n × n` integer matrices of rational
rank `k` bounded in either the sup norm (`Matrix.fixedRankIntMatrices`, `Matrix.fixedRankIntCount`)
or the Frobenius / $\ell^2$ norm (`Matrix.fixedRankIntL2Matrices`, `Matrix.fixedRankIntL2Count`),
together with norm comparison inequalities, the unconditional $\Theta(H^n \log H)$ asymptotic
for rank `1` matrices (`2 ≤ n`), and sharpness results for ranks `0` and `n`.

## Main declarations

* `Matrix.fixedRankIntMatrices`, `Matrix.fixedRankIntMatrices_def`,
  `Matrix.mem_fixedRankIntMatrices_iff`, `Matrix.fixedRankIntCount`,
  `Matrix.fixedRankIntCount_def`.
* `Matrix.fixedRankIntL2Matrices`, `Matrix.fixedRankIntL2Matrices_def`,
  `Matrix.mem_fixedRankIntL2Matrices_iff`, `Matrix.fixedRankIntL2Count`,
  `Matrix.fixedRankIntL2Count_def`.
* `Matrix.fixedRankIntL2Count_le_fixedRankIntCount`,
  `Matrix.fixedRankIntCount_le_fixedRankIntL2Count_mul`.
* `Matrix.fixedRankIntCount_one_isTheta`, `Matrix.fixedRankIntL2Count_one_isTheta`.
* `Matrix.fixedRankIntCount_zero_eq_one`, `Matrix.not_fixedRankIntCount_zero_isTheta`,
  `Matrix.fixedRankIntCount_self_isTheta`, `Matrix.not_fixedRankIntCount_self_isTheta`.
-/

public section

namespace Matrix

open Asymptotics Filter

section Definitions

private lemma abs_int_cast_le_iff_mem_Icc {a : ℤ} {H : ℝ} :
    (|a| : ℝ) ≤ H ↔ a ∈ Finset.Icc (-⌊H⌋) ⌊H⌋ := by
  rw [Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

/-- The finite set of `n × n` integer matrices with all entries bounded in absolute value by `H`
and rational rank equal to `k`. -/
noncomputable def fixedRankIntMatrices (n k : ℕ) (H : ℝ) :
    Finset (Matrix (Fin n) (Fin n) ℤ) :=
  ((Fintype.piFinset fun _ : Fin n ↦
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊H⌋) ⌊H⌋).map
    Matrix.of.toEmbedding).filter fun A ↦ (A.map (Int.castRingHom ℚ)).rank = k

/-- Definitional unfolding of `Matrix.fixedRankIntMatrices`. -/
theorem fixedRankIntMatrices_def (n k : ℕ) (H : ℝ) :
    fixedRankIntMatrices n k H =
      ((Fintype.piFinset fun _ : Fin n ↦
          Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊H⌋) ⌊H⌋).map
        Matrix.of.toEmbedding).filter fun A ↦ (A.map (Int.castRingHom ℚ)).rank = k := by
  rfl

/-- Membership characterization for `Matrix.fixedRankIntMatrices`. -/
@[simp]
theorem mem_fixedRankIntMatrices_iff {n k : ℕ} {H : ℝ} {A : Matrix (Fin n) (Fin n) ℤ} :
    A ∈ fixedRankIntMatrices n k H ↔
      (∀ i j, (|A i j| : ℝ) ≤ H) ∧ (A.map (Int.castRingHom ℚ)).rank = k := by
  simp only [fixedRankIntMatrices, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
    Fintype.mem_piFinset, abs_int_cast_le_iff_mem_Icc]
  exact ⟨fun ⟨⟨B, hB, hBA⟩, hr⟩ ↦ ⟨hBA ▸ hB, hr⟩, fun ⟨hA, hr⟩ ↦ ⟨⟨A, hA, rfl⟩, hr⟩⟩

/-- The number of `n × n` integer matrices of rational rank `k` with sup norm at most `H`. -/
noncomputable def fixedRankIntCount (n k : ℕ) (H : ℝ) : ℕ :=
  (fixedRankIntMatrices n k H).card

/-- Definitional unfolding of `Matrix.fixedRankIntCount`. -/
theorem fixedRankIntCount_def (n k : ℕ) (H : ℝ) :
    fixedRankIntCount n k H = (fixedRankIntMatrices n k H).card := by
  rfl

/-- The finite set of `n × n` integer matrices with Frobenius ($\ell^2$) norm at most `H`
(`0 ≤ H`) and rational rank equal to `k`. -/
noncomputable def fixedRankIntL2Matrices (n k : ℕ) (H : ℝ) :
    Finset (Matrix (Fin n) (Fin n) ℤ) := by
  classical
  exact (fixedRankIntMatrices n k H).filter fun A ↦
    (∑ i, ∑ j, (A i j : ℝ) ^ 2) ≤ H ^ 2 ∧ 0 ≤ H

/-- Definitional unfolding of `Matrix.fixedRankIntL2Matrices`. -/
theorem fixedRankIntL2Matrices_def (n k : ℕ) (H : ℝ) :
    fixedRankIntL2Matrices n k H = by
      classical
      exact (fixedRankIntMatrices n k H).filter fun A ↦
        (∑ i, ∑ j, (A i j : ℝ) ^ 2) ≤ H ^ 2 ∧ 0 ≤ H := by
  rfl

/-- Membership characterization for `Matrix.fixedRankIntL2Matrices`. -/
@[simp]
theorem mem_fixedRankIntL2Matrices_iff {n k : ℕ} {H : ℝ} {A : Matrix (Fin n) (Fin n) ℤ} :
    A ∈ fixedRankIntL2Matrices n k H ↔
      (∑ i, ∑ j, (A i j : ℝ) ^ 2) ≤ H ^ 2 ∧ 0 ≤ H ∧
        (A.map (Int.castRingHom ℚ)).rank = k := by
  classical
  rw [fixedRankIntL2Matrices_def, Finset.mem_filter, mem_fixedRankIntMatrices_iff]
  refine ⟨fun ⟨⟨_, hr⟩, hsq, hH⟩ ↦ ⟨hsq, hH, hr⟩, fun ⟨hsq, hH, hr⟩ ↦ ⟨⟨fun i j ↦ ?_, hr⟩, hsq, hH⟩⟩
  have h1 : (A i j : ℝ) ^ 2 ≤ ∑ j', (A i j' : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j' : ℝ)) (Finset.mem_univ j)
  have h2 : ∑ j', (A i j' : ℝ) ^ 2 ≤ ∑ i', ∑ j', (A i' j' : ℝ) ^ 2 :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j' : ℝ))
      (Finset.mem_univ i)
  have hsqij : (A i j : ℝ) ^ 2 ≤ H ^ 2 := h1.trans (h2.trans hsq)
  have habs : |(A i j : ℝ)| ≤ H := by
    simpa [abs_of_nonneg hH] using sq_le_sq.mp hsqij
  simpa [Int.cast_abs] using habs

/-- The number of `n × n` integer matrices of rational rank `k` with $\ell^2$ norm at most `H`. -/
noncomputable def fixedRankIntL2Count (n k : ℕ) (H : ℝ) : ℕ :=
  (fixedRankIntL2Matrices n k H).card

/-- Definitional unfolding of `Matrix.fixedRankIntL2Count`. -/
theorem fixedRankIntL2Count_def (n k : ℕ) (H : ℝ) :
    fixedRankIntL2Count n k H = (fixedRankIntL2Matrices n k H).card := by
  rfl

end Definitions

section NormComparison

/-- Counting `n × n` integer matrices of rank `k` in the $\ell^2$-ball of radius `H` is bounded
above by the sup-norm count of side `H`. -/
theorem fixedRankIntL2Count_le_fixedRankIntCount {n k : ℕ} {H : ℝ} (_hH : 0 ≤ H) :
    fixedRankIntL2Count n k H ≤ fixedRankIntCount n k H := by
  classical
  rw [fixedRankIntL2Count_def, fixedRankIntCount_def, fixedRankIntL2Matrices_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Counting `n × n` integer matrices of rank `k` in the sup-norm box of side `H` is bounded
above by the $\ell^2$ count of radius `n * H`. -/
theorem fixedRankIntCount_le_fixedRankIntL2Count_mul {n k : ℕ} {H : ℝ} (hH : 0 ≤ H) :
    fixedRankIntCount n k H ≤ fixedRankIntL2Count n k (n * H) := by
  rw [fixedRankIntCount_def, fixedRankIntL2Count_def]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [mem_fixedRankIntMatrices_iff] at hA
  rw [mem_fixedRankIntL2Matrices_iff]
  refine ⟨?_, mul_nonneg (Nat.cast_nonneg n) hH, hA.2⟩
  calc
    ∑ i : Fin n, ∑ j : Fin n, (A i j : ℝ) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, H ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hij : |(A i j : ℝ)| ≤ H := by simpa [Int.cast_abs] using hA.1 i j
      nlinarith [abs_nonneg (A i j : ℝ), sq_abs (A i j : ℝ)]
    _ = ((n : ℝ) * H) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring

end NormComparison

section RankHelpers

private lemma card_vecBox (m N : ℕ) :
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) N).card = (2 * N + 1) ^ m := by
  have hbox : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbox]

private lemma card_matBox (m N : ℕ) :
    ((Fintype.piFinset fun _ : Fin m ↦
      Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) N).map
      Matrix.of.toEmbedding).card = (2 * N + 1) ^ (m ^ 2) := by
  rw [Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_vecBox, ← pow_mul]
  congr 1
  ring

private lemma rank_map_int_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.castRingHom ℚ)).rank = 0 ↔ A = 0 := by
  constructor
  · intro hr
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
    have hrange : LinearMap.range AQ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
    ext i j
    have h0 : AQ.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) :=
      hrange ▸ ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_bot] at h0
    have hi := congr_fun h0 i
    simp only [AQ, mulVecLin_apply, Pi.zero_apply, mulVec_single, MulOpposite.op_one,
      one_smul, col_apply, Int.coe_castRingHom] at hi
    exact Int.cast_eq_zero.mp hi
  · rintro rfl
    simp

private lemma rank_map_int_eq_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.castRingHom ℚ)).rank = 1 ↔
      ∃ u v : Fin n → ℤ, u ≠ 0 ∧ v ≠ 0 ∧ A = Matrix.vecMulVec u v := by
  constructor
  · intro hr
    have hA0 : A ≠ 0 := by
      intro h0
      rw [h0] at hr
      simp at hr
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin n, A i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hA0 (ext h)
    let g : ℕ := Finset.univ.gcd fun j ↦ (A i₀ j).natAbs
    have hg0 : g ≠ 0 := by
      intro hg
      have hd : g ∣ (A i₀ j₀).natAbs :=
        Finset.gcd_dvd (f := fun j ↦ (A i₀ j).natAbs) (Finset.mem_univ j₀)
      rw [hg, zero_dvd_iff] at hd
      exact hij₀ (Int.natAbs_eq_zero.mp hd)
    have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
    let v : Fin n → ℤ := fun j ↦ A i₀ j / (g : ℤ)
    have hv_mul : ∀ j : Fin n, (g : ℤ) * v j = A i₀ j := fun j ↦
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
        (Finset.gcd_dvd (f := fun j ↦ (A i₀ j).natAbs) (Finset.mem_univ j)))
    have hv0 : v ≠ 0 := fun hv ↦ by
      have h := hv_mul j₀
      rw [hv] at h
      simp only [Pi.zero_apply, mul_zero] at h
      exact hij₀ h.symm
    have hvgcd : (Finset.univ.gcd fun j ↦ (v j).natAbs) = 1 := by
      set d := Finset.univ.gcd fun j ↦ (v j).natAbs
      have hd0 : d ≠ 0 := fun hd ↦ by
        have hdv : d ∣ (v j₀).natAbs :=
          Finset.gcd_dvd (f := fun j ↦ (v j).natAbs) (Finset.mem_univ j₀)
        rw [hd, zero_dvd_iff] at hdv
        have h := hv_mul j₀
        rw [Int.natAbs_eq_zero.mp hdv, mul_zero] at h
        exact hij₀ h.symm
      have hdg : d * g ∣ g := by
        refine Finset.dvd_gcd fun j _ ↦ ?_
        have h1 : d ∣ (v j).natAbs :=
          Finset.gcd_dvd (f := fun j ↦ (v j).natAbs) (Finset.mem_univ j)
        have h2 : (A i₀ j).natAbs = g * (v j).natAbs := by
          rw [← hv_mul j, Int.natAbs_mul, Int.natAbs_natCast]
        rw [h2, mul_comm g]
        exact mul_dvd_mul_right h1 g
      have hle : d * g ≤ g := Nat.le_of_dvd hgpos hdg
      have hdle : d ≤ 1 := by nlinarith
      exact Nat.le_antisymm hdle (Nat.pos_of_ne_zero hd0)
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
    let S : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range AQ.row)
    have hS : Module.finrank ℚ S = 1 := (Matrix.rank_eq_finrank_span_row AQ).symm.trans hr
    let vQ : Fin n → ℚ := fun j ↦ (v j : ℚ)
    have hvQ_mem : vQ ∈ S := by
      have hsmul : (g : ℚ)⁻¹ • AQ.row i₀ = vQ := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, AQ, row_apply, map_apply, Int.coe_castRingHom,
          vQ, ← hv_mul j]
        push_cast
        field_simp [Nat.cast_ne_zero.mpr hg0]
      exact hsmul ▸ S.smul_mem _ (Submodule.subset_span ⟨i₀, rfl⟩)
    have hvQ0 : (⟨vQ, hvQ_mem⟩ : S) ≠ 0 := fun h0 ↦ by
      have hvj : v j₀ = 0 := Int.cast_eq_zero.mp (congr_fun (congr_arg Subtype.val h0) j₀)
      have h := hv_mul j₀
      rw [hvj, mul_zero] at h
      exact hij₀ h.symm
    have hrow_int : ∀ i : Fin n, ∃ c : ℤ, ∀ j : Fin n, c * v j = A i j := by
      intro i
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hS hvQ0
        ⟨AQ.row i, Submodule.subset_span ⟨i, rfl⟩⟩
      have hce : ∀ j : Fin n, c * (v j : ℚ) = (A i j : ℚ) := fun j ↦ by
        simpa [AQ, vQ] using congr_fun (congr_arg Subtype.val hc) j
      have hden_dvd : ∀ j : Fin n, c.den ∣ (v j).natAbs := fun j ↦ by
        have hq := hce j
        rw [← Rat.num_div_den c] at hq
        have hz : (c.num : ℚ) * (v j : ℚ) = (c.den : ℚ) * (A i j : ℚ) := by
          field_simp [Nat.cast_ne_zero.mpr c.den_nz] at hq
          linarith
        have hzInt : c.num * v j = (c.den : ℤ) * A i j := by exact_mod_cast hz
        have hnat : c.num.natAbs * (v j).natAbs = c.den * (A i j).natAbs := by
          simpa [Int.natAbs_mul] using congr_arg Int.natAbs hzInt
        exact c.reduced.symm.dvd_of_dvd_mul_left ⟨(A i j).natAbs, hnat⟩
      have hden_one : c.den = 1 :=
        Nat.eq_one_of_dvd_one (hvgcd ▸ Finset.dvd_gcd fun j _ ↦ hden_dvd j)
      refine ⟨c.num, fun j ↦ ?_⟩
      have hq := hce j
      rw [← Rat.num_div_den c, hden_one, Nat.cast_one, div_one] at hq
      exact_mod_cast hq
    choose u hu using hrow_int
    have hu0 : u ≠ 0 := fun hu' ↦ by
      have h := hu i₀ j₀
      rw [hu', Pi.zero_apply, zero_mul] at h
      exact hij₀ h.symm
    exact ⟨u, v, hu0, hv0, ext fun i j ↦ (hu i j).symm⟩
  · rintro ⟨u, v, hu0, hv0, rfl⟩
    let uQ : Fin n → ℚ := fun i ↦ (u i : ℚ)
    let vQ : Fin n → ℚ := fun j ↦ (v j : ℚ)
    have hmap : (Matrix.vecMulVec u v).map (Int.castRingHom ℚ) = Matrix.vecMulVec uQ vQ := by
      ext i j; simp [uQ, vQ, vecMulVec_apply]
    rw [hmap]
    have hle : (Matrix.vecMulVec uQ vQ).rank ≤ 1 := Matrix.rank_vecMulVec_le uQ vQ
    have hne : (Matrix.vecMulVec uQ vQ).rank ≠ 0 := fun hr ↦ by
      have hrange : LinearMap.range (Matrix.vecMulVec uQ vQ).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr
      have h0 : Matrix.vecMulVec uQ vQ = 0 := by
        ext i j
        have hmem : (Matrix.vecMulVec uQ vQ).mulVecLin (Pi.single j 1) ∈
            (⊥ : Submodule ℚ (Fin n → ℚ)) := hrange ▸ ⟨Pi.single j 1, rfl⟩
        rw [Submodule.mem_bot] at hmem
        simpa [mulVec_single] using congr_fun hmem i
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
      have hij : (u i₀ : ℚ) * (v j₀ : ℚ) = 0 := by
        simpa [vecMulVec_apply, uQ, vQ] using congr_fun (congr_fun h0 i₀) j₀
      rcases mul_eq_zero.mp hij with h | h
      · exact hi₀ (Int.cast_eq_zero.mp h)
      · exact hj₀ (Int.cast_eq_zero.mp h)
    omega

private lemma vecMulVec_inj_of_coprime {n : ℕ} (hn : 2 ≤ n)
    {u u' v v' : Fin n → ℤ} (hu : u ≠ 0)
    (hv0 : 0 < v ⟨0, by omega⟩) (hv0' : 0 < v' ⟨0, by omega⟩)
    (hcop : Nat.Coprime (v ⟨0, by omega⟩).natAbs (v ⟨1, by omega⟩).natAbs)
    (hcop' : Nat.Coprime (v' ⟨0, by omega⟩).natAbs (v' ⟨1, by omega⟩).natAbs)
    (heq : Matrix.vecMulVec u v = Matrix.vecMulVec u' v') :
    u = u' ∧ v = v' := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
  have hk0 : u k * v i0 = u' k * v' i0 := by
    simpa [vecMulVec_apply] using congr_fun (congr_fun heq k) i0
  have hk1 : u k * v i1 = u' k * v' i1 := by
    simpa [vecMulVec_apply] using congr_fun (congr_fun heq k) i1
  have hk' : u' k ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hk0
    rcases mul_eq_zero.mp hk0 with h | h
    · exact hk h
    · exact (ne_of_gt hv0) h
  have hcross : v i0 * v' i1 = v i1 * v' i0 := mul_left_cancel₀ hk <| by
    calc
      u k * (v i0 * v' i1) = (u k * v i0) * v' i1 := by ring
      _ = (u' k * v' i0) * v' i1 := by rw [hk0]
      _ = (u' k * v' i1) * v' i0 := by ring
      _ = (u k * v i1) * v' i0 := by rw [← hk1]
      _ = u k * (v i1 * v' i0) := by ring
  have hnat : (v i0).natAbs * (v' i1).natAbs = (v i1).natAbs * (v' i0).natAbs := by
    simpa [Int.natAbs_mul] using congr_arg Int.natAbs hcross
  have heq0_nat : (v i0).natAbs = (v' i0).natAbs := by
    change Nat.Coprime (v i0).natAbs (v i1).natAbs at hcop
    change Nat.Coprime (v' i0).natAbs (v' i1).natAbs at hcop'
    exact Nat.dvd_antisymm
      (hcop.dvd_of_dvd_mul_left ⟨(v' i1).natAbs, by
        rw [← hnat, mul_comm (v i0).natAbs]⟩)
      (hcop'.dvd_of_dvd_mul_left ⟨(v i1).natAbs, by
        rw [mul_comm (v' i1).natAbs, hnat, mul_comm]⟩)
  have heq0 : v i0 = v' i0 := by
    have h1 : (v i0).natAbs = v i0 := Int.natAbs_of_nonneg hv0.le
    have h2 : (v' i0).natAbs = v' i0 := Int.natAbs_of_nonneg hv0'.le
    linarith [congr_arg (Nat.cast (R := ℤ)) heq0_nat]
  have huk : u k = u' k := mul_right_cancel₀ (ne_of_gt hv0') (heq0 ▸ hk0)
  refine ⟨?_, ?_⟩
  · ext i
    have hi0 : u i * v i0 = u' i * v' i0 := by
      simpa [vecMulVec_apply] using congr_fun (congr_fun heq i) i0
    exact mul_right_cancel₀ (ne_of_gt hv0') (heq0 ▸ hi0)
  · ext j
    have hkj : u k * v j = u' k * v' j := by
      simpa [vecMulVec_apply] using congr_fun (congr_fun heq k) j
    exact mul_left_cancel₀ hk' (huk ▸ hkj)

end RankHelpers

section RankOneUpper

private lemma fixedRankIntCount_one_isBigO {n : ℕ} (hn : 1 ≤ n) :
    (fun H : ℝ ↦ (fixedRankIntCount n 1 H : ℝ)) =O[Filter.atTop]
      fun H ↦ H ^ n * Real.log H := by
  classical
  let C : ℝ := 2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with H hH
  have hH1 : 1 ≤ H := (Real.one_lt_exp_iff.mpr one_pos).le.trans hH
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hlog1 : 1 ≤ Real.log H :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hH)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hH0 n) (zero_le_one.trans hlog1))]
  let vecBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊H⌋) ⌊H⌋
  let pairs : Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
    (vecBox ×ˢ vecBox).filter fun p ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∀ i j : Fin n, (|p.1 i * p.2 j| : ℝ) ≤ H
  have hsub : fixedRankIntMatrices n 1 H ⊆ pairs.image fun p ↦ Matrix.vecMulVec p.1 p.2 := by
    intro A hA
    rw [mem_fixedRankIntMatrices_iff] at hA
    obtain ⟨u, v, hu, hv, rfl⟩ := (rank_map_int_eq_one_iff A).mp hA.2
    have hbound : ∀ i j : Fin n, (|u i * v j| : ℝ) ≤ H := fun i j ↦ by
      simpa [vecMulVec_apply] using hA.1 i j
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    have hui₀ : (1 : ℝ) ≤ (|u i₀| : ℝ) := by exact_mod_cast Int.one_le_abs hi₀
    have hvj₀ : (1 : ℝ) ≤ (|v j₀| : ℝ) := by exact_mod_cast Int.one_le_abs hj₀
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
        Fintype.mem_piFinset.mpr fun j ↦ ?_⟩, hu, hv, hbound⟩, rfl⟩
    · rw [← abs_int_cast_le_iff_mem_Icc]
      calc (|u i| : ℝ) = (|u i| : ℝ) * 1 := (mul_one _).symm
        _ ≤ (|u i| : ℝ) * (|v j₀| : ℝ) := mul_le_mul_of_nonneg_left hvj₀ (by positivity)
        _ = (|u i * v j₀| : ℝ) := by exact_mod_cast (abs_mul (u i) (v j₀)).symm
        _ ≤ H := hbound i j₀
    · rw [← abs_int_cast_le_iff_mem_Icc]
      calc (|v j| : ℝ) = 1 * (|v j| : ℝ) := (one_mul _).symm
        _ ≤ (|u i₀| : ℝ) * (|v j| : ℝ) := mul_le_mul_of_nonneg_right hui₀ (by positivity)
        _ = (|u i₀ * v j| : ℝ) := by exact_mod_cast (abs_mul (u i₀) (v j)).symm
        _ ≤ H := hbound i₀ j
  have hfin_nonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let maxNorm : (Fin n → ℤ) → ℕ := fun v ↦ Finset.univ.sup' hfin_nonempty fun j ↦ (v j).natAbs
  let slice : ℕ → Finset ((Fin n → ℤ) × (Fin n → ℤ)) := fun m ↦
    pairs.filter fun p ↦ maxNorm p.2 = m
  have hpairs_eq : pairs = (Finset.Icc 1 ⌊H⌋₊).biUnion slice := by
    ext p
    rw [Finset.mem_biUnion]
    refine ⟨fun hp ↦ ⟨maxNorm p.2, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩,
      fun ⟨_, _, hm⟩ ↦ (Finset.mem_filter.mp hm).1⟩
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hp).2.2.1
      exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj₀))
        (Finset.le_sup' (fun j ↦ (p.2 j).natAbs) (Finset.mem_univ j₀))
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hfin_nonempty fun j ↦ (p.2 j).natAbs
      have hp' := (Finset.mem_filter.mp hp).2
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp'.1
      have hui₀ : (1 : ℝ) ≤ (|p.1 i₀| : ℝ) := by exact_mod_cast Int.one_le_abs hi₀
      refine Nat.le_floor ?_
      change ((Finset.univ.sup' hfin_nonempty fun j ↦ (p.2 j).natAbs : ℕ) : ℝ) ≤ H
      rw [hj₀]
      calc (((p.2 j₀).natAbs : ℕ) : ℝ) = (|p.2 j₀| : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        _ = 1 * (|p.2 j₀| : ℝ) := (one_mul _).symm
        _ ≤ (|p.1 i₀| : ℝ) * (|p.2 j₀| : ℝ) := mul_le_mul_of_nonneg_right hui₀ (by positivity)
        _ = (|p.1 i₀ * p.2 j₀| : ℝ) := by exact_mod_cast (abs_mul (p.1 i₀) (p.2 j₀)).symm
        _ ≤ H := hp'.2.2 i₀ j₀
  have hslice_card : ∀ m ∈ Finset.Icc 1 ⌊H⌋₊,
      (slice m).card ≤ 2 * n * (2 * m + 1) ^ (n - 1) * (2 * ⌊H / m⌋₊ + 1) ^ n := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    let uBox : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊H / m⌋) ⌊H / m⌋
    let vBox : Finset (Fin n → ℤ) :=
      Finset.univ.biUnion fun j₀ : Fin n ↦
        Fintype.piFinset fun j : Fin n ↦
          if j = j₀ then ({-(m : ℤ), (m : ℤ)} : Finset ℤ)
          else Finset.Icc (-(m : ℤ)) (m : ℤ)
    have hslice_sub : slice m ⊆ uBox ×ˢ vBox := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hp, hmax⟩ := Finset.mem_filter.mp huv
      have hp' := (Finset.mem_filter.mp hp).2
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hfin_nonempty fun j ↦ (v j).natAbs
      have hvj₀ : (v j₀).natAbs = m := by dsimp only [maxNorm] at hmax; rw [← hj₀, hmax]
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
        Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩⟩
      · rw [← abs_int_cast_le_iff_mem_Icc, le_div_iff₀ hm_pos]
        calc (|u i| : ℝ) * (m : ℝ) = (|u i| : ℝ) * (|v j₀| : ℝ) := by
              congr 1; rw [← hvj₀, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          _ = (|u i * v j₀| : ℝ) := by exact_mod_cast (abs_mul (u i) (v j₀)).symm
          _ ≤ H := hp'.2.2 i j₀
      · split_ifs with hjj₀
        · subst hjj₀
          have : v j = (m : ℤ) ∨ v j = -(m : ℤ) := by
            rcases Int.natAbs_eq (v j) with h | h <;> [left; right] <;> rw [h, hvj₀]
          simpa [or_comm] using this
        · rw [Finset.mem_Icc, ← abs_le]
          have hle : (v j).natAbs ≤ m :=
            (Finset.le_sup' (fun k ↦ (v k).natAbs) (Finset.mem_univ j)).trans_eq hmax
          exact Int.natCast_natAbs (v j) ▸ Int.ofNat_le.mpr hle
    have hu_card : uBox.card = (2 * ⌊H / m⌋₊ + 1) ^ n := by
      have hfl : ⌊H / m⌋ = (⌊H / m⌋₊ : ℤ) :=
        (Int.natCast_floor_eq_floor (div_nonneg hH0 hm_pos.le)).symm
      have hi : (Finset.Icc (-⌊H / m⌋) ⌊H / m⌋).card = 2 * ⌊H / m⌋₊ + 1 := by
        rw [hfl, Int.card_Icc]; omega
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hi]
    have hv_card : vBox.card ≤ 2 * n * (2 * m + 1) ^ (n - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ j₀ : Fin n, (Fintype.piFinset fun j : Fin n ↦
            if j = j₀ then ({-(m : ℤ), (m : ℤ)} : Finset ℤ)
            else Finset.Icc (-(m : ℤ)) (m : ℤ)).card ≤ 2 * (2 * m + 1) ^ (n - 1) := fun j₀ ↦ by
        rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have h1 : (if j₀ = j₀ then ({-(m : ℤ), (m : ℤ)} : Finset ℤ)
            else Finset.Icc (-(m : ℤ)) (m : ℤ)).card ≤ 2 := by
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact Finset.card_le_two
        have h2 : ∏ x ∈ Finset.univ.erase j₀,
            (if x = j₀ then ({-(m : ℤ), (m : ℤ)} : Finset ℤ)
              else Finset.Icc (-(m : ℤ)) (m : ℤ)).card = (2 * m + 1) ^ (n - 1) := by
          have hprod : ∏ x ∈ Finset.univ.erase j₀,
              (if x = j₀ then ({-(m : ℤ), (m : ℤ)} : Finset ℤ)
                else Finset.Icc (-(m : ℤ)) (m : ℤ)).card =
              ∏ _x ∈ Finset.univ.erase j₀, (2 * m + 1) := by
            refine Finset.prod_congr rfl fun x hx ↦ ?_
            rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hx h).elim, Int.card_Icc]
            omega
          rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
            Finset.card_univ, Fintype.card_fin]
        exact h2 ▸ Nat.mul_le_mul_right _ h1
      calc ∑ j₀ : Fin n, _ ≤ ∑ _j₀ : Fin n, 2 * (2 * m + 1) ^ (n - 1) :=
            Finset.sum_le_sum fun j₀ _ ↦ hterm j₀
        _ = 2 * n * (2 * m + 1) ^ (n - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    calc (slice m).card ≤ (uBox ×ˢ vBox).card := Finset.card_le_card hslice_sub
      _ = vBox.card * uBox.card := by rw [Finset.card_product, mul_comm]
      _ ≤ 2 * n * (2 * m + 1) ^ (n - 1) * (2 * ⌊H / m⌋₊ + 1) ^ n := by
          rw [hu_card]; exact Nat.mul_le_mul_right _ hv_card
  have hsum_real : (pairs.card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 ⌊H⌋₊, (2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * H ^ n) * (m : ℝ)⁻¹ := by
    calc (pairs.card : ℝ) ≤ (∑ m ∈ Finset.Icc 1 ⌊H⌋₊, (slice m).card : ℕ) := by
          exact_mod_cast (hpairs_eq ▸ Finset.card_biUnion_le)
      _ = ∑ m ∈ Finset.Icc 1 ⌊H⌋₊, ((slice m).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊H⌋₊,
            (2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * H ^ n) * (m : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hm_le_H : (m : ℝ) ≤ H := (Nat.le_floor_iff hH0).mp (Finset.mem_Icc.mp hm).2
          have h1le_Hm : 1 ≤ H / m := (one_le_div hm_pos).mpr hm_le_H
          have h2m1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by
            have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1; linarith
          have h2f1 : 2 * (⌊H / m⌋₊ : ℝ) + 1 ≤ 3 * (H / m) := by
            have hf : (⌊H / m⌋₊ : ℝ) ≤ H / m := Nat.floor_le (div_nonneg hH0 hm_pos.le); linarith
          calc ((slice m).card : ℝ)
              ≤ 2 * (n : ℝ) * ((2 * (m : ℝ) + 1) ^ (n - 1)) *
                  ((2 * (⌊H / m⌋₊ : ℝ) + 1) ^ n) := by exact_mod_cast hslice_card m hm
            _ ≤ 2 * (n : ℝ) * ((3 * (m : ℝ)) ^ (n - 1)) * ((3 * (H / m)) ^ n) := by gcongr
            _ = 2 * (n : ℝ) * ((3 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n) *
                  (H ^ n * ((m : ℝ) ^ (n - 1) / (m : ℝ) ^ n)) := by
                rw [mul_pow, mul_pow, div_pow]; ring
            _ = (2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * H ^ n) * (m : ℝ)⁻¹ := by
                have hpow3 : (3 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n = (3 : ℝ) ^ (2 * n - 1) := by
                  rw [← pow_add]; congr 1; omega
                have hpowm : (m : ℝ) ^ (n - 1) / (m : ℝ) ^ n = (m : ℝ)⁻¹ := by
                  nth_rw 2 [show n = (n - 1) + 1 by omega]
                  rw [pow_add, pow_one, mul_comm ((m : ℝ) ^ (n - 1)),
                    div_mul_cancel_right₀ (pow_ne_zero (n - 1) hm_pos.ne')]
                rw [hpow3, hpowm]; ring
  have hharm : ∑ m ∈ Finset.Icc 1 ⌊H⌋₊, (m : ℝ)⁻¹ ≤ 1 + Real.log H := by
    have heq : (∑ m ∈ Finset.Icc 1 ⌊H⌋₊, (m : ℝ)⁻¹) = (harmonic ⌊H⌋₊ : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    exact heq ▸ harmonic_floor_le_one_add_log H hH1
  calc (fixedRankIntCount n 1 H : ℝ)
      ≤ (pairs.card : ℝ) := by
        rw [fixedRankIntCount_def]
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * H ^ n) *
          ∑ m ∈ Finset.Icc 1 ⌊H⌋₊, (m : ℝ)⁻¹ := by simpa [← Finset.mul_sum] using hsum_real
    _ ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * H ^ n) * (1 + Real.log H) := by gcongr
    _ ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (2 * n - 1) * H ^ n) * (2 * Real.log H) := by gcongr; linarith
    _ = C * (H ^ n * Real.log H) := by simp only [C]; ring

end RankOneUpper

section RankOneLower

private lemma card_coprimePairs_ge (N : ℕ) :
    ((N : ℝ) ^ 2) / 4 ≤
      ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℕ) : ℝ) := by
  let cop : ℕ → Finset (ℕ × ℕ) := fun M ↦
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p ↦ Nat.Coprime p.1 p.2
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hcard_Icc : ∀ M : ℕ, (Finset.Icc 1 M).card = M := fun M ↦ by rw [Nat.card_Icc]; omega
  have hcover : Finset.Icc 1 N ×ˢ Finset.Icc 1 N ⊆
      (Finset.Icc 1 N).biUnion fun d ↦ (cop (N / d)).image fun p ↦ (d * p.1, d * p.2) := by
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxy
    let d := Nat.gcd x y
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left y hxy.1.1
    have hdx : d ∣ x := Nat.gcd_dvd_left x y
    have hdy : d ∣ y := Nat.gcd_dvd_right x y
    refine Finset.mem_biUnion.mpr
      ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hxy.1.1 hdx).trans hxy.1.2⟩,
        Finset.mem_image.mpr ⟨(x / d, y / d), ?_,
        Prod.ext (Nat.mul_div_cancel' hdx) (Nat.mul_div_cancel' hdy)⟩⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd hxy.1.1 hdx) hd_pos, Nat.div_le_div_right hxy.1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hxy.2.1 hdy) hd_pos, Nat.div_le_div_right hxy.2.2⟩⟩,
      Nat.coprime_div_gcd_div_gcd hd_pos⟩
  have hN2 : N ^ 2 ≤ ∑ d ∈ Finset.Icc 1 N, (cop (N / d)).card := by
    calc N ^ 2 = (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).card := by
          rw [Finset.card_product, hcard_Icc, sq]
      _ ≤ _ := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (cop (N / d)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
  have hsplit : ∑ d ∈ Finset.Icc 1 N, (cop (N / d)).card =
      (cop N).card + ∑ d ∈ Finset.Icc 2 N, (cop (N / d)).card := by
    have hIoc : Finset.Ioc 1 N = Finset.Icc 2 N := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hN1, Nat.div_one, hIoc]
  have hN2_real : (N : ℝ) ^ 2 ≤
      ((cop N).card : ℝ) + ∑ d ∈ Finset.Icc 2 N, ((cop (N / d)).card : ℝ) := by
    exact_mod_cast hN2.trans_eq hsplit
  have htail_le : ∑ d ∈ Finset.Icc 2 N, ((cop (N / d)).card : ℝ) ≤
      (N : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 N, ((d : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hd).1])
    have hcop_le : (cop (N / d)).card ≤ (N / d) ^ 2 := by
      calc (cop (N / d)).card ≤ (Finset.Icc 1 (N / d) ×ˢ Finset.Icc 1 (N / d)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (N / d) ^ 2 := by rw [Finset.card_product, hcard_Icc, sq]
    calc ((cop (N / d)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcop_le
      _ ≤ ((N : ℝ) / (d : ℝ)) ^ 2 := by gcongr; exact Nat.cast_div_le
      _ = (N : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
  have hinv_sq : ∑ d ∈ Finset.Icc 2 N, ((d : ℝ) ^ 2)⁻¹ ≤ 3 / 4 := by
    by_cases hN2' : N < 2
    · have : N = 1 := by omega
      subst this; norm_num
    have h2N : 2 ≤ N := by omega
    rw [← Finset.add_sum_Ioc_eq_sum_Icc h2N]
    have hIoc : Finset.Ioc 2 N = Finset.Icc 3 N := by
      ext x; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have htele : ∀ k : ℕ, 3 ≤ k →
        ∑ d ∈ Finset.Icc 3 k, (((d : ℝ) - 1)⁻¹ - (d : ℝ)⁻¹) = (2 : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    have h3 : ∑ d ∈ Finset.Icc 3 N, ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
      calc ∑ d ∈ Finset.Icc 3 N, ((d : ℝ) ^ 2)⁻¹
          ≤ ∑ d ∈ Finset.Icc 3 N, (((d : ℝ) - 1)⁻¹ - (d : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
            have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
              have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
              linarith
            have hinv_le : ((d : ℝ) ^ 2)⁻¹ ≤ (((d : ℝ) - 1) * (d : ℝ))⁻¹ :=
              inv_anti₀ (mul_pos hd1 hd0) (by nlinarith)
            exact hinv_le.trans_eq (by field_simp [hd0.ne', hd1.ne']; ring)
        _ = (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
            by_cases hN3 : 3 ≤ N
            · exact htele N hN3
            · have : N = 2 := by omega
              subst this; norm_num
        _ ≤ 1 / 2 := by
            have hinv0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
            linarith
    rw [hIoc]
    norm_num at h3 ⊢
    linarith
  have hcomb : (N : ℝ) ^ 2 ≤ ((cop N).card : ℝ) + (N : ℝ) ^ 2 * (3 / 4) := by
    calc (N : ℝ) ^ 2 ≤ ((cop N).card : ℝ) + ∑ d ∈ Finset.Icc 2 N, ((cop (N / d)).card : ℝ) :=
          hN2_real
      _ ≤ ((cop N).card : ℝ) + (N : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 N, ((d : ℝ) ^ 2)⁻¹ := by gcongr
      _ ≤ ((cop N).card : ℝ) + (N : ℝ) ^ 2 * (3 / 4) := by gcongr
  linarith

private noncomputable def dyadicU (n : ℕ) (H : ℝ) (M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (⌊H / (4 * M : ℝ)⌋₊ : ℤ)

private def dyadicXY (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) (4 * M) ×ˢ Finset.Icc (1 : ℤ) (4 * M)).filter fun p ↦
    Nat.Coprime p.1.natAbs p.2.natAbs ∧ ¬ (p.1 ≤ M ∧ p.2 ≤ M)

private def dyadicV {n : ℕ} (hn : 2 ≤ n) (M : ℕ) : Finset (Fin n → ℤ) :=
  let restIdx := {j : Fin n // j ≠ ⟨0, by omega⟩ ∧ j ≠ ⟨1, by omega⟩}
  let rSet : Finset (restIdx → ℤ) := Fintype.piFinset fun _ : restIdx ↦ Finset.Icc (1 : ℤ) (4 * M)
  (dyadicXY M ×ˢ rSet).image fun q j ↦
    if hj0 : j = ⟨0, by omega⟩ then q.1.1
    else if hj1 : j = ⟨1, by omega⟩ then q.1.2
    else q.2 ⟨j, ⟨hj0, hj1⟩⟩

private lemma dyadicXY_card_ge (M : ℕ) :
    3 * (M : ℝ) ^ 2 ≤ ((dyadicXY M).card : ℝ) := by
  let bigCop := (Finset.Icc 1 (4 * M) ×ˢ Finset.Icc 1 (4 * M)).filter fun p ↦ Nat.Coprime p.1 p.2
  let smallBox := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let fMap : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hf_inj : Function.Injective fMap := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    simp only [fMap, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  have hsub : (bigCop \ smallBox).image fMap ⊆ dyadicXY M := by
    rintro ⟨x, y⟩ hxy'
    rcases Finset.mem_image.mp hxy' with ⟨p, hp, hp_eq⟩
    rcases p with ⟨a, b⟩
    simp only [fMap, Prod.mk.injEq] at hp_eq
    obtain ⟨rfl, rfl⟩ := hp_eq
    rw [Finset.mem_sdiff] at hp
    have hbig := Finset.mem_filter.mp hp.1
    rcases Finset.mem_product.mp hbig.1 with ⟨ha, hb⟩
    dsimp only at ha hb
    rw [Finset.mem_Icc] at ha hb
    rw [dyadicXY, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only
    refine ⟨⟨⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩,
      ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩⟩,
      by simpa using hbig.2, fun hle ↦ hp.2 ?_⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only
    exact ⟨⟨ha.1, by exact_mod_cast hle.1⟩, ⟨hb.1, by exact_mod_cast hle.2⟩⟩
  have hcard_big : ((4 * M : ℕ) : ℝ) ^ 2 / 4 ≤ (bigCop.card : ℝ) := card_coprimePairs_ge (4 * M)
  have hcard_small : (smallBox.card : ℝ) = (M : ℝ) ^ 2 := by
    have hIcc : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
    exact_mod_cast (by rw [Finset.card_product, hIcc, sq] : smallBox.card = M ^ 2)
  have hsdiff : bigCop.card - smallBox.card ≤ (bigCop \ smallBox).card := by
    have := Finset.card_sdiff_add_card_inter bigCop smallBox
    have hinter : (bigCop ∩ smallBox).card ≤ smallBox.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  calc 3 * (M : ℝ) ^ 2 = ((4 * M : ℕ) : ℝ) ^ 2 / 4 - (M : ℝ) ^ 2 := by push_cast; ring
    _ ≤ (bigCop.card : ℝ) - (smallBox.card : ℝ) := by linarith
    _ ≤ ((bigCop \ smallBox).card : ℝ) := by
        rcases le_or_gt smallBox.card bigCop.card with h | h
        · exact_mod_cast hsdiff
        · have : (bigCop.card : ℝ) - (smallBox.card : ℝ) ≤ 0 := by
            have : (bigCop.card : ℝ) < (smallBox.card : ℝ) := by exact_mod_cast h
            linarith
          exact this.trans (Nat.cast_nonneg _)
    _ = (((bigCop \ smallBox).image fMap).card : ℝ) := by
        rw [Finset.card_image_of_injective _ hf_inj]
    _ ≤ ((dyadicXY M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

private lemma dyadicV_card_ge {n : ℕ} (hn : 2 ≤ n) (M : ℕ) :
    3 * (M : ℝ) ^ n ≤ ((dyadicV hn M).card : ℝ) := by
  let restIdx := {j : Fin n // j ≠ ⟨0, by omega⟩ ∧ j ≠ ⟨1, by omega⟩}
  have hrest_card : Fintype.card restIdx = n - 2 := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let s : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hcompl : Fintype.card restIdx = Fintype.card {j : Fin n // j ∉ s} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp [s, not_or])
    rw [hcompl, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      Finset.card_pair h01]
  have hv_inj : Function.Injective (fun q : (ℤ × ℤ) × (restIdx → ℤ) ↦
      fun j : Fin n ↦
        if hj0 : j = ⟨0, by omega⟩ then q.1.1
        else if hj1 : j = ⟨1, by omega⟩ then q.1.2
        else q.2 ⟨j, ⟨hj0, hj1⟩⟩) := by
    rintro ⟨⟨x₁, y₁⟩, r₁⟩ ⟨⟨x₂, y₂⟩, r₂⟩ hq
    have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    have hx : x₁ = x₂ := by simpa using congr_fun hq ⟨0, by omega⟩
    have hy : y₁ = y₂ := by
      have h := congr_fun hq ⟨1, by omega⟩
      dsimp only at h
      simpa [Fin.ext_iff] using h
    have hr : r₁ = r₂ := by
      ext ⟨j, hj0, hj1⟩
      have h := congr_fun hq j
      dsimp only at h
      split_ifs at h <;> simp_all [Fin.ext_iff]
    simp [hx, hy, hr]
  have hr_card : (M : ℝ) ^ (n - 2) ≤
      (((Fintype.piFinset fun _ : restIdx ↦ Finset.Icc (1 : ℤ) (4 * M)).card : ℕ) : ℝ) := by
    have hIcc : (Finset.Icc (1 : ℤ) (4 * M)).card = 4 * M := by rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hrest_card, hIcc]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg M)
      (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]) (n - 2)
  have hv_eq : (dyadicV hn M).card = (dyadicXY M).card *
      (Fintype.piFinset fun _ : restIdx ↦ Finset.Icc (1 : ℤ) (4 * M)).card := by
    rw [dyadicV, Finset.card_image_of_injective _ hv_inj, Finset.card_product]
  rw [hv_eq]; push_cast
  calc 3 * (M : ℝ) ^ n = (3 * (M : ℝ) ^ 2) * (M : ℝ) ^ (n - 2) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ ((dyadicXY M).card : ℝ) * _ :=
        mul_le_mul (dyadicXY_card_ge M) hr_card (by positivity) (by positivity)

private lemma mul_log_isBigO_fixedRankIntCount_one {n : ℕ} (hn : 2 ≤ n) :
    (fun H : ℝ ↦ H ^ n * Real.log H) =O[Filter.atTop]
      fun H ↦ (fixedRankIntCount n 1 H : ℝ) := by
  let c0 : ℝ := (3 / 8 ^ n) / (4 * Real.log 4)
  have hc0 : 0 < c0 := by positivity
  refine IsBigO.of_bound (c0⁻¹) ?_
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with H hH
  have hH0 : 0 ≤ H := by linarith
  have hlog0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hH0 n) hlog0),
    Real.norm_of_nonneg (Nat.cast_nonneg _), le_inv_mul_iff₀ hc0]
  let K : ℕ := Nat.log 4 ⌊H⌋₊
  have hfl16 : 16 ≤ ⌊H⌋₊ := Nat.le_floor (by exact_mod_cast hH)
  have hK2 : 2 ≤ K := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 2 ≤ ⌊H⌋₊)
  have hK_pow : 4 ^ K ≤ ⌊H⌋₊ := Nat.pow_log_le_self 4 (by omega)
  let block : ℕ → Finset ((Fin n → ℤ) × (Fin n → ℤ)) := fun k ↦
    dyadicU n H (4 ^ k) ×ˢ dyadicV hn (4 ^ k)
  let allPairs : Finset ((Fin n → ℤ) × (Fin n → ℤ)) := (Finset.range K).biUnion block
  have hpair_mem : ∀ k ∈ Finset.range K, ∀ p ∈ block k,
      p.1 ≠ 0 ∧ 0 < p.2 ⟨0, by omega⟩ ∧
        Nat.Coprime (p.2 ⟨0, by omega⟩).natAbs (p.2 ⟨1, by omega⟩).natAbs ∧
        4 ^ k < max (p.2 ⟨0, by omega⟩) (p.2 ⟨1, by omega⟩) ∧
        max (p.2 ⟨0, by omega⟩) (p.2 ⟨1, by omega⟩) ≤ 4 ^ (k + 1) ∧
        Matrix.vecMulVec p.1 p.2 ∈ fixedRankIntMatrices n 1 H := by
    intro k hk p hp
    have hkK : k < K := Finset.mem_range.mp hk
    have h4M_le : ((4 * 4 ^ k : ℕ) : ℝ) ≤ H :=
      (Nat.cast_le.mpr ((show 4 * 4 ^ k = 4 ^ (k + 1) by ring) ▸
        (Nat.pow_le_pow_right (by norm_num) hkK).trans hK_pow)).trans (Nat.floor_le hH0)
    have hM_pos : (0 : ℝ) < 4 * (4 ^ k : ℕ) := by positivity
    rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    rcases Finset.mem_image.mp hv with ⟨⟨⟨x, y⟩, r⟩, hxyr, hv_eq⟩
    rcases Finset.mem_product.mp hxyr with ⟨hxy, hr⟩
    rw [dyadicXY, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxy
    have hu_bound : ∀ i : Fin n, 1 ≤ p.1 i ∧ (p.1 i : ℝ) ≤ H / (4 * (4 ^ k : ℕ) : ℝ) := fun i ↦ by
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
      exact ⟨hi.1, (by exact_mod_cast hi.2 : (p.1 i : ℝ) ≤ _).trans
        (Nat.floor_le (div_nonneg hH0 hM_pos.le))⟩
    have hu_ne : p.1 ≠ 0 := fun h0 ↦ by
      have := (hu_bound ⟨0, by omega⟩).1; rw [h0, Pi.zero_apply] at this; omega
    have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    have hv0_eq : p.2 ⟨0, by omega⟩ = x := by rw [← hv_eq]; simp
    have hv1_eq : p.2 ⟨1, by omega⟩ = y := by
      rw [← hv_eq]; dsimp only
      split_ifs with h1 h2
      · exact absurd h1 h01
      · rfl
      · exact absurd rfl h2
    have hv_bound : ∀ j : Fin n, 1 ≤ p.2 j ∧ (p.2 j : ℝ) ≤ 4 * (4 ^ k : ℕ) := fun j ↦ by
      rw [← hv_eq]; dsimp only; split_ifs with hj0 hj1
      · exact ⟨hxy.1.1.1, by exact_mod_cast hxy.1.1.2⟩
      · exact ⟨hxy.1.2.1, by exact_mod_cast hxy.1.2.2⟩
      · have hjr := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr ⟨j, ⟨hj0, hj1⟩⟩)
        exact ⟨hjr.1, by exact_mod_cast hjr.2⟩
    have hv_ne : p.2 ≠ 0 := fun h0 ↦ by
      have h := congr_fun h0 ⟨0, by omega⟩
      rw [hv0_eq, Pi.zero_apply] at h
      linarith [hxy.1.1.1]
    refine ⟨hu_ne, hv0_eq ▸ hxy.1.1.1, hv0_eq ▸ hv1_eq ▸ hxy.2.1, ?_, ?_, ?_⟩
    · rw [hv0_eq, hv1_eq]; by_contra hle; push Not at hle
      exact hxy.2.2 ⟨by exact_mod_cast (le_max_left x y).trans hle,
        by exact_mod_cast (le_max_right x y).trans hle⟩
    · rw [hv0_eq, hv1_eq]
      exact max_le (hxy.1.1.2.trans_eq (by push_cast; ring))
        (hxy.1.2.2.trans_eq (by push_cast; ring))
    · rw [mem_fixedRankIntMatrices_iff]
      refine ⟨fun i j ↦ ?_, (rank_map_int_eq_one_iff _).mpr ⟨p.1, p.2, hu_ne, hv_ne, rfl⟩⟩
      simp only [vecMulVec_apply]
      have hpos : 0 ≤ p.1 i * p.2 j := mul_nonneg (by linarith [(hu_bound i).1])
        (by linarith [(hv_bound j).1])
      rw [← Int.cast_abs, abs_of_nonneg hpos]; push_cast
      calc (p.1 i : ℝ) * (p.2 j : ℝ) ≤ (H / (4 * (4 ^ k : ℕ) : ℝ)) * (4 * (4 ^ k : ℕ) : ℝ) :=
            mul_le_mul (hu_bound i).2 (hv_bound j).2
              (by exact_mod_cast (by linarith [(hv_bound j).1] : (0 : ℤ) ≤ p.2 j))
              (div_nonneg hH0 hM_pos.le)
        _ = H := div_mul_cancel₀ H hM_pos.ne'
  have hall_inj : Set.InjOn (fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦ Matrix.vecMulVec p.1 p.2)
      (allPairs : Set ((Fin n → ℤ) × (Fin n → ℤ))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp₁) with ⟨k₁, hk₁, hpk₁⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp₂) with ⟨k₂, hk₂, hpk₂⟩
    have h1 := hpair_mem k₁ hk₁ p₁ hpk₁
    have h2 := hpair_mem k₂ hk₂ p₂ hpk₂
    obtain ⟨hu, hv⟩ := vecMulVec_inj_of_coprime hn h1.1 h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1 heq
    exact Prod.ext hu hv
  have hall_sub : allPairs.image (fun p ↦ Matrix.vecMulVec p.1 p.2) ⊆
      fixedRankIntMatrices n 1 H := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    exact (hpair_mem k hk p hpk).2.2.2.2.2
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint block := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := hpair_mem k₁ hk₁ p hp₁
    have h2 := hpair_mem k₂ hk₂ p hp₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (4 ^ (k₁ + 1) : ℤ) ≤ 4 ^ k₂ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlt
      linarith [h1.2.2.2.2.1, h2.2.2.2.1]
    · have hpow : (4 ^ (k₂ + 1) : ℤ) ≤ 4 ^ k₁ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlt
      linarith [h2.2.2.2.2.1, h1.2.2.2.1]
  have hblock_card : ∀ k ∈ Finset.range K, (3 / 8 ^ n) * H ^ n ≤ ((block k).card : ℝ) := by
    intro k hk
    let M : ℕ := 4 ^ k
    have hM_pos : 0 < M := pow_pos (by norm_num) k
    have h4M_le : ((4 * M : ℕ) : ℝ) ≤ H :=
      (Nat.cast_le.mpr ((show 4 * M = 4 ^ (k + 1) by ring) ▸
        (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hk)).trans hK_pow)).trans
        (Nat.floor_le hH0)
    have hu_card : (H / (8 * (M : ℝ))) ^ n ≤ ((dyadicU n H M).card : ℝ) := by
      have hu_eq : (dyadicU n H M).card = ⌊H / (4 * M : ℝ)⌋₊ ^ n := by
        rw [dyadicU, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; rw [Int.card_Icc]; omega
      have hdiv1 : 1 ≤ H / (4 * (M : ℝ)) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast h4M_le)
      have hfl_ge : H / (8 * (M : ℝ)) ≤ (⌊H / (4 * (M : ℝ))⌋₊ : ℝ) := by
        have hlt : H / (4 * (M : ℝ)) < (⌊H / (4 * (M : ℝ))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (1 : ℝ) ≤ (⌊H / (4 * (M : ℝ))⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hdiv1
        have hdiv_eq : H / (8 * (M : ℝ)) = (H / (4 * (M : ℝ))) / 2 := by ring
        linarith
      rw [hu_eq]; push_cast
      exact pow_le_pow_left₀ (by positivity) hfl_ge n
    rw [show (block k).card = (dyadicU n H M).card * (dyadicV hn M).card from
      Finset.card_product _ _]
    push_cast
    calc (3 / 8 ^ n) * H ^ n = (H / (8 * (M : ℝ))) ^ n * (3 * (M : ℝ) ^ n) := by
          rw [div_pow, mul_pow]; field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']
      _ ≤ ((dyadicU n H M).card : ℝ) * ((dyadicV hn M).card : ℝ) :=
          mul_le_mul hu_card (dyadicV_card_ge hn M) (by positivity) (by positivity)
  have hK_log : Real.log H / (4 * Real.log 4) ≤ (K : ℝ) := by
    have hlt : ⌊H⌋₊ < 4 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊H⌋₊
    have hH2_lt : H / 2 < (4 ^ (K + 1) : ℝ) := by
      have h1 : H < (⌊H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one H
      have h2 : (⌊H⌋₊ : ℝ) + 1 ≤ (4 ^ (K + 1) : ℝ) := by exact_mod_cast hlt
      linarith
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log (H / 2) < ((K + 1 : ℕ) : ℝ) * Real.log 4 :=
      (Real.log_lt_log (by positivity) hH2_lt).trans_eq (Real.log_pow 4 (K + 1))
    have hlog_div : Real.log (H / 2) = Real.log H - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    have hlog16 : 4 * Real.log 2 ≤ Real.log H := by
      have h := Real.log_le_log (by norm_num) hH
      rwa [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      push_cast; linarith
    have hbound : Real.log H / 2 ≤ 2 * (K : ℝ) * Real.log 4 := by
      calc Real.log H / 2 ≤ Real.log (H / 2) := by linarith
        _ ≤ ((K + 1 : ℕ) : ℝ) * Real.log 4 := hlog_lt.le
        _ ≤ (2 * (K : ℝ)) * Real.log 4 := mul_le_mul_of_nonneg_right hK1_le hlog4.le
    rw [div_le_iff₀ (by positivity)]; linarith
  calc c0 * (H ^ n * Real.log H)
      = (Real.log H / (4 * Real.log 4)) * ((3 / 8 ^ n) * H ^ n) := by simp only [c0]; ring
    _ ≤ (K : ℝ) * ((3 / 8 ^ n) * H ^ n) := mul_le_mul_of_nonneg_right hK_log (by positivity)
    _ = ∑ _k ∈ Finset.range K, (3 / 8 ^ n) * H ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, ((block k).card : ℝ) := Finset.sum_le_sum hblock_card
    _ = (allPairs.card : ℝ) := by exact_mod_cast (Finset.card_biUnion hdisj).symm
    _ = ((allPairs.image (fun p ↦ Matrix.vecMulVec p.1 p.2)).card : ℝ) := by
        rw [Finset.card_image_of_injOn hall_inj]
    _ ≤ (fixedRankIntCount n 1 H : ℝ) := by
        rw [fixedRankIntCount_def]; exact_mod_cast Finset.card_le_card hall_sub

end RankOneLower

section RankOnePublic

/-- The number of `n × n` integer matrices of rational rank `1` with sup norm at most `H` has
order `Θ(H ^ n * Real.log H)` as `H → ∞`, for every `n ≥ 2`. -/
theorem fixedRankIntCount_one_isTheta {n : ℕ} (hn : 2 ≤ n) :
    (fun H : ℝ ↦ (fixedRankIntCount n 1 H : ℝ)) =Θ[Filter.atTop]
      fun H ↦ H ^ n * Real.log H :=
  ⟨fixedRankIntCount_one_isBigO (by omega), mul_log_isBigO_fixedRankIntCount_one hn⟩

/-- The number of `n × n` integer matrices of rational rank `1` with $\ell^2$ norm at most `H`
has order `Θ(H ^ n * Real.log H)` as `H → ∞`, for every `n ≥ 2`. -/
theorem fixedRankIntL2Count_one_isTheta {n : ℕ} (hn : 2 ≤ n) :
    (fun H : ℝ ↦ (fixedRankIntL2Count n 1 H : ℝ)) =Θ[Filter.atTop]
      fun H ↦ H ^ n * Real.log H := by
  have hupper : (fun H : ℝ ↦ (fixedRankIntL2Count n 1 H : ℝ)) =O[Filter.atTop]
      fun H ↦ H ^ n * Real.log H := by
    have hle : (fun H : ℝ ↦ (fixedRankIntL2Count n 1 H : ℝ)) =O[Filter.atTop]
        fun H ↦ (fixedRankIntCount n 1 H : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
        one_mul]
      exact_mod_cast fixedRankIntL2Count_le_fixedRankIntCount hH
    exact hle.trans (fixedRankIntCount_one_isTheta hn).1
  have hlower : (fun H : ℝ ↦ H ^ n * Real.log H) =O[Filter.atTop]
      fun H ↦ (fixedRankIntL2Count n 1 H : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hscale : (fun H : ℝ ↦ H ^ n * Real.log H) =O[Filter.atTop]
        fun H ↦ (H / n) ^ n * Real.log (H / n) := by
      refine IsBigO.of_bound (2 * (n : ℝ) ^ n) ?_
      filter_upwards [eventually_ge_atTop ((n : ℝ) ^ 2)] with H hH
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hH4 : (4 : ℝ) ≤ H := by nlinarith
      have hH_pos : 0 < H := by linarith
      have hHn : (n : ℝ) ≤ H / n := (le_div_iff₀ hn_pos).mpr (by nlinarith)
      have hlog_Hn : Real.log H / 2 ≤ Real.log (H / n) := by
        have h1 : Real.log ((n : ℝ) ^ 2) ≤ Real.log H := Real.log_le_log (by positivity) hH
        rw [Real.log_pow, Real.log_div hH_pos.ne' hn_pos.ne'] at *
        norm_num at h1; linarith
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hH_pos.le n) (Real.log_nonneg (by linarith))),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (div_nonneg hH_pos.le hn_pos.le) n)
          (Real.log_nonneg (by linarith)))]
      calc H ^ n * Real.log H = (n : ℝ) ^ n * (H / n) ^ n * Real.log H := by
            rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hn_pos.ne')]
        _ ≤ (n : ℝ) ^ n * (H / n) ^ n * (2 * Real.log (H / n)) := by gcongr; linarith
        _ = 2 * (n : ℝ) ^ n * ((H / n) ^ n * Real.log (H / n)) := by ring
    have hcomp : (fun H : ℝ ↦ (H / n) ^ n * Real.log (H / n)) =O[Filter.atTop]
        fun H ↦ (fixedRankIntCount n 1 (H / n) : ℝ) :=
      (fixedRankIntCount_one_isTheta hn).2.comp_tendsto
        (Filter.Tendsto.atTop_div_const hn_pos tendsto_id)
    have hle2 : (fun H : ℝ ↦ (fixedRankIntCount n 1 (H / n) : ℝ)) =O[Filter.atTop]
        fun H ↦ (fixedRankIntL2Count n 1 H : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
        one_mul]
      have hbd := fixedRankIntCount_le_fixedRankIntL2Count_mul (n := n) (k := 1)
        (div_nonneg hH hn_pos.le)
      rw [mul_div_cancel₀ H hn_pos.ne'] at hbd
      exact_mod_cast hbd
    exact hscale.trans (hcomp.trans hle2)
  exact ⟨hupper, hlower⟩

end RankOnePublic

section Sharpness

private lemma not_log_isBigO_one :
    ¬ (Real.log =O[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hC
  let H : ℝ := max H₀ (Real.exp (|C| + 1))
  have h1 : ‖Real.log H‖ ≤ C * ‖(1 : ℝ)‖ := hH₀ H (le_max_left _ _)
  have hlog : |C| + 1 ≤ Real.log H :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (le_max_right _ _))
  have hnorm : |C| + 1 ≤ |Real.log H| := hlog.trans (le_abs_self _)
  simp only [Real.norm_eq_abs, norm_one, mul_one] at h1
  linarith [le_abs_self C]

/-- For every `H ≥ 0`, the zero matrix is the unique `n × n` integer matrix of rank `0` and sup
norm at most `H`. -/
theorem fixedRankIntCount_zero_eq_one {n : ℕ} {H : ℝ} (hH : 0 ≤ H) :
    fixedRankIntCount n 0 H = 1 := by
  have hset : fixedRankIntMatrices n 0 H = {0} := by
    ext A
    rw [mem_fixedRankIntMatrices_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hr⟩ ↦ (rank_map_int_eq_zero_iff A).mp hr,
      fun hA ↦ ⟨fun i j ↦ by simp [hA, hH], by simp [hA]⟩⟩
  rw [fixedRankIntCount_def, hset, Finset.card_singleton]

/-- The rank-`0` matrix count does not grow like `H ^ (0 * n) * Real.log H`. -/
theorem not_fixedRankIntCount_zero_isTheta (n : ℕ) :
    ¬ ((fun H : ℝ ↦ (fixedRankIntCount n 0 H : ℝ)) =Θ[Filter.atTop]
      fun H ↦ H ^ (0 * n) * Real.log H) := by
  intro h
  have h1 : (fun H : ℝ ↦ (fixedRankIntCount n 0 H : ℝ)) =ᶠ[Filter.atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
    rw [fixedRankIntCount_zero_eq_one hH, Nat.cast_one]
  have h2 : (fun H : ℝ ↦ H ^ (0 * n) * Real.log H) =ᶠ[Filter.atTop] Real.log := by
    filter_upwards with H; simp
  exact not_log_isBigO_one (h2.symm.trans_isBigO (h.2.trans_eventuallyEq h1))

private lemma card_boxMatrices_det_eq_zero_le :
    ∀ n N : ℕ,
      (((Fintype.piFinset fun _ : Fin n ↦
          Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N).map
        Matrix.of.toEmbedding).filter fun A : Matrix (Fin n) (Fin n) ℤ ↦ A.det = 0).card ≤
      n * (2 * N + 1) ^ (n ^ 2 - 1)
  | 0, N => by
    have hempty : (((Fintype.piFinset fun _ : Fin 0 ↦
        Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc (-(N : ℤ)) N).map
      Matrix.of.toEmbedding).filter fun A : Matrix (Fin 0) (Fin 0) ℤ ↦ A.det = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hdet1 : A.det = 1 := Matrix.det_isEmpty
      have hdet0 : A.det = 0 := (Finset.mem_filter.mp hA).2
      omega
    rw [hempty, Finset.card_empty]; simp
  | n + 1, N => by
    let box : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    have hbox_card : box.card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    let boxMat (m : ℕ) : Finset (Matrix (Fin m) (Fin m) ℤ) :=
      (Fintype.piFinset fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin m ↦ box).map
        Matrix.of.toEmbedding
    let badMat (m : ℕ) : Finset (Matrix (Fin m) (Fin m) ℤ) := (boxMat m).filter fun A ↦ A.det = 0
    have hbad_mem : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ},
        A ∈ badMat m ↔ (∀ i j, A i j ∈ box) ∧ A.det = 0 := fun {m A} ↦ by
      simp only [badMat, boxMat, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
        Fintype.mem_piFinset]
      exact ⟨fun ⟨⟨B, hB, hBA⟩, hd⟩ ↦ ⟨hBA ▸ hB, hd⟩, fun ⟨hA, hd⟩ ↦ ⟨⟨A, hA, rfl⟩, hd⟩⟩
    let bad1 : Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :=
      (badMat (n + 1)).filter fun A ↦ (A.submatrix Fin.castSucc Fin.castSucc).det = 0
    let bad2 : Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :=
      (badMat (n + 1)).filter fun A ↦ (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0
    have hsplit : badMat (n + 1) = bad1 ∪ bad2 := by
      ext A; simp only [bad1, bad2, Finset.mem_union, Finset.mem_filter]; tauto
    let vecBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ box
    have hvecBox_card : vecBox.card = (2 * N + 1) ^ n := card_vecBox n N
    have hsq_idx : n ^ 2 + 2 * n = (n + 1) ^ 2 - 1 := by
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    let f1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ →
        Matrix (Fin n) (Fin n) ℤ × (Fin n → ℤ) × (Fin n → ℤ) × ℤ :=
      fun A ↦ (A.submatrix Fin.castSucc Fin.castSucc,
        (fun j ↦ A (Fin.last n) j.castSucc),
        (fun i ↦ A i.castSucc (Fin.last n)), A (Fin.last n) (Fin.last n))
    have hf1_inj : Function.Injective f1 := fun A₁ A₂ h ↦ by
      simp only [f1, Prod.mk.injEq] at h
      ext i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact h.2.2.2
      · exact congr_fun h.2.1 j'
      · exact congr_fun h.2.2.1 i'
      · exact congr_fun (congr_fun h.1 i') j'
    have hbad1_card : bad1.card ≤ n * (2 * N + 1) ^ ((n + 1) ^ 2 - 1) := by
      by_cases hn0 : n = 0
      · subst hn0
        have hempty : bad1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
          have h1 : (A.submatrix Fin.castSucc Fin.castSucc).det = 1 := Matrix.det_isEmpty
          have h0 : (A.submatrix Fin.castSucc Fin.castSucc).det = 0 := (Finset.mem_filter.mp hA).2
          omega
        rw [hempty, Finset.card_empty]; simp
      have hsub1 : bad1.image f1 ⊆ badMat n ×ˢ vecBox ×ˢ vecBox ×ˢ box := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩
        rw [Finset.mem_filter, hbad_mem] at hA
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_product, hbad_mem]
        exact ⟨⟨fun i j ↦ hA.1.1 i.castSucc j.castSucc, hA.2⟩,
          Fintype.mem_piFinset.mpr fun j ↦ hA.1.1 _ _,
          Fintype.mem_piFinset.mpr fun i ↦ hA.1.1 _ _, hA.1.1 _ _⟩
      have hcard1 : bad1.card ≤ (badMat n).card * (2 * N + 1) ^ (2 * n + 1) := by
        calc bad1.card = (bad1.image f1).card := (Finset.card_image_of_injective _ hf1_inj).symm
          _ ≤ (badMat n ×ˢ vecBox ×ˢ vecBox ×ˢ box).card := Finset.card_le_card hsub1
          _ = (badMat n).card * (2 * N + 1) ^ (2 * n + 1) := by
              simp only [Finset.card_product, hvecBox_card, hbox_card]; ring
      calc bad1.card ≤ n * (2 * N + 1) ^ (n ^ 2 - 1) * (2 * N + 1) ^ (2 * n + 1) :=
            hcard1.trans (Nat.mul_le_mul_right _ (card_boxMatrices_det_eq_zero_le n N))
        _ = n * (2 * N + 1) ^ ((n + 1) ^ 2 - 1) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn0)
            omega
    let f2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ →
        Matrix (Fin n) (Fin n) ℤ × (Fin n → ℤ) × (Fin n → ℤ) :=
      fun A ↦ (A.submatrix Fin.castSucc Fin.castSucc,
        (fun j ↦ A (Fin.last n) j.castSucc), (fun i ↦ A i.castSucc (Fin.last n)))
    have hf2_inj : Set.InjOn f2 (bad2 : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, hbad_mem] at hA₁ hA₂
      simp only [f2, Prod.mk.injEq] at heq
      have hdet1 := Matrix.det_succ_row A₁ (Fin.last n)
      have hdet2 := Matrix.det_succ_row A₂ (Fin.last n)
      rw [Fin.sum_univ_castSucc, hA₁.1.2] at hdet1
      rw [Fin.sum_univ_castSucc, hA₂.1.2] at hdet2
      have hsum_eq : ∑ j : Fin n,
          (-1 : ℤ) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) * A₁ (Fin.last n) j.castSucc *
            (A₁.submatrix (Fin.last n).succAbove j.castSucc.succAbove).det =
          ∑ j : Fin n,
          (-1 : ℤ) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) * A₂ (Fin.last n) j.castSucc *
            (A₂.submatrix (Fin.last n).succAbove j.castSucc.succAbove).det := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : A₁.submatrix (Fin.last n).succAbove j.castSucc.succAbove =
            A₂.submatrix (Fin.last n).succAbove j.castSucc.succAbove := by
          ext r s
          simp only [submatrix_apply, Fin.succAbove_last_apply]
          refine Fin.lastCases (congr_fun heq.2.2 r)
            (fun s' ↦ congr_fun (congr_fun heq.1 r) s') (j.castSucc.succAbove s)
        rw [congr_fun heq.2.1 j, hsub]
      have hlast1 : (-1 : ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) *
          A₁ (Fin.last n) (Fin.last n) *
          (A₁.submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det =
          A₁ (Fin.last n) (Fin.last n) * (A₁.submatrix Fin.castSucc Fin.castSucc).det := by
        rw [Fin.succAbove_last, show (Fin.last n : ℕ) + (Fin.last n : ℕ) = 2 * n by simp; ring]
        simp [pow_mul]
      have hlast2 : (-1 : ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) *
          A₂ (Fin.last n) (Fin.last n) *
          (A₂.submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det =
          A₂ (Fin.last n) (Fin.last n) * (A₁.submatrix Fin.castSucc Fin.castSucc).det := by
        rw [Fin.succAbove_last, heq.1,
          show (Fin.last n : ℕ) + (Fin.last n : ℕ) = 2 * n by simp; ring]
        simp [pow_mul]
      rw [hlast1, hsum_eq] at hdet1
      rw [hlast2] at hdet2
      have hmul : (A₁ (Fin.last n) (Fin.last n) - A₂ (Fin.last n) (Fin.last n)) *
          (A₁.submatrix Fin.castSucc Fin.castSucc).det = 0 := by linarith
      have hcorner : A₁ (Fin.last n) (Fin.last n) = A₂ (Fin.last n) (Fin.last n) := by
        rcases mul_eq_zero.mp hmul with h | h
        · linarith
        · exact (hA₁.2 h).elim
      ext i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact hcorner
      · exact congr_fun heq.2.1 j'
      · exact congr_fun heq.2.2 i'
      · exact congr_fun (congr_fun heq.1 i') j'
    have hbad2_card : bad2.card ≤ (2 * N + 1) ^ ((n + 1) ^ 2 - 1) := by
      have hsub2 : bad2.image f2 ⊆ boxMat n ×ˢ vecBox ×ˢ vecBox := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩
        rw [Finset.mem_filter, hbad_mem] at hA
        rw [Finset.mem_product, Finset.mem_product]
        refine ⟨?_, Fintype.mem_piFinset.mpr fun j ↦ hA.1.1 _ _,
          Fintype.mem_piFinset.mpr fun i ↦ hA.1.1 _ _⟩
        simp only [boxMat, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
        exact ⟨A.submatrix Fin.castSucc Fin.castSucc, fun i j ↦ hA.1.1 _ _, rfl⟩
      calc bad2.card = (bad2.image f2).card := (Finset.card_image_of_injOn hf2_inj).symm
        _ ≤ (boxMat n ×ˢ vecBox ×ˢ vecBox).card := Finset.card_le_card hsub2
        _ = (2 * N + 1) ^ ((n + 1) ^ 2 - 1) := by
            simp only [Finset.card_product]
            dsimp only [boxMat, box]
            rw [card_matBox, hvecBox_card, ← pow_add, ← pow_add, ← two_mul, hsq_idx]
    calc (badMat (n + 1)).card ≤ bad1.card + bad2.card :=
          hsplit ▸ Finset.card_union_le bad1 bad2
      _ ≤ n * (2 * N + 1) ^ ((n + 1) ^ 2 - 1) + (2 * N + 1) ^ ((n + 1) ^ 2 - 1) :=
          add_le_add hbad1_card hbad2_card
      _ = (n + 1) * (2 * N + 1) ^ ((n + 1) ^ 2 - 1) := by ring

/-- For `n ≥ 1`, the number of full-rank `n × n` integer matrices with sup norm at most `H` has
order `Θ(H ^ (n * n))` as `H → ∞`. -/
theorem fixedRankIntCount_self_isTheta {n : ℕ} (hn : 1 ≤ n) :
    (fun H : ℝ ↦ (fixedRankIntCount n n H : ℝ)) =Θ[Filter.atTop] fun H ↦ H ^ (n * n) := by
  have hupper : (fun H : ℝ ↦ (fixedRankIntCount n n H : ℝ)) =O[Filter.atTop]
      fun H ↦ H ^ (n * n) := by
    refine IsBigO.of_bound ((3 : ℝ) ^ (n * n)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    have hH0 : 0 ≤ H := zero_le_one.trans hH
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hH0 _)]
    let allBox : Finset (Matrix (Fin n) (Fin n) ℤ) :=
      (Fintype.piFinset fun _ : Fin n ↦
        Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊H⌋) ⌊H⌋).map Matrix.of.toEmbedding
    have hsub : fixedRankIntMatrices n n H ⊆ allBox := by
      rw [fixedRankIntMatrices_def]; exact Finset.filter_subset _ _
    have hfloor_eq : ⌊H⌋ = (⌊H⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hH0).symm
    have hcard_box : allBox.card = (2 * ⌊H⌋₊ + 1) ^ (n * n) := by
      simpa [allBox, hfloor_eq, sq] using card_matBox n ⌊H⌋₊
    have hle_3H : (2 * (⌊H⌋₊ : ℝ) + 1) ≤ 3 * H := by
      have hfl : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0; linarith
    calc (fixedRankIntCount n n H : ℝ) ≤ (allBox.card : ℝ) := by
          rw [fixedRankIntCount_def]; exact_mod_cast Finset.card_le_card hsub
      _ = (2 * (⌊H⌋₊ : ℝ) + 1) ^ (n * n) := by exact_mod_cast hcard_box
      _ ≤ (3 * H) ^ (n * n) := pow_le_pow_left₀ (by positivity) hle_3H _
      _ = (3 : ℝ) ^ (n * n) * H ^ (n * n) := mul_pow _ _ _
  have hlower : (fun H : ℝ ↦ H ^ (n * n)) =O[Filter.atTop]
      fun H ↦ (fixedRankIntCount n n H : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with H hH
    have hH1 : 1 ≤ H := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hH0 : 0 ≤ H := zero_le_one.trans hH1
    rw [Real.norm_of_nonneg (pow_nonneg hH0 _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    let N : ℕ := ⌊H⌋₊
    have hN_ge : n ≤ N := Nat.le_floor (by linarith)
    have hfloor_eq : ⌊H⌋ = (N : ℤ) := (Int.natCast_floor_eq_floor hH0).symm
    let allBox : Finset (Matrix (Fin n) (Fin n) ℤ) :=
      (Fintype.piFinset fun _ : Fin n ↦
        Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N).map Matrix.of.toEmbedding
    let badBox : Finset (Matrix (Fin n) (Fin n) ℤ) := allBox.filter fun A ↦ A.det = 0
    have hsub : allBox \ badBox ⊆ fixedRankIntMatrices n n H := by
      intro A hA
      rw [Finset.mem_sdiff] at hA
      have hA_det : A.det ≠ 0 := fun h0 ↦ hA.2 (Finset.mem_filter.mpr ⟨hA.1, h0⟩)
      rw [mem_fixedRankIntMatrices_iff]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · have hB := hA.1
        simp only [allBox, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset] at hB
        obtain ⟨B, hB', rfl⟩ := hB
        rw [abs_int_cast_le_iff_mem_Icc, hfloor_eq]; exact hB' i j
      · have hdetQ : (A.map (Int.castRingHom ℚ)).det ≠ 0 := by
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
          exact Int.cast_ne_zero.mpr hA_det
        simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdetQ
    have hbox_card : allBox.card = (2 * N + 1) ^ (n ^ 2) := card_matBox n N
    have hbad_le : badBox.card ≤ n * (2 * N + 1) ^ (n ^ 2 - 1) :=
      card_boxMatrices_det_eq_zero_le n N
    have hgood_ge : (allBox \ badBox).card ≥ (2 * N + 1 - n) * (2 * N + 1) ^ (n ^ 2 - 1) := by
      have hsdiff : allBox.card ≤ (allBox \ badBox).card + badBox.card := by
        have := Finset.card_sdiff_add_card_inter allBox badBox
        have hinter : (allBox ∩ badBox).card ≤ badBox.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
      have hpow_eq : (2 * N + 1) ^ (n ^ 2) = (2 * N + 1) * (2 * N + 1) ^ (n ^ 2 - 1) := by
        conv_lhs => rw [show n ^ 2 = 1 + (n ^ 2 - 1) by omega, pow_add, pow_one]
      have hmul_sub : (2 * N + 1 - n) * (2 * N + 1) ^ (n ^ 2 - 1) =
          (2 * N + 1) ^ (n ^ 2) - n * (2 * N + 1) ^ (n ^ 2 - 1) := by
        rw [Nat.sub_mul, hpow_eq]
      omega
    have hhalf : (2 * (N : ℝ) + 1) / 2 ≤ ((2 * N + 1 - n : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ≤ N := by exact_mod_cast hN_ge
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h2N1_ge_H : H ≤ 2 * (N : ℝ) + 1 := by
      have hlt : H < (N : ℝ) + 1 := Nat.lt_floor_add_one H; linarith
    have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    calc H ^ (n * n) = H ^ (n ^ 2) := by ring_nf
      _ ≤ (2 * (N : ℝ) + 1) ^ (n ^ 2) := pow_le_pow_left₀ hH0 h2N1_ge_H _
      _ = 2 * (((2 * (N : ℝ) + 1) / 2) * (2 * (N : ℝ) + 1) ^ (n ^ 2 - 1)) := by
          conv_lhs => rw [show n ^ 2 = 1 + (n ^ 2 - 1) by omega, pow_add, pow_one]
          ring
      _ ≤ 2 * (((2 * N + 1 - n : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) ^ (n ^ 2 - 1)) := by
          gcongr; push_cast; exact le_rfl
      _ ≤ 2 * ((allBox \ badBox).card : ℝ) := by
          have : ((2 * N + 1 - n : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) ^ (n ^ 2 - 1) ≤
              ((allBox \ badBox).card : ℝ) := by exact_mod_cast hgood_ge
          linarith
      _ ≤ 2 * (fixedRankIntCount n n H : ℝ) := by
          rw [fixedRankIntCount_def]; gcongr
  exact ⟨hupper, hlower⟩

/-- For `n ≥ 1`, the full-rank matrix count does not grow like `H ^ (n * n) * Real.log H`. -/
theorem not_fixedRankIntCount_self_isTheta {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((fun H : ℝ ↦ (fixedRankIntCount n n H : ℝ)) =Θ[Filter.atTop]
      fun H ↦ H ^ (n * n) * Real.log H) := by
  intro h
  have htheta : (fun H : ℝ ↦ H ^ (n * n) * Real.log H) =Θ[Filter.atTop]
      fun H ↦ H ^ (n * n) :=
    h.symm.trans (fixedRankIntCount_self_isTheta hn)
  have hlog : Real.log =O[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := htheta.1.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with H hHC hH0
    have hpow_pos : 0 < H ^ (n * n) := pow_pos hH0 (n * n)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hpow_pos, norm_one, mul_one] at hHC ⊢
    nlinarith
  exact not_log_isBigO_one hlog

end Sharpness

end Matrix
