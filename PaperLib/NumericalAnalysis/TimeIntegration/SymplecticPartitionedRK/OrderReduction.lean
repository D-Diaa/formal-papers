/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticPartitionedRK.StageOrder

/-!
# Explicit `s`-Stage Order-`s` Characterization and Order-Reduction Impossibility

Uniqueness of the explicit 2-stage and 3-stage OCP-order-$s$ Runge–Kutta families, automatic
equal primal-adjoint nodes $c_i = \bar{c}_i$ for explicit 4-stage classical order-4 methods, and
impossibility of avoiding internal-stage order reduction for explicit $s$-stage order-$s$ schemes
($s = 3, 4$).

## Main definitions

None.

## Main results

- `ButcherTableau.eq_heunTableau_of_explicit_two_isOCPOrderTwo`
- `ButcherTableau.hasEqualAdjointNodes_of_explicit_three_isOCPOrderThree`
- `ButcherTableau.eq_explicitRK3OCPTableau_of_explicit_three_isOCPOrderThree`
- `ButcherTableau.not_stageOrderAt_three_of_explicit_three_isOCPOrderThree`
- `ButcherTableau.hasEqualAdjointNodes_of_explicit_four_isOrderFour`
- `ButcherTableau.not_stageOrderAt_four_of_explicit_four_isOCPOrderFour`

## References

* W. W. Hager, *Runge-Kutta methods in optimal control and the transformed adjoint system*,
  Numer. Math. 87 (2000), 247–282.
* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, 2nd ed., Springer, 2006.
-/

public section

namespace ButcherTableau

/-! ### Common Algebraic Helpers for Explicit Tableaus -/

section Helpers

private lemma explicit_nodes_zero {s : ℕ} [NeZero s] {T : ButcherTableau s}
    (hexp : T.IsExplicit) (hc : T.IsNodeConsistent) : T.nodes 0 = 0 :=
  (isNodeConsistent_iff.mp hc 0).trans (Finset.sum_eq_zero fun j _ ↦ hexp 0 j (Fin.zero_le j))

private lemma weights_mul_sum_symplecticAdjoint_mul_pow {s : ℕ} {T : ButcherTableau s}
    {i : Fin s} (hbi : T.weights i ≠ 0) (m : ℕ) :
    T.weights i * (∑ j : Fin s, T.symplecticAdjoint.matrix i j * T.nodes j ^ m) =
      T.weights i * (∑ j : Fin s, T.weights j * T.nodes j ^ m) -
        ∑ j : Fin s, T.weights j * T.matrix j i * T.nodes j ^ m := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym := T.weights_mul_symplecticAdjoint_add hbi j
  linear_combination (T.nodes j ^ m) * hsym

end Helpers

/-! ### Explicit 2-Stage Characterization -/

section ExplicitTwoStage

/-- Every 2-stage explicit node-consistent Butcher tableau with `IsOCPOrderTwo` and
`c_0 = c̄_0` is uniquely equal to `heunTableau`. -/
theorem eq_heunTableau_of_explicit_two_isOCPOrderTwo {T : ButcherTableau 2}
    (hexp : T.IsExplicit) (hc : T.IsNodeConsistent) (h2 : T.IsOCPOrderTwo)
    (hc0_eq : T.nodes 0 = T.symplecticAdjoint.nodes 0) :
    T = heunTableau := by
  have ha00 : T.matrix 0 0 = 0 := hexp 0 0 le_rfl
  have ha01 : T.matrix 0 1 = 0 := hexp 0 1 (by decide)
  have ha11 : T.matrix 1 1 = 0 := hexp 1 1 le_rfl
  have hc0 : T.nodes 0 = 0 := explicit_nodes_zero hexp hc
  have hc1 : T.nodes 1 = T.matrix 1 0 := by
    have h := isNodeConsistent_iff.mp hc 1
    simp only [Fin.sum_univ_two, Fin.isValue, ha11, add_zero] at h
    exact h
  have hsum_b : T.weights 0 + T.weights 1 = 1 := by
    simpa [Fin.sum_univ_two] using isOrderOne_iff.mp h2.1.2
  have hsum_bc : T.weights 1 * T.matrix 1 0 = 1 / 2 := by
    have h := h2.2.2
    simp only [Fin.sum_univ_two, Fin.isValue, hc0, mul_zero, zero_add, hc1] at h
    exact h
  have hbar0 : T.weights 0 - T.weights 1 * T.matrix 1 0 = 0 := by
    have hb0ne : T.weights 0 ≠ 0 := (h2.weights_pos 0).ne'
    have hmul : T.weights 0 * T.symplecticAdjoint.nodes 0 =
        T.weights 0 * T.weights 0 +
          (T.weights 0 * T.weights 1 - T.weights 1 * T.matrix 1 0) := by
      rw [symplecticAdjoint_nodes_apply, Fin.sum_univ_two, ha00, mul_zero, zero_div, sub_zero]
      field_simp [hb0ne]
    rw [← hc0_eq, hc0, mul_zero] at hmul
    nlinarith [hsum_b, hmul]
  have hb0 : T.weights 0 = 1 / 2 := by linarith
  have hb1 : T.weights 1 = 1 / 2 := by linarith
  have ha10 : T.matrix 1 0 = 1 := by nlinarith
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha10, ha11]
  · fin_cases i <;> simp [hb0, hb1]
  · fin_cases i <;> simp [hc0, hc1, ha10]

end ExplicitTwoStage

/-! ### Explicit 3-Stage Characterization and Order-Reduction Impossibility -/

section ExplicitThreeStage

/-- Every 3-stage Butcher tableau with `IsOCPOrderThree` satisfies `T.HasEqualAdjointNodes`
(`c_i = c̄_i` for all `i : Fin 3`). -/
theorem hasEqualAdjointNodes_of_explicit_three_isOCPOrderThree {T : ButcherTableau 3}
    (h3 : T.IsOCPOrderThree) : T.HasEqualAdjointNodes :=
  (isOCPOrderThree_iff_hasEqualAdjointNodes h3.1 h3.2.1).mp h3

/-- Uniqueness of the 3-stage explicit OCP-order-3 family: every 3-stage explicit node-consistent
Butcher tableau with `IsOCPOrderThree` satisfies `1 / 3 < T.nodes 1 < 2 / 3` and
`T = explicitRK3OCPTableau (T.nodes 1)`. -/
theorem eq_explicitRK3OCPTableau_of_explicit_three_isOCPOrderThree {T : ButcherTableau 3}
    (hexp : T.IsExplicit) (hc : T.IsNodeConsistent) (h3 : T.IsOCPOrderThree) :
    (1 / 3 < T.nodes 1 ∧ T.nodes 1 < 2 / 3) ∧ T = explicitRK3OCPTableau (T.nodes 1) := by
  -- Step 1: Extract explicit zeros, node consistency, and order-3 equations.
  have ha00 : T.matrix 0 0 = 0 := hexp 0 0 le_rfl
  have ha01 : T.matrix 0 1 = 0 := hexp 0 1 (by decide)
  have ha02 : T.matrix 0 2 = 0 := hexp 0 2 (by decide)
  have ha11 : T.matrix 1 1 = 0 := hexp 1 1 le_rfl
  have ha12 : T.matrix 1 2 = 0 := hexp 1 2 (by decide)
  have ha22 : T.matrix 2 2 = 0 := hexp 2 2 le_rfl
  have hc0 : T.nodes 0 = 0 := explicit_nodes_zero hexp hc
  have hc1_eq : T.nodes 1 = T.matrix 1 0 := by
    have h := isNodeConsistent_iff.mp hc 1
    simp only [Fin.sum_univ_three, Fin.isValue, ha11, ha12, add_zero] at h
    exact h
  have hc2_eq : T.nodes 2 = T.matrix 2 0 + T.matrix 2 1 := by
    have h := isNodeConsistent_iff.mp hc 2
    simp only [Fin.sum_univ_three, Fin.isValue, ha22, add_zero] at h
    exact h
  have hb0_pos : 0 < T.weights 0 := h3.1.weights_pos 0
  have hb1_pos : 0 < T.weights 1 := h3.1.weights_pos 1
  have hb2_pos : 0 < T.weights 2 := h3.1.weights_pos 2
  -- Step 2: Deduce `c_2 = 1` from equal adjoint nodes and solve weights/matrix in `c_1`.
  have hcol := (hasEqualAdjointNodes_iff_weights_sub_sum h3.2.1.isOrderOne
    fun i ↦ (h3.1.weights_pos i).ne').mp
      (hasEqualAdjointNodes_of_explicit_three_isOCPOrderThree h3)
  have hc2 : T.nodes 2 = 1 := by
    have h2 := hcol 2
    simp only [Fin.sum_univ_three, Fin.isValue, ha02, ha12, ha22, mul_zero, add_zero,
      sub_zero] at h2
    nlinarith
  have hsum1 : T.weights 0 + T.weights 1 + T.weights 2 = 1 := by
    simpa [Fin.sum_univ_three] using isOrderOne_iff.mp h3.2.1.isOrderOne
  have hsum2 : T.weights 1 * T.nodes 1 + T.weights 2 = 1 / 2 := by
    have h := h3.2.1.isOrderTwo.2
    simp only [Fin.sum_univ_three, Fin.isValue, hc0, hc2, mul_zero, zero_add, mul_one] at h
    exact h
  have hsum3 : T.weights 1 * T.nodes 1 ^ 2 + T.weights 2 = 1 / 3 := by
    have h := h3.2.1.2.1
    simp only [Fin.sum_univ_three, Fin.isValue, hc0, hc2, zero_pow two_ne_zero, one_pow,
      mul_zero, zero_add, mul_one] at h
    exact h
  have htree : T.weights 2 * T.matrix 2 1 * T.nodes 1 = 1 / 6 := by
    have h := h3.2.1.2.2
    simp only [Fin.sum_univ_three, Fin.isValue, hc0, ha01, ha02, ha11, ha12, ha22,
      mul_zero, zero_mul, add_zero, zero_add] at h
    exact h
  have hsub : T.weights 1 * (T.nodes 1 * (1 - T.nodes 1)) = 1 / 6 := by linarith
  have hc1_pos : 0 < T.nodes 1 := by
    by_contra hle
    push Not at hle
    have hnonpos : T.nodes 1 * (1 - T.nodes 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb1_pos.le hnonpos]
  have hc1_lt1 : T.nodes 1 < 1 := by
    by_contra hge
    push Not at hge
    have hnonpos : T.nodes 1 * (1 - T.nodes 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb1_pos.le hnonpos]
  have hc1_ne0 : T.nodes 1 ≠ 0 := hc1_pos.ne'
  have hc1_ne1 : 1 - T.nodes 1 ≠ 0 := by linarith
  have hb1_eq : T.weights 1 = 1 / (6 * T.nodes 1 * (1 - T.nodes 1)) := by
    field_simp [hc1_ne0, hc1_ne1]
    linarith
  have hb2_eq : T.weights 2 = (2 - 3 * T.nodes 1) / (6 * (1 - T.nodes 1)) := by
    have h1 : T.weights 2 * (1 - T.nodes 1) = (2 - 3 * T.nodes 1) / 6 := by nlinarith
    field_simp [hc1_ne1]
    linarith
  have hb0_eq : T.weights 0 = (T.nodes 1 - 1 / 3) / (2 * T.nodes 1) := by
    have h1 : T.weights 2 * (1 - T.nodes 1) = (2 - 3 * T.nodes 1) / 6 := by nlinarith
    have h0 : T.weights 0 * (2 * T.nodes 1) = T.nodes 1 - 1 / 3 := by nlinarith
    field_simp [hc1_ne0]
    linarith
  -- Step 3: Bound `c_1 ∈ (1/3, 2/3)` from positivity of `b_0` and `b_2`, then match entries.
  have hbounds : 1 / 3 < T.nodes 1 ∧ T.nodes 1 < 2 / 3 := by
    refine ⟨?_, ?_⟩
    · rw [hb0_eq] at hb0_pos
      have hnum : 0 < T.nodes 1 - 1 / 3 := by
        by_contra hle
        push Not at hle
        linarith [div_nonpos_of_nonpos_of_nonneg hle (by linarith : 0 ≤ 2 * T.nodes 1)]
      linarith
    · rw [hb2_eq] at hb2_pos
      have hnum : 0 < 2 - 3 * T.nodes 1 := by
        by_contra hle
        push Not at hle
        linarith [div_nonpos_of_nonpos_of_nonneg hle (by linarith : 0 ≤ 6 * (1 - T.nodes 1))]
      linarith
  have h23_ne : 2 - 3 * T.nodes 1 ≠ 0 := by linarith [hbounds.2]
  have ha21_eq : T.matrix 2 1 = (1 - T.nodes 1) / (T.nodes 1 * (2 - 3 * T.nodes 1)) := by
    rw [hb2_eq] at htree
    field_simp [hc1_ne0, hc1_ne1, h23_ne] at htree ⊢
    linarith
  have h23_ne' : 2 - T.nodes 1 * 3 ≠ 0 := by linarith [hbounds.2]
  have ha20_eq :
      T.matrix 2 0 =
        (3 * T.nodes 1 - 1 - 3 * T.nodes 1 ^ 2) / (T.nodes 1 * (2 - 3 * T.nodes 1)) := by
    have hsub20 : T.matrix 2 0 = 1 - T.matrix 2 1 := by linarith
    rw [hsub20, ha21_eq]
    field_simp [hc1_ne0, h23_ne, h23_ne']
    ring
  refine ⟨hbounds, ?_⟩
  ext i j
  · fin_cases i <;> fin_cases j
    · exact ha00.trans (explicitRK3OCPTableau_matrix_of_le (T.nodes 1) le_rfl).symm
    · exact ha01.trans
        (explicitRK3OCPTableau_matrix_of_le (T.nodes 1) (show (0 : Fin 3) ≤ 1 by decide)).symm
    · exact ha02.trans
        (explicitRK3OCPTableau_matrix_of_le (T.nodes 1) (show (0 : Fin 3) ≤ 2 by decide)).symm
    · exact hc1_eq.symm
    · exact ha11.trans (explicitRK3OCPTableau_matrix_of_le (T.nodes 1) le_rfl).symm
    · exact ha12.trans
        (explicitRK3OCPTableau_matrix_of_le (T.nodes 1) (show (1 : Fin 3) ≤ 2 by decide)).symm
    · exact ha20_eq
    · exact ha21_eq
    · exact ha22.trans (explicitRK3OCPTableau_matrix_of_le (T.nodes 1) le_rfl).symm
  · fin_cases i <;> simp [hb0_eq, hb1_eq, hb2_eq]
  · fin_cases i <;> simp [hc0, hc2]

/-- Order-reduction impossibility for 3-stage explicit OCP-order-3 methods: no stage `i : Fin 3`
can simultaneously achieve primal and adjoint stage order 3. -/
theorem not_stageOrderAt_three_of_explicit_three_isOCPOrderThree {T : ButcherTableau 3}
    (hexp : T.IsExplicit) (hc : T.IsNodeConsistent) (h3 : T.IsOCPOrderThree) (i : Fin 3) :
    ¬ (T.HasStageOrderAt i 3 ∧ T.HasAdjointStageOrderAt i 3) := by
  obtain ⟨⟨hl, hu⟩, hT⟩ := eq_explicitRK3OCPTableau_of_explicit_three_isOCPOrderThree hexp hc h3
  set c₂ : ℝ := T.nodes 1
  rw [hT]
  rintro ⟨hp, ha⟩
  have hc0 : c₂ ≠ 0 := by linarith
  have hc1 : 1 - c₂ ≠ 0 := by linarith
  have hc2 : 2 - 3 * c₂ ≠ 0 := by linarith
  have hc2' : 2 - c₂ * 3 ≠ 0 := by linarith
  have hc3 : 3 * c₂ - 1 ≠ 0 := by linarith
  have hc3' : c₂ * 3 - 1 ≠ 0 := by linarith
  fin_cases i
  · have ha3 := ha 3 (by omega) le_rfl
    norm_num [Fin.sum_univ_three, symplecticAdjoint_matrix_apply] at ha3
    field_simp [hc0, hc1, hc2, hc2', hc3, hc3'] at ha3
    have hsq : 3 * (c₂ - 1) ^ 2 = 0 := by linear_combination ha3
    have hc2_one : c₂ = 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (by norm_num)))
    linarith
  · have hp3 := (hasStageOrderAt_three_iff.mp hp).2
    norm_num [Fin.sum_univ_three] at hp3
    nlinarith
  · have hp3 := (hasStageOrderAt_three_iff.mp hp).2
    norm_num [Fin.sum_univ_three] at hp3
    field_simp [hc0, hc2, hc2'] at hp3
    have hmul : (1 - c₂) * 2 = 2 - c₂ * 3 := by linarith [hp3]
    linarith

end ExplicitThreeStage

/-! ### Explicit 4-Stage Equal Adjoint Nodes and Order-Reduction Impossibility -/

section ExplicitFourStage

private lemma explicit_four_chain {T : ButcherTableau 4} (hexp : T.IsExplicit)
    (hc : T.IsNodeConsistent) (h4 : T.IsOrderFour) :
    T.weights 3 * T.matrix 3 2 * T.matrix 2 1 * T.nodes 1 = 1 / 24 := by
  have h := h4.2.2.2.2
  simp only [Fin.sum_univ_four, Fin.isValue, explicit_nodes_zero hexp hc,
    hexp 0 1 (by decide), hexp 0 2 (by decide), hexp 0 3 (by decide),
    hexp 1 1 le_rfl, hexp 1 2 (by decide), hexp 1 3 (by decide),
    hexp 2 2 le_rfl, hexp 2 3 (by decide), hexp 3 3 le_rfl,
    mul_zero, zero_mul, add_zero, zero_add] at h
  exact h

/-- Every 4-stage explicit node-consistent Butcher tableau with nonzero weights and classical
order 4 automatically satisfies `T.HasEqualAdjointNodes` (`c_i = c̄_i` for all `i : Fin 4`),
establishing Butcher's column-sum identity `b_i - ∑_j b_j a_{ji} = b_i c_i` via linear
independence of `{1, c, c^2, A c}`. -/
theorem hasEqualAdjointNodes_of_explicit_four_isOrderFour {T : ButcherTableau 4}
    (hexp : T.IsExplicit) (hc : T.IsNodeConsistent) (hb : ∀ i : Fin 4, T.weights i ≠ 0)
    (h4 : T.IsOrderFour) : T.HasEqualAdjointNodes := by
  rw [hasEqualAdjointNodes_iff_weights_sub_sum h4.isOrderThree.isOrderOne hb]
  let d : Fin 4 → ℝ := fun i ↦
    T.weights i * (1 - T.nodes i) - ∑ j : Fin 4, T.weights j * T.matrix j i
  suffices hd0 : ∀ i : Fin 4, d i = 0 from fun i ↦ by
    have hdi := hd0 i
    dsimp only [d] at hdi
    rw [mul_sub, mul_one] at hdi
    linarith
  have h1 := isOrderOne_iff.mp h4.isOrderThree.isOrderOne
  have h2 := h4.isOrderThree.isOrderTwo.2
  have h3a := h4.isOrderThree.2.1
  have h3b := h4.isOrderThree.2.2
  have h4a := h4.2.1
  have h4b := h4.2.2.1
  have h4c := h4.2.2.2.1
  have h4d := h4.2.2.2.2
  let Ac : Fin 4 → ℝ := fun i ↦ ∑ k : Fin 4, T.matrix i k * T.nodes k
  -- Step 1: Show `d` is orthogonal to `1`, `c`, `c^2`, and `A c`.
  have hsum_d : (∑ i : Fin 4, d i) = 0 := by
    have hA : (∑ i : Fin 4, ∑ j : Fin 4, T.weights j * T.matrix j i) = 1 / 2 := by
      rw [Finset.sum_comm]
      calc (∑ j : Fin 4, ∑ i : Fin 4, T.weights j * T.matrix j i)
          = ∑ j : Fin 4, T.weights j * ∑ i : Fin 4, T.matrix j i :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin 4, T.weights j * T.nodes j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← isNodeConsistent_iff.mp hc j]
        _ = 1 / 2 := h2
    have hterm_b : ∀ i : Fin 4, T.weights i * (1 - T.nodes i) =
        T.weights i - T.weights i * T.nodes i := fun _ ↦ by ring
    simp only [d, Finset.sum_sub_distrib, hterm_b, h1, h2, hA]
    norm_num
  have hsum_dc : (∑ i : Fin 4, d i * T.nodes i) = 0 := by
    have hA : (∑ i : Fin 4, (∑ j : Fin 4, T.weights j * T.matrix j i) * T.nodes i) = 1 / 6 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact h3b
    have hL : (∑ i : Fin 4, T.weights i * (1 - T.nodes i) * T.nodes i) = 1 / 6 := by
      have ht : ∀ i : Fin 4, T.weights i * (1 - T.nodes i) * T.nodes i =
          T.weights i * T.nodes i - T.weights i * T.nodes i ^ 2 := fun _ ↦ by ring
      simp_rw [ht, Finset.sum_sub_distrib, h2, h3a]
      norm_num
    simp only [d, sub_mul, Finset.sum_sub_distrib, hL, hA, sub_self]
  have hsum_dc2 : (∑ i : Fin 4, d i * T.nodes i ^ 2) = 0 := by
    have hA : (∑ i : Fin 4, (∑ j : Fin 4, T.weights j * T.matrix j i) * T.nodes i ^ 2) =
        1 / 12 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact h4c
    have hL : (∑ i : Fin 4, T.weights i * (1 - T.nodes i) * T.nodes i ^ 2) = 1 / 12 := by
      have ht : ∀ i : Fin 4, T.weights i * (1 - T.nodes i) * T.nodes i ^ 2 =
          T.weights i * T.nodes i ^ 2 - T.weights i * T.nodes i ^ 3 := fun _ ↦ by ring
      simp_rw [ht, Finset.sum_sub_distrib, h3a, h4a]
      norm_num
    simp only [d, sub_mul, Finset.sum_sub_distrib, hL, hA, sub_self]
  have hsum_dAc : (∑ i : Fin 4, d i * Ac i) = 0 := by
    have hA : (∑ i : Fin 4, (∑ j : Fin 4, T.weights j * T.matrix j i) * Ac i) = 1 / 24 := by
      have hterm : ∀ i : Fin 4, (∑ j : Fin 4, T.weights j * T.matrix j i) * Ac i =
          ∑ j : Fin 4, ∑ k : Fin 4, T.weights j * T.matrix j i * T.matrix i k * T.nodes k := by
        intro i
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact h4d
    have hL : (∑ i : Fin 4, T.weights i * (1 - T.nodes i) * Ac i) = 1 / 24 := by
      have ht : ∀ i : Fin 4, T.weights i * (1 - T.nodes i) * Ac i =
          (∑ k : Fin 4, T.weights i * T.matrix i k * T.nodes k) -
            (∑ k : Fin 4, T.weights i * T.nodes i * T.matrix i k * T.nodes k) := fun i ↦ by
        simp only [Ac, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [ht, Finset.sum_sub_distrib, h3b, h4b]
      norm_num
    simp only [d, sub_mul, Finset.sum_sub_distrib, hL, hA, sub_self]
  -- Step 2: Use explicitness to vanish stage 0 of `c` and stages 0, 1 of `A c`.
  have hc0 := explicit_nodes_zero hexp hc
  have hAc0 : Ac 0 = 0 := by
    simp only [Ac, Fin.sum_univ_four, Fin.isValue, hexp 0 0 le_rfl, hexp 0 1 (by decide),
      hexp 0 2 (by decide), hexp 0 3 (by decide), zero_mul, add_zero]
  have hAc1 : Ac 1 = 0 := by
    simp only [Ac, Fin.sum_univ_four, Fin.isValue, hc0, hexp 1 1 le_rfl, hexp 1 2 (by decide),
      hexp 1 3 (by decide), mul_zero, zero_mul, add_zero]
  have hc1_ne0 : T.nodes 1 ≠ 0 := fun h0 ↦ by
    have hch := explicit_four_chain hexp hc h4
    rw [h0, mul_zero] at hch
    norm_num at hch
  have hsum_d_exp : d 0 + d 1 + d 2 + d 3 = 0 := by simpa [Fin.sum_univ_four] using hsum_d
  have hsum_dc_exp : d 1 * T.nodes 1 + d 2 * T.nodes 2 + d 3 * T.nodes 3 = 0 := by
    have h := hsum_dc
    simp only [Fin.sum_univ_four, Fin.isValue, hc0, mul_zero, zero_add] at h
    exact h
  have hsum_dc2_exp : d 1 * T.nodes 1 ^ 2 + d 2 * T.nodes 2 ^ 2 + d 3 * T.nodes 3 ^ 2 = 0 := by
    have h := hsum_dc2
    simp only [Fin.sum_univ_four, Fin.isValue, hc0, zero_pow two_ne_zero, mul_zero, zero_add] at h
    exact h
  have hsum_dAc_exp : d 1 * Ac 1 + d 2 * Ac 2 + d 3 * Ac 3 = 0 := by
    have h := hsum_dAc
    simp only [Fin.sum_univ_four, Fin.isValue, hAc0, mul_zero, zero_add] at h
    exact h
  -- Step 3: Prove the 3×3 collocation matrix `V` on `{1, 2, 3}` is nonsingular.
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r k ↦
      match k.1 with | 0 => T.nodes r.succ | 1 => T.nodes r.succ ^ 2 | _ => Ac r.succ
  have hV_det : V.det ≠ 0 := by
    intro hdet0
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : ∀ i : Fin 4, w 0 * T.nodes i + w 1 * T.nodes i ^ 2 + w 2 * Ac i = 0 := fun i ↦ by
      refine Fin.cases (by simp [hc0, hAc0]) (fun r ↦ ?_) i
      have hr := congr_fun hw_ker r
      simp only [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
        Pi.zero_apply, Fin.val_zero, Fin.val_one] at hr
      linear_combination hr
    have hmom1 : w 0 * (1 / 2) + w 1 * (1 / 3) + w 2 * (1 / 6) = 0 := by
      have hsum : (∑ i : Fin 4, T.weights i *
          (w 0 * T.nodes i + w 1 * T.nodes i ^ 2 + w 2 * Ac i)) = 0 := by simp [hcomb]
      have hexp' : (∑ i : Fin 4, T.weights i *
          (w 0 * T.nodes i + w 1 * T.nodes i ^ 2 + w 2 * Ac i)) =
          w 0 * (∑ i : Fin 4, T.weights i * T.nodes i) +
            w 1 * (∑ i : Fin 4, T.weights i * T.nodes i ^ 2) +
            w 2 * (∑ i : Fin 4, ∑ j : Fin 4, T.weights i * T.matrix i j * T.nodes j) := by
        simp only [mul_add, Finset.sum_add_distrib, Ac, Finset.mul_sum]
        congr 1
        · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp', h2, h3a, h3b] at hsum
      exact hsum
    have hmom2 : w 0 * (1 / 3) + w 1 * (1 / 4) + w 2 * (1 / 8) = 0 := by
      have hsum : (∑ i : Fin 4, T.weights i * T.nodes i *
          (w 0 * T.nodes i + w 1 * T.nodes i ^ 2 + w 2 * Ac i)) = 0 := by simp [hcomb]
      have hexp' : (∑ i : Fin 4, T.weights i * T.nodes i *
          (w 0 * T.nodes i + w 1 * T.nodes i ^ 2 + w 2 * Ac i)) =
          w 0 * (∑ i : Fin 4, T.weights i * T.nodes i ^ 2) +
            w 1 * (∑ i : Fin 4, T.weights i * T.nodes i ^ 3) +
            w 2 * (∑ i : Fin 4, ∑ j : Fin 4,
              T.weights i * T.nodes i * T.matrix i j * T.nodes j) := by
        simp only [mul_add, Finset.sum_add_distrib, Ac, Finset.mul_sum]
        congr 1
        · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp', h3a, h4a, h4b] at hsum
      exact hsum
    have hw0 : w 0 = 0 := by linarith
    have hw2 : w 2 = -2 * w 1 := by linarith
    have hc1_comb := hcomb 1
    rw [hw0, hAc1, zero_mul, zero_add, mul_zero, add_zero] at hc1_comb
    have hw1 : w 1 = 0 := (mul_eq_zero.mp hc1_comb).resolve_right (pow_ne_zero 2 hc1_ne0)
    have hw2_zero : w 2 = 0 := by linarith
    exact hw_ne (funext fun k ↦ by fin_cases k <;> simp [hw0, hw1, hw2_zero])
  -- Step 4: Invert `V` to conclude `d 1 = d 2 = d 3 = 0`, hence `d 0 = 0`.
  let d_tail : Fin 3 → ℝ := fun r ↦ d r.succ
  have hd_ker : Matrix.vecMul d_tail V = 0 := by
    ext k
    fin_cases k
    · simpa [d_tail, V, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hsum_dc_exp
    · simpa [d_tail, V, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hsum_dc2_exp
    · simpa [d_tail, V, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hsum_dAc_exp
  have hd_tail_zero : d_tail = 0 := by
    have hmul : Matrix.vecMul d_tail (V * V⁻¹) = 0 := by
      rw [← Matrix.vecMul_vecMul, hd_ker, Matrix.zero_vecMul]
    rwa [Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV_det), Matrix.vecMul_one] at hmul
  have hd1 : d 1 = 0 := congr_fun hd_tail_zero 0
  have hd2 : d 2 = 0 := congr_fun hd_tail_zero 1
  have hd3 : d 3 = 0 := congr_fun hd_tail_zero 2
  have hd0_val : d 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact hd0_val
  · exact hd1
  · exact hd2
  · exact hd3

private lemma rk4_stage0_impossible {b₀ b₁ b₂ b₃ c₁ c₂ a₂₀ a₂₁ a₃₀ a₃₁ a₃₂ : ℝ}
    (hb₂ : 0 < b₂) (hsum_b : b₀ + b₁ + b₂ + b₃ = 1)
    (hsum_bc : b₁ * c₁ + b₂ * c₂ + b₃ = 1 / 2)
    (hsum_bc2 : b₁ * c₁ ^ 2 + b₂ * c₂ ^ 2 + b₃ = 1 / 3)
    (hsum_bc3 : b₁ * c₁ ^ 3 + b₂ * c₂ ^ 3 + b₃ = 1 / 4)
    (hcol1 : b₁ - (b₂ * a₂₁ + b₃ * a₃₁) = b₁ * c₁) (hcol2 : b₂ - b₃ * a₃₂ = b₂ * c₂)
    (hb2a21 : b₂ * a₂₁ * (1 - c₂) * c₁ = 1 / 24) (hc2_eq : c₂ = a₂₀ + a₂₁)
    (hc3_eq : 1 = a₃₀ + a₃₁ + a₃₂) (hba0c : b₁ * c₁ * c₁ + b₂ * a₂₀ * c₂ + b₃ * a₃₀ = b₀ / 2)
    (hba0c2 : b₁ * c₁ * c₁ ^ 2 + b₂ * a₂₀ * c₂ ^ 2 + b₃ * a₃₀ = b₀ / 3) : False := by
  have hsub1 : b₁ * c₁ * c₁ + b₂ * a₂₀ * c₂ + b₃ * a₃₀ =
      1 / 3 + b₂ * a₂₁ * (1 - c₂) - (1 / 2 - b₀) := by
    linear_combination hsum_bc2 - b₂ * c₂ * hc2_eq - b₃ * hc3_eq + hcol1 + hcol2 - hsum_b + hsum_bc
  have hsub2 : b₁ * c₁ * c₁ ^ 2 + b₂ * a₂₀ * c₂ ^ 2 + b₃ * a₃₀ =
      1 / 4 + b₂ * a₂₁ * (1 - c₂ ^ 2) - (1 / 2 - b₀) := by
    linear_combination hsum_bc3 - b₂ * c₂ ^ 2 * hc2_eq - b₃ * hc3_eq + hcol1 + hcol2 -
      hsum_b + hsum_bc
  have heq1 : (12 * b₀ - 4) * c₁ = -1 := by
    linear_combination -24 * c₁ * hsub1 + 24 * c₁ * hba0c - 24 * hb2a21
  have heq2 : (16 * b₀ - 6) * c₁ = -(1 + c₂) := by
    linear_combination -24 * c₁ * hsub2 + 24 * c₁ * hba0c2 - 24 * (1 + c₂) * hb2a21
  have hrel : 3 * c₂ - 1 = 2 * c₁ := by linear_combination 3 * heq2 - 4 * heq1
  have hvand : b₀ * c₁ * c₂ = 1 / 12 - (c₁ + c₂) / 6 + c₁ * c₂ / 2 := by
    linear_combination (c₁ * c₂) * hsum_b - (c₁ + c₂ + c₁ * c₂) * hsum_bc +
      (1 + c₁ + c₂) * hsum_bc2 - hsum_bc3
  have hprod : (2 * c₁ - 1) * (c₂ - 1) = 0 := by linear_combination c₂ * heq1 - 12 * hvand
  rcases mul_eq_zero.mp hprod with hc1_half | hc2_one
  · have hc1_val : c₁ = 1 / 2 := by linarith
    have hc2_val : c₂ = 2 / 3 := by linarith
    have hsimp : b₁ * c₁ * (c₁ - 1 / 2) * (c₁ - 1) + b₂ * c₂ * (c₂ - 1 / 2) * (c₂ - 1) = 0 := by
      linear_combination hsum_bc3 - (3 / 2) * hsum_bc2 + (1 / 2) * hsum_bc
    rw [hc1_val, hc2_val] at hsimp
    linarith
  · have hc2_val : c₂ = 1 := by linarith
    have hc1_val : c₁ = 1 := by linarith
    have hsum_sub : b₀ + b₁ * (1 - c₁) + b₂ * (1 - c₂) = 1 / 2 := by linarith
    rw [hc1_val, hc2_val] at hsum_sub
    rw [hc1_val] at heq1
    linarith

private lemma rk4_stage3_impossible {b₁ b₂ b₃ c₁ c₂ a₂₁ a₃₁ a₃₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : b₂ ≠ 0) (hc₁ : c₁ ≠ 0) (ha₂₁ : a₂₁ ≠ 0)
    (hsum_bc : b₁ * c₁ + b₂ * c₂ + b₃ = 1 / 2)
    (hsum_bc2 : b₁ * c₁ ^ 2 + b₂ * c₂ ^ 2 + b₃ = 1 / 3)
    (hsum_bc3 : b₁ * c₁ ^ 3 + b₂ * c₂ ^ 3 + b₃ = 1 / 4)
    (h3b : b₂ * a₂₁ * c₁ + b₃ * a₃₁ * c₁ + b₃ * a₃₂ * c₂ = 1 / 6)
    (h4b : b₂ * c₂ * a₂₁ * c₁ + b₃ * a₃₁ * c₁ + b₃ * a₃₂ * c₂ = 1 / 8)
    (h4c : b₂ * a₂₁ * c₁ ^ 2 + b₃ * a₃₁ * c₁ ^ 2 + b₃ * a₃₂ * c₂ ^ 2 = 1 / 12)
    (hp3 : a₃₁ * c₁ + a₃₂ * c₂ = 1 / 2) (hp4 : a₃₁ * c₁ ^ 2 + a₃₂ * c₂ ^ 2 = 1 / 3) : False := by
  set X : ℝ := b₂ * a₂₁ * c₁
  have hX_ne : X ≠ 0 := mul_ne_zero (mul_ne_zero hb₂ ha₂₁) hc₁
  have hX1 : X = 1 / 6 - b₃ / 2 := by linear_combination h3b - b₃ * hp3
  have hX2 : X * c₂ = 1 / 8 - b₃ / 2 := by linear_combination h4b - b₃ * hp3
  have hX3 : X * c₁ = 1 / 12 - b₃ / 3 := by linear_combination h4c - b₃ * hp4
  have h3c1 : 3 * c₁ = 2 * c₂ := by
    have hmul : X * (3 * c₁ - 2 * c₂) = 0 := by
      have h1 : 3 * (b₂ * a₂₁ * c₁ * c₁) = 1 / 4 - b₃ := by linear_combination 3 * hX3
      have h2 : 2 * (b₂ * a₂₁ * c₁ * c₂) = 1 / 4 - b₃ := by linear_combination 2 * hX2
      linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hX_ne]
  have hvand : b₃ * (1 - c₁) * (1 - c₂) = 1 / 4 - (c₁ + c₂) / 3 + c₁ * c₂ / 2 := by
    linear_combination hsum_bc3 - (c₁ + c₂) * hsum_bc2 + (c₁ * c₂) * hsum_bc
  have hc2_half : c₂ = 1 / 2 := by
    have hX_1sub : X * (1 - c₂) = 1 / 24 := by linarith
    have hlin : c₁ * (1 - 2 * c₂) = 0 := by
      have hprod : b₃ * (1 - c₁) * (1 - c₂) =
          (1 / 3 - 2 * X) * (1 - c₁) * (1 - c₂) := by
        rw [hX1]
        ring
      linear_combination 12 * hvand - 12 * hprod + 24 * (1 - c₁) * hX_1sub
    linarith [(mul_eq_zero.mp hlin).resolve_left hc₁]
  have hc1_third : c₁ = 1 / 3 := by linarith
  have hsimp : b₁ * c₁ * (c₁ - 1 / 2) * (c₁ - 1) + b₂ * c₂ * (c₂ - 1 / 2) * (c₂ - 1) = 0 := by
    linear_combination hsum_bc3 - (3 / 2) * hsum_bc2 + (1 / 2) * hsum_bc
  rw [hc1_third, hc2_half] at hsimp
  linarith

/-- Order-reduction impossibility for 4-stage explicit order-4 methods with positive weights (in
particular, every 4-stage explicit OCP-order-4 tableau): no stage `i : Fin 4` can simultaneously
achieve primal and adjoint stage order 4. -/
theorem not_stageOrderAt_four_of_explicit_four_isOCPOrderFour {T : ButcherTableau 4}
    (hexp : T.IsExplicit) (hc : T.IsNodeConsistent) (hb : ∀ i : Fin 4, 0 < T.weights i)
    (h4 : T.IsOrderFour) (i : Fin 4) :
    ¬ (T.HasStageOrderAt i 4 ∧ T.HasAdjointStageOrderAt i 4) := by
  rintro ⟨hp, ha⟩
  -- Step 1: Gather explicit zeros, chain nonvanishing, `c_3 = 1`, and classical order-4 moments.
  have ha01 := hexp 0 1 (by decide)
  have ha02 := hexp 0 2 (by decide)
  have ha03 := hexp 0 3 (by decide)
  have ha11 := hexp 1 1 le_rfl
  have ha12 := hexp 1 2 (by decide)
  have ha13 := hexp 1 3 (by decide)
  have ha22 := hexp 2 2 le_rfl
  have ha23 := hexp 2 3 (by decide)
  have ha33 := hexp 3 3 le_rfl
  have hc0 := explicit_nodes_zero hexp hc
  have hchain := explicit_four_chain hexp hc h4
  have hc1_ne0 : T.nodes 1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hchain
    norm_num at hchain
  have ha21_ne0 : T.matrix 2 1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hchain
    norm_num at hchain
  have ha32_ne0 : T.matrix 3 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul, zero_mul] at hchain
    norm_num at hchain
  have hcol := (hasEqualAdjointNodes_iff_weights_sub_sum h4.isOrderThree.isOrderOne
    fun k ↦ (hb k).ne').mp
      (hasEqualAdjointNodes_of_explicit_four_isOrderFour hexp hc (fun k ↦ (hb k).ne') h4)
  have hc3 : T.nodes 3 = 1 := by
    have hcol3 := hcol 3
    simp only [Fin.sum_univ_four, Fin.isValue, ha03, ha13, ha23, ha33, mul_zero, add_zero,
      sub_zero] at hcol3
    nlinarith [hb 3]
  have hsum_bc : T.weights 1 * T.nodes 1 + T.weights 2 * T.nodes 2 + T.weights 3 = 1 / 2 := by
    simpa [Fin.sum_univ_four, hc0, hc3] using h4.isOrderThree.isOrderTwo.2
  have hsum_bc2 :
      T.weights 1 * T.nodes 1 ^ 2 + T.weights 2 * T.nodes 2 ^ 2 + T.weights 3 = 1 / 3 := by
    simpa [Fin.sum_univ_four, hc0, hc3] using h4.isOrderThree.2.1
  have hsum_bc3 :
      T.weights 1 * T.nodes 1 ^ 3 + T.weights 2 * T.nodes 2 ^ 3 + T.weights 3 = 1 / 4 := by
    simpa [Fin.sum_univ_four, hc0, hc3] using h4.2.1
  have h3b_exp :
      T.weights 2 * T.matrix 2 1 * T.nodes 1 + T.weights 3 * T.matrix 3 1 * T.nodes 1 +
        T.weights 3 * T.matrix 3 2 * T.nodes 2 = 1 / 6 := by
    have h := h4.isOrderThree.2.2
    simp only [Fin.sum_univ_four, Fin.isValue, hc0, ha01, ha02, ha03, ha11, ha12, ha13,
      ha22, ha23, ha33, mul_zero, zero_mul, add_zero, zero_add] at h
    linarith
  have h4b_exp :
      T.weights 2 * T.nodes 2 * T.matrix 2 1 * T.nodes 1 +
        T.weights 3 * T.matrix 3 1 * T.nodes 1 +
        T.weights 3 * T.matrix 3 2 * T.nodes 2 = 1 / 8 := by
    have h := h4.2.2.1
    simp only [Fin.sum_univ_four, Fin.isValue, hc0, hc3, ha01, ha02, ha03, ha11, ha12, ha13,
      ha22, ha23, ha33, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    linarith
  -- Step 2: Rule out simultaneous stage order 4 at each stage `i = 0, 1, 2, 3`.
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl
  · have hsum_b : T.weights 0 + T.weights 1 + T.weights 2 + T.weights 3 = 1 := by
      simpa [Fin.sum_univ_four] using isOrderOne_iff.mp h4.isOrderThree.isOrderOne
    have hc1_eq : T.nodes 1 = T.matrix 1 0 := by
      have h := isNodeConsistent_iff.mp hc 1
      simp only [Fin.sum_univ_four, Fin.isValue, ha11, ha12, ha13, add_zero] at h
      exact h
    have hc2_eq : T.nodes 2 = T.matrix 2 0 + T.matrix 2 1 := by
      have h := isNodeConsistent_iff.mp hc 2
      simp only [Fin.sum_univ_four, Fin.isValue, ha22, ha23, add_zero] at h
      exact h
    have hc3_eq : (1 : ℝ) = T.matrix 3 0 + T.matrix 3 1 + T.matrix 3 2 := by
      have h := isNodeConsistent_iff.mp hc 3
      simp only [Fin.sum_univ_four, Fin.isValue, hc3, ha33, add_zero] at h
      exact h
    have hcol1 : T.weights 1 - (T.weights 2 * T.matrix 2 1 + T.weights 3 * T.matrix 3 1) =
        T.weights 1 * T.nodes 1 := by
      have h := hcol 1
      simp only [Fin.sum_univ_four, Fin.isValue, ha01, ha11, mul_zero, zero_add] at h
      linarith
    have hcol2 : T.weights 2 - T.weights 3 * T.matrix 3 2 = T.weights 2 * T.nodes 2 := by
      have h := hcol 2
      simp only [Fin.sum_univ_four, Fin.isValue, ha02, ha12, ha22, mul_zero, zero_add] at h
      linarith
    have hb0_ne : T.weights 0 ≠ 0 := (hb 0).ne'
    have hba0c :
        T.weights 1 * T.nodes 1 * T.nodes 1 + T.weights 2 * T.matrix 2 0 * T.nodes 2 +
          T.weights 3 * T.matrix 3 0 = T.weights 0 / 2 := by
      have h3 := ha 3 (by omega) (by omega)
      simp only [Nat.reduceSub] at h3
      have hm := congrArg (T.weights 0 * ·) h3
      rw [weights_mul_sum_symplecticAdjoint_mul_pow hb0_ne 1] at hm
      simp only [Fin.sum_univ_four, Fin.isValue, hc0, hc3, pow_one, mul_zero, zero_add,
        mul_one, zero_pow two_ne_zero, zero_div] at hm
      rw [hsum_bc, ← hc1_eq] at hm
      linarith
    have hba0c2 :
        T.weights 1 * T.nodes 1 * T.nodes 1 ^ 2 + T.weights 2 * T.matrix 2 0 * T.nodes 2 ^ 2 +
          T.weights 3 * T.matrix 3 0 = T.weights 0 / 3 := by
      have h4a := ha 4 (by omega) le_rfl
      simp only [Nat.reduceSub] at h4a
      have hm := congrArg (T.weights 0 * ·) h4a
      rw [weights_mul_sum_symplecticAdjoint_mul_pow hb0_ne 2] at hm
      simp only [Fin.sum_univ_four, Fin.isValue, hc0, hc3, one_pow, zero_pow two_ne_zero,
        zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_add, mul_one, zero_div] at hm
      rw [hsum_bc2, ← hc1_eq] at hm
      linarith
    exact rk4_stage0_impossible (hb 2) hsum_b hsum_bc hsum_bc2 hsum_bc3 hcol1 hcol2
      (by linarith) hc2_eq hc3_eq hba0c hba0c2
  · have hp3 := (hasStageOrderAt_three_iff.mp (hp.mono (by omega))).2
    simp only [Fin.sum_univ_four, Fin.isValue, hc0, ha11, ha12, ha13, mul_zero, zero_mul,
      add_zero] at hp3
    exact hc1_ne0 (sq_eq_zero_iff.mp (by linarith))
  · have hcol2 : T.weights 3 * T.matrix 3 2 = T.weights 2 * (1 - T.nodes 2) := by
      have h := hcol 2
      simp only [Fin.sum_univ_four, Fin.isValue, ha02, ha12, ha22, mul_zero, zero_add] at h
      linarith
    have ha3 := ha 3 (by omega) (by omega)
    simp only [Nat.reduceSub] at ha3
    have hb2_ne : T.weights 2 ≠ 0 := (hb 2).ne'
    have hm := congrArg (T.weights 2 * ·) ha3
    rw [weights_mul_sum_symplecticAdjoint_mul_pow hb2_ne 1] at hm
    simp only [Fin.sum_univ_four, Fin.isValue, hc0, hc3, ha02, ha12, ha22, pow_one, mul_zero,
      zero_add, mul_one] at hm
    norm_num at hm
    rw [hsum_bc, hcol2] at hm
    have hc2_one : T.nodes 2 = 1 := by
      have hsq : T.weights 2 * (T.nodes 2 - 1) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hb2_ne))
    rw [hc2_one, sub_self, mul_zero] at hcol2
    exact (hb 3).ne' ((mul_eq_zero.mp hcol2).resolve_right ha32_ne0)
  · have h4c_exp :
        T.weights 2 * T.matrix 2 1 * T.nodes 1 ^ 2 + T.weights 3 * T.matrix 3 1 * T.nodes 1 ^ 2 +
          T.weights 3 * T.matrix 3 2 * T.nodes 2 ^ 2 = 1 / 12 := by
      have h := h4.2.2.2.1
      simp only [Fin.sum_univ_four, Fin.isValue, hc0, ha01, ha02, ha03, ha11, ha12, ha13,
        ha22, ha23, ha33, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, zero_add] at h
      linarith
    have hp3_eq : T.matrix 3 1 * T.nodes 1 + T.matrix 3 2 * T.nodes 2 = 1 / 2 := by
      have h := (hasStageOrderAt_three_iff.mp (hp.mono (by omega))).2
      simp only [Fin.sum_univ_four, Fin.isValue, hc0, hc3, ha33, mul_zero, zero_mul, zero_add,
        add_zero] at h
      linarith
    have hp4_eq : T.matrix 3 1 * T.nodes 1 ^ 2 + T.matrix 3 2 * T.nodes 2 ^ 2 = 1 / 3 := by
      have h := (hasStageOrderAt_four_iff.mp hp).2
      simp only [Fin.sum_univ_four, Fin.isValue, hc0, hc3, ha33, zero_pow two_ne_zero, mul_zero,
        zero_mul, zero_add, add_zero] at h
      linarith
    exact rk4_stage3_impossible (hb 1) (hb 2).ne' hc1_ne0 ha21_ne0 hsum_bc hsum_bc2 hsum_bc3
      h3b_exp h4b_exp h4c_exp hp3_eq hp4_eq

end ExplicitFourStage

end ButcherTableau
