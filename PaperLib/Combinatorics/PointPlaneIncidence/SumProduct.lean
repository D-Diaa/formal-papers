module

public import PaperLib.Combinatorics.PointPlaneIncidence.AdditiveEnergy

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers

/-!
# Roche-Newton–Rudnev–Shkredov Sum–Product and Three-Variable Expander Bounds

This module derives sum–product, difference–product, and three-variable expander bounds from
Rudnev's three-dimensional point–plane incidence theorem and the Roche-Newton–Rudnev–Shkredov
additive energy estimates, together with prime-field cutoff sharpness counterexamples:

1. **Self-energy and conditional sum–product bounds**: right negation preserves additive energy,
   giving `#X ^ 2 * #Z ^ 2 ≤ #(X - Z) * X.addEnergy Z`. Under
   `Projectivization.RudnevPointPlaneBound F p C_rud`, specializing `X = Y = Z = A` collapses the
   collinearity term via `#(A * A) ≤ #A ^ 2`, yielding self-energy, cube, and `6 / 5`
   sum–product and difference–product bounds under `#A ^ 8 ≤ p ^ 5`.
2. **Unconditional sum–product corollaries (`@[megatheorem_corollary]`)**: uniform self-energy,
   sum–product, and difference–product bounds in characteristic zero, positive characteristic, and
   `ZMod p`.
3. **Three-variable expander `A * B + C` and incidence bijection**: `Finset.mulAddEnergy A B C`
   satisfies Cauchy–Schwarz against `#(A * B + C)` and equals the projective point–plane incidence
   count between `(A ×ˢ C ×ˢ (-B)).map (tupleChartEmbedding F 0)` and
   `((-C) ×ˢ B ×ˢ A).map (tupleChartEmbedding F 2)`, giving conditional and unconditional
   `√(#A * #B * #C)` and `#A ^ (3 / 2)` expander bounds and the unrestricted `ZMod p` bound
   `c * min ((#A) ^ (3 / 2)) p ≤ #(A * A + A)`.
4. **Positive-characteristic cutoff sharpness**: `A = Finset.univ` in `ZMod p` refutes both
   unrestricted `6 / 5` sum–product and `3 / 2` three-variable expander bounds.

## Main declarations

- `Finset.addEnergy_neg_right`, `Finset.le_card_sub_mul_addEnergy`,
  `Finset.addEnergy_self_le_of_rudnevPointPlaneBound`,
  `Finset.card_cube_le_card_add_mul_card_mul_rpow_of_rudnevPointPlaneBound`,
  `Finset.card_cube_le_card_sub_mul_card_mul_rpow_of_rudnevPointPlaneBound`,
  `Finset.rpow_six_fifths_le_max_card_add_card_mul_of_rudnevPointPlaneBound`,
  `Finset.rpow_six_fifths_le_max_card_sub_card_mul_of_rudnevPointPlaneBound`.
- `Finset.exists_const_addEnergy_self_le_charZero`, `Finset.exists_const_addEnergy_self_le_charP`,
  `Finset.exists_const_addEnergy_self_le_zmod`, `Finset.exists_const_sum_product_charZero`,
  `Finset.exists_const_diff_product_charZero`, `Finset.exists_const_sum_product_charP`,
  `Finset.exists_const_diff_product_charP`, `Finset.exists_const_sum_product_zmod`,
  `Finset.exists_const_diff_product_zmod`.
- `Finset.mulAddEnergy`, `Finset.mulAddEnergy_def`, `Finset.mulAddEnergy_eq_card_filter`,
  `Finset.mulAddEnergy_empty_left`, `Finset.mulAddEnergy_empty_mid`,
  `Finset.mulAddEnergy_empty_right`, `Finset.le_mulAddEnergy`, `Finset.mulAddEnergy_pos`,
  `Finset.sq_card_mul_le_card_mul_add_mul_mulAddEnergy`,
  `Finset.mulAddEnergy_eq_hyperplaneIncidences`, `Finset.exists_mulAddEnergy_pos_rat`.
- `Finset.sqrt_mul_le_card_mul_add_of_rudnevPointPlaneBound`,
  `Finset.rpow_three_halves_le_card_mul_add_self_of_rudnevPointPlaneBound`,
  `Finset.exists_const_card_mul_add_ge_charZero`, `Finset.exists_const_card_mul_add_ge_charP`,
  `Finset.exists_const_card_mul_add_ge_zmod`, `Finset.exists_const_card_mul_add_self_ge_charZero`,
  `Finset.exists_const_card_mul_add_self_ge_charP`,
  `Finset.exists_const_card_mul_add_self_ge_zmod`.
- `Finset.exists_prime_counterexample_sum_product_zmod`,
  `Finset.exists_prime_counterexample_mul_add_self_zmod`.
-/

@[expose] public section

open scoped Finset LinearAlgebra.Projectivization Pointwise

namespace Finset

/-! ### Self-energy simplification and conditional sum–product bounds -/

/-- Difference-set Cauchy–Schwarz energy lower bound in any additive commutative group:
`#X ^ 2 * #Z ^ 2 ≤ #(X - Z) * X.addEnergy Z`. -/
theorem le_card_sub_mul_addEnergy {G : Type*} [AddCommGroup G] [DecidableEq G] (X Z : Finset G) :
    #X ^ 2 * #Z ^ 2 ≤ #(X - Z) * X.addEnergy Z := by
  simpa only [sub_eq_add_neg, card_neg, addEnergy_neg_right] using
    le_card_add_mul_addEnergy X (-Z)

/-- Self-energy bound from `Projectivization.RudnevPointPlaneBound`: under `0 ≤ C₀`,
`(A.erase 0).Nonempty`, and `(#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2`,
`(A.addEnergy A : ℝ) ≤ 2 * rnrsEnergyConst C_rud C₀ * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem addEnergy_self_le_of_rudnevPointPlaneBound {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {A : Finset F} (hA : (A.erase 0).Nonempty)
    (hcard : (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (A.addEnergy A : ℝ) ≤
      2 * rnrsEnergyConst C_rud C₀ * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have ha₀A : a₀ ∈ A := mem_of_mem_erase ha₀
  have ha₀0 : a₀ ≠ 0 := ne_of_mem_erase ha₀
  have hAne : A.Nonempty := ⟨a₀, ha₀A⟩
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hAne.card_pos
  have hbase := addEnergy_le_of_rudnevPointPlaneBound_of_exists_ne_zero hRud hC₀
    (X := A) (Y := A) (Z := A) ⟨a₀, ha₀⟩ ⟨a₀, ha₀A, ha₀0⟩ (by simpa [sq] using hcard)
  have hA_le_AA : #A ≤ #(A * A) :=
    card_le_card_of_injOn (fun x ↦ x * a₀) (fun x hx ↦ mul_mem_mul hx ha₀A)
      fun _ _ _ _ hmul ↦ mul_right_cancel₀ ha₀0 hmul
  have hAA_le_sq : (#(A * A) : ℝ) ≤ (#A : ℝ) ^ 2 := by
    exact_mod_cast (card_mul_le : #(A * A) ≤ #A * #A).trans_eq (sq #A).symm
  have hAA_pos : (0 : ℝ) < (#(A * A) : ℝ) := hA_pos.trans_le (by exact_mod_cast hA_le_AA)
  have hterm1 :
      ((#A : ℝ) * (#(A * A) : ℝ)) ^ (3 / 2 : ℝ) * (#A : ℝ) ^ (-(1 / 2 : ℝ)) =
        (#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hA_pos.le hAA_pos.le, mul_right_comm, ← Real.rpow_add hA_pos]; norm_num
  have hterm2 :
      (max (#A) (#(A * A)) : ℝ) * (#A : ℝ) * (#(A * A) : ℝ) * (#A : ℝ)⁻¹ ≤
        (#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (max (#A) (#(A * A)) : ℝ) = (#(A * A) : ℝ) by exact_mod_cast max_eq_right hA_le_AA]
    have hsimp : (#(A * A) : ℝ) * (#A : ℝ) * (#(A * A) : ℝ) * (#A : ℝ)⁻¹ =
        (#(A * A) : ℝ) ^ (1 / 2 : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ) := by
      have hne : (#A : ℝ) ≠ 0 := hA_pos.ne'
      rw [← Real.rpow_add hAA_pos]; norm_num; field_simp
    have hsqrt : (#(A * A) : ℝ) ^ (1 / 2 : ℝ) ≤ (#A : ℝ) :=
      (Real.rpow_le_rpow hAA_pos.le hAA_le_sq (by norm_num)).trans_eq <| by
        rw [← Real.rpow_natCast (#A : ℝ) 2, ← Real.rpow_mul hA_pos.le]; norm_num
    rw [hsimp]; gcongr
  have hCpos : 0 < rnrsEnergyConst C_rud C₀ := rnrsEnergyConst_pos hRud.pos hC₀
  nlinarith

private lemma card_cube_le_of_sq_mul_sq_le_mul_addEnergy {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {A : Finset F} (hA : (A.erase 0).Nonempty)
    (hcard : (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2)
    {S : ℕ} (hCS : #A ^ 2 * #A ^ 2 ≤ S * A.addEnergy A) :
    (#A : ℝ) ^ 3 ≤
      2 * rnrsEnergyConst C_rud C₀ * ((S : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (hA.mono (erase_subset 0 A)).card_pos
  have hE := addEnergy_self_le_of_rudnevPointPlaneBound hRud hC₀ hA hcard
  have hCSR : (#A : ℝ) ^ 4 ≤ (S : ℝ) * (A.addEnergy A : ℝ) := by
    rw [show (#A : ℝ) ^ 4 = (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 by ring]; exact_mod_cast hCS
  have hmul := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) S)
  exact le_of_mul_le_mul_left (by nlinarith : (#A : ℝ) * (#A : ℝ) ^ 3 ≤
    (#A : ℝ) * (2 * rnrsEnergyConst C_rud C₀ * ((S : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)))) hA_pos

/-- Conditional sum–product cube bound from `Projectivization.RudnevPointPlaneBound`: if `0 ≤ C₀`,
`(A.erase 0).Nonempty`, and `(#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, then
`(#A : ℝ) ^ 3 ≤ 2 * rnrsEnergyConst C_rud C₀ * ((#(A + A) : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem card_cube_le_card_add_mul_card_mul_rpow_of_rudnevPointPlaneBound {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {A : Finset F} (hA : (A.erase 0).Nonempty)
    (hcard : (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (#A : ℝ) ^ 3 ≤
      2 * rnrsEnergyConst C_rud C₀ * ((#(A + A) : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) :=
  card_cube_le_of_sq_mul_sq_le_mul_addEnergy hRud hC₀ hA hcard (le_card_add_mul_addEnergy A A)

/-- Conditional difference–product cube bound from `Projectivization.RudnevPointPlaneBound`: if
`0 ≤ C₀`, `(A.erase 0).Nonempty`, and `(#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, then
`(#A : ℝ) ^ 3 ≤ 2 * rnrsEnergyConst C_rud C₀ * ((#(A - A) : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem card_cube_le_card_sub_mul_card_mul_rpow_of_rudnevPointPlaneBound {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {A : Finset F} (hA : (A.erase 0).Nonempty)
    (hcard : (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (#A : ℝ) ^ 3 ≤
      2 * rnrsEnergyConst C_rud C₀ * ((#(A - A) : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) :=
  card_cube_le_of_sq_mul_sq_le_mul_addEnergy hRud hC₀ hA hcard (le_card_sub_mul_addEnergy A A)

private lemma rpow_six_fifths_le_max_of_cube_bound {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} {C_rud : ℝ} (hRud : Projectivization.RudnevPointPlaneBound F p C_rud)
    {A : Finset F} (hcard : (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5) {S : ℕ}
    (hcube : (A.erase 0).Nonempty → (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ 1 * (p : ℝ) ^ 2 →
      (#A : ℝ) ^ 3 ≤ 2 * rnrsEnergyConst C_rud 1 * ((S : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))) :
    min (1 : ℝ) ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))) * (#A : ℝ) ^ (6 / 5 : ℝ) ≤
      max (S : ℝ) (#(A * A) : ℝ) := by
  let K : ℝ := 2 * rnrsEnergyConst C_rud 1
  have hK_pos : 0 < K := by have := rnrsEnergyConst_pos hRud.pos zero_le_one; positivity
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.zero_rpow (by norm_num : (6 / 5 : ℝ) ≠ 0)]
  · by_cases hmul : (#A : ℝ) ^ (6 / 5 : ℝ) ≤ (#(A * A) : ℝ)
    · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by simpa using hmul)).trans (le_max_right _ _)
    · have hlt : (#(A * A) : ℝ) < (#A : ℝ) ^ (6 / 5 : ℝ) := not_le.mp hmul
      have hA_erase : (A.erase 0).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have hsub : A ⊆ {0} := fun x hx ↦ by
          by_contra hx0; exact absurd (mem_erase.mpr ⟨by simpa using hx0, hx⟩) (by simp [hne])
        obtain ⟨a, ha⟩ := hAne
        have hAeq : A = {0} :=
          Subset.antisymm hsub (singleton_subset_iff.mpr (mem_singleton.mp (hsub ha) ▸ ha))
        subst hAeq
        rw [show ({0} : Finset F) * {0} = {0} by simp, card_singleton] at hlt; norm_num at hlt
      have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hAne.card_pos
      have hprod_le : (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ 1 * (p : ℝ) ^ 2 := by
        rw [one_mul]
        calc (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ (#A : ℝ) ^ 2 * (#A : ℝ) ^ (6 / 5 : ℝ) := by gcongr
          _ = ((#A : ℝ) ^ 8) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_natCast (#A : ℝ) 2, ← Real.rpow_add hA_pos,
              ← Real.rpow_natCast (#A : ℝ) 8, ← Real.rpow_mul hA_pos.le]; norm_num
          _ ≤ ((p : ℝ) ^ 5) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hcard (by norm_num)
          _ = (p : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast (p : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg p),
              show ((5 : ℕ) : ℝ) * (2 / 5 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      let M : ℝ := max (S : ℝ) (#(A * A) : ℝ)
      have hM_nonneg : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_right _ _)
      have hdiv : K⁻¹ * (#A : ℝ) ^ 3 ≤ M ^ (5 / 2 : ℝ) := by
        rw [inv_mul_eq_div, div_le_iff₀' hK_pos, show M ^ (5 / 2 : ℝ) = M * M ^ (3 / 2 : ℝ) by
          rw [← Real.rpow_one_add' hM_nonneg (by norm_num)]; norm_num]
        exact (hcube hA_erase hprod_le).trans <| mul_le_mul_of_nonneg_left
          (mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_right _ _) (by norm_num))
            (by positivity) hM_nonneg) hK_pos.le
      have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [Real.mul_rpow (inv_nonneg.mpr hK_pos.le) (by positivity), Real.inv_rpow hK_pos.le,
        ← Real.rpow_neg hK_pos.le, ← Real.rpow_natCast (#A : ℝ) 3, ← Real.rpow_mul hA_pos.le,
        ← Real.rpow_mul hM_nonneg] at hrpow
      norm_num at hrpow
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hrpow

/-- Conditional sum–product bound from `Projectivization.RudnevPointPlaneBound`: for every finite
`A ⊆ F` (including `∅` and `{0}`) with `(#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5`,
`min 1 ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))) * (#A : ℝ) ^ (6 / 5 : ℝ) ≤
max (#(A + A) : ℝ) (#(A * A) : ℝ)`. -/
theorem rpow_six_fifths_le_max_card_add_card_mul_of_rudnevPointPlaneBound {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud)
    {A : Finset F} (hcard : (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5) :
    min (1 : ℝ) ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))) * (#A : ℝ) ^ (6 / 5 : ℝ) ≤
      max (#(A + A) : ℝ) (#(A * A) : ℝ) :=
  rpow_six_fifths_le_max_of_cube_bound hRud hcard fun hA hprod ↦
    card_cube_le_card_add_mul_card_mul_rpow_of_rudnevPointPlaneBound hRud zero_le_one hA hprod

/-- Conditional difference–product bound from `Projectivization.RudnevPointPlaneBound`: for every
finite `A ⊆ F` (including `∅` and `{0}`) with `(#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5`,
`min 1 ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))) * (#A : ℝ) ^ (6 / 5 : ℝ) ≤
max (#(A - A) : ℝ) (#(A * A) : ℝ)`. -/
theorem rpow_six_fifths_le_max_card_sub_card_mul_of_rudnevPointPlaneBound {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud)
    {A : Finset F} (hcard : (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5) :
    min (1 : ℝ) ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))) * (#A : ℝ) ^ (6 / 5 : ℝ) ≤
      max (#(A - A) : ℝ) (#(A * A) : ℝ) :=
  rpow_six_fifths_le_max_of_cube_bound hRud hcard fun hA hprod ↦
    card_cube_le_card_sub_mul_card_mul_rpow_of_rudnevPointPlaneBound hRud zero_le_one hA hprod

/-! ### Unconditional Roche-Newton–Rudnev–Shkredov sum–product corollaries -/

section SumProductCorollaries

universe u

/-- Uniform characteristic-zero self-energy bound without cardinality cutoff: there exists `0 < C`
such that for every characteristic-zero field `F : Type u` and finite `A ⊆ F` with
`(A.erase 0).Nonempty`, `(A.addEnergy A : ℝ) ≤ C * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem exists_const_addEnergy_self_le_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (A : Finset F),
        (A.erase 0).Nonempty →
          (A.addEnergy A : ℝ) ≤ C * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  refine ⟨2 * rnrsEnergyConst (max C_rud 1) 1, ?_, fun F _ _ _ A hA ↦ ?_⟩
  · have := rnrsEnergyConst_pos (lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)) zero_le_one
    positivity
  · let p : ℕ := #A ^ 2 * #(A * A)
    have hcard : (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ 1 * (p : ℝ) ^ 2 := by
      rw [one_mul]; exact_mod_cast Nat.le_self_pow two_ne_zero p
    exact addEnergy_self_le_of_rudnevPointPlaneBound
      (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound p) zero_le_one hA hcard

/-- Uniform positive-characteristic self-energy bound: for every `0 ≤ C₀`, there exists `0 < C`
such that for every field `F : Type u` of characteristic `p ≠ 0` and finite `A ⊆ F` with
`(A.erase 0).Nonempty` and `(#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2`,
`(A.addEnergy A : ℝ) ≤ C * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem exists_const_addEnergy_self_le_charP {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (A : Finset F), (A.erase 0).Nonempty →
          (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (A.addEnergy A : ℝ) ≤ C * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  refine ⟨2 * rnrsEnergyConst C_rud C₀, ?_, fun F _ _ p _ hp A hA hcard ↦
    addEnergy_self_le_of_rudnevPointPlaneBound (hU.rudnevPointPlaneBound F p hp) hC₀ hA hcard⟩
  have := rnrsEnergyConst_pos hU.pos hC₀; positivity

/-- Uniform prime-field self-energy bound: for every `0 ≤ C₀`, there exists `0 < C` such that for
every prime `p` and `A : Finset (ZMod p)` with `(A.erase 0).Nonempty` and
`(#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2`,
`(A.addEnergy A : ℝ) ≤ C * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ))`. -/
theorem exists_const_addEnergy_self_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), (A.erase 0).Nonempty →
        (#A : ℝ) ^ 2 * (#(A * A) : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (A.addEnergy A : ℝ) ≤ C * ((#A : ℝ) * (#(A * A) : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_addEnergy_self_le_charP.{0} hC₀
  exact ⟨C, hCpos, fun p _ A hA hcard ↦ hC (ZMod p) p (Fact.out : p.Prime).ne_zero A hA hcard⟩

private lemma card_pow_eight_le_sq_pow_five (n : ℕ) : (n : ℝ) ^ 8 ≤ ((n ^ 2 : ℕ) : ℝ) ^ 5 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc
      (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
      _ = ((n ^ 2 : ℕ) : ℝ) ^ 5 := by push_cast; ring

/-- Uniform characteristic-zero sum–product theorem: there exists `0 < c` such that for every
characteristic-zero field `F : Type u` and finite `A ⊆ F`,
`c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ)`. -/
theorem exists_const_sum_product_charZero :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (A : Finset F),
        c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  have hK : 0 < 2 * rnrsEnergyConst (max C_rud 1) 1 := by
    have := rnrsEnergyConst_pos (lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)) zero_le_one
    positivity
  exact ⟨min (1 : ℝ) ((2 * rnrsEnergyConst (max C_rud 1) 1) ^ (-(2 / 5 : ℝ))),
    lt_min zero_lt_one (Real.rpow_pos_of_pos hK _), fun F _ _ _ A ↦
      rpow_six_fifths_le_max_card_add_card_mul_of_rudnevPointPlaneBound
        (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound (#A ^ 2))
        (card_pow_eight_le_sq_pow_five #A)⟩

/-- Uniform characteristic-zero difference–product theorem: there exists `0 < c` such that for
every characteristic-zero field `F : Type u` and finite `A ⊆ F`,
`c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ)`. -/
theorem exists_const_diff_product_charZero :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (A : Finset F),
        c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  have hK : 0 < 2 * rnrsEnergyConst (max C_rud 1) 1 := by
    have := rnrsEnergyConst_pos (lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)) zero_le_one
    positivity
  exact ⟨min (1 : ℝ) ((2 * rnrsEnergyConst (max C_rud 1) 1) ^ (-(2 / 5 : ℝ))),
    lt_min zero_lt_one (Real.rpow_pos_of_pos hK _), fun F _ _ _ A ↦
      rpow_six_fifths_le_max_card_sub_card_mul_of_rudnevPointPlaneBound
        (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound (#A ^ 2))
        (card_pow_eight_le_sq_pow_five #A)⟩

/-- Uniform positive-characteristic sum–product theorem: there exists `0 < c` such that for every
field `F : Type u` of characteristic `p ≠ 0` and finite `A ⊆ F` with `(#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5`,
`c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ)`. -/
theorem exists_const_sum_product_charP :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (A : Finset F), (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5 →
          c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  have hK : 0 < 2 * rnrsEnergyConst C_rud 1 := by
    have := rnrsEnergyConst_pos hU.pos zero_le_one; positivity
  exact ⟨min (1 : ℝ) ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))),
    lt_min zero_lt_one (Real.rpow_pos_of_pos hK _), fun F _ _ p _ hp A hcard ↦
      rpow_six_fifths_le_max_card_add_card_mul_of_rudnevPointPlaneBound
        (hU.rudnevPointPlaneBound F p hp) hcard⟩

/-- Uniform positive-characteristic difference–product theorem: there exists `0 < c` such that for
every field `F : Type u` of characteristic `p ≠ 0` and finite `A ⊆ F` with
`(#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5`, `c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ)`. -/
theorem exists_const_diff_product_charP :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (A : Finset F), (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5 →
          c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  have hK : 0 < 2 * rnrsEnergyConst C_rud 1 := by
    have := rnrsEnergyConst_pos hU.pos zero_le_one; positivity
  exact ⟨min (1 : ℝ) ((2 * rnrsEnergyConst C_rud 1) ^ (-(2 / 5 : ℝ))),
    lt_min zero_lt_one (Real.rpow_pos_of_pos hK _), fun F _ _ p _ hp A hcard ↦
      rpow_six_fifths_le_max_card_sub_card_mul_of_rudnevPointPlaneBound
        (hU.rudnevPointPlaneBound F p hp) hcard⟩

/-- Uniform prime-field sum–product theorem: there exists `0 < c` such that for every prime `p`
and `A : Finset (ZMod p)` with `(#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5`,
`c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ)`. -/
theorem exists_const_sum_product_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5 →
        c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨c, hcpos, hc⟩ := exists_const_sum_product_charP.{0}
  exact ⟨c, hcpos, fun p _ A hcard ↦ hc (ZMod p) p (Fact.out : p.Prime).ne_zero A hcard⟩

/-- Uniform prime-field difference–product theorem: there exists `0 < c` such that for every prime
`p` and `A : Finset (ZMod p)` with `(#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5`,
`c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ)`. -/
theorem exists_const_diff_product_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), (#A : ℝ) ^ 8 ≤ (p : ℝ) ^ 5 →
        c * (#A : ℝ) ^ (6 / 5 : ℝ) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ) := by
  obtain ⟨c, hcpos, hc⟩ := exists_const_diff_product_charP.{0}
  exact ⟨c, hcpos, fun p _ A hcard ↦ hc (ZMod p) p (Fact.out : p.Prime).ne_zero A hcard⟩

end SumProductCorollaries

/-! ### Three-variable expander `A * B + C` and incidence bijection -/

/-- Three-variable multiplicative–additive energy of finite subsets `A, B, C`: the number of pairs
of triples `((a₁, b₁, c₁), (a₂, b₂, c₂)) ∈ (A × B × C)²` satisfying
`a₁ * b₁ + c₁ = a₂ * b₂ + c₂`. -/
noncomputable def mulAddEnergy {R : Type*} [Mul R] [Add R] (A B C : Finset R) : ℕ :=
  {x : (R × R × R) × (R × R × R) |
    x.1 ∈ A ×ˢ B ×ˢ C ∧ x.2 ∈ A ×ˢ B ×ˢ C ∧
      x.1.1 * x.1.2.1 + x.1.2.2 = x.2.1 * x.2.2.1 + x.2.2.2}.ncard

/-- Definitional unfolding of `Finset.mulAddEnergy`. -/
lemma mulAddEnergy_def {R : Type*} [Mul R] [Add R] (A B C : Finset R) :
    mulAddEnergy A B C =
      {x : (R × R × R) × (R × R × R) |
        x.1 ∈ A ×ˢ B ×ˢ C ∧ x.2 ∈ A ×ˢ B ×ˢ C ∧
          x.1.1 * x.1.2.1 + x.1.2.2 = x.2.1 * x.2.2.1 + x.2.2.2}.ncard := rfl

/-- Under decidable equality, `mulAddEnergy A B C` equals the cardinality of the filtered product
`{x ∈ (A ×ˢ B ×ˢ C) ×ˢ (A ×ˢ B ×ˢ C) | x.1.1 * x.1.2.1 + x.1.2.2 = x.2.1 * x.2.2.1 + x.2.2.2}`. -/
lemma mulAddEnergy_eq_card_filter {R : Type*} [Mul R] [Add R] [DecidableEq R]
    (A B C : Finset R) :
    mulAddEnergy A B C =
      #{x ∈ (A ×ˢ B ×ˢ C) ×ˢ (A ×ˢ B ×ˢ C) |
        x.1.1 * x.1.2.1 + x.1.2.2 = x.2.1 * x.2.2.1 + x.2.2.2} := by
  rw [mulAddEnergy_def, ← Set.ncard_coe_finset]
  congr 1; ext ⟨u, v⟩; simp [and_assoc]

/-- `mulAddEnergy ∅ B C` evaluates to `0`. -/
@[simp, grind =]
lemma mulAddEnergy_empty_left {R : Type*} [Mul R] [Add R] (B C : Finset R) :
    mulAddEnergy ∅ B C = 0 := by classical rw [mulAddEnergy_eq_card_filter]; simp

/-- `mulAddEnergy A ∅ C` evaluates to `0`. -/
@[simp, grind =]
lemma mulAddEnergy_empty_mid {R : Type*} [Mul R] [Add R] (A C : Finset R) :
    mulAddEnergy A ∅ C = 0 := by classical rw [mulAddEnergy_eq_card_filter]; simp

/-- `mulAddEnergy A B ∅` evaluates to `0`. -/
@[simp, grind =]
lemma mulAddEnergy_empty_right {R : Type*} [Mul R] [Add R] (A B : Finset R) :
    mulAddEnergy A B ∅ = 0 := by classical rw [mulAddEnergy_eq_card_filter]; simp

/-- Diagonal lower bound `#A * #B * #C ≤ mulAddEnergy A B C`. -/
theorem le_mulAddEnergy {R : Type*} [Mul R] [Add R] (A B C : Finset R) :
    #A * #B * #C ≤ mulAddEnergy A B C := by
  classical
  rw [mulAddEnergy_eq_card_filter,
    show #A * #B * #C = #(A ×ˢ B ×ˢ C) by rw [card_product, card_product, Nat.mul_assoc]]
  exact card_le_card_of_injOn (fun t : R × R × R ↦ (t, t))
    (fun t ht ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ht, ht⟩, rfl⟩))
    fun _ _ _ _ h ↦ (Prod.mk.inj h).1

/-- Strict positivity of `mulAddEnergy A B C` whenever `A`, `B`, and `C` are nonempty. -/
theorem mulAddEnergy_pos {R : Type*} [Mul R] [Add R] {A B C : Finset R}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 < mulAddEnergy A B C :=
  (Nat.mul_pos (Nat.mul_pos hA.card_pos hB.card_pos) hC.card_pos).trans_le (le_mulAddEnergy A B C)

/-- Cauchy–Schwarz inequality for the three-variable expander `A * B + C`:
`(#A * #B * #C) ^ 2 ≤ #(A * B + C) * mulAddEnergy A B C`. -/
theorem sq_card_mul_le_card_mul_add_mul_mulAddEnergy {R : Type*} [Mul R] [Add R] [DecidableEq R]
    (A B C : Finset R) : (#A * #B * #C) ^ 2 ≤ #(A * B + C) * mulAddEnergy A B C := by
  let S : Finset (R × R × R) := A ×ˢ B ×ˢ C
  let f : R × R × R → R := fun t ↦ t.1 * t.2.1 + t.2.2
  have hf_mem : ∀ t ∈ S, f t ∈ A * B + C := by
    rintro ⟨a, b, c⟩ ht
    rcases mem_product.mp ht with ⟨ha, hbc⟩; rcases mem_product.mp hbc with ⟨hb, hc⟩
    exact add_mem_add (mul_mem_mul ha hb) hc
  have hsum : ∑ s ∈ A * B + C, #{t ∈ S | f t = s} = #A * #B * #C := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hf_mem, card_product, card_product,
      Nat.mul_assoc]
  have hcs : (#A * #B * #C) ^ 2 ≤ #(A * B + C) * ∑ s ∈ A * B + C, #{t ∈ S | f t = s} ^ 2 := by
    rw [← hsum]
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (A * B + C) 1 (fun s ↦ #{t ∈ S | f t = s})
  refine hcs.trans_eq (congrArg (#(A * B + C) * ·) ?_)
  let T : Finset ((R × R × R) × (R × R × R)) := {x ∈ S ×ˢ S | f x.1 = f x.2}
  have hfib : ∀ s ∈ A * B + C, #{t ∈ S | f t = s} ^ 2 = #{x ∈ T | f x.1 = s} := by
    intro s _; rw [sq, ← card_product]; congr 1; ext ⟨u, v⟩; simp only [T, mem_product, mem_filter]
    exact ⟨fun ⟨⟨hu, hfu⟩, ⟨hv, hfv⟩⟩ ↦ ⟨⟨⟨hu, hv⟩, hfu.trans hfv.symm⟩, hfu⟩,
      fun ⟨⟨⟨hu, hv⟩, heq⟩, hfu⟩ ↦ ⟨⟨hu, hfu⟩, ⟨hv, heq.symm.trans hfu⟩⟩⟩
  rw [sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter,
    filter_eq_self.mpr (fun x hx ↦ hf_mem x.1 (mem_product.mp (mem_filter.mp hx).1).1),
    mulAddEnergy_eq_card_filter]

/-- Exact projective point–plane incidence identity for `mulAddEnergy`: over any field `F`,
`mulAddEnergy A B C` equals `Projectivization.hyperplaneIncidences` between
`(A ×ˢ C ×ˢ (-B)).map (Projectivization.tupleChartEmbedding F 0)` and
`((-C) ×ˢ B ×ˢ A).map (Projectivization.tupleChartEmbedding F 2)`. -/
theorem mulAddEnergy_eq_hyperplaneIncidences {F : Type*} [Field F] [DecidableEq F]
    (A B C : Finset F) :
    mulAddEnergy A B C =
      Projectivization.hyperplaneIncidences
        ((A ×ˢ C ×ˢ (-B)).map (Projectivization.tupleChartEmbedding F 0))
        (((-C) ×ˢ B ×ˢ A).map (Projectivization.tupleChartEmbedding F 2)) := by
  classical
  rw [mulAddEnergy_eq_card_filter, Projectivization.hyperplaneIncidences_eq_card_filter]
  refine Finset.card_bij
    (fun x _ ↦ (Projectivization.tupleChartEmbedding F 0 (x.1.1, x.1.2.2, -x.2.2.1),
      Projectivization.tupleChartEmbedding F 2 (-x.2.2.2, x.1.2.1, x.2.1)))
    (fun ⟨⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩⟩ hx ↦ ?_)
    (fun ⟨⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩⟩ _ ⟨⟨a₁', b₁', c₁'⟩, ⟨a₂', b₂', c₂'⟩⟩ _ hEq ↦ ?_)
    (fun ⟨p, q⟩ hpq ↦ ?_)
  · simp only [mem_filter, mem_product] at hx
    rcases hx with ⟨⟨⟨ha₁, hb₁, hc₁⟩, ⟨ha₂, hb₂, hc₂⟩⟩, hmuladd⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_map_of_mem _ (mem_product.mpr ⟨ha₁,
      mem_product.mpr ⟨hc₁, neg_mem_neg hb₂⟩⟩), mem_map_of_mem _ (mem_product.mpr ⟨neg_mem_neg hc₂,
      mem_product.mpr ⟨hb₁, ha₂⟩⟩)⟩, ?_⟩
    rw [Projectivization.orthogonal_tupleChartEmbedding_zero_two_iff]
    calc -c₂ + a₁ * b₁ + c₁ + -b₂ * a₂ = (a₁ * b₁ + c₁) - (a₂ * b₂ + c₂) := by ring
      _ = 0 := sub_eq_zero.mpr hmuladd
  · have hPeq := (Projectivization.tupleChartEmbedding F 0).injective (Prod.mk.inj hEq).1
    have hQeq := (Projectivization.tupleChartEmbedding F 2).injective (Prod.mk.inj hEq).2
    simp only [Prod.mk.injEq, neg_inj] at hPeq hQeq
    rcases hPeq with ⟨rfl, rfl, rfl⟩; rcases hQeq with ⟨rfl, rfl, rfl⟩; rfl
  · rcases mem_filter.mp hpq with ⟨hmem, horth⟩; rcases mem_product.mp hmem with ⟨hp, hq⟩
    obtain ⟨⟨a₁, c₁, nb₂⟩, hp', rfl⟩ := mem_map.mp hp
    obtain ⟨⟨nc₂, b₁, a₂⟩, hq', rfl⟩ := mem_map.mp hq
    rcases mem_product.mp hp' with ⟨ha₁, hp''⟩; rcases mem_product.mp hp'' with ⟨hc₁, hnb₂⟩
    rcases mem_product.mp hq' with ⟨hnc₂, hq''⟩; rcases mem_product.mp hq'' with ⟨hb₁, ha₂⟩
    rcases mem_neg.mp hnb₂ with ⟨b₂, hb₂, rfl⟩; rcases mem_neg.mp hnc₂ with ⟨c₂, hc₂, rfl⟩
    refine ⟨((a₁, b₁, c₁), (a₂, b₂, c₂)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨ha₁, mem_product.mpr ⟨hb₁, hc₁⟩⟩, mem_product.mpr ⟨ha₂, mem_product.mpr ⟨hb₂, hc₂⟩⟩⟩,
      sub_eq_zero.mp ?_⟩, rfl⟩
    rw [Projectivization.orthogonal_tupleChartEmbedding_zero_two_iff] at horth
    calc (a₁ * b₁ + c₁) - (a₂ * b₂ + c₂) = -c₂ + a₁ * b₁ + c₁ + -b₂ * a₂ := by ring
      _ = 0 := horth

/-- Active rational witness for `mulAddEnergy`: taking `A = B = C = {0, 1}` in `ℚ` yields
`0 < mulAddEnergy A B C` and `#(A * B + C) = 3`. -/
theorem exists_mulAddEnergy_pos_rat :
    ∃ A B C : Finset ℚ,
      A = {0, 1} ∧ B = {0, 1} ∧ C = {0, 1} ∧ 0 < mulAddEnergy A B C ∧ #(A * B + C) = 3 := by
  let A : Finset ℚ := {0, 1}
  refine ⟨A, A, A, rfl, rfl, rfl, mulAddEnergy_pos ⟨0, by simp [A]⟩ ⟨0, by simp [A]⟩
    ⟨0, by simp [A]⟩, ?_⟩
  have h : A * A + A = {0, 1, 2} := by
    ext x; simp only [A, mem_add, mem_mul, mem_insert, mem_singleton]
    refine ⟨by rintro ⟨_, ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩, _, rfl | rfl, rfl⟩ <;> norm_num, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by norm_num⟩, 0, Or.inl rfl, by norm_num⟩
    · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by norm_num⟩, 1, Or.inr rfl, by norm_num⟩
    · exact ⟨1, ⟨1, Or.inr rfl, 1, Or.inr rfl, by norm_num⟩, 1, Or.inr rfl, by norm_num⟩
  rw [h]; norm_num

/-- Conditional three-variable expander bound from `Projectivization.RudnevPointPlaneBound`: if
`#A * #B * #C ≤ p ^ 2` and `max (#A) (max (#B) (#C)) ≤ √(#A * #B * #C)`, then
`√(#A * #B * #C) ≤ 2 * C_rud * (#(A * B + C) : ℝ)`. -/
theorem sqrt_mul_le_card_mul_add_of_rudnevPointPlaneBound {F : Type*} [Field F] [DecidableEq F]
    {p : ℕ} {C_rud : ℝ} (hRud : Projectivization.RudnevPointPlaneBound F p C_rud)
    {A B C : Finset F} (hcard : #A * #B * #C ≤ p ^ 2)
    (hmax : (max (#A) (max (#B) (#C)) : ℝ) ≤ Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ))) :
    Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ≤ 2 * C_rud * (#(A * B + C) : ℝ) := by
  have hCpos : 0 < C_rud := hRud.pos
  rcases Nat.eq_zero_or_pos (#A * #B * #C) with h0 | hpos
  · rw [show (#A : ℝ) * (#B : ℝ) * (#C : ℝ) = 0 by exact_mod_cast h0, Real.sqrt_zero]; positivity
  · let P : Finset (ℙ F (Fin 4 → F)) :=
      (A ×ˢ C ×ˢ (-B)).map (Projectivization.tupleChartEmbedding F 0)
    let Q : Finset (ℙ F (Fin 4 → F)) :=
      ((-C) ×ˢ B ×ˢ A).map (Projectivization.tupleChartEmbedding F 2)
    have hPcard : #P = #A * #B * #C := by
      rw [Projectivization.card_product_map_tupleChartEmbedding, card_neg]; ring
    have hQcard : #Q = #A * #B * #C := by
      rw [Projectivization.card_product_map_tupleChartEmbedding, card_neg]; ring
    have hinc := hRud.apply (P := P) (Q := Q) (by omega) (by omega)
    have hcol : Projectivization.maxCollinear P ≤ max (#A) (max (#B) (#C)) :=
      (Projectivization.maxCollinear_product_map_tupleChartEmbedding_le 0 A C (-B)).trans
        (by rw [card_neg, max_comm (#C) (#B)])
    set N : ℝ := (#A : ℝ) * (#B : ℝ) * (#C : ℝ)
    have hcolR : (Projectivization.maxCollinear P : ℝ) ≤ Real.sqrt N :=
      (by exact_mod_cast hcol : (Projectivization.maxCollinear P : ℝ) ≤
        (max (#A) (max (#B) (#C)) : ℝ)).trans hmax
    have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast hpos
    have hP_eq : (#P : ℝ) = N := by dsimp [N]; exact_mod_cast hPcard
    have hQ_eq : (#Q : ℝ) = N := by dsimp [N]; exact_mod_cast hQcard
    have hE_le : (mulAddEnergy A B C : ℝ) ≤ 2 * C_rud * (N * Real.sqrt N) := by
      rw [mulAddEnergy_eq_hyperplaneIncidences]
      change (Projectivization.hyperplaneIncidences P Q : ℝ) ≤ 2 * C_rud * (N * Real.sqrt N)
      rw [hP_eq, hQ_eq] at hinc
      have hstep := mul_le_mul_of_nonneg_right hcolR hN_pos.le
      nlinarith [hinc, hstep, hCpos]
    have hcs : N ^ 2 ≤ (#(A * B + C) : ℝ) * (mulAddEnergy A B C : ℝ) := by
      dsimp [N]; exact_mod_cast sq_card_mul_le_card_mul_add_mul_mulAddEnergy A B C
    have hNsq : Real.sqrt N * (N * Real.sqrt N) = N ^ 2 := by
      calc
        Real.sqrt N * (N * Real.sqrt N) = N * (Real.sqrt N * Real.sqrt N) := by ring
        _ = N ^ 2 := by rw [Real.mul_self_sqrt hN_pos.le, sq]
    have hmul : (#(A * B + C) : ℝ) * (mulAddEnergy A B C : ℝ) ≤
        (2 * C_rud * (#(A * B + C) : ℝ)) * (N * Real.sqrt N) :=
      (mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg _)).trans_eq (by ring)
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hN_pos (Real.sqrt_pos.mpr hN_pos))

/-- Conditional diagonal three-variable expander bound from
`Projectivization.RudnevPointPlaneBound`: for every finite `A ⊆ F` (including `∅`) with
`#A ^ 3 ≤ p ^ 2`, `(#A : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * C_rud * (#(A * A + A) : ℝ)`. -/
theorem rpow_three_halves_le_card_mul_add_self_of_rudnevPointPlaneBound {F : Type*} [Field F]
    [DecidableEq F] {p : ℕ} {C_rud : ℝ}
    (hRud : Projectivization.RudnevPointPlaneBound F p C_rud)
    {A : Finset F} (hcard : #A ^ 3 ≤ p ^ 2) :
    (#A : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * C_rud * (#(A * A + A) : ℝ) := by
  have hmax : (max (#A) (max (#A) (#A)) : ℝ) ≤ Real.sqrt ((#A : ℝ) * (#A : ℝ) * (#A : ℝ)) := by
    rw [max_self, max_self]
    rcases Nat.eq_zero_or_pos #A with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hpos
      exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hsqrt := sqrt_mul_le_card_mul_add_of_rudnevPointPlaneBound hRud
    (by simpa [pow_succ, mul_assoc] using hcard) hmax
  have heq : (#A : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt ((#A : ℝ) * (#A : ℝ) * (#A : ℝ)) := by
    rw [Real.sqrt_eq_rpow, show (#A : ℝ) * (#A : ℝ) * (#A : ℝ) = (#A : ℝ) ^ (3 : ℕ) by ring,
      ← Real.rpow_natCast (#A : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  rwa [heq]

section ExpanderCorollaries

universe u

/-- Uniform characteristic-zero three-variable expander bound: there exists `0 < c` such that for
every characteristic-zero field `F : Type u` and finite `A, B, C ⊆ F` with
`max (#A) (max (#B) (#C)) ≤ √(#A * #B * #C)`, `c * √(#A * #B * #C) ≤ (#(A * B + C) : ℝ)`. -/
theorem exists_const_card_mul_add_ge_charZero :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (A B C : Finset F),
        (max (#A) (max (#B) (#C)) : ℝ) ≤ Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) →
          c * Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ≤ (#(A * B + C) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  have hC'pos : 0 < max C_rud 1 := lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)
  refine ⟨(2 * max C_rud 1)⁻¹, by positivity, fun F _ _ _ A B C hmax ↦ ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < 2 * max C_rud 1)]
  exact sqrt_mul_le_card_mul_add_of_rudnevPointPlaneBound
    (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound (#A * #B * #C))
    (Nat.le_self_pow two_ne_zero _) hmax

/-- Uniform positive-characteristic three-variable expander bound: there exists `0 < c` such that
for every field `F : Type u` of characteristic `p ≠ 0` and finite `A, B, C ⊆ F` with
`#A * #B * #C ≤ p ^ 2` and `max (#A) (max (#B) (#C)) ≤ √(#A * #B * #C)`,
`c * √(#A * #B * #C) ≤ (#(A * B + C) : ℝ)`. -/
theorem exists_const_card_mul_add_ge_charP :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (A B C : Finset F), #A * #B * #C ≤ p ^ 2 →
          (max (#A) (max (#B) (#C)) : ℝ) ≤ Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) →
            c * Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ≤ (#(A * B + C) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  have hCpos : 0 < C_rud := hU.pos
  refine ⟨(2 * C_rud)⁻¹, by positivity, fun F _ _ p _ hp A B C hcard hmax ↦ ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < 2 * C_rud)]
  exact sqrt_mul_le_card_mul_add_of_rudnevPointPlaneBound (hU.rudnevPointPlaneBound F p hp)
    hcard hmax

/-- Uniform prime-field three-variable expander bound: there exists `0 < c` such that for every
prime `p` and `A, B, C : Finset (ZMod p)` with `#A * #B * #C ≤ p ^ 2` and
`max (#A) (max (#B) (#C)) ≤ √(#A * #B * #C)`, `c * √(#A * #B * #C) ≤ (#(A * B + C) : ℝ)`. -/
theorem exists_const_card_mul_add_ge_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), #A * #B * #C ≤ p ^ 2 →
        (max (#A) (max (#B) (#C)) : ℝ) ≤ Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) →
          c * Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ≤ (#(A * B + C) : ℝ) := by
  obtain ⟨c, hcpos, hc⟩ := exists_const_card_mul_add_ge_charP.{0}
  exact ⟨c, hcpos, fun p _ A B C hcard hmax ↦
    hc (ZMod p) p (Fact.out : p.Prime).ne_zero A B C hcard hmax⟩

/-- Uniform characteristic-zero diagonal three-variable expander bound: there exists `0 < c` such
that for every characteristic-zero field `F : Type u` and finite `A ⊆ F`,
`c * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (#(A * A + A) : ℝ)`. -/
theorem exists_const_card_mul_add_self_ge_charZero :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [CharZero F] (A : Finset F),
        c * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (#(A * A + A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.exists_uniform_pointPlaneBound_charZero.{u}
  have hC'pos : 0 < max C_rud 1 := lt_of_lt_of_le zero_lt_one (le_max_right C_rud 1)
  refine ⟨(2 * max C_rud 1)⁻¹, by positivity, fun F _ _ _ A ↦ ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < 2 * max C_rud 1)]
  exact rpow_three_halves_le_card_mul_add_self_of_rudnevPointPlaneBound
    (((hU F).mono_const (le_max_left C_rud 1)).rudnevPointPlaneBound (#A ^ 3))
    (Nat.le_self_pow two_ne_zero _)

/-- Uniform positive-characteristic diagonal three-variable expander bound: there exists `0 < c`
such that for every field `F : Type u` of characteristic `p ≠ 0` and finite `A ⊆ F` with
`#A ^ 3 ≤ p ^ 2`, `c * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (#(A * A + A) : ℝ)`. -/
theorem exists_const_card_mul_add_self_ge_charP :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (A : Finset F), #A ^ 3 ≤ p ^ 2 →
          c * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (#(A * A + A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{u}
  have hCpos : 0 < C_rud := hU.pos
  refine ⟨(2 * C_rud)⁻¹, by positivity, fun F _ _ p _ hp A hcard ↦ ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < 2 * C_rud)]
  exact rpow_three_halves_le_card_mul_add_self_of_rudnevPointPlaneBound
    (hU.rudnevPointPlaneBound F p hp) hcard

/-- Unrestricted prime-field diagonal three-variable expander bound: there exists `0 < c` such that
for every prime `p` and `A : Finset (ZMod p)`,
`c * min ((#A : ℝ) ^ (3 / 2 : ℝ)) (p : ℝ) ≤ (#(A * A + A) : ℝ)`. -/
theorem exists_const_card_mul_add_self_ge_zmod :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        c * min ((#A : ℝ) ^ (3 / 2 : ℝ)) (p : ℝ) ≤ (#(A * A + A) : ℝ) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem_iff.mp
    Projectivization.rudnevPointPlaneMegatheorem.{0}
  have hCpos : 0 < C_rud := hU.pos
  refine ⟨(8 * C_rud)⁻¹, by positivity, fun p _ A ↦ ?_⟩
  by_cases hcard : #A ^ 3 ≤ p ^ 2
  · have hbound := rpow_three_halves_le_card_mul_add_self_of_rudnevPointPlaneBound
      (hU.rudnevPointPlaneBound_zmod p) hcard
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
    rw [inv_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < 8 * C_rud)]
    nlinarith [hbound, Nat.cast_nonneg (α := ℝ) #(A * A + A)]
  · have hp_prime : p.Prime := Fact.out
    let m : ℕ := ⌊(p : ℝ) ^ (2 / 3 : ℝ)⌋₊
    have hm_ge1 : 1 ≤ m := Nat.le_floor <| by
      simpa using Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le : (1 : ℝ) ≤ p)
        (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hm3_le_p2 : m ^ 3 ≤ p ^ 2 := by
      have hR : (m : ℝ) ^ 3 ≤ (p : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (by positivity)) 3).trans_eq <| by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg p),
            show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hR
    have hm_le_A : m ≤ #A := by
      by_contra hgt
      have hpow : #A ^ 3 < m ^ 3 := Nat.pow_lt_pow_left (not_le.mp hgt) (by decide)
      omega
    obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq hm_le_A
    have hbound' := rpow_three_halves_le_card_mul_add_self_of_rudnevPointPlaneBound
      (hU.rudnevPointPlaneBound_zmod p) (hA'card ▸ hm3_le_p2)
    have hcard_mono : (#(A' * A' + A') : ℝ) ≤ (#(A * A + A) : ℝ) := by
      exact_mod_cast card_le_card (add_subset_add (mul_subset_mul hA'sub hA'sub) hA'sub)
    have hp_le_2m : (p : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (m : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (2 / 3 : ℝ))
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith
    have hp_le_4m : (p : ℝ) ≤ 4 * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp_le_2m (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg p), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at h1
      have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
          (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
    rw [hA'card] at hbound'
    have h1 := hbound'.trans (mul_le_mul_of_nonneg_left hcard_mono (by positivity))
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [inv_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < 8 * C_rud)]; linarith

end ExpanderCorollaries

/-! ### Positive-characteristic cutoff sharpness -/

private lemma exists_prime_lt_mul_rpow {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    ∃ (p : ℕ) (_ : Fact p.Prime), (p : ℝ) < c * (p : ℝ) ^ (1 + (k : ℝ)⁻¹) := by
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes (⌈(c⁻¹) ^ k⌉₊ + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
  have hcinv_lt : (c⁻¹) ^ k < (p : ℝ) := by
    have := Nat.le_ceil ((c⁻¹) ^ k)
    have : (⌈(c⁻¹) ^ k⌉₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpN
    linarith
  have hrpow_lt : c⁻¹ < (p : ℝ) ^ (k : ℝ)⁻¹ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hcinv_lt (inv_pos.mpr hk_pos)
    rwa [← Real.rpow_natCast c⁻¹ k, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hk_pos.ne', Real.rpow_one] at h1
  have h1_lt : 1 < c * (p : ℝ) ^ (k : ℝ)⁻¹ := by
    have hmul := mul_lt_mul_of_pos_left hrpow_lt hc; rwa [mul_inv_cancel₀ hc.ne'] at hmul
  refine ⟨p, ⟨hpPrime⟩, ?_⟩
  have hmul := mul_lt_mul_of_pos_right h1_lt hp_pos
  rwa [one_mul, mul_assoc, mul_comm ((p : ℝ) ^ (k : ℝ)⁻¹),
    ← Real.rpow_one_add' hp_pos.le (by positivity)] at hmul

/-- Necessity of the characteristic cutoff in prime-field sum–product bounds: for every `0 < c`,
there exist a prime `p` and nonempty `A : Finset (ZMod p)` (`A = univ`) with
`max (#(A + A) : ℝ) (#(A * A) : ℝ) < c * (#A : ℝ) ^ (6 / 5 : ℝ)`. -/
theorem exists_prime_counterexample_sum_product_zmod {c : ℝ} (hc : 0 < c) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Finset (ZMod p)),
      A.Nonempty ∧ max (#(A + A) : ℝ) (#(A * A) : ℝ) < c * (#A : ℝ) ^ (6 / 5 : ℝ) := by
  obtain ⟨p, hfact, hp_lt⟩ := exists_prime_lt_mul_rpow hc (by decide : 0 < 5)
  refine ⟨p, hfact, univ, univ_nonempty, ?_⟩
  have hle : ∀ S : Finset (ZMod p), (#S : ℝ) ≤ (p : ℝ) := fun S ↦ by
    exact_mod_cast (card_le_univ S).trans_eq (ZMod.card p)
  rw [card_univ, ZMod.card]
  exact (max_le (hle _) (hle _)).trans_lt (by norm_num at hp_lt ⊢; exact hp_lt)

/-- Necessity of the characteristic cutoff in prime-field three-variable expander bounds: for every
`0 < c`, there exist a prime `p` and nonempty `A : Finset (ZMod p)` (`A = univ`) with
`(#(A * A + A) : ℝ) < c * (#A : ℝ) ^ (3 / 2 : ℝ)`. -/
theorem exists_prime_counterexample_mul_add_self_zmod {c : ℝ} (hc : 0 < c) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Finset (ZMod p)),
      A.Nonempty ∧ (#(A * A + A) : ℝ) < c * (#A : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨p, hfact, hp_lt⟩ := exists_prime_lt_mul_rpow hc (by decide : 0 < 2)
  refine ⟨p, hfact, univ, univ_nonempty, ?_⟩
  rw [card_univ, ZMod.card]
  exact (by exact_mod_cast (card_le_univ _).trans_eq (ZMod.card p) :
    (#((univ : Finset (ZMod p)) * univ + univ) : ℝ) ≤ p).trans_lt
    (by norm_num at hp_lt ⊢; exact hp_lt)

end Finset
