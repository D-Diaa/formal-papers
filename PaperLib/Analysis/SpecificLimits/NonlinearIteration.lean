module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.FastGeometric

/-!
# Multi-Scale Stampacchia–De Giorgi Iteration, Simultaneous Absorption, and Discrete Bihari–LaSalle

Extending `TauCeti.Analysis.SpecificLimits.{Stampacchia, FastGeometric, Absorption}`, this module
establishes multi-term Stampacchia finite-extinction bounds, coupled vector De Giorgi superlinear
recurrences, explicit-constant and simultaneous multi-exponent concentric-radii absorption, and
discrete sublinear Bihari–LaSalle and Ou-Iang inequalities, with active `Fin 2` and `ℕ` witnesses.

## Main declarations

* `SpecificLimits.multiStampacchiaShift`, `SpecificLimits.multiStampacchiaShift_eq_of_unique`,
  `SpecificLimits.apply_add_multiStampacchiaShift_eq_zero`: multi-scale Stampacchia shift, singleton
  reduction, and finite-extinction theorem.
* `SpecificLimits.sum_le_geom_of_le_mul_pow_mul_sum_rpow`,
  `SpecificLimits.le_geom_of_le_mul_pow_mul_sum_rpow`,
  `SpecificLimits.sum_le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_sum_rpow`,
  `SpecificLimits.le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_sum_rpow`,
  `SpecificLimits.tendsto_sum_atTop_zero_of_le_mul_pow_mul_sum_rpow`,
  `SpecificLimits.tendsto_atTop_zero_of_le_mul_pow_mul_sum_rpow`: coupled vector De Giorgi
  recurrences.
* `SpecificLimits.absorptionRatio`, `SpecificLimits.absorptionConst`,
  `SpecificLimits.absorptionRatio_mem_Ioo`,
  `SpecificLimits.mul_absorptionRatio_rpow_neg_mem_Ico`, `SpecificLimits.absorptionConst_pos`,
  `SpecificLimits.le_absorptionConst_mul_rpow_add_of_le_mul_add`,
  `SpecificLimits.exists_le_mul_sum_mul_rpow_add_of_le_mul_add`: explicit and multi-exponent
  absorption.
* `SpecificLimits.rpow_one_sub_le_of_le_add_mul_rpow`,
  `SpecificLimits.le_rpow_one_div_sub_of_le_add_mul_rpow`,
  `SpecificLimits.le_prod_mul_rpow_of_le_one_add_mul_add_mul_rpow`,
  `SpecificLimits.le_sqrt_add_sum_of_sq_le_sq_add_add_two_mul`: discrete Bihari–LaSalle and Ou-Iang.
* `SpecificLimits.exists_fin_two_multiStampacchia_eq_zero`,
  `SpecificLimits.exists_fin_two_coupled_deGiorgi_tendsto_zero`,
  `SpecificLimits.exists_pos_bihari_lasalle_and_ou_iang`: active non-vacuity witnesses on `Fin 2`
  and `ℕ`.
-/

public section

open Filter Finset Set
open scoped Topology

namespace SpecificLimits

/-! ### Multi-term Stampacchia finite-extinction lemma -/

section MultiStampacchia

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The multi-scale Stampacchia shift associated to scale constants `M : ι → ℝ`, exponents
`α β : ι → ℝ`, and initial level measure `P : ℝ`. With `αMax = sup_i α_i`,
`γMin = inf_i (β_i - 1)`, and `q = 2 ^ (-(αMax / γMin))`, this equals `0` at `P = 0` and
`2 * sup_i (M_i * (|ι| * P ^ (β_i - 1) / q) ^ (1 / α_i))` otherwise. -/
noncomputable def multiStampacchiaShift (M α β : ι → ℝ) (P : ℝ) : ℝ :=
  if P = 0 then 0
  else
    let αMax := Finset.univ.sup' Finset.univ_nonempty α
    let γMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ β i - 1)
    let q := (2 : ℝ) ^ (-(αMax / γMin))
    2 * Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ M i * ((Fintype.card ι : ℝ) * P ^ (β i - 1) / q) ^ (1 / α i))

/-- Explicit formula for `SpecificLimits.multiStampacchiaShift`. -/
theorem multiStampacchiaShift_def (M α β : ι → ℝ) (P : ℝ) :
    multiStampacchiaShift M α β P = if P = 0 then 0 else 2 * Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ M i * ((Fintype.card ι : ℝ) * P ^ (β i - 1) / (2 : ℝ) ^
        (-(Finset.univ.sup' Finset.univ_nonempty α /
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ β j - 1)))) ^ (1 / α i)) := by rfl

/-- At `P = 0`, `SpecificLimits.multiStampacchiaShift` vanishes. -/
@[simp, grind =] theorem multiStampacchiaShift_zero (M α β : ι → ℝ) :
    multiStampacchiaShift M α β 0 = 0 := by simp [multiStampacchiaShift]

/-- Unfolding formula for `SpecificLimits.multiStampacchiaShift` away from `P = 0`. -/
theorem multiStampacchiaShift_of_ne_zero (M α β : ι → ℝ) {P : ℝ} (hP : P ≠ 0) :
    multiStampacchiaShift M α β P = 2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      M i * ((Fintype.card ι : ℝ) * P ^ (β i - 1) /
        (2 : ℝ) ^ (-(Finset.univ.sup' Finset.univ_nonempty α /
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ β j - 1)))) ^ (1 / α i)) := by
  simp [multiStampacchiaShift, hP]

/-- Strict positivity of `SpecificLimits.multiStampacchiaShift` for `∀ i, 0 < M i` and `0 < P`. -/
theorem multiStampacchiaShift_pos_of_pos {M α β : ι → ℝ} {P : ℝ}
    (hM : ∀ i, 0 < M i) (hP : 0 < P) : 0 < multiStampacchiaShift M α β P := by
  rw [multiStampacchiaShift_of_ne_zero M α β hP.ne']
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let g : ι → ℝ := fun i ↦ M i * ((Fintype.card ι : ℝ) * P ^ (β i - 1) / (2 : ℝ) ^
    (-(Finset.univ.sup' Finset.univ_nonempty α /
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ β j - 1)))) ^ (1 / α i)
  have hM₀ : 0 < M i₀ := hM i₀
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  exact mul_pos two_pos ((by dsimp only [g]; positivity : 0 < g i₀).trans_le
    (Finset.le_sup' g (Finset.mem_univ i₀)))

/-- Nonnegativity of `SpecificLimits.multiStampacchiaShift` for `∀ i, 0 ≤ M i` and `0 ≤ P`. -/
theorem multiStampacchiaShift_nonneg {M α β : ι → ℝ} {P : ℝ}
    (hM : ∀ i, 0 ≤ M i) (hP : 0 ≤ P) : 0 ≤ multiStampacchiaShift M α β P := by
  rcases hP.eq_or_lt with rfl | hPpos
  · simp
  · rw [multiStampacchiaShift_of_ne_zero M α β hPpos.ne']
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let g : ι → ℝ := fun i ↦ M i * ((Fintype.card ι : ℝ) * P ^ (β i - 1) / (2 : ℝ) ^
      (-(Finset.univ.sup' Finset.univ_nonempty α /
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ β j - 1)))) ^ (1 / α i)
    have hM₀ : 0 ≤ M i₀ := hM i₀
    exact mul_nonneg zero_le_two ((by dsimp only [g]; positivity : 0 ≤ g i₀).trans
      (Finset.le_sup' g (Finset.mem_univ i₀)))

/-- **Multi-term Stampacchia finite-extinction lemma.** Let `φ : ℝ → ℝ` be nonnegative and
antitone on `[k₀, ∞)`, and suppose `φ h ≤ ∑ i, (M i / (h - k)) ^ α i * φ k ^ β i` whenever
`k₀ ≤ k < h`, where `ι` is a nonempty finite index type and `0 < M i`, `0 < α i`, `1 < β i` for
every `i : ι`. Then `φ (k₀ + multiStampacchiaShift M α β (φ k₀)) = 0`. -/
theorem apply_add_multiStampacchiaShift_eq_zero {φ : ℝ → ℝ} {k₀ : ℝ} {M α β : ι → ℝ}
    (hM : ∀ i, 0 < M i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i)
    (hφ : ∀ h, k₀ ≤ h → 0 ≤ φ h) (hanti : AntitoneOn φ (Set.Ici k₀))
    (hrec : ∀ k h, k₀ ≤ k → k < h → φ h ≤ ∑ i, (M i / (h - k)) ^ α i * φ k ^ β i) :
    φ (k₀ + multiStampacchiaShift M α β (φ k₀)) = 0 := by
  set P := φ k₀
  have hP : 0 ≤ P := hφ k₀ le_rfl
  rcases hP.eq_or_lt with hP0 | hPpos
  · rw [← hP0, multiStampacchiaShift_zero, add_zero]; exact hP0.symm
  set d := multiStampacchiaShift M α β P
  have hd : 0 < d := multiStampacchiaShift_pos_of_pos hM hPpos
  set αMax := Finset.univ.sup' Finset.univ_nonempty α
  set γMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ β i - 1)
  set q : ℝ := (2 : ℝ) ^ (-(αMax / γMin))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hαMax : 0 < αMax := (hα i₀).trans_le (Finset.le_sup' α (Finset.mem_univ i₀))
  have hγMin : 0 < γMin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ sub_pos.2 (hβ i)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (div_pos hαMax hγMin))
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hcoeff : ∀ i, (2 * M i / d) ^ α i * P ^ (β i - 1) ≤ q / (Fintype.card ι : ℝ) := fun i ↦ by
    have hMi : 0 < M i := hM i
    have hαi : 0 < α i := hα i
    let g : ι → ℝ := fun l ↦ M l * ((Fintype.card ι : ℝ) * P ^ (β l - 1) / q) ^ (1 / α l)
    set R := (Fintype.card ι : ℝ) * P ^ (β i - 1) / q
    have hR : 0 < R := by positivity
    have hd_ge : 2 * M i * R ^ (1 / α i) ≤ d := by
      rw [show d = 2 * Finset.univ.sup' Finset.univ_nonempty g from
        multiStampacchiaShift_of_ne_zero M α β hPpos.ne', mul_assoc]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ i)) zero_le_two
    have hdα : (2 * M i) ^ α i * R ≤ d ^ α i := by
      calc (2 * M i) ^ α i * R
          = (2 * M i) ^ α i * (R ^ (1 / α i)) ^ α i := by
              rw [← Real.rpow_mul hR.le, one_div_mul_cancel hαi.ne', Real.rpow_one]
        _ = (2 * M i * R ^ (1 / α i)) ^ α i :=
              (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ d ^ α i := Real.rpow_le_rpow (by positivity) hd_ge hαi.le
    rw [Real.div_rpow (by positivity) hd.le, div_mul_eq_mul_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hd (α i)) hcard]
    have hR_eq : R * q = (Fintype.card ι : ℝ) * P ^ (β i - 1) := div_mul_cancel₀ _ hq0.ne'
    calc (2 * M i) ^ α i * P ^ (β i - 1) * (Fintype.card ι : ℝ)
        = ((2 * M i) ^ α i * R) * q := by linear_combination -(2 * M i) ^ α i * hR_eq
      _ ≤ d ^ α i * q := mul_le_mul_of_nonneg_right hdα hq0.le
      _ = q * d ^ α i := mul_comm _ _
  have hratio : ∀ i, (2 : ℝ) ^ α i * q ^ (β i - 1) ≤ 1 := fun i ↦ by
    have h2le := Real.rpow_le_rpow_of_exponent_le one_le_two (Finset.le_sup' α (Finset.mem_univ i))
    have hqle := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
      (Finset.inf'_le (fun l ↦ β l - 1) (Finset.mem_univ i))
    exact (mul_le_mul h2le hqle (by positivity) (by positivity)).trans_eq <| by
      rw [← Real.rpow_mul zero_le_two, neg_mul, div_mul_cancel₀ _ hγMin.ne',
        ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  set k : ℕ → ℝ := fun j ↦ k₀ + d * (1 - (2 ^ j : ℝ)⁻¹)
  have hk₀ : ∀ j, k₀ ≤ k j := fun j ↦ by
    have h1 : (2 ^ j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    simp only [k]; nlinarith
  have hkd : ∀ j, k j ≤ k₀ + d := fun j ↦ by
    simp only [k]; linarith [mul_nonneg hd.le (inv_nonneg.2 (pow_nonneg zero_le_two j))]
  have hgap : ∀ j, k (j + 1) - k j = d / 2 / 2 ^ j := fun j ↦ by
    simp only [k, pow_succ]; field_simp; ring
  set Y : ℕ → ℝ := fun j ↦ φ (k j)
  have hY_le : ∀ j, Y j ≤ q ^ j * P := fun j ↦ by
    induction j with
    | zero => simp [Y, k, P]
    | succ j ih =>
      have hstep := hrec (k j) (k (j + 1)) (hk₀ j) (by rw [← sub_pos, hgap j]; positivity)
      rw [hgap j] at hstep
      refine hstep.trans ((Finset.sum_le_sum (g := fun _ ↦ q / (Fintype.card ι : ℝ) * (q ^ j * P))
        fun i _ ↦ ?_).trans_eq ?_)
      · have hMi : 0 < M i := hM i
        have hβi : 1 < β i := hβ i
        have hsplit₁ : (M i / (d / 2 / 2 ^ j)) ^ α i =
            (2 * M i / d) ^ α i * ((2 : ℝ) ^ α i) ^ j := by
          rw [show M i / (d / 2 / 2 ^ j) = 2 * M i / d * 2 ^ j by field_simp,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm zero_le_two]
        have hsplit₂ : (q ^ j * P) ^ β i =
            P ^ (β i - 1) * (q ^ (β i - 1)) ^ j * (q ^ j * P) := by
          nth_rw 1 [show β i = 1 + (β i - 1) by ring]
          rw [Real.rpow_one_add' (by positivity) (by linarith),
            Real.mul_rpow (by positivity) hPpos.le, ← Real.rpow_pow_comm hq0.le]; ring
        calc (M i / (d / 2 / 2 ^ j)) ^ α i * Y j ^ β i
            ≤ (M i / (d / 2 / 2 ^ j)) ^ α i * (q ^ j * P) ^ β i :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hφ _ (hk₀ j)) ih (by linarith))
                (by positivity)
          _ = ((2 * M i / d) ^ α i * P ^ (β i - 1)) *
                ((2 : ℝ) ^ α i * q ^ (β i - 1)) ^ j * (q ^ j * P) := by
              rw [hsplit₁, hsplit₂, mul_pow]; ring
          _ ≤ (q / (Fintype.card ι : ℝ)) * 1 * (q ^ j * P) := by
              gcongr
              · exact hcoeff i
              · exact pow_le_one₀ (by positivity) (hratio i)
          _ = (q / (Fintype.card ι : ℝ)) * (q ^ j * P) := by ring
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
        field_simp [hcard.ne']
  have hlim : Tendsto (fun j : ℕ ↦ q ^ j * P) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const P
  refine le_antisymm (ge_of_tendsto' hlim fun j ↦ ?_) (hφ _ (by linarith))
  exact (hanti (hk₀ j) (by linarith : k₀ ≤ k₀ + d) (hkd j)).trans (hY_le j)

end MultiStampacchia

section MultiStampacchiaUnique

variable {ι : Type*} [Fintype ι] [Unique ι]

/-- On a singleton index type `[Unique ι]`, `SpecificLimits.multiStampacchiaShift` reduces for
`0 ≤ P` (whenever `α default ≠ 0` and `β default ≠ 1`, in particular for `0 < α default` and
`1 < β default`) to Stampacchia's classical constant
`M default * P ^ ((β default - 1) / α default) * 2 ^ (β default / (β default - 1))`. -/
theorem multiStampacchiaShift_eq_of_unique (M α β : ι → ℝ) {P : ℝ}
    (hα : α default ≠ 0) (hβ : β default ≠ 1) (hP : 0 ≤ P) :
    multiStampacchiaShift M α β P =
      M default * P ^ ((β default - 1) / α default) * 2 ^ (β default / (β default - 1)) := by
  have hβ1 : β default - 1 ≠ 0 := sub_ne_zero.2 hβ
  rcases hP.eq_or_lt with rfl | hPpos
  · rw [multiStampacchiaShift_zero, Real.zero_rpow (div_ne_zero hβ1 hα), mul_zero, zero_mul]
  · rw [multiStampacchiaShift_of_ne_zero M α β hPpos.ne']
    have hsup (g : ι → ℝ) : Finset.univ.sup' Finset.univ_nonempty g = g default :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [Unique.eq_default i])
        (Finset.le_sup' g (Finset.mem_univ default))
    have hinf (g : ι → ℝ) : Finset.univ.inf' Finset.univ_nonempty g = g default :=
      le_antisymm (Finset.inf'_le g (Finset.mem_univ default))
        (Finset.le_inf' _ _ fun i _ ↦ by rw [Unique.eq_default i])
    rw [hsup α, hinf (fun j ↦ β j - 1), hsup, Fintype.card_unique, Nat.cast_one, one_mul,
      div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hPpos.le,
      ← Real.rpow_mul zero_le_two, mul_one_div,
      show α default / (β default - 1) * (1 / α default) = 1 / (β default - 1) by field_simp]
    calc 2 * (M default * (P ^ ((β default - 1) / α default) *
            (2 : ℝ) ^ (1 / (β default - 1))))
        = M default * P ^ ((β default - 1) / α default) *
            ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / (β default - 1))) := by rw [Real.rpow_one]; ring
      _ = M default * P ^ ((β default - 1) / α default) *
            (2 : ℝ) ^ (β default / (β default - 1)) := by
            rw [← Real.rpow_add two_pos,
              show (1 : ℝ) + 1 / (β default - 1) = β default / (β default - 1) by field_simp; ring]

end MultiStampacchiaUnique

/-! ### Coupled vector De Giorgi superlinear recurrence -/

section CoupledDeGiorgi

variable {ι : Type*} [Fintype ι]

private lemma sum_coupled_succ_le {Y : ι → ℕ → ℝ} {C : ι → ℝ} {b α : ℝ}
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) (n : ℕ) :
    (∑ j, Y j (n + 1)) ≤ (∑ i, C i) * b ^ n * (∑ j, Y j n) ^ (1 + α) :=
  (Finset.sum_le_sum fun i _ ↦ hrec i n).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul])

/-- **Coupled De Giorgi geometric bound for the total mass, general ratio.** Let `Y : ι → ℕ → ℝ`
be nonnegative sequences satisfying `Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)` with
`0 ≤ b` and `-1 < α`. If `0 ≤ q`, `b * q ^ α ≤ 1`, and `(∑ i, C i) * (∑ j, Y j 0) ^ α ≤ q`, then
`∑ j, Y j n ≤ q ^ n * ∑ j, Y j 0` for every `n : ℕ`. -/
theorem sum_le_geom_of_le_mul_pow_mul_sum_rpow {Y : ι → ℕ → ℝ} {C : ι → ℝ} {b q α : ℝ}
    (hY : ∀ i n, 0 ≤ Y i n) (hb : 0 ≤ b) (hq : 0 ≤ q) (hα : -1 < α)
    (hbq : b * q ^ α ≤ 1) (h0 : (∑ i, C i) * (∑ j, Y j 0) ^ α ≤ q)
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) (n : ℕ) :
    ∑ j, Y j n ≤ q ^ n * ∑ j, Y j 0 := by
  have _ : 0 ≤ b ∧ 0 ≤ q := ⟨hb, hq⟩
  exact TauCeti.le_geom_of_le_mul_pow_mul_rpow (fun m ↦ Finset.sum_nonneg fun j _ ↦ hY j m)
    hα hbq h0 (sum_coupled_succ_le hrec) n

/-- **Coupled De Giorgi componentwise geometric bound, general ratio.** Under the hypotheses of
`SpecificLimits.sum_le_geom_of_le_mul_pow_mul_sum_rpow`, `Y i n ≤ q ^ n * ∑ j, Y j 0`. -/
theorem le_geom_of_le_mul_pow_mul_sum_rpow {Y : ι → ℕ → ℝ} {C : ι → ℝ} {b q α : ℝ}
    (hY : ∀ i n, 0 ≤ Y i n) (hb : 0 ≤ b) (hq : 0 ≤ q) (hα : -1 < α)
    (hbq : b * q ^ α ≤ 1) (h0 : (∑ i, C i) * (∑ j, Y j 0) ^ α ≤ q)
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) (i : ι) (n : ℕ) :
    Y i n ≤ q ^ n * ∑ j, Y j 0 :=
  (Finset.single_le_sum (fun j _ ↦ hY j n) (Finset.mem_univ i)).trans
    (sum_le_geom_of_le_mul_pow_mul_sum_rpow hY hb hq hα hbq h0 hrec n)

/-- **Coupled De Giorgi total-mass geometric bound at the classical threshold.** For nonnegative
`Y : ι → ℕ → ℝ` with `Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)`, `0 < ∑ i, C i`,
`0 < b`, `0 < α`, and `∑ j, Y j 0 ≤ (∑ i, C i) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹)`, one has
`∑ j, Y j n ≤ (b ^ (-α⁻¹)) ^ n * ∑ j, Y j 0`. -/
theorem sum_le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_sum_rpow {Y : ι → ℕ → ℝ} {C : ι → ℝ}
    {b α : ℝ} (hY : ∀ i n, 0 ≤ Y i n) (hC : 0 < ∑ i, C i) (hb : 0 < b) (hα : 0 < α)
    (h0 : ∑ j, Y j 0 ≤ (∑ i, C i) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹))
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) (n : ℕ) :
    ∑ j, Y j n ≤ (b ^ (-α⁻¹)) ^ n * ∑ j, Y j 0 := by
  have _ := hC
  exact TauCeti.le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_rpow
    (fun m ↦ Finset.sum_nonneg fun j _ ↦ hY j m) hb.le hα h0 (sum_coupled_succ_le hrec) n

/-- **Coupled De Giorgi componentwise geometric bound at the classical threshold.** Under the
hypotheses of `SpecificLimits.sum_le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_sum_rpow`,
`Y i n ≤ (b ^ (-α⁻¹)) ^ n * ∑ j, Y j 0` for all `i : ι` and `n : ℕ`. -/
theorem le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_sum_rpow {Y : ι → ℕ → ℝ} {C : ι → ℝ}
    {b α : ℝ} (hY : ∀ i n, 0 ≤ Y i n) (hC : 0 < ∑ i, C i) (hb : 0 < b) (hα : 0 < α)
    (h0 : ∑ j, Y j 0 ≤ (∑ i, C i) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹))
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) (i : ι) (n : ℕ) :
    Y i n ≤ (b ^ (-α⁻¹)) ^ n * ∑ j, Y j 0 :=
  (Finset.single_le_sum (fun j _ ↦ hY j n) (Finset.mem_univ i)).trans
    (sum_le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_sum_rpow hY hC hb hα h0 hrec n)

/-- **Coupled De Giorgi total-mass convergence to zero.** For nonnegative `Y : ι → ℕ → ℝ` with
`Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)`, `0 < ∑ i, C i`, `1 < b`, `0 < α`, and
`∑ j, Y j 0 ≤ (∑ i, C i) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹)`, one has `∑ j, Y j n → 0`. -/
theorem tendsto_sum_atTop_zero_of_le_mul_pow_mul_sum_rpow {Y : ι → ℕ → ℝ} {C : ι → ℝ}
    {b α : ℝ} (hY : ∀ i n, 0 ≤ Y i n) (hC : 0 < ∑ i, C i) (hb : 1 < b) (hα : 0 < α)
    (h0 : ∑ j, Y j 0 ≤ (∑ i, C i) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹))
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) :
    Tendsto (fun n ↦ ∑ j, Y j n) atTop (𝓝 0) := by
  have _ := hC
  exact TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow
    (fun m ↦ Finset.sum_nonneg fun j _ ↦ hY j m) hb hα h0 (sum_coupled_succ_le hrec)

/-- **Coupled De Giorgi componentwise convergence to zero.** Under the hypotheses of
`SpecificLimits.tendsto_sum_atTop_zero_of_le_mul_pow_mul_sum_rpow`, `Y i n → 0` for every
`i : ι`. -/
theorem tendsto_atTop_zero_of_le_mul_pow_mul_sum_rpow {Y : ι → ℕ → ℝ} {C : ι → ℝ}
    {b α : ℝ} (hY : ∀ i n, 0 ≤ Y i n) (hC : 0 < ∑ i, C i) (hb : 1 < b) (hα : 0 < α)
    (h0 : ∑ j, Y j 0 ≤ (∑ i, C i) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹))
    (hrec : ∀ i n, Y i (n + 1) ≤ C i * b ^ n * (∑ j, Y j n) ^ (1 + α)) (i : ι) :
    Tendsto (Y i) atTop (𝓝 0) :=
  squeeze_zero (hY i) (fun n ↦ Finset.single_le_sum (fun j _ ↦ hY j n) (Finset.mem_univ i))
    (tendsto_sum_atTop_zero_of_le_mul_pow_mul_sum_rpow hY hC hb hα h0 hrec)

end CoupledDeGiorgi

/-! ### Explicit-constant and simultaneous multi-exponent concentric-radii absorption -/

section MultiAbsorption

/-- Explicit concentric-radii shrinking ratio `τ(θ, β)` for single-exponent absorption:
`1 / 2` when `θ = 0` or `β = 0`, and `θ ^ (1 / (2 * β))` otherwise. -/
noncomputable def absorptionRatio (θ β : ℝ) : ℝ :=
  if θ = 0 ∨ β = 0 then 1 / 2 else θ ^ (1 / (2 * β))

/-- Explicit formula for `SpecificLimits.absorptionRatio`. -/
theorem absorptionRatio_def (θ β : ℝ) :
    absorptionRatio θ β = if θ = 0 ∨ β = 0 then 1 / 2 else θ ^ (1 / (2 * β)) := by rfl

/-- At `θ = 0`, `SpecificLimits.absorptionRatio` equals `1 / 2`. -/
@[simp, grind =] theorem absorptionRatio_zero_left (β : ℝ) : absorptionRatio 0 β = 1 / 2 := by
  simp [absorptionRatio]

/-- At `β = 0`, `SpecificLimits.absorptionRatio` equals `1 / 2`. -/
@[simp, grind =] theorem absorptionRatio_zero_right (θ : ℝ) : absorptionRatio θ 0 = 1 / 2 := by
  simp [absorptionRatio]

/-- Away from `θ = 0` and `β = 0`, `SpecificLimits.absorptionRatio θ β` equals
`θ ^ (1 / (2 * β))`. -/
theorem absorptionRatio_of_ne_zero {θ β : ℝ} (hθ : θ ≠ 0) (hβ : β ≠ 0) :
    absorptionRatio θ β = θ ^ (1 / (2 * β)) := by simp [absorptionRatio, hθ, hβ]

/-- For `0 ≤ θ` and any `β : ℝ`, `0 < absorptionRatio θ β`. -/
theorem absorptionRatio_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (β : ℝ) : 0 < absorptionRatio θ β := by
  rcases hθ0.eq_or_lt with rfl | hθpos
  · simp
  · rcases eq_or_ne β 0 with rfl | hβne
    · simp
    · rw [absorptionRatio_of_ne_zero hθpos.ne' hβne]; exact Real.rpow_pos_of_pos hθpos _

/-- For `0 ≤ θ < 1` and `0 ≤ β`, `absorptionRatio θ β < 1`. -/
theorem absorptionRatio_lt_one {θ β : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hβ : 0 ≤ β) :
    absorptionRatio θ β < 1 := by
  rcases hθ0.eq_or_lt with rfl | hθpos
  · norm_num [absorptionRatio_zero_left]
  · rcases hβ.eq_or_lt with rfl | hβpos
    · norm_num [absorptionRatio_zero_right]
    · rw [absorptionRatio_of_ne_zero hθpos.ne' hβpos.ne']
      exact Real.rpow_lt_one hθpos.le hθ1 (by positivity)

/-- For `0 ≤ θ < 1` and `0 ≤ β`, `absorptionRatio θ β ∈ (0, 1)`. -/
theorem absorptionRatio_mem_Ioo {θ β : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hβ : 0 ≤ β) :
    0 < absorptionRatio θ β ∧ absorptionRatio θ β < 1 :=
  ⟨absorptionRatio_pos hθ0 β, absorptionRatio_lt_one hθ0 hθ1 hβ⟩

/-- For `0 ≤ θ` and any `β : ℝ`, `0 ≤ θ * (absorptionRatio θ β) ^ (-β)`. -/
theorem mul_absorptionRatio_rpow_neg_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (β : ℝ) :
    0 ≤ θ * (absorptionRatio θ β) ^ (-β) :=
  mul_nonneg hθ0 (Real.rpow_nonneg (absorptionRatio_pos hθ0 β).le _)

/-- For `0 ≤ θ < 1` and any `β : ℝ`, `θ * (absorptionRatio θ β) ^ (-β) < 1`. -/
theorem mul_absorptionRatio_rpow_neg_lt_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (β : ℝ) :
    θ * (absorptionRatio θ β) ^ (-β) < 1 := by
  rcases hθ0.eq_or_lt with rfl | hθpos
  · simp
  · rcases eq_or_ne β 0 with rfl | hβne
    · simpa using hθ1
    · rw [absorptionRatio_of_ne_zero hθpos.ne' hβne, ← Real.rpow_mul hθpos.le,
        show 1 / (2 * β) * -β = -(1 / 2 : ℝ) by field_simp]
      have hmul : θ * θ ^ (-(1 / 2 : ℝ)) = θ ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one θ]; rw [← Real.rpow_add hθpos]; norm_num
      rw [hmul]; exact Real.rpow_lt_one hθpos.le hθ1 (by norm_num)

/-- For `0 ≤ θ < 1` and any `β : ℝ`, `θ * (absorptionRatio θ β) ^ (-β) ∈ [0, 1)`. -/
theorem mul_absorptionRatio_rpow_neg_mem_Ico {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (β : ℝ) :
    0 ≤ θ * (absorptionRatio θ β) ^ (-β) ∧ θ * (absorptionRatio θ β) ^ (-β) < 1 :=
  ⟨mul_absorptionRatio_rpow_neg_nonneg hθ0 β, mul_absorptionRatio_rpow_neg_lt_one hθ0 hθ1 β⟩

/-- Explicit closed-form constant `C(θ, β)` in concentric-radii absorption:
`max ((1 - absorptionRatio θ β) ^ (-β) / (1 - θ * (absorptionRatio θ β) ^ (-β))) (1 - θ)⁻¹`. -/
noncomputable def absorptionConst (θ β : ℝ) : ℝ :=
  max ((1 - absorptionRatio θ β) ^ (-β) / (1 - θ * (absorptionRatio θ β) ^ (-β))) (1 - θ)⁻¹

/-- Explicit formula for `SpecificLimits.absorptionConst`. -/
theorem absorptionConst_def (θ β : ℝ) : absorptionConst θ β =
    max ((1 - absorptionRatio θ β) ^ (-β) / (1 - θ * (absorptionRatio θ β) ^ (-β))) (1 - θ)⁻¹ := by
  rfl

/-- At `θ = 0`, `SpecificLimits.absorptionConst 0 β` equals `max (2 ^ β) 1`. -/
@[simp, grind =] theorem absorptionConst_zero_left (β : ℝ) :
    absorptionConst 0 β = max ((2 : ℝ) ^ β) 1 := by
  rw [absorptionConst_def, absorptionRatio_zero_left, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
    Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, zero_mul, sub_zero, div_one,
    inv_one]

/-- At `β = 0`, `SpecificLimits.absorptionConst θ 0` equals `(1 - θ)⁻¹`. -/
@[simp, grind =] theorem absorptionConst_zero_right (θ : ℝ) : absorptionConst θ 0 = (1 - θ)⁻¹ := by
  simp [absorptionConst_def, one_div]

/-- Whenever `θ < 1`, `0 < absorptionConst θ β`. -/
theorem absorptionConst_pos {θ : ℝ} (hθ1 : θ < 1) (β : ℝ) : 0 < absorptionConst θ β :=
  lt_max_of_lt_right (inv_pos.2 (sub_pos.2 hθ1))

private theorem le_sum_div_add_div_of_le_mul_add_sum {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} {r₀ r₁ θ τ B : ℝ} {A β : ι → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hq1 : ∀ i, θ * τ ^ (-β i) < 1)
    (hr : r₀ < r₁) (hA : ∀ i, 0 ≤ A i) (hB : 0 ≤ B) (hbdd : BddAbove (f '' Set.Icc r₀ r₁))
    (hf : ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
      f s ≤ θ * f t + (∑ i, A i * (t - s) ^ (-β i)) + B) :
    f r₀ ≤ (∑ i, (1 - τ) ^ (-β i) / (1 - θ * τ ^ (-β i)) * (A i * (r₁ - r₀) ^ (-β i))) +
      B / (1 - θ) := by
  obtain ⟨M, hM⟩ := hbdd
  set d := r₁ - r₀; have hd : 0 < d := sub_pos.2 hr; have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  set s : ℕ → ℝ := fun k ↦ r₁ - τ ^ k * d
  have hs_mem : ∀ k, s k ∈ Set.Icc r₀ r₁ := fun k ↦
    ⟨by nlinarith [pow_le_one₀ hτ0.le hτ1.le (n := k)], by nlinarith [pow_nonneg hτ0.le k]⟩
  have hgap : ∀ k, s (k + 1) - s k = τ ^ k * ((1 - τ) * d) := fun k ↦ by
    simp only [s, pow_succ]; ring
  set K : ι → ℝ := fun i ↦ (1 - τ) ^ (-β i) * d ^ (-β i)
  set q : ι → ℝ := fun i ↦ θ * τ ^ (-β i)
  have hgapβ : ∀ i k, (s (k + 1) - s k) ^ (-β i) = (τ ^ (-β i)) ^ k * K i := fun i k ↦ by
    rw [hgap k, Real.mul_rpow (pow_nonneg hτ0.le k) (by positivity),
      Real.rpow_pow_comm hτ0.le, Real.mul_rpow h1τ.le hd.le]
  have hiter : ∀ m : ℕ, f r₀ ≤ θ ^ m * f (s m) +
      ∑ k ∈ Finset.range m, ((∑ i, A i * K i * q i ^ k) + B * θ ^ k) := fun m ↦ by
    induction m with
    | zero => simp [s, d]
    | succ m ih =>
      have hstep := hf (s m) (s (m + 1)) (hs_mem m).1
        (by rw [← sub_pos, hgap m]; positivity) (hs_mem (m + 1)).2
      have hθm : 0 ≤ θ ^ m := pow_nonneg hθ0 m
      have hmulSum :
          θ ^ m * ∑ i, A i * (s (m + 1) - s m) ^ (-β i) = ∑ i, A i * K i * q i ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgapβ i m]; simp only [q, mul_pow]; ring
      calc f r₀
          ≤ θ ^ m * (θ * f (s (m + 1)) + (∑ i, A i * (s (m + 1) - s m) ^ (-β i)) + B) +
              ∑ k ∈ Finset.range m, ((∑ i, A i * K i * q i ^ k) + B * θ ^ k) :=
            ih.trans (add_le_add_left (mul_le_mul_of_nonneg_left hstep hθm) _)
        _ = θ ^ (m + 1) * f (s (m + 1)) +
              ∑ k ∈ Finset.range (m + 1), ((∑ i, A i * K i * q i ^ k) + B * θ ^ k) := by
            rw [Finset.sum_range_succ, mul_add, mul_add, hmulSum, pow_succ]; ring
  set L := (∑ i, (1 - τ) ^ (-β i) / (1 - q i) * (A i * d ^ (-β i))) + B / (1 - θ)
  have hbound : ∀ m : ℕ, f r₀ ≤ θ ^ m * max M 0 + L := fun m ↦ by
    have hfM : f (s m) ≤ max M 0 :=
      (hM (Set.mem_image_of_mem f (hs_mem m))).trans (le_max_left _ _)
    refine (hiter m).trans (add_le_add (mul_le_mul_of_nonneg_left hfM (pow_nonneg hθ0 m)) ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · rw [← Finset.mul_sum]
      have hgq := geom_sum_Ico_le_of_lt_one (m := 0) (n := m)
        (mul_nonneg hθ0 (Real.rpow_nonneg hτ0.le _)) (hq1 i)
      rw [pow_zero, one_div, ← Finset.range_eq_Ico] at hgq
      have hAi := hA i
      exact (mul_le_mul_of_nonneg_left hgq (by positivity)).trans_eq
        (by simp only [K, div_eq_mul_inv]; ring)
    · have hgθ := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hθ0 hθ1
      rw [pow_zero, one_div, ← Finset.range_eq_Ico] at hgθ
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hgθ hB
  have hlim : Tendsto (fun m : ℕ ↦ θ ^ m * max M 0 + L) atTop (𝓝 L) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (max M 0)).add_const L
  exact ge_of_tendsto' hlim hbound

/-- **Concentric-radii absorption with explicit closed-form constant.** For `0 ≤ θ < 1`, `0 ≤ β`,
`r₀ < r₁`, `0 ≤ A`, `0 ≤ B`, and `f : ℝ → ℝ` bounded above on `[r₀, r₁]` satisfying
`f s ≤ θ * f t + A * (t - s) ^ (-β) + B` whenever `r₀ ≤ s < t ≤ r₁`, one has
`f r₀ ≤ absorptionConst θ β * (A * (r₁ - r₀) ^ (-β) + B)`. -/
theorem le_absorptionConst_mul_rpow_add_of_le_mul_add {f : ℝ → ℝ} {r₀ r₁ θ β A B : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hβ : 0 ≤ β) (hr : r₀ < r₁) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbdd : BddAbove (f '' Set.Icc r₀ r₁))
    (hf : ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ → f s ≤ θ * f t + A * (t - s) ^ (-β) + B) :
    f r₀ ≤ absorptionConst θ β * (A * (r₁ - r₀) ^ (-β) + B) := by
  have hstep : f r₀ ≤
      (∑ _i : Unit, (1 - absorptionRatio θ β) ^ (-β) /
        (1 - θ * (absorptionRatio θ β) ^ (-β)) * (A * (r₁ - r₀) ^ (-β))) + B / (1 - θ) :=
    le_sum_div_add_div_of_le_mul_add_sum (ι := Unit) hθ0 hθ1
      (absorptionRatio_pos hθ0 β) (absorptionRatio_lt_one hθ0 hθ1 hβ)
      (fun _ ↦ mul_absorptionRatio_rpow_neg_lt_one hθ0 hθ1 β) hr (fun _ ↦ hA) hB hbdd
      (fun s t hs hst ht ↦ by simpa using hf s t hs hst ht)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hstep
  have hd : 0 < r₁ - r₀ := sub_pos.2 hr
  refine hstep.trans ?_
  rw [div_eq_inv_mul B (1 - θ), absorptionConst_def, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

/-- **Simultaneous multi-exponent concentric-radii absorption.** For `0 ≤ θ < 1`, a finite index
type `ι` (possibly empty), and exponents `β : ι → ℝ` (of arbitrary sign), there exists `0 < C`
depending only on `θ`, `ι`, and `β` such that whenever `r₀ < r₁`, `∀ i, 0 ≤ A i`, `0 ≤ B`, `f` is
bounded above on `[r₀, r₁]`, and `f s ≤ θ * f t + (∑ i, A i * (t - s) ^ (-β i)) + B` for all
`r₀ ≤ s < t ≤ r₁`, one has `f r₀ ≤ C * ((∑ i, A i * (r₁ - r₀) ^ (-β i)) + B)`. -/
theorem exists_le_mul_sum_mul_rpow_add_of_le_mul_add {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (β : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ} {r₀ r₁ : ℝ} {A : ι → ℝ} {B : ℝ},
      r₀ < r₁ → (∀ i, 0 ≤ A i) → 0 ≤ B → BddAbove (f '' Set.Icc r₀ r₁) →
      (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
        f s ≤ θ * f t + (∑ i, A i * (t - s) ^ (-β i)) + B) →
      f r₀ ≤ C * ((∑ i, A i * (r₁ - r₀) ^ (-β i)) + B) := by
  let βStar : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun o : Option ι ↦ o.elim 0 β)
  obtain ⟨τ, hτ0, hτ1, hθτ⟩ := Real.exists_pos_lt_one_lt_rpow hθ1 βStar
  have hqStar : θ * τ ^ (-βStar) < 1 := by
    rw [Real.rpow_neg hτ0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hτ0 βStar)]
    exact hθτ
  have hqi : ∀ i, θ * τ ^ (-β i) < 1 := fun i ↦ by
    have hβle := Finset.le_sup' (fun o : Option ι ↦ o.elim 0 β) (Finset.mem_univ (some i))
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le (neg_le_neg hβle)) hθ0).trans_lt hqStar
  let g : Option ι → ℝ :=
    fun o ↦ o.elim (1 - θ)⁻¹ (fun i ↦ (1 - τ) ^ (-β i) / (1 - θ * τ ^ (-β i)))
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hC_inv : (1 - θ)⁻¹ ≤ C := Finset.le_sup' g (Finset.mem_univ none)
  refine ⟨C, (inv_pos.2 (sub_pos.2 hθ1)).trans_le hC_inv, ?_⟩
  intro f r₀ r₁ A B hr hA hB hbdd hf
  have hd : 0 < r₁ - r₀ := sub_pos.2 hr
  refine (le_sum_div_add_div_of_le_mul_add_sum hθ0 hθ1 hτ0 hτ1 hqi hr hA hB hbdd hf).trans ?_
  rw [div_eq_inv_mul B (1 - θ), mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (mul_le_mul_of_nonneg_right hC_inv hB)
  have hAi := hA i
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' g (Finset.mem_univ (some i))) (by positivity)

end MultiAbsorption

/-! ### Discrete sublinear Bihari–LaSalle and Ou-Iang inequalities -/

section DiscreteBihariLaSalle

private lemma rpow_one_sub_step_le {p x v c : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hc : 0 ≤ c) (hstep : v ≤ x + c * x ^ p) :
    v ^ (1 - p) ≤ x ^ (1 - p) + (1 - p) * c := by
  set q := 1 - p
  have hq0 : 0 < q := sub_pos.2 hp1
  have hq1 : q ≤ 1 := sub_le_self 1 hp0
  have hone_add : ∀ {h : ℝ}, 0 ≤ h → (1 + h) ^ q ≤ 1 + q * h := fun {h} hh ↦ by
    have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow
      (p := 1 / q) (u := (1 + h) ^ q) (v := 1)
      ((one_le_div hq0).2 hq1) (Real.rpow_nonneg (by linarith) q) zero_le_one
    rw [Real.one_rpow, Real.one_rpow, mul_one, ← Real.rpow_mul (by linarith),
      mul_one_div_cancel hq0.ne', Real.rpow_one] at htan
    have hdiv : ((1 + h) ^ q - 1) / q ≤ h := by rw [div_eq_inv_mul, ← one_div]; linarith
    linarith [(div_le_iff₀ hq0).1 hdiv]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hp0.eq_or_lt with rfl | hp_pos
    · simp only [q, sub_zero, Real.rpow_zero, mul_one, zero_add, Real.rpow_one] at hstep ⊢
      linarith
    · rw [Real.zero_rpow hp_pos.ne', mul_zero, add_zero] at hstep
      rw [le_antisymm hstep hv, Real.zero_rpow hq0.ne', zero_add]
      exact mul_nonneg hq0.le hc
  · set h := c * x ^ (p - 1)
    have hh : 0 ≤ h := mul_nonneg hc (Real.rpow_nonneg hx_pos.le _)
    have hxfac : x + c * x ^ p = x * (1 + h) := by
      simp only [h]; rw [Real.rpow_sub_one hx_pos.ne']; field_simp
    have hxpow : x ^ q * x ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hx_pos, show q + (p - 1) = 0 by simp [q], Real.rpow_zero]
    calc v ^ q
        ≤ (x + c * x ^ p) ^ q := Real.rpow_le_rpow hv hstep hq0.le
      _ = x ^ q * (1 + h) ^ q := by rw [hxfac, Real.mul_rpow hx_pos.le (by linarith)]
      _ ≤ x ^ q * (1 + q * h) :=
          mul_le_mul_of_nonneg_left (hone_add hh) (Real.rpow_nonneg hx_pos.le q)
      _ = x ^ q + q * c * (x ^ q * x ^ (p - 1)) := by simp only [h]; ring
      _ = x ^ q + q * c := by rw [hxpow, mul_one]

/-- **Discrete sublinear Bihari–LaSalle inequality (linearized `(1 - p)`-power form).** Let
`0 ≤ p < 1` and let `u, c : ℕ → ℝ` be nonnegative sequences satisfying
`u (n + 1) ≤ u n + c n * u n ^ p` for every `n : ℕ`. Then
`u n ^ (1 - p) ≤ u 0 ^ (1 - p) + (1 - p) * ∑ k ∈ Finset.range n, c k` for all `n : ℕ`. -/
theorem rpow_one_sub_le_of_le_add_mul_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {u c : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, u (n + 1) ≤ u n + c n * u n ^ p) (n : ℕ) :
    u n ^ (1 - p) ≤ u 0 ^ (1 - p) + (1 - p) * ∑ k ∈ Finset.range n, c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hone := rpow_one_sub_step_le hp0 hp1 (hu n) (hu (n + 1)) (hc n) (hstep n)
    rw [Finset.sum_range_succ, mul_add]; linarith

/-- **Discrete sublinear Bihari–LaSalle inequality.** Let `0 ≤ p < 1` and let `u, c : ℕ → ℝ` be
nonnegative sequences satisfying `u (n + 1) ≤ u n + c n * u n ^ p` for every `n : ℕ`. Then
`u n ≤ (u 0 ^ (1 - p) + (1 - p) * ∑ k ∈ Finset.range n, c k) ^ (1 / (1 - p))` for all `n : ℕ`. -/
theorem le_rpow_one_div_sub_of_le_add_mul_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {u c : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, u (n + 1) ≤ u n + c n * u n ^ p) (n : ℕ) :
    u n ≤ (u 0 ^ (1 - p) + (1 - p) * ∑ k ∈ Finset.range n, c k) ^ (1 / (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  calc u n
      = (u n ^ (1 - p)) ^ (1 / (1 - p)) := by
          rw [← Real.rpow_mul (hu n), mul_one_div_cancel hq.ne', Real.rpow_one]
    _ ≤ (u 0 ^ (1 - p) + (1 - p) * ∑ k ∈ Finset.range n, c k) ^ (1 / (1 - p)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hu n) _)
            (rpow_one_sub_le_of_le_add_mul_rpow hp0 hp1 hu hc hstep n) (by positivity)

/-- **Discrete Bihari–LaSalle inequality with linear drift and additive forcing.** Let `0 ≤ p < 1`
and let `u, a, b, c : ℕ → ℝ` be nonnegative sequences satisfying
`u (n + 1) ≤ (1 + a n) * u n + b n + c n * u n ^ p` for every `n : ℕ`. Writing
`P k = ∏ j ∈ Finset.range k, (1 + a j)`, one has for all `n : ℕ`:
`u n ≤ P n * ((u 0 + ∑ k ∈ Finset.range n, b k / P (k + 1)) ^ (1 - p) +
  (1 - p) * ∑ k ∈ Finset.range n, c k * P k ^ p / P (k + 1)) ^ (1 / (1 - p))`. -/
theorem le_prod_mul_rpow_of_le_one_add_mul_add_mul_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {u a b c : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, u (n + 1) ≤ (1 + a n) * u n + b n + c n * u n ^ p) (n : ℕ) :
    u n ≤ (∏ j ∈ Finset.range n, (1 + a j)) *
      ((u 0 + ∑ k ∈ Finset.range n, b k / ∏ j ∈ Finset.range (k + 1), (1 + a j)) ^ (1 - p) +
        (1 - p) * ∑ k ∈ Finset.range n,
          c k * (∏ j ∈ Finset.range k, (1 + a j)) ^ p /
            ∏ j ∈ Finset.range (k + 1), (1 + a j)) ^ (1 / (1 - p)) := by
  set P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 + a j)
  have hP_pos : ∀ k, 0 < P k := fun k ↦ Finset.prod_pos fun j _ ↦ by linarith [ha j]
  set v : ℕ → ℝ := fun k ↦ u k / P k
  have hv : ∀ k, 0 ≤ v k := fun k ↦ div_nonneg (hu k) (hP_pos k).le
  have hv_step : ∀ k, v (k + 1) ≤
      v k + b k / P (k + 1) + c k * P k ^ p / P (k + 1) * v k ^ p := fun k ↦ by
    have hPk : 0 < P k := hP_pos k
    have hak : 0 < 1 + a k := by linarith [ha k]
    have hup : u k ^ p = P k ^ p * v k ^ p := by
      rw [← mul_div_cancel₀ (u k) hPk.ne', Real.mul_rpow hPk.le (hv k)]
    refine (div_le_div_of_nonneg_right (hstep k) (hP_pos (k + 1)).le).trans_eq ?_
    rw [hup, add_div, add_div]
    congr 2
    · dsimp only [P]
      rw [Finset.prod_range_succ, mul_comm (1 + a k) (u k), mul_div_mul_right _ _ hak.ne']
    · ring
  set S : ℝ := ∑ j ∈ Finset.range n, b j / P (j + 1)
  set Bpart : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, b j / P (j + 1)
  have hbP : ∀ j, 0 ≤ b j / P (j + 1) := fun j ↦ div_nonneg (hb j) (hP_pos (j + 1)).le
  set y : ℕ → ℝ := fun k ↦ if k ≤ n then v k + (S - Bpart k) else v n
  set c' : ℕ → ℝ := fun k ↦ if k < n then c k * P k ^ p / P (k + 1) else 0
  have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦ by
    dsimp only [y]; split_ifs with hk
    · have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ ↦ hbP j
      linarith [hv k]
    · exact hv n
  have hc'_nonneg : ∀ k, 0 ≤ c' k := fun k ↦ by
    dsimp only [c']; split_ifs with hk
    · exact div_nonneg (mul_nonneg (hc k) (Real.rpow_nonneg (hP_pos k).le _)) (hP_pos (k + 1)).le
    · exact le_rfl
  have hy_step : ∀ k, y (k + 1) ≤ y k + c' k * y k ^ p := fun k ↦ by
    by_cases hk : k < n
    · have hk_le : k ≤ n := hk.le
      have hk1_le : k + 1 ≤ n := hk
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) fun j _ _ ↦ hbP j
      have hvy : v k ≤ y k := by simp only [y, hk_le, ↓reduceIte]; linarith
      calc y (k + 1)
          = v (k + 1) + (S - Bpart k - b k / P (k + 1)) := by
              simp only [y, hk1_le, ↓reduceIte, Bpart, Finset.sum_range_succ]; ring
        _ ≤ (v k + b k / P (k + 1) + c' k * v k ^ p) + (S - Bpart k - b k / P (k + 1)) := by
              have hvs := hv_step k; simp only [c', hk, ↓reduceIte] at hvs ⊢; linarith
        _ = y k + c' k * v k ^ p := by simp only [y, hk_le, ↓reduceIte]; ring
        _ ≤ y k + c' k * y k ^ p := add_le_add_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv k) hvy hp0) (hc'_nonneg k)) _
    · have hnk : n ≤ k := le_of_not_gt hk
      have hk1 : ¬ k + 1 ≤ n := by omega
      have hyk : y k = v n := by
        rcases hnk.eq_or_lt with rfl | hlt <;> simp [y, S, Bpart, not_le.2, *]
      simp [y, hk1, hyk, c', hk]
  have hyN : y n = u n / P n := by simp [y, v, S, Bpart]
  have hy0 : y 0 = u 0 + S := by simp [y, v, P, Bpart]
  have hsum_c' : ∑ k ∈ Finset.range n, c' k = ∑ k ∈ Finset.range n, c k * P k ^ p / P (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.1 hk]
  have hbound := le_rpow_one_div_sub_of_le_add_mul_rpow hp0 hp1 hy_nonneg hc'_nonneg hy_step n
  rwa [hyN, hy0, hsum_c', div_le_iff₀ (hP_pos n), mul_comm _ (P n)] at hbound

/-- **Discrete Ou-Iang quadratic inequality.** Let `u, b, c : ℕ → ℝ` be nonnegative sequences
satisfying `u (n + 1) ^ 2 ≤ u n ^ 2 + b n + 2 * c n * u n` for every `n : ℕ`. Then
`u n ≤ Real.sqrt (u 0 ^ 2 + ∑ k ∈ Finset.range n, b k) + ∑ k ∈ Finset.range n, c k` for all
`n : ℕ`. -/
theorem le_sqrt_add_sum_of_sq_le_sq_add_add_two_mul {u b c : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, u (n + 1) ^ 2 ≤ u n ^ 2 + b n + 2 * c n * u n) (n : ℕ) :
    u n ≤ Real.sqrt (u 0 ^ 2 + ∑ k ∈ Finset.range n, b k) + ∑ k ∈ Finset.range n, c k := by
  set B : ℕ → ℝ := fun k ↦ u 0 ^ 2 + ∑ j ∈ Finset.range k, b j
  set C : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, c j
  have hB0 : ∀ k, 0 ≤ B k := fun k ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ hb j)
  have hC0 : ∀ k, 0 ≤ C k := fun k ↦ Finset.sum_nonneg fun j _ ↦ hc j
  induction n with
  | zero => simp [Real.sqrt_sq (hu 0)]
  | succ n ih =>
    have hBsucc : B (n + 1) = B n + b n := by simp only [B, Finset.sum_range_succ, add_assoc]
    have hCsucc : C (n + 1) = C n + c n := Finset.sum_range_succ _ n
    have hsqrt_le : Real.sqrt (B n) ≤ Real.sqrt (B (n + 1)) :=
      hBsucc ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (hb n))
    have hsq_le : u (n + 1) ^ 2 ≤ (Real.sqrt (B (n + 1)) + C (n + 1)) ^ 2 := by
      have hsqBn : Real.sqrt (B n) ^ 2 = B n := Real.sq_sqrt (hB0 n)
      have hsqBn1 : Real.sqrt (B (n + 1)) ^ 2 = B n + b n := hBsucc ▸ Real.sq_sqrt (hB0 (n + 1))
      have hprod := mul_le_mul_of_nonneg_left hsqrt_le (add_nonneg (hC0 n) (hc n))
      have hun_sq := pow_le_pow_left₀ (hu n) ih 2
      have hcu := mul_le_mul_of_nonneg_left ih (by linarith [hc n] : 0 ≤ 2 * c n)
      calc u (n + 1) ^ 2
          ≤ (Real.sqrt (B n) + C n) ^ 2 + b n + 2 * c n * (Real.sqrt (B n) + C n) := by
              linarith [hstep n]
        _ = B n + b n + C n ^ 2 + 2 * c n * C n + 2 * (C n + c n) * Real.sqrt (B n) := by
              linear_combination hsqBn
        _ ≤ (Real.sqrt (B (n + 1)) + C (n + 1)) ^ 2 := by
              rw [hCsucc, ← hsqBn1]; nlinarith [sq_nonneg (c n)]
    exact (abs_le_of_sq_le_sq' hsq_le (add_nonneg (Real.sqrt_nonneg _) (hC0 (n + 1)))).2

end DiscreteBihariLaSalle

/-! ### Active non-vacuity witnesses on `Fin 2` and `ℕ → ℝ` -/

section Witnesses

/-- Active two-scale witness on `Fin 2` (`[Nontrivial (Fin 2)]`) for
`SpecificLimits.apply_add_multiStampacchiaShift_eq_zero`: `φ t = max (1 - t) 0` has `φ 0 = 1 > 0`,
distinct exponents `α = (1, 2)` and `β = (2, 3)`, and vanishes at
`multiStampacchiaShift M α β (φ 0) > 0`. -/
theorem exists_fin_two_multiStampacchia_eq_zero :
    ∃ (φ : ℝ → ℝ) (M α β : Fin 2 → ℝ),
      0 < φ 0 ∧ α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      (∀ i, 0 < M i) ∧ (∀ i, 0 < α i) ∧ (∀ i, 1 < β i) ∧
      (∀ h, 0 ≤ h → 0 ≤ φ h) ∧ AntitoneOn φ (Set.Ici 0) ∧
      (∀ k h, 0 ≤ k → k < h → φ h ≤ ∑ i, (M i / (h - k)) ^ α i * φ k ^ β i) ∧
      0 < multiStampacchiaShift M α β (φ 0) ∧ φ (multiStampacchiaShift M α β (φ 0)) = 0 := by
  let φ : ℝ → ℝ := fun t ↦ max (1 - t) 0
  let M : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1
  let α : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1
  let β : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 2
  have hφ0 : φ 0 = 1 := by norm_num [φ]
  have hM : ∀ i, 0 < M i := fun i ↦ by positivity
  have hα : ∀ i, 0 < α i := fun i ↦ by positivity
  have hβ : ∀ i, 1 < β i := fun i ↦ by dsimp only [β]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hφ_nonneg : ∀ h, 0 ≤ h → 0 ≤ φ h := fun _ _ ↦ le_max_right _ _
  have hanti : AntitoneOn φ (Set.Ici 0) := fun a _ b _ hab ↦ max_le_max_right 0 (by linarith)
  have hrec : ∀ k h, 0 ≤ k → k < h → φ h ≤ ∑ i, (M i / (h - k)) ^ α i * φ k ^ β i := by
    intro k h hk hkh
    have hgap : 0 < h - k := sub_pos.2 hkh
    rw [Fin.sum_univ_two]
    have hterm1 : 0 ≤ (M 1 / (h - k)) ^ α 1 * φ k ^ β 1 :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (hM 1).le hgap.le) _)
        (Real.rpow_nonneg (hφ_nonneg k hk) _)
    rcases le_or_gt 1 h with hh1 | hh1
    · rw [show φ h = 0 from max_eq_right (by linarith)]
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg (hM 0).le hgap.le) _)
        (Real.rpow_nonneg (hφ_nonneg k hk) _)) hterm1
    · have hφh : φ h = 1 - h := max_eq_left (by linarith)
      have hterm0 : 1 - h ≤ (M 0 / (h - k)) ^ α 0 * φ k ^ β 0 := by
        rw [show M 0 = 1 by norm_num [M], show α 0 = 1 by norm_num [α],
          show β 0 = 2 by norm_num [β], show φ k = 1 - k from max_eq_left (by linarith),
          Real.rpow_one, Real.rpow_two, one_div, inv_mul_eq_div, le_div_iff₀ hgap]; nlinarith
      linarith
  have hext := apply_add_multiStampacchiaShift_eq_zero hM hα hβ hφ_nonneg hanti hrec
  rw [zero_add] at hext
  exact ⟨φ, M, α, β, by linarith, by norm_num [α], by norm_num [β], hM, hα, hβ, hφ_nonneg, hanti,
    hrec, multiStampacchiaShift_pos_of_pos hM (by linarith), hext⟩

/-- Active coupled two-component De Giorgi witness on `Fin 2` (`[Nontrivial (Fin 2)]`): two
distinct strictly positive super-exponentially decaying sequences satisfy the coupled recurrence
with `b = 2`, `α = 1`, and asymmetric weights `C 0 = 1 / 3`, `C 1 = 2 / 3` right at the sharp
classical threshold `∑ j, Y j 0 = 1 / 2`. -/
theorem exists_fin_two_coupled_deGiorgi_tendsto_zero :
    ∃ (Y : Fin 2 → ℕ → ℝ) (C : Fin 2 → ℝ),
      C 0 ≠ C 1 ∧ (∀ i n, 0 < Y i n) ∧ 0 < ∑ i, C i ∧
      ∑ j, Y j 0 ≤ (∑ i, C i) ^ (-(1 : ℝ)⁻¹) * (2 : ℝ) ^ (-((1 : ℝ) ^ 2)⁻¹) ∧
      (∀ i n, Y i (n + 1) ≤ C i * (2 : ℝ) ^ n * (∑ j, Y j n) ^ (1 + (1 : ℝ))) ∧
      ∀ i, Tendsto (Y i) atTop (𝓝 0) := by
  let C : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 / 3 else 2 / 3
  let Y : Fin 2 → ℕ → ℝ := fun i n ↦ C i * (1 / 2 : ℝ) ^ (2 ^ n)
  have hCsum : ∑ i, C i = 1 := by rw [Fin.sum_univ_two]; norm_num [C]
  have hCpos : ∀ i, 0 < C i := fun i ↦ by fin_cases i <;> norm_num [C]
  have hYpos : ∀ i n, 0 < Y i n := fun i n ↦ mul_pos (hCpos i) (by positivity)
  have hYsum : ∀ n, ∑ j, Y j n = (1 / 2 : ℝ) ^ (2 ^ n) := fun n ↦ by
    simp only [Y, ← Finset.sum_mul, hCsum, one_mul]
  have hthresh : ∑ j, Y j 0 ≤ (∑ i, C i) ^ (-(1 : ℝ)⁻¹) * (2 : ℝ) ^ (-((1 : ℝ) ^ 2)⁻¹) := by
    rw [hYsum 0, hCsum]; norm_num
  have hrec : ∀ i n, Y i (n + 1) ≤ C i * (2 : ℝ) ^ n * (∑ j, Y j n) ^ (1 + (1 : ℝ)) := by
    intro i n
    rw [hYsum n, show ((1 / 2 : ℝ) ^ (2 ^ n)) ^ (1 + (1 : ℝ)) = (1 / 2 : ℝ) ^ (2 ^ (n + 1)) by
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul, ← pow_succ]]
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    have hCi : 0 ≤ C i := (hCpos i).le
    exact (by ring : Y i (n + 1) = C i * 1 * (1 / 2 : ℝ) ^ (2 ^ (n + 1))).trans_le (by gcongr)
  exact ⟨Y, C, by norm_num [C], hYpos, by linarith, hthresh, hrec, fun i ↦
    tendsto_atTop_zero_of_le_mul_pow_mul_sum_rpow (fun j m ↦ (hYpos j m).le) (by linarith)
      one_lt_two zero_lt_one hthresh hrec i⟩

/-- Active strictly positive sequences witnessing all three discrete sublinear Bihari–LaSalle and
Ou-Iang hypotheses with nonzero initial data `0 < u 0`. -/
theorem exists_pos_bihari_lasalle_and_ou_iang :
    ∃ u a b c : ℕ → ℝ,
      (∀ n, 0 < u n) ∧ (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧ (∀ n, 0 < c n) ∧
      (∀ n, u (n + 1) ≤ u n + c n * u n ^ (1 / 2 : ℝ)) ∧
      (∀ n, u (n + 1) ≤ (1 + a n) * u n + b n + c n * u n ^ (1 / 2 : ℝ)) ∧
      (∀ n, u n ≤ (u 0 ^ (1 - (1 / 2 : ℝ)) +
        (1 - (1 / 2 : ℝ)) * ∑ k ∈ Finset.range n, c k) ^ (1 / (1 - (1 / 2 : ℝ)))) ∧
      ∃ v : ℕ → ℝ, (∀ n, 0 < v n) ∧ (∀ n, v (n + 1) ^ 2 ≤ v n ^ 2 + b n + 2 * c n * v n) ∧
        ∀ n, v n ≤ Real.sqrt (v 0 ^ 2 + ∑ k ∈ Finset.range n, b k) + ∑ k ∈ Finset.range n, c k := by
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2; let v : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let a : ℕ → ℝ := fun _ ↦ 1; let b : ℕ → ℝ := fun _ ↦ 1; let c : ℕ → ℝ := fun _ ↦ 3
  have hu : ∀ n, 0 < u n := fun n ↦ by dsimp only [u]; positivity
  have hv : ∀ n, 0 < v n := fun n ↦ by dsimp only [v]; positivity
  have ha : ∀ n, 0 < a n := fun _ ↦ zero_lt_one
  have hb : ∀ n, 0 < b n := fun _ ↦ zero_lt_one
  have hc : ∀ n, 0 < c n := fun _ ↦ by norm_num [c]
  have hu_step : ∀ n, u (n + 1) ≤ u n + c n * u n ^ (1 / 2 : ℝ) := fun n ↦ by
    dsimp only [u, c]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]; push_cast; nlinarith
  have hu_drift : ∀ n, u (n + 1) ≤ (1 + a n) * u n + b n + c n * u n ^ (1 / 2 : ℝ) := fun n ↦ by
    dsimp only [a, b]; linarith [hu_step n, (hu n).le]
  have hv_step : ∀ n, v (n + 1) ^ 2 ≤ v n ^ 2 + b n + 2 * c n * v n := fun n ↦ by
    dsimp only [v, b, c]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨u, a, b, c, hu, ha, hb, hc, hu_step, hu_drift,
    le_rpow_one_div_sub_of_le_add_mul_rpow (by norm_num) (by norm_num)
      (fun n ↦ (hu n).le) (fun n ↦ (hc n).le) hu_step,
    v, hv, hv_step,
    le_sqrt_add_sum_of_sq_le_sq_add_add_two_mul (fun n ↦ (hv n).le) (fun n ↦ (hb n).le)
      (fun n ↦ (hc n).le) hv_step⟩

end Witnesses

end SpecificLimits
