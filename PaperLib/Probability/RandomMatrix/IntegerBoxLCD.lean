module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom

import PaperLib.Probability.RandomMatrix.RandomRoundingNet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log

/-!
# Integer Box LCD Rarity, Lattice Ball Coverings, and Subcube Partitions

Reusable integer-box and anti-concentration infrastructure for random matrices

1. **Symmetric integer annuli (`symmIntAnnulus`) and LCD rarity (`\label{lem:lcd-rare}`)**:
   cardinality bounds `κ N ≤ |symmIntAnnulus N κ| ≤ 2 κ N`, upper bounds on the number and
   uniform probability of integer box vectors with small `leastCommonDenom` under
   `κ * K * N < 2^d`, and the Dirichlet-approximation counterexample
   `counterexample_lcd_rare_large_kappa` showing failure of the unamended `K * N < 2^d` hypothesis.
2. **Integer box covering of rescaled lattice balls (`IsIntegerBox`, `\label{lem:covZBall}`)**:
   dyadic-shell covering `exists_integerBox_cover_ball_of_le` of
   `B_n(0, 2) ∩ (4 ε / √n) · ℤ^n ∩ I'([d])` by at most `κ^n` `(N, κ, d)`-boxes.
3. **Subcube partition of integer boxes (`\label{lem:rmt-lcd-box-counting}`(b))**:
   `exists_subbox_cover_ball_of_pos` and `exists_subbox_cover_ball`, covering `B ∩ B_2^m(0, R)` by
   sub-boxes of diameter at most `β R`.
4. **`[Nontrivial]` witnesses**: positive and negative witnesses for `symmIntAnnulus` and
   `IsIntegerBox` on `ℤ` and `Fin 2 → ℤ`.

## Main declarations

* `ProbabilityTheory.symmIntAnnulus`, `ProbabilityTheory.card_symmIntAnnulus_bounds`,
  `ProbabilityTheory.le_card_symmIntAnnulus`.
* `ProbabilityTheory.card_integerBox_leastCommonDenom_le`,
  `ProbabilityTheory.prob_integerBox_leastCommonDenom_le`,
  `ProbabilityTheory.counterexample_lcd_rare_large_kappa`.
* `ProbabilityTheory.IsIntegerBox`, `ProbabilityTheory.exists_integerBox_cover_ball_of_le`.
* `ProbabilityTheory.exists_subbox_cover_ball_of_pos`, `ProbabilityTheory.exists_subbox_cover_ball`.
* `ProbabilityTheory.symmIntAnnulus_nontrivial_witness`,
  `ProbabilityTheory.isIntegerBox_nontrivial_witness`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. LCD rarity on integer hypercubes (`lem:lcd-rare`) and large-`κ` counterexample -/

section IntegerBoxLCD

/-- The symmetric integer annulus `[-⌊κ N⌋, -N] ∪ [N, ⌊κ N⌋] ⊆ ℤ`. -/
def symmIntAnnulus (N : ℕ) (κ : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊κ * (N : ℝ)⌋) (-(N : ℤ)) ∪ Finset.Icc (N : ℤ) ⌊κ * (N : ℝ)⌋

/-- Definitional expansion of `ProbabilityTheory.symmIntAnnulus`. -/
theorem symmIntAnnulus_def (N : ℕ) (κ : ℝ) :
    symmIntAnnulus N κ =
      Finset.Icc (-⌊κ * (N : ℝ)⌋) (-(N : ℤ)) ∪
        Finset.Icc (N : ℤ) ⌊κ * (N : ℝ)⌋ := by rfl

@[simp, grind =]
theorem mem_symmIntAnnulus_iff {N : ℕ} {κ : ℝ} {z : ℤ} :
    z ∈ symmIntAnnulus N κ ↔ (N : ℤ) ≤ |z| ∧ |z| ≤ ⌊κ * (N : ℝ)⌋ := by
  simp only [symmIntAnnulus, Finset.mem_union, Finset.mem_Icc]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]; omega
  · rw [abs_of_neg hz]; omega

/-- Cardinality bounds `κ N ≤ |symmIntAnnulus N κ| ≤ 2 κ N` when `1 ≤ N` and `2 ≤ κ`. -/
theorem card_symmIntAnnulus_bounds {N : ℕ} {κ : ℝ} (hN : 1 ≤ N) (hκ : 2 ≤ κ) :
    κ * (N : ℝ) ≤ ((symmIntAnnulus N κ).card : ℝ) ∧
      ((symmIntAnnulus N κ).card : ℝ) ≤ 2 * κ * (N : ℝ) := by
  let L : ℤ := ⌊κ * (N : ℝ)⌋
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL_ge : 2 * (N : ℤ) ≤ L := Int.le_floor.mpr (by push_cast; nlinarith)
  have hdisj : Disjoint (Finset.Icc (-L) (-(N : ℤ))) (Finset.Icc (N : ℤ) L) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by simp only [Finset.mem_Icc] at hz1 hz2; omega
  have hc_int : ((symmIntAnnulus N κ).card : ℤ) = 2 * (L - (N : ℤ) + 1) := by
    rw [symmIntAnnulus_def, Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc,
      show -(N : ℤ) + 1 - -L = L + 1 - (N : ℤ) by ring, Nat.cast_add,
      Int.toNat_of_nonneg (by omega)]; ring
  have hcast : ((symmIntAnnulus N κ).card : ℝ) = 2 * ((L : ℝ) - (N : ℝ) + 1) := by
    exact_mod_cast hc_int
  rw [hcast]
  exact ⟨by nlinarith [Int.sub_one_lt_floor (κ * (N : ℝ))],
    by linarith [Int.floor_le (κ * (N : ℝ))]⟩

/-- Lower bound `N ≤ (symmIntAnnulus N κ).card` when `1 ≤ N` and `2 ≤ κ`. -/
theorem le_card_symmIntAnnulus {N : ℕ} {κ : ℝ} (hN : 1 ≤ N) (hκ : 2 ≤ κ) :
    N ≤ (symmIntAnnulus N κ).card := by
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact_mod_cast (by nlinarith : (N : ℝ) ≤ κ * (N : ℝ)).trans
    (card_symmIntAnnulus_bounds hN hκ).1

private lemma card_symmIntAnnulus_torusDist_lt_le {N : ℕ} {κ ψ δ : ℝ}
    (hN : 1 ≤ N) (hκ : 2 ≤ κ) (hδ : 0 < δ)
    (hψ_lo : (2 * κ * (N : ℝ))⁻¹ ≤ ψ) (hψ_hi : ψ ≤ 2 * δ) :
    (((symmIntAnnulus N κ).filter fun z : ℤ ↦ torusDist (ψ * (z : ℝ)) < δ).card : ℝ) ≤
      24 * δ * κ * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hκN_pos : 0 < κ * (N : ℝ) := by positivity
  have hψ_pos : 0 < ψ := (inv_pos.mpr (by positivity)).trans_le hψ_lo
  have hprod_ge : 1 ≤ 2 * ψ * κ * (N : ℝ) := by
    have := (inv_le_iff_one_le_mul₀ (by positivity)).mp hψ_lo; linarith
  set M_p : ℤ := ⌊2 * ψ * κ * (N : ℝ)⌋
  have hMp_nn : 0 ≤ M_p := Int.floor_nonneg.mpr (by linarith)
  let P_int : Finset ℤ := Finset.Icc (-M_p) M_p
  have hP_card : (P_int.card : ℝ) ≤ 6 * ψ * κ * (N : ℝ) := by
    have hc_int : (P_int.card : ℤ) = 2 * M_p + 1 := by
      rw [Int.card_Icc, show M_p + 1 - -M_p = 2 * M_p + 1 by ring, Int.toNat_of_nonneg (by omega)]
    have hc_r : (P_int.card : ℝ) = 2 * (M_p : ℝ) + 1 := by exact_mod_cast hc_int
    linarith [Int.floor_le (2 * ψ * κ * (N : ℝ))]
  let Z_p : ℤ → Finset ℤ := fun p ↦
    (symmIntAnnulus N κ).filter fun z : ℤ ↦ |ψ * (z : ℝ) - (p : ℝ)| < δ
  have hsub : ((symmIntAnnulus N κ).filter fun z : ℤ ↦ torusDist (ψ * (z : ℝ)) < δ) ⊆
      P_int.biUnion Z_p := fun z hz ↦ by
    obtain ⟨hzA, hz_td⟩ := Finset.mem_filter.mp hz
    let p : ℤ := round (ψ * (z : ℝ)); rw [torusDist_def] at hz_td
    refine Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_Icc.mpr ?_, Finset.mem_filter.mpr ⟨hzA, hz_td⟩⟩
    have hz_le : |(z : ℝ)| ≤ κ * (N : ℝ) := by
      have h1 : (|z| : ℝ) ≤ (⌊κ * (N : ℝ)⌋ : ℝ) := by
        exact_mod_cast (mem_symmIntAnnulus_iff.mp hzA).2
      simpa using h1.trans (Int.floor_le _)
    have hp_abs : |(p : ℝ)| ≤ 2 * ψ * κ * (N : ℝ) := by
      have hrd : |(p : ℝ) - ψ * (z : ℝ)| ≤ 1 / 2 := by
        rw [abs_sub_comm]; exact abs_sub_round (ψ * (z : ℝ))
      have htri : |(p : ℝ)| ≤ ψ * |(z : ℝ)| + |(p : ℝ) - ψ * (z : ℝ)| := by
        have := abs_add_le (ψ * (z : ℝ)) ((p : ℝ) - ψ * (z : ℝ))
        rwa [add_sub_cancel, abs_mul, abs_of_pos hψ_pos] at this
      nlinarith
    exact abs_le.mp (Int.le_floor.mpr (by simpa using hp_abs))
  set W : ℤ := ⌊2 * δ / ψ⌋
  have h2d_ge1 : 1 ≤ 2 * δ / ψ := (one_le_div hψ_pos).mpr hψ_hi
  have hW_nn : 0 ≤ W := Int.floor_nonneg.mpr (by linarith)
  have hW_le : (W : ℝ) ≤ 2 * δ / ψ := Int.floor_le (2 * δ / ψ)
  have hZp_card (p : ℤ) : ((Z_p p).card : ℝ) ≤ 4 * δ / ψ := by
    by_cases hne : (Z_p p).Nonempty
    · let z₀ : ℤ := (Z_p p).min' hne
      have hz₀_lt : |ψ * (z₀ : ℝ) - (p : ℝ)| < δ :=
        (Finset.mem_filter.mp ((Z_p p).min'_mem hne)).2
      have hZ_sub : Z_p p ⊆ Finset.Icc z₀ (z₀ + W) := fun z hz ↦ by
        refine Finset.mem_Icc.mpr ⟨(Z_p p).min'_le z hz, ?_⟩
        have hz_lt : |ψ * (z : ℝ) - (p : ℝ)| < δ := (Finset.mem_filter.mp hz).2
        have hdiff : ψ * ((z : ℝ) - (z₀ : ℝ)) < 2 * δ := by
          linarith [(abs_lt.mp hz_lt).2, (abs_lt.mp hz₀_lt).1]
        have hle_div : (((z - z₀ : ℤ) : ℝ)) ≤ 2 * δ / ψ := by
          push_cast; exact (le_div_iff₀ hψ_pos).mpr (by linarith)
        linarith [Int.le_floor.mpr hle_div]
      have hc_int : ((Finset.Icc z₀ (z₀ + W)).card : ℤ) = W + 1 := by
        rw [Int.card_Icc, show z₀ + W + 1 - z₀ = W + 1 by ring, Int.toNat_of_nonneg (by omega)]
      have hc_r : ((Finset.Icc z₀ (z₀ + W)).card : ℝ) = (W : ℝ) + 1 := by
        exact_mod_cast hc_int
      exact ((Nat.cast_le.mpr (Finset.card_le_card hZ_sub)).trans_eq hc_r).trans
        (by linarith [show (2 * δ / ψ) + (2 * δ / ψ) = 4 * δ / ψ by ring])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  calc (((symmIntAnnulus N κ).filter fun z : ℤ ↦ torusDist (ψ * (z : ℝ)) < δ).card : ℝ)
      ≤ ∑ p ∈ P_int, ((Z_p p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ (P_int.card : ℝ) * (4 * δ / ψ) := (Finset.sum_le_sum fun p _ ↦ hZp_card p).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (6 * ψ * κ * (N : ℝ)) * (4 * δ / ψ) :=
        mul_le_mul_of_nonneg_right hP_card (by positivity)
    _ = 24 * δ * κ * (N : ℝ) := by field_simp [hψ_pos.ne']; ring

private lemma lcd_rare_mem_phi {d N : ℕ} {α γ K K' κ r_n : ℝ}
    (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 2 ≤ κ) (hN1 : 1 ≤ N)
    (hr0 : 0 < r_n) (hKK' : K < K') (hd_pos : 0 < d)
    {x : Fin d → ℤ} (hxB : x ∈ Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ)
    (hx_lcd : leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K) :
    ∃ φ : ℝ, (2 * κ * (N : ℝ))⁻¹ ≤ φ ∧ φ ≤ K' * r_n ∧
      torusNorm (fun i ↦ φ * (x i : ℝ)) < Real.sqrt (α * (d : ℝ)) := by
  let v : Fin d → ℝ := fun i ↦ r_n * (x i : ℝ)
  have hκN_pos : 0 < κ * (N : ℝ) := by positivity
  have hx_abs (i : Fin d) : |(x i : ℝ)| ≤ κ * (N : ℝ) := by
    have h1 : (|x i| : ℝ) ≤ (⌊κ * (N : ℝ)⌋ : ℝ) := by
      exact_mod_cast (mem_symmIntAnnulus_iff.mp (Fintype.mem_piFinset.mp hxB i)).2
    simpa using h1.trans (Int.floor_le _)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 := congrFun hv0 ⟨0, hd_pos⟩
    simp only [v, Pi.zero_apply, mul_eq_zero, hr0.ne', false_or, Int.cast_eq_zero] at h0
    have hmem := (mem_symmIntAnnulus_iff.mp (Fintype.mem_piFinset.mp hxB ⟨0, hd_pos⟩)).1
    rw [h0, abs_zero] at hmem; omega
  have hlb_lcd : (2 * (r_n * (κ * (N : ℝ))))⁻¹ ≤ leastCommonDenom α γ v :=
    inv_two_mul_le_leastCommonDenom_of_forall_abs_le hα0 hγ0 hγ1 hv_ne (by positivity)
      fun i ↦ by
        simp only [v, abs_mul, abs_of_pos hr0]
        exact mul_le_mul_of_nonneg_left (hx_abs i) hr0.le
  have hx_sInf : sInf {t : ℝ | 0 < t ∧
      torusNorm (t • v) <
        min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * (d : ℝ)))} < K' := by
    rw [← leastCommonDenom_def]; exact hx_lcd.trans_lt hKK'
  obtain ⟨t, ht_mem, ht_lt⟩ :=
    exists_lt_of_csInf_lt (leastCommonDenom_set_nonempty hα0 hγ0 hv_ne) hx_sInf
  have hlb_t := hlb_lcd.trans (leastCommonDenom_le_of_mem ht_mem.1 ht_mem.2)
  refine ⟨t * r_n, ?_, mul_le_mul_of_nonneg_right ht_lt.le hr0.le, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hlb_t hr0.le
    field_simp [hr0.ne', hκN_pos.ne'] at h ⊢; linarith
  · have heq : (fun i ↦ (t * r_n) * (x i : ℝ)) = t • v := by ext i; dsimp [v]; ring
    rw [heq]; exact ht_mem.2.trans_le (min_le_right _ _)

private lemma lcd_rare_cover {d N : ℕ} {α γ K K' κ r_n : ℝ}
    (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 2 ≤ κ) (hN1 : 1 ≤ N)
    (hr0 : 0 < r_n) (hKK' : K < K') (hd_pos : 0 < d) :
    let a₀ := (2 * κ * (N : ℝ))⁻¹
    let b₀ := K' * r_n
    let η := Real.sqrt α / (κ * (N : ℝ))
    let J_grid := Finset.range (⌊(b₀ - a₀) / η⌋₊ + 1)
    let ψ := fun j : ℕ ↦ min b₀ (a₀ + (j : ℝ) * η)
    let F_sets := Finset.univ.filter fun S : Finset (Fin d) ↦
      (3 / 4 : ℝ) * (d : ℝ) ≤ (S.card : ℝ)
    let A_ann := symmIntAnnulus N κ
    let box_of := fun (j : ℕ) (S : Finset (Fin d)) ↦ Fintype.piFinset fun i : Fin d ↦
      if i ∈ S then A_ann.filter (fun z : ℤ ↦ torusDist (ψ j * (z : ℝ)) < 4 * Real.sqrt α)
      else A_ann
    ((Fintype.piFinset fun _ : Fin d ↦ A_ann).filter
        fun x ↦ leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K) ⊆
      J_grid.biUnion fun j ↦ F_sets.biUnion fun S ↦ box_of j S := by
  intro a₀ b₀ η J_grid ψ F_sets A_ann box_of x hx
  obtain ⟨hxB, hx_lcd⟩ := Finset.mem_filter.mp hx
  obtain ⟨φ, ha₀_φ, hφ_b₀, htn_φ⟩ :=
    lcd_rare_mem_phi hα0 hγ0 hγ1 hκ hN1 hr0 hKK' hd_pos hxB hx_lcd
  have hκN_pos : 0 < κ * (N : ℝ) := by positivity
  have hη_pos : 0 < η := div_pos (by positivity) hκN_pos
  have hx_abs (i : Fin d) : |(x i : ℝ)| ≤ κ * (N : ℝ) := by
    have h1 : (|x i| : ℝ) ≤ (⌊κ * (N : ℝ)⌋ : ℝ) := by
      exact_mod_cast (mem_symmIntAnnulus_iff.mp (Fintype.mem_piFinset.mp hxB i)).2
    simpa using h1.trans (Int.floor_le _)
  let j : ℕ := ⌊(φ - a₀) / η⌋₊
  have hj_mem : j ∈ J_grid := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη_pos.le)))
  have hψ_diff : |ψ j - φ| ≤ η := by
    have hfl_le : (j : ℝ) ≤ (φ - a₀) / η :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr ha₀_φ) hη_pos.le)
    have hj_le : a₀ + (j : ℝ) * η ≤ φ := by
      linarith [(mul_le_mul_of_nonneg_right hfl_le hη_pos.le).trans_eq
        (div_mul_cancel₀ (φ - a₀) hη_pos.ne')]
    have hj_gt : φ < a₀ + ((j : ℝ) + 1) * η := by
      have := (div_mul_cancel₀ (φ - a₀) hη_pos.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((φ - a₀) / η)) hη_pos)
      linarith
    rw [show ψ j = a₀ + (j : ℝ) * η from min_eq_right (hj_le.trans hφ_b₀)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htn_grid : torusNorm (fun i ↦ ψ j * (x i : ℝ)) < 2 * Real.sqrt (α * (d : ℝ)) := by
    have hdiff_norm :
        torusNorm (fun i ↦ (ψ j - φ) * (x i : ℝ)) ≤ Real.sqrt (α * (d : ℝ)) := by
      refine (torusNorm_le_norm _).trans ?_; rw [EuclideanSpace.norm_eq]
      refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ ↦ Real.sqrt α ^ 2)
          fun i _ ↦ ?_)).trans_eq ?_
      · simp only [Real.norm_eq_abs, sq_abs]
        have hcoord : |ψ j - φ| * |(x i : ℝ)| ≤ Real.sqrt α :=
          (mul_le_mul hψ_diff (hx_abs i) (abs_nonneg _) hη_pos.le).trans_eq
            (by dsimp [η]; field_simp [hκN_pos.ne'])
        have hsq1 := pow_le_pow_left₀ (by positivity) hcoord 2
        rwa [← abs_mul, sq_abs] at hsq1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sq_sqrt hα0.le, mul_comm]
    have hadd_eq : (fun i ↦ ψ j * (x i : ℝ)) =
        (fun i ↦ φ * (x i : ℝ)) + (fun i ↦ (ψ j - φ) * (x i : ℝ)) := by ext i; simp; ring
    rw [hadd_eq]
    linarith [torusNorm_add_le (fun i ↦ φ * (x i : ℝ)) (fun i ↦ (ψ j - φ) * (x i : ℝ))]
  let S_bad : Finset (Fin d) :=
    Finset.univ.filter fun i ↦ torusDist (ψ j * (x i : ℝ)) < 4 * Real.sqrt α
  have hS_mem : S_bad ∈ F_sets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcompl_sq : (S_badᶜ.card : ℝ) * (16 * α) ≤
        ∑ i : Fin d, torusDist (ψ j * (x i : ℝ)) ^ 2 := by
      calc (S_badᶜ.card : ℝ) * (16 * α)
          = ∑ _i ∈ S_badᶜ, (4 * Real.sqrt α) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt hα0.le]; ring
        _ ≤ ∑ i ∈ S_badᶜ, torusDist (ψ j * (x i : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i hi ↦
              pow_le_pow_left₀ (by positivity) (by simpa [S_bad] using hi) 2
        _ ≤ ∑ i : Fin d, torusDist (ψ j * (x i : ℝ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have htn_sq : ∑ i : Fin d, torusDist (ψ j * (x i : ℝ)) ^ 2 < 4 * α * (d : ℝ) := by
      rw [← torusNorm_sq]
      exact (pow_lt_pow_left₀ htn_grid (torusNorm_nonneg _) two_ne_zero).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
    have hcard_sum : (S_bad.card : ℝ) + (S_badᶜ.card : ℝ) = (d : ℝ) := by
      exact_mod_cast (Finset.card_add_card_compl S_bad).trans (Fintype.card_fin d)
    have hsc_lt : (S_badᶜ.card : ℝ) < (d : ℝ) / 4 := by
      have := hcompl_sq.trans_lt htn_sq
      exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by nlinarith)
    linarith
  refine Finset.mem_biUnion.mpr ⟨j, hj_mem, Finset.mem_biUnion.mpr ⟨S_bad, hS_mem, ?_⟩⟩
  refine Fintype.mem_piFinset.mpr fun i ↦ ?_
  have hxi : x i ∈ A_ann := Fintype.mem_piFinset.mp hxB i
  split_ifs with hi
  · exact Finset.mem_filter.mpr ⟨hxi, (Finset.mem_filter.mp hi).2⟩
  · exact hxi

/-- **LCD rarity on integer hypercubes (`\label{lem:lcd-rare}`, repaired)**: under
`κ * K * N < 2 ^ d` (restoring `κ` from Lemma 7.4 of `[RSM2]`), the number of integer vectors
`x ∈ symmIntAnnulus N κ ^ d` with `leastCommonDenom α γ (r_n • x) ≤ K` is at most
`(2 ^ 20 * α) ^ (d / 4) * |symmIntAnnulus N κ ^ d|`. -/
theorem card_integerBox_leastCommonDenom_le {d n N : ℕ} {α γ K κ r_n : ℝ}
    (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hK : 1 ≤ K) (hκ : 2 ≤ κ) (hdK : K ^ 2 / α ≤ (d : ℝ)) (hdn : d ≤ n)
    (hN : 2 ≤ N) (hκKN : κ * K * (N : ℝ) < (2 : ℝ) ^ d)
    (hr0 : 0 < r_n) (hrn : r_n ≤ (1 / 32) / Real.sqrt n) :
    (((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).filter fun x ↦
        leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K).card : ℝ) ≤
      (2 ^ 20 * α) ^ ((d : ℝ) / 4) *
        ((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).card : ℝ) := by
  classical
  let A_ann := symmIntAnnulus N κ; let B := Fintype.piFinset fun _ : Fin d ↦ A_ann
  by_cases hα_big : 1 ≤ 2 ^ 20 * α
  · have hrp : 1 ≤ (2 ^ 20 * α) ^ ((d : ℝ) / 4) := Real.one_le_rpow hα_big (by positivity)
    exact ((Nat.cast_le.mpr (Finset.card_filter_le B _)).trans_eq (one_mul _).symm).trans
      (mul_le_mul_of_nonneg_right hrp (Nat.cast_nonneg _))
  push Not at hα_big
  have hN1 : 1 ≤ N := by omega
  have hA_bounds := card_symmIntAnnulus_bounds hN1 hκ
  have hd_ge : (2 : ℝ) ^ 20 < (d : ℝ) := by
    have h1 : 1 / α ≤ K ^ 2 / α := div_le_div_of_nonneg_right (by nlinarith) hα0.le
    have h2 : (2 : ℝ) ^ 20 < 1 / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  have hd8 : 8 ≤ d := by
    by_contra hlt; have : (d : ℝ) < 8 := by exact_mod_cast not_le.mp hlt
    norm_num at hd_ge; linarith
  have hd_pos : 0 < d := by omega
  have hκN_pos : 0 < κ * (N : ℝ) := by positivity
  set K' : ℝ := min (2 * K) ((κ * K * (N : ℝ) + (2 : ℝ) ^ d) / (2 * κ * (N : ℝ)))
  have hKK' : K < K' := lt_min (by linarith) ((lt_div_iff₀ (by positivity)).mpr (by nlinarith))
  have hK'2 : K' ≤ 2 * K := min_le_left _ _
  have hκK'N : κ * K' * (N : ℝ) ≤ (2 : ℝ) ^ d := by
    have h := min_le_right (2 * K) ((κ * K * (N : ℝ) + (2 : ℝ) ^ d) / (2 * κ * (N : ℝ)))
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * κ * (N : ℝ))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; nlinarith
  have hsqrt_ad_ge1 : 1 ≤ Real.sqrt (α * (d : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h := (div_le_iff₀ hα0).mp hdK; nlinarith
  have hK_le_sqrt : K ≤ Real.sqrt α * Real.sqrt d := by
    rw [← Real.sqrt_mul hα0.le]
    have hKd : K ^ 2 ≤ α * (d : ℝ) := by linarith [(div_le_iff₀ hα0).mp hdK]
    exact (Real.sqrt_sq (by linarith)).symm.le.trans (Real.sqrt_le_sqrt hKd)
  have hrn_d : r_n ≤ (1 / 32) / Real.sqrt d :=
    hrn.trans (div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by exact_mod_cast hdn)))
  have hK'rn_le : K' * r_n ≤ Real.sqrt α / 16 := by
    have h1 : K' * r_n ≤ (2 * K) * ((1 / 32) / Real.sqrt d) :=
      mul_le_mul hK'2 hrn_d hr0.le (by positivity)
    have hd_sqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
    have h2 : (2 * K) * ((1 / 32) / Real.sqrt d) ≤ Real.sqrt α / 16 := by
      rw [mul_div_assoc', div_le_iff₀ hd_sqrt_pos]; linarith
    exact h1.trans h2
  set a₀ : ℝ := (2 * κ * (N : ℝ))⁻¹; set b₀ : ℝ := K' * r_n
  by_cases hab_lt : b₀ < a₀
  · have hemp :
        (B.filter fun x ↦ leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        obtain ⟨hxB, hx_lcd⟩ := Finset.mem_filter.mp hx
        obtain ⟨φ, h1, h2, _⟩ :=
          lcd_rare_mem_phi hα0 hγ0 hγ1 hκ hN1 hr0 hKK' hd_pos hxB hx_lcd
        linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  push Not at hab_lt
  set η : ℝ := Real.sqrt α / (κ * (N : ℝ))
  have hη_pos : 0 < η := div_pos (by positivity) hκN_pos
  let J_grid : Finset ℕ := Finset.range (⌊(b₀ - a₀) / η⌋₊ + 1)
  let ψ : ℕ → ℝ := fun j ↦ min b₀ (a₀ + (j : ℝ) * η)
  have hJ_card : (J_grid.card : ℝ) ≤ (2 : ℝ) ^ d := by
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have h256 : (256 : ℝ) ≤ (2 : ℝ) ^ d :=
      (by norm_num : (256 : ℝ) = (2 : ℝ) ^ 8).le.trans (pow_le_pow_right₀ (by norm_num) hd8)
    have hfl : (⌊(b₀ - a₀) / η⌋₊ : ℝ) ≤ b₀ / η :=
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab_lt) hη_pos.le)).trans
        (div_le_div_of_nonneg_right (by linarith [show 0 ≤ a₀ by positivity]) hη_pos.le)
    have hquot : b₀ / η ≤ (2 : ℝ) ^ d / 32 := by
      have h1 : b₀ / η ≤ (K' * ((1 / 32) / Real.sqrt d)) / η :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrn_d (by linarith)) hη_pos.le
      have h2 : (K' * ((1 / 32) / Real.sqrt d)) / η =
          (κ * K' * (N : ℝ)) / (32 * Real.sqrt (α * (d : ℝ))) := by
        dsimp [η]; rw [Real.sqrt_mul hα0.le]
        have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsa : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
        field_simp [hsd, hsa, hκN_pos.ne']
      have h3 :
          (κ * K' * (N : ℝ)) / (32 * Real.sqrt (α * (d : ℝ))) ≤ (2 : ℝ) ^ d / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hκK'N, hsqrt_ad_ge1, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)]
      exact h1.trans (h2.le.trans h3)
    linarith
  set δ : ℝ := 4 * Real.sqrt α
  let F_sets : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun S : Finset (Fin d) ↦ (3 / 4 : ℝ) * (d : ℝ) ≤ (S.card : ℝ)
  let box_of : ℕ → Finset (Fin d) → Finset (Fin d → ℤ) := fun j S ↦
    Fintype.piFinset fun i : Fin d ↦
      if i ∈ S then A_ann.filter (fun z : ℤ ↦ torusDist (ψ j * (z : ℝ)) < δ) else A_ann
  have hcover : (B.filter fun x ↦ leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K) ⊆
      J_grid.biUnion fun j ↦ F_sets.biUnion fun S ↦ box_of j S :=
    lcd_rare_cover hα0 hγ0 hγ1 hκ hN1 hr0 hKK' hd_pos
  set r_fac : ℝ := 2 ^ 7 * Real.sqrt α; have hr_pos : 0 < r_fac := by positivity
  have hsqrt_lt : Real.sqrt α ≤ 1 / 1024 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1024)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_le1 : r_fac ≤ 1 := by dsimp [r_fac]; linarith
  have hbox_card (j : ℕ) (S : Finset (Fin d)) (hS : S ∈ F_sets) :
      ((box_of j S).card : ℝ) ≤ r_fac ^ ((3 / 4 : ℝ) * (d : ℝ)) * (B.card : ℝ) := by
    have hψ_lo : a₀ ≤ ψ j := le_min hab_lt (le_add_of_nonneg_right (by positivity))
    have hψ_hi : ψ j ≤ 2 * δ :=
      (min_le_left _ _).trans (hK'rn_le.trans (by dsimp [δ]; linarith [Real.sqrt_pos.mpr hα0]))
    have h1D : (((A_ann.filter fun z : ℤ ↦ torusDist (ψ j * (z : ℝ)) < δ)).card : ℝ) ≤
        r_fac * (A_ann.card : ℝ) := by
      have hc := card_symmIntAnnulus_torusDist_lt_le hN1 hκ (by positivity) hψ_lo hψ_hi
      have h96 : 24 * δ * κ * (N : ℝ) ≤ r_fac * (A_ann.card : ℝ) := by
        dsimp [δ, r_fac]
        have := mul_le_mul_of_nonneg_left hA_bounds.1 (by positivity : 0 ≤ 96 * Real.sqrt α)
        nlinarith [Real.sqrt_pos.mpr hα0, (Nat.cast_nonneg A_ann.card : (0 : ℝ) ≤ A_ann.card)]
      exact hc.trans h96
    have hprod_le : ((box_of j S).card : ℝ) ≤ r_fac ^ S.card * (B.card : ℝ) := by
      simp only [box_of, B, Fintype.card_piFinset, Nat.cast_prod]
      calc ∏ i : Fin d, ((if i ∈ S then
              A_ann.filter (fun z : ℤ ↦ torusDist (ψ j * (z : ℝ)) < δ)
              else A_ann).card : ℝ)
          ≤ ∏ i : Fin d, ((if i ∈ S then r_fac else 1) * (A_ann.card : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by
              split_ifs
              · exact h1D
              · simp
        _ = r_fac ^ S.card * ∏ _i : Fin d, (A_ann.card : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
    have hpow_le : r_fac ^ S.card ≤ r_fac ^ ((3 / 4 : ℝ) * (d : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (Finset.mem_filter.mp hS).2
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
  have hF_card : (F_sets.card : ℝ) ≤ (2 : ℝ) ^ d := by
    have hle : F_sets.card ≤ Fintype.card (Finset (Fin d)) :=
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    simpa [Fintype.card_finset, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle
  have hsum_bound :
      (((B.filter fun x ↦
          leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K)).card : ℝ) ≤
        ((2 : ℝ) ^ d * (2 : ℝ) ^ d * r_fac ^ ((3 / 4 : ℝ) * (d : ℝ))) * (B.card : ℝ) := by
    calc (((B.filter fun x ↦
            leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K)).card : ℝ)
        ≤ ∑ j ∈ J_grid, (((F_sets.biUnion fun S ↦ box_of j S).card : ℝ)) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J_grid,
            (F_sets.card : ℝ) * (r_fac ^ ((3 / 4 : ℝ) * (d : ℝ)) * (B.card : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hbi : ((F_sets.biUnion fun S ↦ box_of j S).card : ℝ) ≤
                ∑ S ∈ F_sets, ((box_of j S).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            exact hbi.trans ((Finset.sum_le_sum fun S hS ↦ hbox_card j S hS).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul]))
      _ = (J_grid.card : ℝ) * (F_sets.card : ℝ) *
            (r_fac ^ ((3 / 4 : ℝ) * (d : ℝ)) * (B.card : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ d * r_fac ^ ((3 / 4 : ℝ) * (d : ℝ))) *
            (B.card : ℝ) := by
          have hJF : (J_grid.card : ℝ) * (F_sets.card : ℝ) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ d :=
            mul_le_mul hJ_card hF_card (Nat.cast_nonneg _) (by positivity)
          exact (mul_le_mul_of_nonneg_right hJF (by positivity)).trans_eq (by ring)
  refine hsum_bound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h2d : (2 : ℝ) ^ d = ((2 : ℝ) ^ (4 : ℕ)) ^ ((d : ℝ) / 4) := by
    rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * ((d : ℝ) / 4) = (d : ℝ) by norm_num; ring, Real.rpow_natCast]
  have hrd_eq : r_fac ^ ((3 / 4 : ℝ) * (d : ℝ)) = (r_fac ^ (3 : ℕ)) ^ ((d : ℝ) / 4) := by
    rw [← Real.rpow_natCast r_fac 3, ← Real.rpow_mul hr_pos.le,
      show ((3 : ℕ) : ℝ) * ((d : ℝ) / 4) = (3 / 4 : ℝ) * (d : ℝ) by norm_num; ring]
  rw [h2d, hrd_eq, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hr3 : (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (4 : ℕ) * r_fac ^ (3 : ℕ) =
      2 ^ 29 * α * Real.sqrt α := by
    dsimp [r_fac]
    rw [mul_pow, show (Real.sqrt α) ^ 3 = Real.sqrt α ^ 2 * Real.sqrt α by ring,
      Real.sq_sqrt hα0.le]; ring
  rw [hr3]; nlinarith

/-- **Probabilistic form of LCD rarity on integer hypercubes (`\label{lem:lcd-rare}`,
repaired)**: under uniform sampling from `symmIntAnnulus N κ ^ d` (`κ * K * N < 2 ^ d`), the
fraction of vectors with `leastCommonDenom α γ (r_n • x) ≤ K` is at most
`(2 ^ 20 * α) ^ (d / 4)`. -/
theorem prob_integerBox_leastCommonDenom_le {d n N : ℕ} {α γ K κ r_n : ℝ}
    (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hK : 1 ≤ K) (hκ : 2 ≤ κ) (hdK : K ^ 2 / α ≤ (d : ℝ)) (hdn : d ≤ n)
    (hN : 2 ≤ N) (hκKN : κ * K * (N : ℝ) < (2 : ℝ) ^ d)
    (hr0 : 0 < r_n) (hrn : r_n ≤ (1 / 32) / Real.sqrt n) :
    (((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).filter fun x ↦
        leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K).card : ℝ) /
      ((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).card : ℝ) ≤
        (2 ^ 20 * α) ^ ((d : ℝ) / 4) := by
  have hcard_pos : 0 < ((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).card : ℝ) := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
      (le_card_symmIntAnnulus (by omega) hκ))) d
  exact (div_le_iff₀ hcard_pos).mpr
    (card_integerBox_leastCommonDenom_le hα0 hγ0 hγ1 hK hκ hdK hdn hN hκKN hr0 hrn)

private lemma exists_nat_le_pow_torusDist_lt_inv {d M : ℕ} (hM : 0 < M) (w : Fin d → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ^ d ∧
      ∀ i : Fin d, torusDist ((k : ℝ) * w i) < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let cell : Fin (M ^ d + 1) → (Fin d → Fin M) := fun m i ↦
    let q := ⌊(M : ℝ) * Int.fract ((m.val : ℝ) * w i)⌋
    have hq_lt : q < (M : ℤ) := Int.floor_lt.mpr
      ((mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos).trans_eq (by simp))
    have hq_nn : 0 ≤ q := Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    ⟨q.toNat, by omega⟩
  obtain ⟨a, b, hab, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  have hpair : ∃ u v : Fin (M ^ d + 1), u.val < v.val ∧ cell u = cell v := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a, b, hlt, hcell⟩
    · exact absurd (Fin.ext heq) hab
    · exact ⟨b, a, hgt, hcell.symm⟩
  rcases hpair with ⟨u, v, huv, huv_eq⟩
  refine ⟨v.val - u.val, by omega, by omega, fun i ↦ ?_⟩
  have hci : (cell u i).val = (cell v i).val := congrArg Fin.val (congrFun huv_eq i)
  set fu := Int.fract ((u.val : ℝ) * w i); set fv := Int.fract ((v.val : ℝ) * w i)
  have hqu_nn : 0 ≤ ⌊(M : ℝ) * fu⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hqv_nn : 0 ≤ ⌊(M : ℝ) * fv⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hfloor_eq : ⌊(M : ℝ) * fu⌋ = ⌊(M : ℝ) * fv⌋ := by
    have hnat : ⌊(M : ℝ) * fu⌋.toNat = ⌊(M : ℝ) * fv⌋.toNat := hci; omega
  have hu1 := Int.floor_le ((M : ℝ) * fu); have hu2 := Int.lt_floor_add_one ((M : ℝ) * fu)
  have hv1 := Int.floor_le ((M : ℝ) * fv); have hv2 := Int.lt_floor_add_one ((M : ℝ) * fv)
  rw [hfloor_eq] at hu1 hu2
  have habs_diff : |fv - fu| < 1 / (M : ℝ) := by
    rw [lt_div_iff₀ hM_pos, mul_comm, ← abs_of_pos hM_pos, ← abs_mul, mul_sub]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdecomp : ((v.val - u.val : ℕ) : ℝ) * w i =
      (fv - fu) + ((⌊(v.val : ℝ) * w i⌋ - ⌊(u.val : ℝ) * w i⌋ : ℤ) : ℝ) := by
    rw [Nat.cast_sub huv.le]
    have hfu := Int.floor_add_fract ((u.val : ℝ) * w i)
    have hfv := Int.floor_add_fract ((v.val : ℝ) * w i)
    have h1 :
        (v.val : ℝ) * w i - (u.val : ℝ) * w i = ((v.val : ℝ) - (u.val : ℝ)) * w i := by
      ring
    push_cast; linarith
  rw [hdecomp, torusDist_add_int]; exact (torusDist_le_abs (fv - fu)).trans_lt habs_diff

/-- **Counterexample to unamended `\label{lem:lcd-rare}` (`RSM3-pi-Revised-3.tex`, line 2747)**:
without `κ` in `κ * K * N < 2 ^ d`, there exist parameters `(d, n, N, α, γ, K, κ, c₀, r_n)`
satisfying all hypotheses of Lemma `\ref{lem:lcd-rare}` (`K * N < 2 ^ d`, `n ≥ d ≥ K² / α`,
`N ≥ 2`, `κ ≥ 2`, `r_n = c₀ * 2⁻⁵ * n⁻¹/²`) for which
`(2 ^ 20 * α) ^ (d / 4) < 1 / 2` while uniformly random `X ∈ symmIntAnnulus N κ ^ d`
satisfies `D_{α, γ}(r_n X) ≤ K` with probability strictly exceeding `1 / 2`. -/
theorem counterexample_lcd_rare_large_kappa :
    ∃ (d n N : ℕ) (α γ K κ c₀ r_n : ℝ),
      0 < α ∧ α < 1 ∧ 0 < γ ∧ γ < 1 ∧ 1 ≤ K ∧ 2 ≤ κ ∧
      K ^ 2 / α ≤ (d : ℝ) ∧ d ≤ n ∧ 2 ≤ N ∧ K * (N : ℝ) < (2 : ℝ) ^ d ∧
      0 < c₀ ∧ c₀ ≤ (2 : ℝ) ^ (-50 : ℤ) ∧ r_n = c₀ * (1 / 32) / Real.sqrt n ∧
      (2 ^ 20 * α) ^ ((d : ℝ) / 4) < 1 / 2 ∧
      (1 / 2 : ℝ) <
        (((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).filter fun x ↦
            leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K).card : ℝ) /
          ((Fintype.piFinset fun _ : Fin d ↦ symmIntAnnulus N κ).card : ℝ) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2 ^ 24 := ⟨2 ^ 24, rfl⟩
  obtain ⟨M_dir, hM_dir⟩ : ∃ M : ℕ, M = 2 ^ 13 := ⟨2 ^ 13, rfl⟩
  have hd_pos : 0 < d := by rw [hd]; norm_num
  have hM_pos : 0 < M_dir := by rw [hM_dir]; norm_num
  let N : ℕ := 2; let α : ℝ := 1 / (2 ^ 24 : ℝ); let γ : ℝ := 1 / 2; let K : ℝ := 1
  let c₀ : ℝ := (2 : ℝ) ^ (-50 : ℤ); let r_n : ℝ := c₀ * (1 / 32) / Real.sqrt d
  have hα0 : 0 < α := by norm_num [α]
  have hγ0 : 0 < γ := by norm_num [γ]
  have hr0 : 0 < r_n := div_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))
  let M_pow : ℝ := (M_dir : ℝ) ^ d
  have hM_pow_pos : 0 < M_pow := pow_pos (Nat.cast_pos.mpr hM_pos) d
  let L_min : ℕ := ⌈Real.sqrt (α * (d : ℝ)) * M_pow / (γ * K * r_n)⌉₊ + 4
  let κ : ℝ := 4 * (L_min : ℝ)
  have hL_ge4 : 4 ≤ L_min := Nat.le_add_left 4 _
  have hL4_r : (4 : ℝ) ≤ L_min := by exact_mod_cast hL_ge4
  have hκ2 : 2 ≤ κ := by dsimp [κ]; linarith
  have hrhs_lt : (2 ^ 20 * α) ^ ((d : ℝ) / 4) < 1 / 2 := by
    have hbase : 2 ^ 20 * α = (1 / 16 : ℝ) := by norm_num [α]
    have hexp : (d : ℝ) / 4 = ((2 ^ 22 : ℕ) : ℝ) := by rw [hd]; norm_num
    rw [hbase, hexp, Real.rpow_natCast]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 2 ^ 22)).trans_lt (by norm_num)
  have hKN_lt : K * (N : ℝ) < (2 : ℝ) ^ d := by
    rw [hd]; have h2 : K * (N : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num [K, N]
    rw [h2]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have hdK : K ^ 2 / α ≤ (d : ℝ) := by rw [hd]; norm_num [K, α]
  refine ⟨d, d, N, α, γ, K, κ, c₀, r_n, hα0, by norm_num [α], hγ0, by norm_num [γ],
    by norm_num [K], hκ2, hdK, le_rfl, le_rfl, hKN_lt, by positivity, le_rfl, rfl, hrhs_lt, ?_⟩
  let A_ann := symmIntAnnulus N κ; let B := Fintype.piFinset fun _ : Fin d ↦ A_ann
  let A_large := A_ann.filter fun z : ℤ ↦ (L_min : ℤ) ≤ |z|
  let A_small := A_ann.filter fun z : ℤ ↦ ¬((L_min : ℤ) ≤ |z|)
  have hA_card_ge : 8 * (L_min : ℝ) ≤ (A_ann.card : ℝ) := by
    have hb := (card_symmIntAnnulus_bounds (by norm_num [N] : 1 ≤ N) hκ2).1
    exact (by dsimp [κ, N]; linarith : 8 * (L_min : ℝ) ≤ κ * (N : ℝ)).trans hb
  have hAs_le : (A_small.card : ℝ) ≤ 2 * (L_min : ℝ) + 1 := by
    have hsub : A_small ⊆ Finset.Icc (-(L_min : ℤ)) (L_min : ℤ) := fun z hz ↦
      Finset.mem_Icc.mpr (abs_le.mp (not_le.mp (Finset.mem_filter.mp hz).2).le)
    have hc : (Finset.Icc (-(L_min : ℤ)) (L_min : ℤ)).card = 2 * L_min + 1 := by
      rw [Int.card_Icc]; omega
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hc
  have hAl_gt : (1 / 2 : ℝ) * (A_ann.card : ℝ) < (A_large.card : ℝ) := by
    have hsum : (A_large.card : ℝ) + (A_small.card : ℝ) = (A_ann.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (fun z : ℤ ↦ (L_min : ℤ) ≤ |z|)
    linarith
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let B_large : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ if i = i₀ then A_large else A_ann
  have hA_pos : 0 < (A_ann.card : ℝ) := by linarith
  have hBl_gt : (1 / 2 : ℝ) * (B.card : ℝ) < (B_large.card : ℝ) := by
    have hB_eq : (B.card : ℝ) =
        (A_ann.card : ℝ) * ∏ _i ∈ Finset.univ.erase i₀, (A_ann.card : ℝ) := by
      simp only [B, Fintype.card_piFinset, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun _ ↦ (A_ann.card : ℝ))
        (Finset.mem_univ i₀)]
    have hBl_eq : (B_large.card : ℝ) =
        (A_large.card : ℝ) * ∏ _i ∈ Finset.univ.erase i₀, (A_ann.card : ℝ) := by
      simp only [B_large, Fintype.card_piFinset, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ((if i = i₀ then A_large else A_ann).card : ℝ)) (Finset.mem_univ i₀)]
      simp only [↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hB_eq, hBl_eq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hAl_gt (Finset.prod_pos fun _ _ ↦ hA_pos)
  have hBl_sub : B_large ⊆ B.filter fun x ↦
      leastCommonDenom α γ (fun i ↦ r_n * (x i : ℝ)) ≤ K := fun x hx ↦ by
    have hx_mem := Fintype.mem_piFinset.mp hx
    have hxB : x ∈ B := Fintype.mem_piFinset.mpr fun i ↦ by
      have hi := hx_mem i
      by_cases h0 : i = i₀
      · subst h0; simp only [↓reduceIte] at hi; exact (Finset.mem_filter.mp hi).1
      · simpa only [h0, ↓reduceIte] using hi
    refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
    have hx0_ge : (L_min : ℝ) ≤ |(x i₀ : ℝ)| := by
      have h0 := hx_mem i₀; simp only [↓reduceIte] at h0
      exact_mod_cast (Finset.mem_filter.mp h0).2
    let w : Fin d → ℝ := fun i ↦ (K * r_n / M_pow) * (x i : ℝ)
    obtain ⟨k, hk1, hk_le, hk_dist⟩ := exists_nat_le_pow_torusDist_lt_inv hM_pos w
    let t : ℝ := (k : ℝ) * K / M_pow
    have ht_pos : 0 < t := div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num [K]))
      hM_pow_pos
    have ht_le_K : t ≤ K := by
      have hk_r : (k : ℝ) ≤ M_pow := by
        simpa [M_pow, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hk_le
      dsimp [t]; rw [div_le_iff₀ hM_pow_pos]; nlinarith [show K = 1 from rfl]
    let v : Fin d → ℝ := fun i ↦ r_n * (x i : ℝ)
    have htn_lt : torusNorm (t • v) < Real.sqrt (α * (d : ℝ)) := by
      have hinv_lt : 1 / (M_dir : ℝ) < Real.sqrt α := by
        have hsq_α : Real.sqrt α = 1 / 4096 := by
          rw [show α = (1 / 4096 : ℝ) ^ 2 by norm_num [α], Real.sqrt_sq (by norm_num)]
        rw [hsq_α, hM_dir]; norm_num
      have hsq_lt : torusNorm (t • v) ^ 2 < α * (d : ℝ) := by
        rw [torusNorm_sq]
        have hsum_lt : ∑ i : Fin d, torusDist ((t • v) i) ^ 2 <
            ∑ _i : Fin d, Real.sqrt α ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩ fun i _ ↦ ?_
          have heq_i : (t • v) i = (k : ℝ) * w i := by
            simp only [Pi.smul_apply, smul_eq_mul, t, v, w]; field_simp [hM_pow_pos.ne']
          rw [heq_i]
          exact pow_lt_pow_left₀ ((hk_dist i).trans hinv_lt) (torusDist_nonneg _) two_ne_zero
        simpa [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt hα0.le, mul_comm] using hsum_lt
      rw [← Real.sqrt_sq (torusNorm_nonneg _)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hnorm_ge : Real.sqrt (α * (d : ℝ)) ≤ γ * ‖WithLp.toLp 2 (t • v)‖ := by
      have hcoord_le : |(t • v) i₀| ≤ ‖WithLp.toLp 2 (t • v)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (t • v)) i₀
      have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have ht_ge : K / M_pow ≤ t :=
        div_le_div_of_nonneg_right (by nlinarith [show K = 1 from rfl]) hM_pow_pos.le
      have htv0 : (K / M_pow) * r_n * (L_min : ℝ) ≤ |(t • v) i₀| := by
        simp only [Pi.smul_apply, smul_eq_mul, v, abs_mul, abs_of_pos ht_pos, abs_of_pos hr0]
        calc (K / M_pow) * r_n * (L_min : ℝ)
            ≤ t * r_n * (L_min : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_ge hr0.le) (by positivity)
          _ ≤ t * (r_n * |(x i₀ : ℝ)|) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx0_ge hr0.le) ht_pos.le
      have hL_ceil : Real.sqrt (α * (d : ℝ)) * M_pow / (γ * K * r_n) ≤ (L_min : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 4)
      have hprod_ge : Real.sqrt (α * (d : ℝ)) ≤ γ * ((K / M_pow) * r_n * (L_min : ℝ)) := by
        have hpos_den : 0 < γ * K * r_n := by positivity
        have h1 := (div_le_iff₀ hpos_den).mp hL_ceil
        have h2 : Real.sqrt (α * (d : ℝ)) ≤ (L_min : ℝ) * (γ * K * r_n) / M_pow :=
          (le_div_iff₀ hM_pow_pos).mpr (by linarith)
        exact h2.trans_eq (by field_simp [hM_pow_pos.ne'])
      exact hprod_ge.trans (mul_le_mul_of_nonneg_left (htv0.trans hcoord_le) hγ0.le)
    exact (leastCommonDenom_le_of_mem ht_pos (lt_min (htn_lt.trans_le hnorm_ge) htn_lt)).trans
      ht_le_K
  have hB_pos : 0 < (B.card : ℝ) := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]; exact pow_pos hA_pos d
  exact (lt_div_iff₀ hB_pos).mpr (hBl_gt.trans_le (Nat.cast_le.mpr (Finset.card_le_card hBl_sub)))

end IntegerBoxLCD

/-! ### 2. Integer box covering of `Λ_ε` (`lem:covZBall`) and subcube partition -/

section IntegerBoxCover

/-- An `(N, κ, d)`-**integer box** in `Fin n → ℤ` (`RSM3-pi-Revised-3.tex`, Section 10):
a Cartesian product `∏ i, S i` with `N ≤ |S i|` for all `i`, `S i = symmIntAnnulus N κ` for
`i < d`, and total cardinality `|B| ≤ (κ * N) ^ n`. -/
def IsIntegerBox {n : ℕ} (N : ℕ) (κ : ℝ) (d : ℕ) (B : Finset (Fin n → ℤ)) : Prop :=
  (B.card : ℝ) ≤ (κ * (N : ℝ)) ^ n ∧
    ∃ S : Fin n → Finset ℤ, B = Fintype.piFinset S ∧
      (∀ i : Fin n, N ≤ (S i).card) ∧ ∀ i : Fin n, i.val < d → S i = symmIntAnnulus N κ

/-- Definitional expansion of `ProbabilityTheory.IsIntegerBox`. -/
theorem isIntegerBox_def {n : ℕ} (N : ℕ) (κ : ℝ) (d : ℕ) (B : Finset (Fin n → ℤ)) :
    IsIntegerBox N κ d B ↔ (B.card : ℝ) ≤ (κ * (N : ℝ)) ^ n ∧
      ∃ S : Fin n → Finset ℤ, B = Fintype.piFinset S ∧
        (∀ i : Fin n, N ≤ (S i).card) ∧
        ∀ i : Fin n, i.val < d → S i = symmIntAnnulus N κ :=
  Iff.rfl

@[simp, grind =]
theorem isIntegerBox_iff {n : ℕ} {N : ℕ} {κ : ℝ} {d : ℕ} {B : Finset (Fin n → ℤ)} :
    IsIntegerBox N κ d B ↔ (B.card : ℝ) ≤ (κ * (N : ℝ)) ^ n ∧
      ∃ S : Fin n → Finset ℤ, B = Fintype.piFinset S ∧
        (∀ i : Fin n, N ≤ (S i).card) ∧
        ∀ i : Fin n, i.val < d → S i = symmIntAnnulus N κ :=
  Iff.rfl

private def dyadicShell (N : ℕ) : ℕ → Finset ℤ
  | 0 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  | m + 1 =>
    let lo : ℤ := ((2 ^ m * N : ℕ) : ℤ); let hi : ℤ := ((2 ^ (m + 1) * N : ℕ) : ℤ)
    Finset.Icc (-hi) (-(lo + 1)) ∪ Finset.Icc (lo + 1) hi

private lemma card_dyadicShell_bounds {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    N ≤ (dyadicShell N m).card ∧
      ((dyadicShell N m).card : ℝ) ≤ 3 * (2 : ℝ) ^ m * (N : ℝ) := by
  cases m with
  | zero =>
    have hc : (dyadicShell N 0).card = 2 * N + 1 := by simp [dyadicShell, Int.card_Icc]; omega
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨by omega, by rw [hc]; push_cast; linarith⟩
  | succ m =>
    set lo : ℤ := ((2 ^ m * N : ℕ) : ℤ); set hi : ℤ := ((2 ^ (m + 1) * N : ℕ) : ℤ)
    have hpos : 1 ≤ 2 ^ m * N := Nat.mul_pos (pow_pos zero_lt_two m) hN
    have hhi : hi = 2 * lo := by dsimp [lo, hi]; rw [pow_succ']; ring
    have hdisj : Disjoint (Finset.Icc (-hi) (-(lo + 1))) (Finset.Icc (lo + 1) hi) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hc : (dyadicShell N (m + 1)).card = 2 ^ (m + 1) * N := by
      change (Finset.Icc (-hi) (-(lo + 1)) ∪ Finset.Icc (lo + 1) hi).card = 2 ^ (m + 1) * N
      rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]
      have h2m : 2 ^ (m + 1) * N = 2 * (2 ^ m * N) := by rw [pow_succ']; ring
      omega
    rw [hc]; refine ⟨Nat.le_mul_of_pos_left N (pow_pos zero_lt_two _), ?_⟩
    push_cast; linarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) (m + 1))
      (Nat.cast_nonneg (α := ℝ) N)]

private def shellIdx (N : ℕ) (z : ℤ) : ℕ := Nat.clog 2 ((|z|.toNat + N - 1) / N)

private lemma mem_dyadicShell_shellIdx {N : ℕ} (hN : 1 ≤ N) (z : ℤ) :
    z ∈ dyadicShell N (shellIdx N z) ∧
      ((4 : ℝ) ^ (shellIdx N z) - 1) * (N : ℝ) ^ 2 ≤ 4 * (z : ℝ) ^ 2 := by
  set a : ℕ := |z|.toNat; have ha_z : (a : ℤ) = |z| := Int.toNat_of_nonneg (abs_nonneg z)
  set q : ℕ := (a + N - 1) / N
  by_cases ha_le : a ≤ N
  · have hq1 : q ≤ 1 := by
      have hlt : (a + N - 1) / N < 2 := (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
      omega
    have hs0 : shellIdx N z = 0 := Nat.clog_of_right_le_one hq1 2
    rw [hs0]; refine ⟨?_, by norm_num; positivity⟩
    exact Finset.mem_Icc.mpr (abs_le.mp (by omega))
  · have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hN).mpr (by omega)
    have hpos : 0 < Nat.clog 2 q := Nat.clog_pos one_lt_two (by omega)
    set m : ℕ := Nat.clog 2 q - 1
    have hs_eq : shellIdx N z = m + 1 := by change Nat.clog 2 q = m + 1; omega
    have hgt : 2 ^ m < q := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hle : q ≤ 2 ^ (m + 1) := by
      simpa [show Nat.clog 2 q = m + 1 by omega] using Nat.le_pow_clog one_lt_two q
    have ha_lo : 2 ^ m * N + 1 ≤ a := by
      have h1 : 2 ^ m * N + N ≤ q * N := by
        have h0 : (2 ^ m + 1) * N ≤ q * N := Nat.mul_le_mul_right N hgt
        linarith
      have h2 : q * N ≤ a + N - 1 := by
        rw [mul_comm]; exact Nat.mul_div_le (a + N - 1) N
      omega
    have ha_hi : a ≤ 2 ^ (m + 1) * N := by
      have h1 : q * N ≤ 2 ^ (m + 1) * N := Nat.mul_le_mul_right N hle
      have h2 : a + N - 1 < N * (q + 1) := Nat.lt_mul_div_succ (a + N - 1) hN
      have h3 : N * (q + 1) = q * N + N := by ring
      omega
    rw [hs_eq]; refine ⟨?_, ?_⟩
    · dsimp [dyadicShell]; simp only [Finset.mem_union, Finset.mem_Icc]
      have ha_lo_z : ((2 ^ m * N : ℕ) : ℤ) + 1 ≤ |z| := by
        rw [← ha_z]; exact_mod_cast (by omega : 2 ^ m * N + 1 ≤ a)
      have ha_hi_z : |z| ≤ ((2 ^ (m + 1) * N : ℕ) : ℤ) := by
        rw [← ha_z]; exact_mod_cast ha_hi
      push_cast at ha_lo_z ha_hi_z
      rcases le_or_gt 0 z with hz | hz
      · right; rw [abs_of_nonneg hz] at ha_lo_z ha_hi_z; exact ⟨ha_lo_z, ha_hi_z⟩
      · left; rw [abs_of_neg hz] at ha_lo_z ha_hi_z; omega
    · have hle_r : (2 : ℝ) ^ m * (N : ℝ) ≤ |(z : ℝ)| := by
        have h1 : ((2 ^ m * N : ℕ) : ℤ) ≤ |z| := by
          rw [← ha_z]; exact_mod_cast (by omega : 2 ^ m * N ≤ a)
        simpa using (Int.cast_le (R := ℝ)).mpr h1
      have hsq : ((2 : ℝ) ^ m * (N : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 := by
        rw [← sq_abs (z : ℝ)]; exact pow_le_pow_left₀ (by positivity) hle_r 2
      have h4 : (4 : ℝ) ^ (m + 1) * (N : ℝ) ^ 2 = 4 * ((2 : ℝ) ^ m * (N : ℝ)) ^ 2 := by
        rw [pow_succ', mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num; ring
      nlinarith [sq_nonneg (N : ℝ)]

private lemma nat_sq_le_four_pow_sub_one : ∀ m : ℕ, (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m - 1
  | 0 => by norm_num
  | 1 => by norm_num
  | m + 2 => by
    have ih := nat_sq_le_four_pow_sub_one (m + 1); have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [show (4 : ℝ) ^ (m + 2) = 4 * (4 : ℝ) ^ (m + 1) by ring]; push_cast at ih ⊢; nlinarith

/-- **Integer box covering of `Λ_ε` (`\label{lem:covZBall}`, flexible `N` form)**: when
`2 * d ≤ n`, `1 ≤ N`, `N ≤ κ₀ / (4 * ε) ≤ 2 * N`, `κ₁ / (4 * ε) ≤ κ * N`, and
`2 ^ 8 / κ₀ ^ 4 ≤ κ`, there exists a family `F` of at most `κ ^ n` `(N, κ, d)`-integer boxes
covering all integer points `x` whose scaled vector `(4 * ε / √n) • x` lies in
`B_n(0, 2) ∩ I'([d])`. -/
theorem exists_integerBox_cover_ball_of_le {n d N : ℕ} (hdn : 2 * d ≤ n) (hN : 1 ≤ N)
    {κ₀ κ₁ ε κ : ℝ} (hκ₀0 : 0 < κ₀) (hκ₀1 : κ₀ < 1) (hε : 0 < ε)
    (hN_lo : (N : ℝ) ≤ κ₀ / (4 * ε)) (hN_hi : κ₀ / (4 * ε) ≤ 2 * (N : ℝ))
    (hκ_hi : κ₁ / (4 * ε) ≤ κ * (N : ℝ)) (hκ_base : 2 ^ 8 / κ₀ ^ 4 ≤ κ) :
    ∃ F : Finset (Finset (Fin n → ℤ)),
      (F.card : ℝ) ≤ κ ^ n ∧ (∀ B ∈ F, IsIntegerBox N κ d B) ∧
      ∀ x : Fin n → ℤ,
        ‖WithLp.toLp 2 (fun i : Fin n ↦ (4 * ε / Real.sqrt n) * (x i : ℝ))‖ ≤ 2 →
        (∀ i : Fin n, i.val < d →
          κ₀ / Real.sqrt n ≤ |(4 * ε / Real.sqrt n) * (x i : ℝ)| ∧
            |(4 * ε / Real.sqrt n) * (x i : ℝ)| ≤ κ₁ / Real.sqrt n) →
        ∃ B ∈ F, x ∈ B := by
  classical
  have hκ0_pow : κ₀ ^ 4 ≤ κ₀ := by
    have : κ₀ ^ 4 ≤ κ₀ ^ 1 := pow_le_pow_of_le_one hκ₀0.le hκ₀1.le (by omega)
    simpa using this
  have h256_κ : 256 / κ₀ ≤ κ := by
    have hκ_base' : (256 : ℝ) / κ₀ ^ 4 ≤ κ := by norm_num at hκ_base; exact hκ_base
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hκ0_pow).trans hκ_base'
  have hκ_ge256 : 256 ≤ κ :=
    (by rw [le_div_iff₀ hκ₀0]; linarith : (256 : ℝ) ≤ 256 / κ₀).trans h256_κ
  have hκ2 : 2 ≤ κ := by linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨{Finset.univ}, by simp, fun B hB ↦ ?_,
      fun x _ _ ↦ ⟨Finset.univ, by simp, Finset.mem_univ x⟩⟩
    rw [Finset.mem_singleton.mp hB]
    exact ⟨by simp, Fin.elim0, by ext y; simp [Subsingleton.elim y Fin.elim0],
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set r : ℕ := n - d
  have hr_pos : 0 < r := by omega
  have hdr : d ≤ r := by omega
  have hnr : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * r)
  set S_lin : ℕ := ⌊(12 / κ₀) * (r : ℝ)⌋₊
  let grid : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.range (S_lin + 1)
  let valid : Finset (Fin r → ℕ) := grid.filter fun m ↦
    ∑ j : Fin r, m j ≤ S_lin ∧
      ∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1) ≤ (128 / κ₀ ^ 2) * (r : ℝ)
  let boxOf : (Fin r → ℕ) → Finset (Fin n → ℤ) := fun m ↦
    Fintype.piFinset fun i : Fin n ↦
      if hi : i.val < d then symmIntAnnulus N κ
      else dyadicShell N (m ⟨i.val - d, by omega⟩)
  let F : Finset (Finset (Fin n → ℤ)) := valid.image boxOf
  have hF_card : (F.card : ℝ) ≤ κ ^ n := by
    set b : ℝ := κ₀ / 12; have hb_pos : 0 < b := by positivity
    set p : ℝ := (1 + b)⁻¹; have hp_pos : 0 < p := by positivity
    have hp_lt1 : p < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    set a : ℝ := 1 - p; have ha_pos : 0 < a := sub_pos.mpr hp_lt1
    have hgeo : ∑ k ∈ Finset.range (S_lin + 1), a * p ^ k ≤ 1 := by
      have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 - p) * p ^ k = 1 - p ^ M := fun M ↦ by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel (S_lin + 1)]; linarith [pow_nonneg hp_pos.le (S_lin + 1)]
    have hprod_lb : ∀ m ∈ valid, a ^ r * p ^ S_lin ≤ ∏ j : Fin r, (a * p ^ (m j)) :=
      fun m hm ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hp_pos.le hp_lt1.le (Finset.mem_filter.mp hm).2.1) (by positivity)
    have hsum_le1 : (valid.card : ℝ) * (a ^ r * p ^ S_lin) ≤ 1 := by
      calc (valid.card : ℝ) * (a ^ r * p ^ S_lin)
          ≤ ∑ m ∈ valid, ∏ j : Fin r, (a * p ^ (m j)) :=
            (by simp [Finset.sum_const, nsmul_eq_mul] : _ = _).le.trans
              (Finset.sum_le_sum hprod_lb)
        _ ≤ ∑ m ∈ grid, ∏ j : Fin r, (a * p ^ (m j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
        _ = (∑ k ∈ Finset.range (S_lin + 1), a * p ^ k) ^ r :=
            (Finset.sum_pow' (Finset.range (S_lin + 1)) (fun k ↦ a * p ^ k) r).symm
        _ ≤ 1 :=
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hgeo r).trans_eq
            (one_pow r)
    have ha_inv : a⁻¹ ≤ 13 / κ₀ := by
      have ha_eq : a = b / (1 + b) := by dsimp [a, p]; field_simp; ring
      rw [ha_eq, inv_div]; dsimp [b]; field_simp; linarith
    have hp_inv_S : (p⁻¹) ^ S_lin ≤ (3 : ℝ) ^ r := by
      have hp_inv : p⁻¹ = 1 + b := inv_inv (1 + b)
      have hbS : b * (S_lin : ℝ) ≤ (r : ℝ) := by
        have hfl : (S_lin : ℝ) ≤ (12 / κ₀) * (r : ℝ) := Nat.floor_le (by positivity)
        exact (mul_le_mul_of_nonneg_left hfl hb_pos.le).trans_eq
          (by dsimp [b]; field_simp [hκ₀0.ne'])
      calc (p⁻¹) ^ S_lin = (1 + b) ^ S_lin := by rw [hp_inv]
        _ ≤ (Real.exp b) ^ S_lin := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp b]) S_lin
        _ = Real.exp ((S_lin : ℝ) * b) := (Real.exp_nat_mul b S_lin).symm
        _ ≤ Real.exp (r : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ r := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (3 : ℝ) ^ r := pow_le_pow_left₀ (Real.exp_pos 1).le
            (Real.exp_one_lt_d9.le.trans (by norm_num)) r
    have hval_le : (valid.card : ℝ) ≤ (39 / κ₀) ^ r := by
      have hpos_ap : 0 < a ^ r * p ^ S_lin := by positivity
      have h1 : (valid.card : ℝ) ≤ (a⁻¹) ^ r * (p⁻¹) ^ S_lin := by
        rw [inv_pow, inv_pow, ← mul_inv, inv_eq_one_div, le_div_iff₀ hpos_ap]
        exact hsum_le1
      exact h1.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) ha_inv r) hp_inv_S
        (by positivity) (by positivity)).trans_eq (by rw [← mul_pow]; ring))
    have h39_le_κ : 39 / κ₀ ≤ κ :=
      (div_le_div_of_nonneg_right (by norm_num) hκ₀0.le).trans h256_κ
    exact (Nat.cast_le.mpr Finset.card_image_le).trans
      (hval_le.trans ((pow_le_pow_left₀ (by positivity) h39_le_κ r).trans
        (pow_le_pow_right₀ (by linarith) (Nat.sub_le n d))))
  have hB_box : ∀ B ∈ F, IsIntegerBox N κ d B := fun B hBF ↦ by
    rcases Finset.mem_image.mp hBF with ⟨m, hm_val, rfl⟩
    have hm_sum := (Finset.mem_filter.mp hm_val).2.2
    refine ⟨?_, _, rfl, fun i ↦ ?_, fun i hi ↦ by simp [hi]⟩
    · set μ : ℝ := 129 / κ₀ ^ 2; have hμ_pos : 0 < μ := by positivity
      have hsum4 : ∑ j : Fin r, (4 : ℝ) ^ (m j) ≤ μ * (r : ℝ) := by
        have hsplit : ∑ j : Fin r, (4 : ℝ) ^ (m j) =
            (r : ℝ) + ∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1) := by
          simp [Finset.sum_sub_distrib, add_sub_cancel]
        have h1_le : (1 : ℝ) ≤ 1 / κ₀ ^ 2 :=
          one_le_div (by positivity) |>.mpr (by nlinarith)
        rw [hsplit]; dsimp [μ]
        have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have h129 : (1 : ℝ) + 128 / κ₀ ^ 2 ≤ 129 / κ₀ ^ 2 := by
          have : 1 / κ₀ ^ 2 + 128 / κ₀ ^ 2 = 129 / κ₀ ^ 2 := by ring
          linarith
        nlinarith
      have hprod4 : ∏ j : Fin r, (4 : ℝ) ^ (m j) ≤ ((12 / κ₀) ^ r) ^ 2 := by
        have hexp_le : ∏ j : Fin r, ((4 : ℝ) ^ (m j) / μ) ≤ 1 := by
          calc ∏ j : Fin r, ((4 : ℝ) ^ (m j) / μ)
              ≤ ∏ j : Fin r, Real.exp ((4 : ℝ) ^ (m j) / μ - 1) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
                  linarith [Real.add_one_le_exp ((4 : ℝ) ^ (m j) / μ - 1)]
            _ = Real.exp (∑ j : Fin r, ((4 : ℝ) ^ (m j) / μ - 1)) := (Real.exp_sum _ _).symm
            _ ≤ 1 := Real.exp_le_one_iff.mpr (by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one, ← Finset.sum_div, sub_nonpos, div_le_iff₀ hμ_pos]
                linarith)
        have hmul_μ : ∏ j : Fin r, (4 : ℝ) ^ (m j) ≤ μ ^ r := by
          have hid : ∏ j : Fin r, (4 : ℝ) ^ (m j) =
              (∏ j : Fin r, ((4 : ℝ) ^ (m j) / μ)) * μ ^ r := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              div_mul_cancel₀ _ (pow_ne_zero r hμ_pos.ne')]
          rw [hid]; exact mul_le_of_le_one_left (by positivity) hexp_le
        have hμ144 : μ ≤ (12 / κ₀) ^ 2 := by
          dsimp [μ]; rw [div_pow]; gcongr; norm_num
        exact hmul_μ.trans ((pow_le_pow_left₀ hμ_pos.le hμ144 r).trans_eq
          (by rw [← pow_mul, mul_comm 2 r, pow_mul]))
      have hprod2 : ∏ j : Fin r, (2 : ℝ) ^ (m j) ≤ (12 / κ₀) ^ r := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [← Finset.prod_pow]; refine (?_ : _ = ∏ j : Fin r, (4 : ℝ) ^ (m j)).le.trans hprod4
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [← pow_mul, mul_comm (m j) 2, pow_mul]; norm_num
      simp only [boxOf, Fintype.card_piFinset, Nat.cast_prod]
      let e_sum : Fin d ⊕ Fin r ≃ Fin n :=
        (finSumFinEquiv.trans (finCongr (by omega : d + r = n)))
      rw [← e_sum.prod_comp, Fintype.prod_sum_type]
      have hd_prod : (∏ a : Fin d, ((if h : (e_sum (Sum.inl a)).val < d then symmIntAnnulus N κ
            else dyadicShell N (m ⟨(e_sum (Sum.inl a)).val - d, by omega⟩)).card : ℝ)) ≤
          (2 * κ * (N : ℝ)) ^ d := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun a _ ↦ ?_).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        have ha : (e_sum (Sum.inl a)).val < d := by simp [e_sum]
        simp only [ha, ↓reduceDIte]; exact (card_symmIntAnnulus_bounds hN hκ2).2
      have hr_prod : (∏ b_idx : Fin r, ((if h : (e_sum (Sum.inr b_idx)).val < d then
            symmIntAnnulus N κ else
            dyadicShell N (m ⟨(e_sum (Sum.inr b_idx)).val - d, by omega⟩)).card : ℝ)) ≤
          ((36 / κ₀) * (N : ℝ)) ^ r := by
        calc _ ≤ ∏ b_idx : Fin r, (3 * (2 : ℝ) ^ (m b_idx) * (N : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun b_idx _ ↦ by
                have hb_not : ¬((e_sum (Sum.inr b_idx)).val < d) := by simp [e_sum]
                simp only [hb_not, ↓reduceDIte]
                have hidx : (⟨(e_sum (Sum.inr b_idx)).val - d, by omega⟩ : Fin r) = b_idx := by
                  ext; simp [e_sum]
                rw [hidx]; exact (card_dyadicShell_bounds hN (m b_idx)).2
          _ = 3 ^ r * (∏ j : Fin r, (2 : ℝ) ^ (m j)) * (N : ℝ) ^ r := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ 3 ^ r * (12 / κ₀) ^ r * (N : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hprod2 (by positivity)) (by positivity)
          _ = ((36 / κ₀) * (N : ℝ)) ^ r := by rw [← mul_pow, ← mul_pow]; congr 1; ring
      have hcomb := mul_le_mul hd_prod hr_prod (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (by positivity)
      refine hcomb.trans ?_
      have h2d_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two hdr
      have h72_κ : 72 / κ₀ ≤ κ :=
        (div_le_div_of_nonneg_right (by norm_num) hκ₀0.le).trans h256_κ
      calc (2 * κ * (N : ℝ)) ^ d * ((36 / κ₀) * (N : ℝ)) ^ r
          = κ ^ d * ((N : ℝ) ^ d * (N : ℝ) ^ r) * ((2 : ℝ) ^ d * (36 / κ₀) ^ r) := by
            rw [mul_pow, mul_pow, mul_pow]; ring
        _ ≤ κ ^ d * (N : ℝ) ^ n * ((2 : ℝ) ^ r * (36 / κ₀) ^ r) := by
            rw [← pow_add, show d + r = n by omega]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2d_le (by positivity)) (by positivity)
        _ = κ ^ d * (72 / κ₀) ^ r * (N : ℝ) ^ n := by rw [← mul_pow]; ring
        _ ≤ κ ^ d * κ ^ r * (N : ℝ) ^ n := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h72_κ r)
              (by positivity)) (by positivity)
        _ = (κ * (N : ℝ)) ^ n := by rw [← pow_add, show d + r = n by omega, mul_pow]
    · split_ifs with hi
      · exact le_card_symmIntAnnulus hN hκ2
      · exact (card_dyadicShell_bounds hN _).1
  refine ⟨F, hF_card, hB_box, fun x hx_ball hx_ann ↦ ?_⟩
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  let m : Fin r → ℕ := fun j ↦ shellIdx N (x ⟨d + j.val, by omega⟩)
  have hsum_x_sq : 4 * ε ^ 2 * ∑ i : Fin n, (x i : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_ball 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have hrew : (∑ i : Fin n, ‖(4 * ε / Real.sqrt n) * (x i : ℝ)‖ ^ 2) =
        (16 * ε ^ 2 / (n : ℝ)) * ∑ i : Fin n, (x i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    rw [hrew, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hn_pos)] at hsq; linarith
  have hm_sum4 : ∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1) ≤ (128 / κ₀ ^ 2) * (r : ℝ) := by
    let emb : Fin r ↪ Fin n := ⟨fun j ↦ ⟨d + j.val, by omega⟩, fun j₁ j₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega⟩
    have hsub_sum : ∑ j : Fin r, (x (emb j) : ℝ) ^ 2 ≤ ∑ i : Fin n, (x i : ℝ) ^ 2 := by
      rw [← Finset.sum_map (s := Finset.univ) (e := emb) (f := fun i ↦ (x i : ℝ) ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hsh_sum : (∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1)) * (N : ℝ) ^ 2 ≤
        4 * ∑ i : Fin n, (x i : ℝ) ^ 2 := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun j _ ↦ (mem_dyadicShell_shellIdx hN (x (emb j))).2).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hsub_sum (by norm_num)))
    have hκ0_8 : κ₀ ≤ 8 * ε * (N : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 4 * ε)).mp hN_hi; linarith
    have hκ0_sq : κ₀ ^ 2 ≤ 64 * ε ^ 2 * (N : ℝ) ^ 2 :=
      (pow_le_pow_left₀ hκ₀0.le hκ0_8 2).trans_eq (by ring)
    have hsum_nn : 0 ≤ ∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hκ₀0)]
    calc (∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1)) * κ₀ ^ 2
        ≤ (∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1)) * (64 * ε ^ 2 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hκ0_sq hsum_nn
      _ = 64 * ε ^ 2 * ((∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1)) * (N : ℝ) ^ 2) := by ring
      _ ≤ 64 * ε ^ 2 * (4 * ∑ i : Fin n, (x i : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsh_sum (by positivity)
      _ = 64 * (4 * ε ^ 2 * ∑ i : Fin n, (x i : ℝ) ^ 2) := by ring
      _ ≤ 64 * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_x_sq (by norm_num)
      _ ≤ 128 * (r : ℝ) := by linarith
  have hm_lin : ∑ j : Fin r, m j ≤ S_lin := by
    refine Nat.le_floor ?_
    have hcs : ((∑ j : Fin r, m j : ℕ) : ℝ) ^ 2 ≤ ((12 / κ₀) * (r : ℝ)) ^ 2 := by
      calc ((∑ j : Fin r, m j : ℕ) : ℝ) ^ 2
          = (∑ j : Fin r, (1 : ℝ) * (m j : ℝ)) ^ 2 := by simp
        _ ≤ (∑ _j : Fin r, (1 : ℝ) ^ 2) * ∑ j : Fin r, (m j : ℝ) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ (r : ℝ) * ∑ j : Fin r, ((4 : ℝ) ^ (m j) - 1) := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ nat_sq_le_four_pow_sub_one (m j)) (Nat.cast_nonneg r)
        _ ≤ (r : ℝ) * ((128 / κ₀ ^ 2) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_sum4 (Nat.cast_nonneg r)
        _ ≤ ((12 / κ₀) * (r : ℝ)) ^ 2 := by
            rw [mul_pow, div_pow, show (12 : ℝ) ^ 2 = 144 by norm_num]
            have h128 : (128 : ℝ) / κ₀ ^ 2 ≤ 144 / κ₀ ^ 2 := by gcongr; norm_num
            nlinarith [sq_nonneg (r : ℝ)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hcs
  have hm_valid : m ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_,
      hm_lin, hm_sum4⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans hm_lin)
  refine ⟨boxOf m, Finset.mem_image_of_mem boxOf hm_valid,
    Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
  split_ifs with hi
  · rw [mem_symmIntAnnulus_iff]
    obtain ⟨hlo, hhi⟩ := hx_ann i hi
    have hfac_pos : 0 < 4 * ε / Real.sqrt n := by positivity
    rw [abs_mul, abs_of_pos hfac_pos] at hlo hhi
    have hlo' : κ₀ / (4 * ε) ≤ |(x i : ℝ)| := by
      have h1 : κ₀ / Real.sqrt n ≤ (4 * ε / Real.sqrt n) * |(x i : ℝ)| := hlo
      rw [div_le_iff₀ hsn_pos, div_mul_eq_mul_div, div_mul_cancel₀ _ hsn_pos.ne'] at h1
      exact (div_le_iff₀' (by positivity : 0 < 4 * ε)).mpr h1
    have hhi' : |(x i : ℝ)| ≤ κ₁ / (4 * ε) := by
      have h1 : (4 * ε / Real.sqrt n) * |(x i : ℝ)| ≤ κ₁ / Real.sqrt n := hhi
      rw [le_div_iff₀ hsn_pos, div_mul_eq_mul_div, div_mul_cancel₀ _ hsn_pos.ne'] at h1
      exact (le_div_iff₀' (by positivity : 0 < 4 * ε)).mpr h1
    refine ⟨?_, Int.le_floor.mpr (by simpa using hhi'.trans hκ_hi)⟩
    have hN_abs : (N : ℝ) ≤ |(x i : ℝ)| := hN_lo.trans hlo'
    exact_mod_cast hN_abs
  · have hm_eq : m ⟨i.val - d, by omega⟩ = shellIdx N (x i) := by
      dsimp [m]; congr 2; ext; dsimp; omega
    rw [hm_eq]
    exact (mem_dyadicShell_shellIdx hN (x i)).1

/-- **Subcube partition of an integer box intersected with a Euclidean ball
(`\label{lem:rmt-lcd-box-counting}`(b), general `0 < β`)**: any finite Cartesian box
`B = Fintype.piFinset S ⊆ Fin m → ℤ` intersected with `B_2^m(0, R)` can be covered by at most
`(11 * (1 + 1 / β)) ^ m` Cartesian sub-boxes `B' ⊆ B` of Euclidean diameter at most `β * R`. -/
theorem exists_subbox_cover_ball_of_pos {m : ℕ} (S : Fin m → Finset ℤ)
    {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    ∃ F : Finset (Finset (Fin m → ℤ)),
      (F.card : ℝ) ≤ (11 * (1 + 1 / β)) ^ m ∧
      (∀ B' ∈ F, B' ⊆ Fintype.piFinset S ∧
        (∃ S' : Fin m → Finset ℤ, B' = Fintype.piFinset S' ∧ ∀ i, S' i ⊆ S i) ∧
        ∀ x ∈ B', ∀ y ∈ B',
          ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ)) -
            WithLp.toLp 2 (fun i ↦ (y i : ℝ))‖ ≤ β * R) ∧
      ∀ x ∈ Fintype.piFinset S,
        ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ ≤ R → ∃ B' ∈ F, x ∈ B' := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨{Fintype.piFinset S}, by simp, fun B' hB' ↦ ?_,
      fun x hx _ ↦ ⟨_, by simp, hx⟩⟩
    rw [Finset.mem_singleton.mp hB']
    refine ⟨Subset.rfl, ⟨S, rfl, fun i ↦ i.elim0⟩, fun x _ y _ ↦ ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy; simp [mul_nonneg hβ.le hR.le]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
  set η : ℝ := β * R / Real.sqrt m
  have hη_pos : 0 < η := div_pos (mul_pos hβ hR) hsm_pos
  let cellOf : (Fin m → ℤ) → (Fin m → ℤ) := fun x i ↦ ⌊(x i : ℝ) / η⌋
  let B : Finset (Fin m → ℤ) := Fintype.piFinset S
  let B_ball : Finset (Fin m → ℤ) :=
    B.filter fun x ↦ ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ ≤ R
  let Q : Finset (Fin m → ℤ) := B_ball.image cellOf
  let subbox : (Fin m → ℤ) → Finset (Fin m → ℤ) := fun q ↦
    Fintype.piFinset fun i : Fin m ↦ (S i).filter fun z : ℤ ↦ ⌊(z : ℝ) / η⌋ = q i
  let F : Finset (Finset (Fin m → ℤ)) := Q.image subbox
  have hQ_sq : ∀ q ∈ Q, ∑ i : Fin m, (q i : ℝ) ^ 2 ≤ (2 / β ^ 2 + 2) * (m : ℝ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have hx_ball : ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ ≤ R := (Finset.mem_filter.mp hx).2
    have hsum_x : ∑ i : Fin m, (x i : ℝ) ^ 2 ≤ R ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_ball 2
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hterm (i : Fin m) : (cellOf x i : ℝ) ^ 2 ≤ 2 * ((x i : ℝ) / η) ^ 2 + 2 := by
      have hfl := Int.floor_le ((x i : ℝ) / η)
      have hlt := Int.lt_floor_add_one ((x i : ℝ) / η)
      have habs : |(cellOf x i : ℝ)| ≤ |(x i : ℝ) / η| + 1 := abs_le.mpr
        ⟨by linarith [neg_le_abs ((x i : ℝ) / η)],
          by linarith [le_abs_self ((x i : ℝ) / η)]⟩
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq1
      nlinarith [sq_nonneg (|(x i : ℝ) / η| - 1), sq_abs ((x i : ℝ) / η)]
    calc ∑ i : Fin m, (cellOf x i : ℝ) ^ 2
        ≤ ∑ i : Fin m, (2 * ((x i : ℝ) / η) ^ 2 + 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (2 / η ^ 2) * ∑ i : Fin m, (x i : ℝ) ^ 2 + 2 * (m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by ring
          · ring
      _ ≤ (2 / η ^ 2) * R ^ 2 + 2 * (m : ℝ) := by gcongr
      _ = (2 / β ^ 2 + 2) * (m : ℝ) := by
          dsimp [η]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          field_simp [hβ.ne', hR.ne']
  have hF_card : (F.card : ℝ) ≤ (11 * (1 + 1 / β)) ^ m := by
    have hA_pos : (0 : ℝ) < 2 / β ^ 2 + 2 := by positivity
    have hQ_card := card_int_sq_sum_le hA_pos Q (fun q hq ↦ (hQ_sq q hq).trans_eq (by simp))
    rw [Fintype.card_fin] at hQ_card
    have hbase : Real.sqrt (48 * (2 / β ^ 2 + 2) + 12) ≤ 11 * (1 + 1 / β) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : (48 * (2 / β ^ 2 + 2) + 12 : ℝ) = 96 / β ^ 2 + 108 := by ring
      have h2 : (11 * (1 + 1 / β)) ^ 2 = 121 / β ^ 2 + 242 / β + 121 := by ring
      rw [h1, h2]
      have hb1 : (0 : ℝ) < 242 / β := by positivity
      have hb2 : 96 / β ^ 2 ≤ 121 / β ^ 2 := by gcongr; norm_num
      linarith
    exact (Nat.cast_le.mpr Finset.card_image_le).trans
      (hQ_card.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase m))
  refine ⟨F, hF_card, fun B' hB' ↦ ?_, fun x hxB hx_ball ↦ ?_⟩
  · rcases Finset.mem_image.mp hB' with ⟨q, _, rfl⟩
    refine ⟨fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.filter_subset _ _ (Fintype.mem_piFinset.mp hx i),
      ⟨fun i ↦ (S i).filter fun z : ℤ ↦ ⌊(z : ℝ) / η⌋ = q i, rfl,
        fun i ↦ Finset.filter_subset _ _⟩, fun x hx y hy ↦ ?_⟩
    have hx_q (i : Fin m) : ⌊(x i : ℝ) / η⌋ = q i :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2
    have hy_q (i : Fin m) : ⌊(y i : ℝ) / η⌋ = q i :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
    have hsq_le : ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ)) -
        WithLp.toLp 2 (fun i ↦ (y i : ℝ))‖ ^ 2 ≤ (β * R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (i : Fin m) :
          ‖(WithLp.toLp 2 (fun i ↦ (x i : ℝ)) -
            WithLp.toLp 2 (fun i ↦ (y i : ℝ))) i‖ ^ 2 ≤ η ^ 2 := by
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hx1 := Int.floor_le ((x i : ℝ) / η)
        have hx2 := Int.lt_floor_add_one ((x i : ℝ) / η)
        have hy1 := Int.floor_le ((y i : ℝ) / η)
        have hy2 := Int.lt_floor_add_one ((y i : ℝ) / η)
        rw [hx_q i] at hx1 hx2; rw [hy_q i] at hy1 hy2
        have hdiff_div : |(x i : ℝ) / η - (y i : ℝ) / η| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hdiff : |(x i : ℝ) - (y i : ℝ)| ≤ η := by
          calc |(x i : ℝ) - (y i : ℝ)|
              = η * |(x i : ℝ) / η - (y i : ℝ) / η| := by
                rw [show (x i : ℝ) - (y i : ℝ) = η * ((x i : ℝ) / η - (y i : ℝ) / η) by
                  field_simp [hη_pos.ne'], abs_mul, abs_of_pos hη_pos]
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left hdiff_div hη_pos.le
            _ = η := mul_one η
        rw [← sq_abs ((x i : ℝ) - (y i : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      calc ∑ i : Fin m,
            ‖(WithLp.toLp 2 (fun i ↦ (x i : ℝ)) -
              WithLp.toLp 2 (fun i ↦ (y i : ℝ))) i‖ ^ 2
          ≤ ∑ _i : Fin m, η ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * η ^ 2 := by simp
        _ = (β * R) ^ 2 := by
            dsimp [η]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            field_simp [show (m : ℝ) ≠ 0 by positivity]
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hβ.le hR.le) hsq_le
  · have hx_mem : x ∈ B_ball := Finset.mem_filter.mpr ⟨hxB, hx_ball⟩
    refine ⟨subbox (cellOf x),
      Finset.mem_image_of_mem subbox (Finset.mem_image_of_mem cellOf hx_mem),
      Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hxB i, rfl⟩⟩

/-- **Subcube partition of an integer box intersected with a Euclidean ball
(`\label{lem:rmt-lcd-box-counting}`(b), `β ≤ 1`)**: when `0 < β ≤ 1`, the covering family has
cardinality at most `(22 / β) ^ m`. -/
theorem exists_subbox_cover_ball {m : ℕ} (S : Fin m → Finset ℤ)
    {R β : ℝ} (hR : 0 < R) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ F : Finset (Finset (Fin m → ℤ)),
      (F.card : ℝ) ≤ (22 / β) ^ m ∧
      (∀ B' ∈ F, B' ⊆ Fintype.piFinset S ∧
        (∃ S' : Fin m → Finset ℤ, B' = Fintype.piFinset S' ∧ ∀ i, S' i ⊆ S i) ∧
        ∀ x ∈ B', ∀ y ∈ B',
          ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ)) -
            WithLp.toLp 2 (fun i ↦ (y i : ℝ))‖ ≤ β * R) ∧
      ∀ x ∈ Fintype.piFinset S,
        ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ ≤ R → ∃ B' ∈ F, x ∈ B' := by
  obtain ⟨F, hcard, hprop, hcov⟩ := exists_subbox_cover_ball_of_pos S hR hβ0
  have hle : 11 * (1 + 1 / β) ≤ 22 / β := by
    have h1 : (1 : ℝ) ≤ 1 / β := (one_le_div hβ0).mpr hβ1
    have h2 : 11 * (1 + 1 / β) ≤ 11 * (1 / β + 1 / β) := by gcongr
    linarith [show (11 : ℝ) * (1 / β + 1 / β) = 22 / β by ring]
  exact ⟨F, hcard.trans (pow_le_pow_left₀ (by positivity) hle m), hprop, hcov⟩

/-! ### 3. `[Nontrivial]` positive and negative witnesses -/

/-- Positive and negative `[Nontrivial]` witnesses for `symmIntAnnulus` on `ℤ`:
`2 ∈ symmIntAnnulus 2 2` whereas `0 ∉ symmIntAnnulus 2 2`. -/
theorem symmIntAnnulus_nontrivial_witness :
    (2 : ℤ) ∈ symmIntAnnulus 2 2 ∧ (0 : ℤ) ∉ symmIntAnnulus 2 2 := by
  simp only [mem_symmIntAnnulus_iff]
  norm_num

/-- Positive and negative `[Nontrivial]` witnesses for `IsIntegerBox` on `Fin 2 → ℤ`:
`Fintype.piFinset ![symmIntAnnulus 2 4, Finset.Icc 1 2]` is a `(2, 4, 1)`-integer box,
whereas `∅` is not. -/
theorem isIntegerBox_nontrivial_witness :
    IsIntegerBox 2 4 1 (Fintype.piFinset ![symmIntAnnulus 2 4, Finset.Icc 1 2]) ∧
      ¬ IsIntegerBox 2 4 1 (∅ : Finset (Fin 2 → ℤ)) := by
  refine ⟨⟨?_, ![symmIntAnnulus 2 4, Finset.Icc 1 2], rfl,
    fun i ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · have hb : ((symmIntAnnulus 2 4).card : ℝ) ≤ 16 := by
      have h := (card_symmIntAnnulus_bounds (N := 2) (κ := 4) (by norm_num) (by norm_num)).2
      norm_num at h; exact_mod_cast h
    have hcard_icc : ((Finset.Icc (1 : ℤ) 2).card : ℝ) = 2 := by norm_num [Int.card_Icc]
    rw [Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hcard_icc]; norm_num; linarith
  · fin_cases i
    · exact le_card_symmIntAnnulus (N := 2) (κ := 4) (by norm_num) (by norm_num)
    · simp
  · fin_cases i
    · rfl
    · simp at hi
  · rintro ⟨_, S, hS, hcard, _⟩
    have hne : (Fintype.piFinset S).Nonempty :=
      ⟨fun i ↦ (S i).min' (Finset.card_pos.mp (by have := hcard i; omega)),
        Fintype.mem_piFinset.mpr fun i ↦ Finset.min'_mem _ _⟩
    rw [← hS] at hne
    exact Finset.not_nonempty_empty hne

end IntegerBoxCover

end ProbabilityTheory
