module

public import PaperLib.Probability.RandomMatrix.DysonIteration

/-!
# Geometric Outer-Shell Tail Bounds for the Discrete Dyson Semigroup

This module combines the high-probability weighted `L¹` bound (`prob_energy1_bounds_compl_le`),
weighted `L²` bound (`prob_energy2_upper_compl_le`), and unified two-phase De Giorgi `L² → L^∞`
iteration (`prob_degiorgi_linfty_compl_le`) to establish:

1. `idxBall_subset_spectralBall`: under bulk rigidity, every site in `idxBall i R_in` lies in
   the spectral ball `|z x - γ_i| ≤ (2 / bulkMinDensity κ') * (R_in / N)`.
2. `polyWeight_outer_sum_le_of_rigidity`: sharp outer-tail weighted `L¹` sum bound
   `∑_{y ∉ idxBall i R_out} polyWeight (γ_i) d (z y) ≤ (4 + 8 / κ') * (N * d)² / R_out`.
3. `prob_dysonProp_shell_tail_compl_le`: geometric outer-shell tail decay
   `∑_{y ∉ idxBall i R_out} dysonProp B h k₀ (k₀ + n) x y ≤ C_t * (R_in / R_out)` feeding
   `hshell` in `parabolic_oscillation_decay`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix BigOperators

namespace ProbabilityTheory

section DysonShellTail

/-- Under bulk rigidity (`N * δ ≤ R_in ≤ (κ'/2) * N`), every site `x ∈ idxBall i R_in` lies in
the spectral ball `|z x - γ_i| ≤ (2 / bulkMinDensity κ') * (R_in / N)`. -/
theorem idxBall_subset_spectralBall {κ' δ R_in : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 4 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ}
    (hR_top : R_in ≤ (κ' / 2) * (N : ℝ)) (hNδ : (N : ℝ) * δ ≤ R_in)
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) (hx : x ∈ idxBall i R_in) :
    |z x - semicircleClassicalLocation N i.rev| ≤
      (2 / bulkMinDensity κ') * (R_in / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hρ_le1 : bulkMinDensity κ' ≤ 1 :=
    (bulkMinDensity_le_inv_pi κ').trans (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi]))
  have hi1' : (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hi1, hκN]
  have hi2' : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hi2, hκN]
  rw [mem_idxBall] at hx
  have hR_nn : 0 ≤ R_in := (idxDist_nonneg x i).trans hx
  have hix_abs : |(i.val : ℝ) - (x.val : ℝ)| ≤ R_in := by
    rwa [abs_sub_comm, ← idxDist_def]
  have hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 := by
    linarith only [(abs_le.mp hix_abs).2, hi1, hR_top]
  have hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
    linarith only [(abs_le.mp hix_abs).1, hi2, hR_top]
  have hγ := (semicircleClassicalLocation_sub_bounds hκ' hκN hx1 hx2 hi1' hi2').2
  have hrx := hrig x hx1 hx2
  have htri : |z x - semicircleClassicalLocation N i.rev| ≤
      |z x - semicircleClassicalLocation N x.rev| +
      |semicircleClassicalLocation N x.rev - semicircleClassicalLocation N i.rev| := by
    have heq : z x - semicircleClassicalLocation N i.rev =
        (z x - semicircleClassicalLocation N x.rev) +
        (semicircleClassicalLocation N x.rev - semicircleClassicalLocation N i.rev) := by ring
    rw [heq]; exact abs_add_le _ _
  have h1 : idxDist x i / ((N : ℝ) * bulkMinDensity κ') ≤
      R_in / ((N : ℝ) * bulkMinDensity κ') :=
    div_le_div_of_nonneg_right hx (by positivity)
  have h2 : δ ≤ R_in / ((N : ℝ) * bulkMinDensity κ') := by
    have hδN : δ ≤ R_in / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [hNδ])
    have hmul : (N : ℝ) * bulkMinDensity κ' ≤ (N : ℝ) := by nlinarith only [hρ_le1, hN_pos]
    exact hδN.trans (div_le_div_of_nonneg_left hR_nn (by positivity) hmul)
  have heq : R_in / ((N : ℝ) * bulkMinDensity κ') + R_in / ((N : ℝ) * bulkMinDensity κ') =
      (2 / bulkMinDensity κ') * (R_in / (N : ℝ)) := by
    field_simp [hN_pos.ne', hρ_pos.ne']; ring
  linarith only [htri, hrx, hγ, h1, h2, heq]

/-- Sharp outer-tail weighted `L¹` sum bound for `polyWeight (γ_i) d (z y)` outside
`idxBall i R_out` under bulk rigidity. -/
theorem polyWeight_outer_sum_le_of_rigidity {κ' δ d R_out : ℝ}
    (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) {N : ℕ} (hκN : 16 ≤ κ' * (N : ℝ))
    {z : Fin N → ℝ} (hz : Monotone z) (hδ : δ ≤ κ' / 8) (hd : 0 < d)
    (hR1 : 1 ≤ R_out) (hRδ : 2 * (N : ℝ) * δ ≤ R_out) (hR_top : R_out ≤ (κ' / 8) * (N : ℝ))
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) :
    ∑ y ∈ Finset.univ \ idxBall i R_out,
      polyWeight (semicircleClassicalLocation N i.rev) d (z y) ≤
      (4 + 8 / κ') * ((N : ℝ) * d) ^ 2 / R_out := by
  have hκp : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκp.le
  have hκ4 : 4 ≤ κ' * (N : ℝ) := by linarith only [hκN]
  have hi1' : (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hi1, hκN]
  have hi2' : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hi2, hκN]
  have hR_pos : 0 < R_out := by linarith only [hR1]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev
  have hw_eq : ∀ u, polyWeight z₀ d u = (1 + ((u - z₀) / d) ^ 2)⁻¹ := fun _ ↦ rfl
  let S := Finset.univ \ idxBall i R_out
  let isBulk : Fin N → Prop :=
    fun y ↦ (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧ (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
  have hsplit : ∑ y ∈ S, polyWeight z₀ d (z y) =
      (∑ y ∈ S.filter isBulk, polyWeight z₀ d (z y)) +
      (∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y)) :=
    (Finset.sum_filter_add_sum_filter_not S isBulk _).symm
  let L : ℕ := Nat.floor R_out
  have hL_le : (L : ℝ) ≤ R_out := Nat.floor_le hR_pos.le
  have hL_gt : R_out < (L : ℝ) + 1 := Nat.lt_floor_add_one R_out
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hR1)
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hbulk : ∑ y ∈ S.filter isBulk, polyWeight z₀ d (z y) ≤
      4 * ((N : ℝ) * d) ^ 2 / R_out := by
    have hpt : ∀ y ∈ S.filter isBulk,
        polyWeight z₀ d (z y) ≤ ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ := fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, S, isBulk,
        mem_idxBall, not_le] at hy
      obtain ⟨hgt, hy1, hy2⟩ := hy
      have hdist_pos : 0 < idxDist i y := by rw [idxDist_comm]; exact lt_trans hR_pos hgt
      have hγ : Real.pi * idxDist y i / (N : ℝ) ≤ |semicircleClassicalLocation N y.rev - z₀| :=
        (semicircleClassicalLocation_sub_bounds hκ' hκ4 hy1 hy2 hi1' hi2').1
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h2d : 2 * (idxDist i y / (N : ℝ)) ≤ Real.pi * idxDist y i / (N : ℝ) := by
        rw [idxDist_comm y i, mul_div_assoc]
        nlinarith only [hpi, div_nonneg hdist_pos.le hN_pos.le]
      have hzy_rig := hrig y hy1 hy2
      have htri : |semicircleClassicalLocation N y.rev - z₀| ≤
          |z y - z₀| + |z y - semicircleClassicalLocation N y.rev| := by
        have heq : semicircleClassicalLocation N y.rev - z₀ =
            (z y - z₀) - (z y - semicircleClassicalLocation N y.rev) := by ring
        rw [heq]; exact abs_sub _ _
      have hδ_le : δ ≤ idxDist i y / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos, idxDist_comm]
        have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hrig i hi1' hi2')
        have hgt' : 2 * (N : ℝ) * δ < idxDist y i := lt_of_le_of_lt hRδ hgt
        nlinarith only [hgt', hδ0, hN_pos]
      have hgap : idxDist i y / (N : ℝ) ≤ |z y - z₀| := by
        linarith only [hγ, h2d, hzy_rig, htri, hδ_le]
      have hrat : idxDist i y / ((N : ℝ) * d) ≤ |(z y - z₀) / d| := by
        rw [abs_div, abs_of_pos hd, ← div_div, div_le_div_iff_of_pos_right hd]; exact hgap
      have hsq : (idxDist i y / ((N : ℝ) * d)) ^ 2 ≤ ((z y - z₀) / d) ^ 2 := by
        rw [← sq_abs ((z y - z₀) / d)]; exact pow_le_pow_left₀ (by positivity) hrat 2
      rw [hw_eq]
      calc (1 + ((z y - z₀) / d) ^ 2)⁻¹
          ≤ ((idxDist i y / ((N : ℝ) * d)) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith only [hsq])
        _ = ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ := by
            field_simp [hN_pos.ne', hd.ne', hdist_pos.ne']
    have hsub : S.filter isBulk ⊆
        Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (i.val : ℤ))) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, S, mem_idxBall,
        not_le] at hy ⊢
      have hdist_eq : idxDist y i = (Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) : ℝ) := by
        rw [idxDist_def, ← Int.cast_natCast (R := ℝ) y.val, ← Int.cast_natCast (R := ℝ) i.val,
          ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      have hlt_r : (L : ℝ) < (Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) : ℝ) :=
        hL_le.trans_lt (hdist_eq ▸ hy.1)
      exact_mod_cast hlt_r
    have hsum_le : ∑ y ∈ S.filter isBulk, polyWeight z₀ d (z y) ≤
        ((N : ℝ) * d) ^ 2 * (2 / (L : ℝ)) := by
      calc ∑ y ∈ S.filter isBulk, polyWeight z₀ d (z y)
          ≤ ∑ y ∈ S.filter isBulk, ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ y ∈ Finset.univ.filter
              (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (i.val : ℤ))),
              ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ = ((N : ℝ) * d) ^ 2 *
              ∑ y ∈ Finset.univ.filter
                (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (i.val : ℤ))),
                (idxDist i y ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ ((N : ℝ) * d) ^ 2 * (2 / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_idxDist_gt_le i L hL_pos) (by positivity)
    have hR_le_2L : R_out ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      linarith only [hL_gt, this]
    have h2L : 2 / (L : ℝ) ≤ 4 / R_out := by
      rw [div_le_div_iff₀ hL_rpos hR_pos]; linarith only [hR_le_2L]
    calc ∑ y ∈ S.filter isBulk, polyWeight z₀ d (z y)
        ≤ ((N : ℝ) * d) ^ 2 * (2 / (L : ℝ)) := hsum_le
      _ ≤ ((N : ℝ) * d) ^ 2 * (4 / R_out) := mul_le_mul_of_nonneg_left h2L (by positivity)
      _ = 4 * ((N : ℝ) * d) ^ 2 / R_out := by ring
  have hout : ∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y) ≤
      (8 / κ') * ((N : ℝ) * d) ^ 2 / R_out := by
    have hpt : ∀ y ∈ S.filter (fun y ↦ ¬ isBulk y),
        polyWeight z₀ d (z y) ≤ 64 * d ^ 2 / κ' ^ 2 := fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, S, isBulk] at hy
      have hgap := abs_sub_ge_of_bulk_edge hκ' hκN hz hδ hrig hi1 hi2 hy.2
      have hzi := hrig i hi1' hi2'
      have htri : |z i - z y| ≤ |z y - z₀| + |z i - z₀| := by
        have heq : z i - z y = (z i - z₀) - (z y - z₀) := by ring
        rw [heq]; linarith only [abs_sub (z i - z₀) (z y - z₀)]
      have hdist : κ' / 8 ≤ |z y - z₀| := by linarith only [hgap, hzi, htri, hδ]
      have hsq : (κ' / (8 * d)) ^ 2 ≤ ((z y - z₀) / d) ^ 2 := by
        rw [← sq_abs ((z y - z₀) / d), abs_div, abs_of_pos hd]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [show κ' / (8 * d) = (κ' / 8) / d by ring, div_le_div_iff_of_pos_right hd]
        exact hdist
      rw [hw_eq]
      calc (1 + ((z y - z₀) / d) ^ 2)⁻¹
          ≤ ((κ' / (8 * d)) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith only [hsq])
        _ = 64 * d ^ 2 / κ' ^ 2 := by field_simp [hd.ne', hκp.ne']; ring
    have hsum_N : ∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y) ≤
        64 * (N : ℝ) * d ^ 2 / κ' ^ 2 := by
      calc ∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y)
          ≤ ∑ _y ∈ S.filter (fun y ↦ ¬ isBulk y), (64 * d ^ 2 / κ' ^ 2) := Finset.sum_le_sum hpt
        _ = ((S.filter (fun y ↦ ¬ isBulk y)).card : ℝ) * (64 * d ^ 2 / κ' ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (64 * d ^ 2 / κ' ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (S.filter (fun y ↦ ¬ isBulk y)).card ≤ Fintype.card (Fin N) :=
              Finset.card_le_univ _
            simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr hc)
        _ = 64 * (N : ℝ) * d ^ 2 / κ' ^ 2 := by ring
    have hinvN : (1 : ℝ) / (N : ℝ) ≤ (κ' / 8) / R_out := by
      rw [div_le_div_iff₀ hN_pos hR_pos]; linarith only [hR_top]
    calc ∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y)
        ≤ 64 * (N : ℝ) * d ^ 2 / κ' ^ 2 := hsum_N
      _ = (64 / κ' ^ 2) * ((N : ℝ) * d) ^ 2 * ((1 : ℝ) / (N : ℝ)) := by
          field_simp [hN_pos.ne', hκp.ne']
      _ ≤ (64 / κ' ^ 2) * ((N : ℝ) * d) ^ 2 * ((κ' / 8) / R_out) :=
          mul_le_mul_of_nonneg_left hinvN (by positivity)
      _ = (8 / κ') * ((N : ℝ) * d) ^ 2 / R_out := by field_simp [hκp.ne', hR_pos.ne']; ring
  have hadd : 4 * ((N : ℝ) * d) ^ 2 / R_out + (8 / κ') * ((N : ℝ) * d) ^ 2 / R_out =
      (4 + 8 / κ') * ((N : ℝ) * d) ^ 2 / R_out := by ring
  linarith only [hsplit, hbulk, hout, hadd]

/-- Pointwise domination of the `E₁` and `E₂` step-expansion remainders and Chebyshev variance
numerators by `trunc_rem_and_var_le` at `w = d`, `M_v = 1`. -/
private lemma energy12_rem_var_le {N : ℕ} (hN : 1 ≤ N) {h d r_gap R_G : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hd : 0 < d) (hr : 0 < r_gap) (hRG : 0 ≤ R_G) :
    let B_det : ℝ := 5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    let Rem1 : ℝ :=
      (N : ℝ) * (4 * (1 * (1 : ℝ) + 0 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 +
        (1 : ℝ) * ((1 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (6 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (1 / d) * 1 * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
    let Rem2 : ℝ :=
      (N : ℝ) * (4 * (2 * (1 : ℝ) * 1 + 2 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 +
        (1 : ℝ) ^ 2 * ((2 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (14 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (84 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (2 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
    let P_rem : ℝ := 4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
      (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6
    let P_var : ℝ := 16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2
    Rem1 ≤ P_rem ∧ Rem2 ≤ P_rem ∧
    (((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * ((1 / d) * 1 / r_gap) ^ 2) ≤ P_var ∧
    (((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2) ≤ P_var := by
  intro B_det Rem1 Rem2 P_rem P_var
  obtain ⟨hRtr, hVtr⟩ := trunc_rem_and_var_le hN hh0 hh1 hd hr hRG zero_le_one
  have hB_nn : 0 ≤ B_det := by dsimp only [B_det]; positivity
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA1 : 0 ≤ 256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap) := by
    positivity
  have hA2 : 0 ≤ h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det) := by
    positivity
  have hA3 : 0 ≤ h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by positivity
  have hA4 : 0 ≤ (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by positivity
  have hRem1_le : Rem1 ≤ Rem2 := by
    dsimp only [Rem1, Rem2]
    refine mul_le_mul_of_nonneg_left ?_ hN_nn
    have h1 : 4 * (1 * (1 : ℝ) + 0 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 ≤
        4 * (2 * (1 : ℝ) * 1 + 2 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 := by
      have : 0 ≤ (h / r_gap ^ 2) ^ 2 := sq_nonneg _
      nlinarith only [this]
    have h2 : (1 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) ≤
        (2 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hd.le) hA1
    have h3 : (6 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) ≤
        (14 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg d)) hA2
    have h4 : (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 ≤
        (84 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 84) (pow_nonneg hd.le 3)) hA3
      linarith only [hmul, show (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 =
        (24 / d ^ 3) * (h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) by ring,
        show (84 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 =
        (84 / d ^ 3) * (h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) by ring]
    have h5 : 2 * (1 / d) * 1 * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 ≤
        2 * (2 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hd.le) hA4
      linarith only [hmul, show 2 * (1 / d) * 1 * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
        (2 / d) * ((R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring,
        show 2 * (2 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
        (8 / d) * ((R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring]
    linarith only [h1, h2, h3, h4, h5]
  have hRem2_le : Rem2 ≤ P_rem := by
    have hle_tr : Rem2 ≤ (N : ℝ) * (4 * (2 * (1 : ℝ) * 1 + 2 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 +
        (1 : ℝ) ^ 2 * ((4 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (4 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) := by
      dsimp only [Rem2]
      refine mul_le_mul_of_nonneg_left ?_ hN_nn
      have h2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hd.le) hA1
      have h3 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (14 : ℝ) ≤ 38) (sq_nonneg d)) hA2
      have h4 : (84 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 ≤
          (300 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num : (84 : ℝ) ≤ 300) (pow_nonneg hd.le 3)) hA3
        linarith only [hmul, show (84 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 =
          (84 / d ^ 3) * (h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) by ring,
          show (300 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 =
          (300 / d ^ 3) * (h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) by ring]
      have h5 : 2 * (2 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 ≤
          2 * (4 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) hd.le) hA4
        linarith only [hmul,
          show 2 * (2 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
            (8 / d) * ((R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring,
          show 2 * (4 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
            (16 / d) * ((R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring]
      linarith only [h2, h3, h4, h5]
    refine hle_tr.trans (hRtr.trans_eq ?_)
    dsimp only [P_rem]; ring
  have hV2_le : (((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2) ≤ P_var := by
    have hle : (((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
        8 * (N : ℝ) ^ 2 * ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2) ≤
        (((38 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
          8 * (N : ℝ) ^ 2 * ((4 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2) := by
      have ha : ((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 ≤ ((38 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by simpa only [one_pow, mul_one] using
            div_le_div_of_nonneg_right (by norm_num : (14 : ℝ) ≤ 38) (sq_nonneg d)) 2
      have hb : ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2 ≤ ((4 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right
            (by simpa only [one_pow, mul_one] using
              div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hd.le) hr.le) 2
      nlinarith only [ha, hb, sq_nonneg (N : ℝ)]
    refine hle.trans (hVtr.trans_eq ?_)
    dsimp only [P_var]; ring
  have hV1_le : (((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((1 / d) * 1 / r_gap) ^ 2) ≤ P_var := by
    refine le_trans ?_ hV2_le
    have ha : ((6 / d ^ 2) * (1 : ℝ)) ^ 2 ≤ ((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by simpa only [one_pow, mul_one] using
          div_le_div_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 14) (sq_nonneg d)) 2
    have hb : ((1 / d) * 1 / r_gap) ^ 2 ≤ ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right
          (by simpa only [one_pow, mul_one] using
            div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hd.le) hr.le) 2
    nlinarith only [ha, hb, sq_nonneg (N : ℝ)]
  exact ⟨hRem1_le.trans hRem2_le, hRem2_le, hV1_le, hV2_le⟩

/-- Probability combination helper for `prob_dysonProp_shell_tail_compl_le`. -/
private lemma shell_tail_prob_combine {N K L : ℕ}
    {h d r_gap R_G R_in R_out R q C_10 C_2base C_var C_h c_az1 c_az2 c_dg c_st
      lam_d1 lam_e1 V_cap1 lam_d2 lam_e2 V_cap2 err_h err_dg : ℝ}
    (hN_ge1 : (1 : ℝ) ≤ N) (hh0 : 0 < h) (hr : 0 < r_gap) (hRG : 0 ≤ R_G)
    (hRin_pos : 0 < R_in) (hRout_pos : 0 < R_out) (hR_pos : 0 < R) (hR_ge1 : 1 ≤ R)
    (hR_ge_Rin : R_in ≤ R) (hq_pos : 0 < q) (hinv_q_le : 1 / q ≤ (N : ℝ))
    (hC10_pos : 0 < C_10) (hC2base_pos : 0 < C_2base)
    (hcaz1_pos : 0 < c_az1) (hcaz2_pos : 0 < c_az2) (hcdg_pos : 0 < c_dg)
    (hCh_v1 : C_var / C_10 ^ 2 ≤ C_h) (hCh_v2 : C_var / C_2base ^ 2 ≤ C_h)
    (hCvar_eq : C_var = 3 * 16384 * (10 : ℝ) ^ 4)
    (hL_Pvar_le : (L : ℝ) * h ^ 2 * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 *
      (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2) ≤
      1024 * (10 : ℝ) ^ 4 * Real.sqrt h * (N : ℝ) ^ 6 * (1 + 1 / r_gap) ^ 2)
    (hVar1_bd : (((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((1 / d) * 1 / r_gap) ^ 2) ≤
      16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2)
    (hVar2_bd : (((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2) ≤
      16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2)
    (hlam_e1_eq : lam_e1 = C_10 * R * q / 4)
    (hlam_e2_eq : lam_e2 = C_2base * R * q ^ 2 / 4)
    (hlam1_rat : lam_d1 ^ 2 / (2 * V_cap1) = c_az1 * (R_in ^ 3 / R_out))
    (hlam2_rat : lam_d2 ^ 2 / (2 * V_cap2) = c_az2 * (R_in ^ 4 / R_out ^ 2))
    (hc_st_eq : c_st = min c_az1 (min c_az2 c_dg))
    (herr_eq : err_h = C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6)
    (herr_dg_le : err_dg ≤ err_h / 3)
    {Bad₁ Bad₂ Bad₃ : Set (Fin K → Fin N × Fin N → ℝ)}
    (hBad₁_prob : (dysonChainMeasure N K).real Bad₁ ≤
      2 * Real.exp (-(lam_d1 ^ 2) / (2 * V_cap1)) +
        ((L : ℝ) * h ^ 2 * (((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 +
          8 * (N : ℝ) ^ 2 * ((1 / d) * 1 / r_gap) ^ 2)) / lam_e1 ^ 2)
    (hBad₂_prob : (dysonChainMeasure N K).real Bad₂ ≤
      2 * Real.exp (-(lam_d2 ^ 2) / (2 * V_cap2)) +
        ((L : ℝ) * h ^ 2 * (((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
          8 * (N : ℝ) ^ 2 * ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2)) / lam_e2 ^ 2)
    (hBad₃_prob : (dysonChainMeasure N K).real Bad₃ ≤
      Real.exp (-c_dg * R ^ ((1 : ℝ) / 5)) + err_dg) :
    (dysonChainMeasure N K).real (Bad₁ ∪ Bad₂ ∪ Bad₃) ≤
      5 * Real.exp (-c_st *
        min (R_in ^ 3 / R_out) (min (R_in ^ 4 / R_out ^ 2) (R_in ^ ((1 : ℝ) / 5)))) + err_h := by
  set m_exp : ℝ := min (R_in ^ 3 / R_out) (min (R_in ^ 4 / R_out ^ 2) (R_in ^ ((1 : ℝ) / 5)))
  have hm_nn : 0 ≤ m_exp :=
    le_min (by positivity) (le_min (by positivity) (by positivity))
  have hCvar_nn : 0 ≤ C_var := by rw [hCvar_eq]; positivity
  have hCh_nn : 0 ≤ C_h := (by positivity : 0 ≤ C_var / C_10 ^ 2).trans hCh_v1
  have h1RG9 : (1 : ℝ) ≤ (1 + R_G) ^ 9 := one_le_pow₀ (by linarith only [hRG])
  have h1rg26 : (1 + 1 / r_gap) ^ 2 ≤ (1 + 1 / r_gap) ^ 6 :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have hChb1 : ((L : ℝ) * h ^ 2 * (((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((1 / d) * 1 / r_gap) ^ 2)) / lam_e1 ^ 2 ≤ err_h / 3 := by
    have hinv_e1 : 1 / lam_e1 ^ 2 ≤ (16 / C_10 ^ 2) * (N : ℝ) ^ 2 := by
      rw [hlam_e1_eq]
      calc 1 / (C_10 * R * q / 4) ^ 2 = (16 / C_10 ^ 2) * (1 / R) ^ 2 * (1 / q) ^ 2 := by
            field_simp [hC10_pos.ne', hR_pos.ne', hq_pos.ne']; ring
        _ ≤ (16 / C_10 ^ 2) * 1 ^ 2 * (N : ℝ) ^ 2 := by
            have h1R : (1 / R) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_one_of_le₀ hR_ge1 hR_pos.le) 2
            have hq2 : (1 / q) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_q_le 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1R (by positivity)) hq2
              (by positivity) (by positivity)
        _ = (16 / C_10 ^ 2) * (N : ℝ) ^ 2 := by ring
    have hN817 : (N : ℝ) ^ 8 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
    calc ((L : ℝ) * h ^ 2 * _) / lam_e1 ^ 2
        = ((L : ℝ) * h ^ 2 * _) * (1 / lam_e1 ^ 2) := by ring
      _ ≤ (1024 * (10 : ℝ) ^ 4 * Real.sqrt h * (N : ℝ) ^ 6 * (1 + 1 / r_gap) ^ 2) *
            ((16 / C_10 ^ 2) * (N : ℝ) ^ 2) :=
          mul_le_mul ((mul_le_mul_of_nonneg_left hVar1_bd (by positivity)).trans hL_Pvar_le)
            hinv_e1 (by positivity) (by positivity)
      _ = ((C_var / C_10 ^ 2) / 3) * Real.sqrt h * (N : ℝ) ^ 8 * (1 + 1 / r_gap) ^ 2 := by
          rw [hCvar_eq]; ring
      _ ≤ (C_h / 3) * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
          have hm1 := mul_le_mul (div_le_div_of_nonneg_right hCh_v1 (by norm_num : (0 : ℝ) ≤ 3))
            hN817 (by positivity) (by positivity)
          have hm2 := mul_le_mul hm1 h1rg26 (by positivity) (by positivity)
          have hm3 := hm2.trans (le_mul_of_one_le_right (by positivity) h1RG9)
          calc _ = ((C_var / C_10 ^ 2) / 3 * (N : ℝ) ^ 8 * (1 + 1 / r_gap) ^ 2) *
                Real.sqrt h := by ac_rfl
            _ ≤ ((C_h / 3) * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 * (1 + R_G) ^ 9) *
                Real.sqrt h := mul_le_mul_of_nonneg_right hm3 (Real.sqrt_nonneg h)
            _ = _ := by ac_rfl
      _ = err_h / 3 := by rw [herr_eq]; ring
  have hChb2 : ((L : ℝ) * h ^ 2 * (((14 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 +
      8 * (N : ℝ) ^ 2 * ((2 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2)) / lam_e2 ^ 2 ≤ err_h / 3 := by
    have hinv_e2 : 1 / lam_e2 ^ 2 ≤ (16 / C_2base ^ 2) * (N : ℝ) ^ 4 := by
      rw [hlam_e2_eq]
      calc 1 / (C_2base * R * q ^ 2 / 4) ^ 2 = (16 / C_2base ^ 2) * (1 / R) ^ 2 * (1 / q) ^ 4 := by
            field_simp [hC2base_pos.ne', hR_pos.ne', hq_pos.ne']; ring
        _ ≤ (16 / C_2base ^ 2) * 1 ^ 2 * (N : ℝ) ^ 4 := by
            have h1R : (1 / R) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_one_of_le₀ hR_ge1 hR_pos.le) 2
            have hq4 : (1 / q) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hinv_q_le 4
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1R (by positivity)) hq4
              (by positivity) (by positivity)
        _ = (16 / C_2base ^ 2) * (N : ℝ) ^ 4 := by ring
    have hN1017 : (N : ℝ) ^ 10 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
    calc ((L : ℝ) * h ^ 2 * _) / lam_e2 ^ 2
        = ((L : ℝ) * h ^ 2 * _) * (1 / lam_e2 ^ 2) := by ring
      _ ≤ (1024 * (10 : ℝ) ^ 4 * Real.sqrt h * (N : ℝ) ^ 6 * (1 + 1 / r_gap) ^ 2) *
            ((16 / C_2base ^ 2) * (N : ℝ) ^ 4) :=
          mul_le_mul ((mul_le_mul_of_nonneg_left hVar2_bd (by positivity)).trans hL_Pvar_le)
            hinv_e2 (by positivity) (by positivity)
      _ = ((C_var / C_2base ^ 2) / 3) * Real.sqrt h * (N : ℝ) ^ 10 * (1 + 1 / r_gap) ^ 2 := by
          rw [hCvar_eq]; ring
      _ ≤ (C_h / 3) * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
          have hm1 := mul_le_mul (div_le_div_of_nonneg_right hCh_v2 (by norm_num : (0 : ℝ) ≤ 3))
            hN1017 (by positivity) (by positivity)
          have hm2 := mul_le_mul hm1 h1rg26 (by positivity) (by positivity)
          have hm3 := hm2.trans (le_mul_of_one_le_right (by positivity) h1RG9)
          calc _ = ((C_var / C_2base ^ 2) / 3 * (N : ℝ) ^ 10 * (1 + 1 / r_gap) ^ 2) *
                Real.sqrt h := by ac_rfl
            _ ≤ ((C_h / 3) * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 * (1 + R_G) ^ 9) *
                Real.sqrt h := mul_le_mul_of_nonneg_right hm3 (Real.sqrt_nonneg h)
            _ = _ := by ac_rfl
      _ = err_h / 3 := by rw [herr_eq]; ring
  have hexp1 : Real.exp (-(lam_d1 ^ 2) / (2 * V_cap1)) ≤ Real.exp (-c_st * m_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hc : c_st ≤ c_az1 := hc_st_eq ▸ min_le_left _ _
    have hm : m_exp ≤ R_in ^ 3 / R_out := min_le_left _ _
    have hmul : c_st * m_exp ≤ c_az1 * (R_in ^ 3 / R_out) :=
      mul_le_mul hc hm hm_nn hcaz1_pos.le
    rw [neg_div, hlam1_rat]; linarith only [hmul]
  have hexp2 : Real.exp (-(lam_d2 ^ 2) / (2 * V_cap2)) ≤ Real.exp (-c_st * m_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hc : c_st ≤ c_az2 := hc_st_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hm : m_exp ≤ R_in ^ 4 / R_out ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : c_st * m_exp ≤ c_az2 * (R_in ^ 4 / R_out ^ 2) :=
      mul_le_mul hc hm hm_nn hcaz2_pos.le
    rw [neg_div, hlam2_rat]; linarith only [hmul]
  have hexp3 : Real.exp (-c_dg * R ^ ((1 : ℝ) / 5)) ≤ Real.exp (-c_st * m_exp) := by
    refine Real.exp_le_exp.mpr ?_
    have hc : c_st ≤ c_dg := hc_st_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hm : m_exp ≤ R ^ ((1 : ℝ) / 5) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans
        (Real.rpow_le_rpow hRin_pos.le hR_ge_Rin (by norm_num))
    have hmul : c_st * m_exp ≤ c_dg * R ^ ((1 : ℝ) / 5) :=
      mul_le_mul hc hm hm_nn hcdg_pos.le
    linarith only [hmul]
  have hu1 := measureReal_union_le (μ := dysonChainMeasure N K) (Bad₁ ∪ Bad₂) Bad₃
  have hu2 := measureReal_union_le (μ := dysonChainMeasure N K) Bad₁ Bad₂
  linarith only [hu1, hu2, hBad₁_prob, hBad₂_prob, hBad₃_prob,
    hChb1, hChb2, herr_dg_le, hexp1, hexp2, hexp3]

/-- Deterministic shell-tail conclusion helper for `prob_dysonProp_shell_tail_compl_le`. -/
private lemma shell_tail_det_conclusion {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    {κ' h δ_rig r_gap R_G R_in R_out r_inf d R q c_r C_10 C_20 C_E1_raw C_E2_raw V₀_thr C_t : ℝ}
    (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hκN16 : 16 ≤ κ' * (N : ℝ))
    (hh0 : 0 < h) (hδκ : δ_rig ≤ κ' / 32) (hr : 0 < r_gap)
    (hRin_pos : 0 < R_in) (hRin_out : 8 * R_in ≤ R_out) (hRout_ge8 : 8 ≤ R_out)
    (hRout_top : R_out ≤ (κ' / 8) * (N : ℝ))
    (hr_inf_pos : 0 < r_inf) (hr_inf_eq : r_inf = (2 / bulkMinDensity κ') * (R_in / (N : ℝ)))
    (hd_eq : d = 8 * r_inf) (hR_pos : 0 < R)
    (hR_eq : R = c_r * R_in) (hNd_eq : (N : ℝ) * d = 8 * R)
    (hq_eq : q = R_in / R_out) (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    (hLh_hi : (L : ℝ) * h ≤ 4 * r_inf)
    (hNδ_le_Rin : (N : ℝ) * δ_rig ≤ R_in) (h2Nδ_Rout : 2 * (N : ℝ) * δ_rig ≤ R_out)
    (hC10_eq : C_10 = 64 * (4 + 8 / κ') * c_r)
    (hC20_eq : C_20 = 4096 * (4 + 8 / κ') * c_r ^ 3)
    (hV₀_pos : 0 < V₀_thr) (hCt_ge1 : 1 ≤ C_t)
    (hCt_sq_4 : 4 * C_E2_raw ≤ C_t ^ 2) (hCt_sq_16 : 16 * C_E2_raw / V₀_thr ≤ C_t ^ 2)
    (hCE1_pos : 0 < C_E1_raw) (hCE2_pos : 0 < C_E2_raw)
    (x₀ : Fin N → ℝ) (i : Fin N)
    (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1) (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (g : Fin K → Fin N × Fin N → ℝ)
    (htraj : dysonGoodTraj k₀ L hkL (1 - Real.exp (-h)) x₀ κ' δ_rig r_gap R_G g)
    (hE1_imp :
      let z := fun m ↦ dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ (k₀ + m)
      let f₀ : Fin N → ℝ := fun y ↦ if y ∈ Finset.univ \ idxBall i R_out then 1 else 0
      let v := fun m ↦ dysonProp (fun j ↦ dysonRate
        (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀
      (∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z 0 y) * v 0 y ≤
        C_10 * R * q) →
      ∀ m ≤ L, ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z m y) * v m y ≤
        C_E1_raw * R * q)
    (hE2_imp :
      let z := fun m ↦ dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ (k₀ + m)
      let f₀ : Fin N → ℝ := fun y ↦ if y ∈ Finset.univ \ idxBall i R_out then 1 else 0
      let v := fun m ↦ dysonProp (fun j ↦ dysonRate
        (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀
      (∀ m < L, ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z m y) * v m y ≤
        C_E1_raw * R * q) →
      (∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z 0 y) ^ 2 * v 0 y ^ 2 ≤
        C_20 * R * q ^ 2) →
      ∀ m ≤ L, ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z m y) ^ 2 *
        v m y ^ 2 ≤ C_E2_raw * R * q ^ 2)
    (hDG_imp :
      let z := fun m ↦ dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ (k₀ + m)
      let f₀ : Fin N → ℝ := fun y ↦ if y ∈ Finset.univ \ idxBall i R_out then 1 else 0
      let v := fun m ↦ dysonProp (fun j ↦ dysonRate
        (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀
      (∀ m < L, ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z m y) *
        max (v m y - 0) 0 ≤ C_E1_raw * (R * (C_t * q))) →
      (∀ m < L, ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦
        |z m y - semicircleClassicalLocation N i.rev| ≤ 2 * r_inf),
        max (v m y - 0) 0 ^ 2 ≤ 1 * ((C_t * q) ^ 2 * R)) →
      (∑ m ∈ Finset.range L, h * ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦
        |z m y - semicircleClassicalLocation N i.rev| ≤ 2 * r_inf),
        max (v m y - 0) 0 ^ 2 ≤ V₀_thr * ((C_t * q) ^ 2 * R * r_inf)) →
      ∀ n, L / 2 ≤ n → n ≤ L → ∀ x : Fin N,
        |z n x - semicircleClassicalLocation N i.rev| ≤ r_inf → v n x ≤ 0 + C_t * q) :
    ∀ n, L / 2 ≤ n → n ≤ L → ∀ x ∈ idxBall i R_in,
      ∑ y ∈ Finset.univ \ idxBall i R_out,
        dysonProp (fun j ↦ dysonRate (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j))
          h k₀ (k₀ + n) x y ≤ C_t * (R_in / R_out) := by
  intro n hn1 hn2 x hx
  have hκp : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith only [hκN16]) hκp.le
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hRout_pos : 0 < R_out := by linarith only [hRout_ge8]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev
  let f₀ : Fin N → ℝ := fun y ↦ if y ∈ Finset.univ \ idxBall i R_out then 1 else 0
  let z (m : ℕ) := dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ (k₀ + m)
  let v (m : ℕ) := dysonProp (fun j ↦ dysonRate
    (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀
  obtain ⟨hgap_all, _, hrig_all, _⟩ := (dysonGoodTraj_def _ _ _ _ _ _ _ _ _ _).mp htraj
  have hz_mono : ∀ m ≤ L, Monotone (z m) := fun m hm a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · linarith only [hr, hgap_all m hm a b hlt]
  have hrig_half : ∀ m ≤ L, ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z m a - semicircleClassicalLocation N a.rev| ≤ δ_rig := fun m hm a ha1 ha2 ↦
    hrig_all m hm a (by linarith only [ha1, hκN16]) (by linarith only [ha2, hκN16])
  have hv0 : v 0 = f₀ := by
    dsimp only [v]; rw [Nat.add_zero, dysonProp_self, Matrix.one_mulVec]
  have hv_nn : ∀ m y, 0 ≤ v m y := fun m y ↦ by
    dsimp only [v]; rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg
      (dysonProp_nonneg hh0.le (fun j p q ↦ dysonRate_nonneg _ p q) k₀ (k₀ + m) y b) ?_
    dsimp only [f₀]; split_ifs <;> norm_num
  have hE1_init : ∑ y : Fin N, polyWeight z₀ d (z 0 y) * v 0 y ≤ C_10 * R * q := by
    have hsum_eq : ∑ y : Fin N, polyWeight z₀ d (z 0 y) * v 0 y =
        ∑ y ∈ Finset.univ \ idxBall i R_out, polyWeight z₀ d (z 0 y) := by
      calc ∑ y : Fin N, polyWeight z₀ d (z 0 y) * v 0 y
          = ∑ y : Fin N, if y ∈ Finset.univ \ idxBall i R_out then
              polyWeight z₀ d (z 0 y) else 0 := by
            rw [hv0]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            dsimp only [f₀]; split_ifs <;> ring
        _ = ∑ y ∈ Finset.univ \ idxBall i R_out, polyWeight z₀ d (z 0 y) :=
            (Finset.sum_ite_mem Finset.univ (Finset.univ \ idxBall i R_out) _).trans
              (by rw [Finset.univ_inter])
    rw [hsum_eq]
    have hout := polyWeight_outer_sum_le_of_rigidity hκ' hκN16 (hz_mono 0 (Nat.zero_le L))
      (by linarith only [hδκ, hκp]) hd_pos (by linarith only [hRout_ge8]) h2Nδ_Rout hRout_top
      (hrig_half 0 (Nat.zero_le L)) hi1 hi2
    refine hout.trans_eq ?_
    rw [hNd_eq, hC10_eq, hq_eq]
    calc (4 + 8 / κ') * (8 * R) ^ 2 / R_out
        = 64 * (4 + 8 / κ') * R * (R / R_out) := by ring
      _ = 64 * (4 + 8 / κ') * R * ((c_r * R_in) / R_out) := by rw [hR_eq]
      _ = 64 * (4 + 8 / κ') * c_r * R * (R_in / R_out) := by ring
  have hE1_all : ∀ m < L, ∑ y : Fin N, polyWeight z₀ d (z m y) * v m y ≤ C_E1_raw * R * q :=
    fun m hm ↦ hE1_imp hE1_init m (Nat.le_of_lt hm)
  have hE2_init : ∑ y : Fin N, polyWeight z₀ d (z 0 y) ^ 2 * v 0 y ^ 2 ≤ C_20 * R * q ^ 2 := by
    have hsum_eq : ∑ y : Fin N, polyWeight z₀ d (z 0 y) ^ 2 * v 0 y ^ 2 =
        ∑ y ∈ Finset.univ \ idxBall i R_out, polyWeight z₀ d (z 0 y) ^ 2 := by
      calc ∑ y : Fin N, polyWeight z₀ d (z 0 y) ^ 2 * v 0 y ^ 2
          = ∑ y : Fin N, if y ∈ Finset.univ \ idxBall i R_out then
              polyWeight z₀ d (z 0 y) ^ 2 else 0 := by
            rw [hv0]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            dsimp only [f₀]; split_ifs <;> ring
        _ = ∑ y ∈ Finset.univ \ idxBall i R_out, polyWeight z₀ d (z 0 y) ^ 2 :=
            (Finset.sum_ite_mem Finset.univ (Finset.univ \ idxBall i R_out) _).trans
              (by rw [Finset.univ_inter])
    rw [hsum_eq]
    have hpt : ∀ y ∈ Finset.univ \ idxBall i R_out,
        polyWeight z₀ d (z 0 y) ^ 2 ≤ (((N : ℝ) * d) ^ 2 / R_out ^ 2) * polyWeight z₀ d (z 0 y) :=
      fun y hy ↦ by
        have hw_le := polyWeight_le_of_not_mem_idxBall hκ' hκN16 (hz_mono 0 (Nat.zero_le L))
          (by linarith only [hδκ, hκp]) hd_pos hRout_pos.le h2Nδ_Rout hRout_top
          (hrig_half 0 (Nat.zero_le L)) hi1 hi2 (Finset.mem_sdiff.mp hy).2
        have hw_le2 : polyWeight z₀ d (z 0 y) ≤ ((N : ℝ) * d) ^ 2 / R_out ^ 2 :=
          hw_le.trans (by
            calc (1 + (R_out / ((N : ℝ) * d)) ^ 2)⁻¹
                ≤ ((R_out / ((N : ℝ) * d)) ^ 2)⁻¹ :=
                  inv_anti₀ (by positivity) (by linarith only [sq_nonneg (R_out / ((N : ℝ) * d))])
              _ = ((N : ℝ) * d) ^ 2 / R_out ^ 2 := by
                  field_simp [hN_pos.ne', hd_pos.ne', hRout_pos.ne'])
        rw [sq]; exact mul_le_mul_of_nonneg_right hw_le2 (polyWeight_pos z₀ d _).le
    have hout := polyWeight_outer_sum_le_of_rigidity hκ' hκN16 (hz_mono 0 (Nat.zero_le L))
      (by linarith only [hδκ, hκp]) hd_pos (by linarith only [hRout_ge8]) h2Nδ_Rout hRout_top
      (hrig_half 0 (Nat.zero_le L)) hi1 hi2
    calc ∑ y ∈ Finset.univ \ idxBall i R_out, polyWeight z₀ d (z 0 y) ^ 2
        ≤ ∑ y ∈ Finset.univ \ idxBall i R_out,
            (((N : ℝ) * d) ^ 2 / R_out ^ 2) * polyWeight z₀ d (z 0 y) := Finset.sum_le_sum hpt
      _ = (((N : ℝ) * d) ^ 2 / R_out ^ 2) *
            ∑ y ∈ Finset.univ \ idxBall i R_out, polyWeight z₀ d (z 0 y) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((N : ℝ) * d) ^ 2 / R_out ^ 2) * ((4 + 8 / κ') * ((N : ℝ) * d) ^ 2 / R_out) :=
          mul_le_mul_of_nonneg_left hout (by positivity)
      _ = C_20 * R * q ^ 3 := by
          rw [hNd_eq, hC20_eq, hq_eq]
          calc ((8 * R) ^ 2 / R_out ^ 2) * ((4 + 8 / κ') * (8 * R) ^ 2 / R_out)
              = 4096 * (4 + 8 / κ') * R * (R / R_out) ^ 3 := by ring
            _ = 4096 * (4 + 8 / κ') * R * ((c_r * R_in) / R_out) ^ 3 := by rw [hR_eq]
            _ = 4096 * (4 + 8 / κ') * c_r ^ 3 * R * (R_in / R_out) ^ 3 := by ring
      _ ≤ C_20 * R * q ^ 2 := by
          have hq32 : q ^ 3 ≤ q ^ 2 := by
            rw [show q ^ 3 = q ^ 2 * q by ring]
            exact mul_le_of_le_one_right (sq_nonneg q) hq_le1
          have hC20_nn : 0 ≤ C_20 := by
            rw [hC20_eq]
            have hc_nn : 0 ≤ c_r := by nlinarith only [hR_eq, hR_pos, hRin_pos]
            positivity
          exact mul_le_mul_of_nonneg_left hq32 (by positivity)
  have hE2_all : ∀ m < L, ∑ y : Fin N, polyWeight z₀ d (z m y) ^ 2 * v m y ^ 2 ≤
      C_E2_raw * R * q ^ 2 := fun m hm ↦ hE2_imp hE1_all hE2_init m (Nat.le_of_lt hm)
  have hloc_L2 : ∀ m < L,
      ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ |z m y - z₀| ≤ 2 * r_inf),
        max (v m y - 0) 0 ^ 2 ≤ 4 * C_E2_raw * R * q ^ 2 := fun m hm ↦ by
    have hpt : ∀ y ∈ Finset.univ.filter (fun y : Fin N ↦ |z m y - z₀| ≤ 2 * r_inf),
        max (v m y - 0) 0 ^ 2 ≤ 4 * (polyWeight z₀ d (z m y) ^ 2 * v m y ^ 2) := fun y hy ↦ by
      have habs : |z m y - z₀| ≤ 2 * r_inf := (Finset.mem_filter.mp hy).2
      have hdiv : ((z m y - z₀) / d) ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs ((z m y - z₀) / d), abs_div, abs_of_pos hd_pos]
        have hle : |z m y - z₀| / d ≤ 1 / 4 := by
          rw [div_le_iff₀ hd_pos, hd_eq]; linarith only [habs]
        exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by norm_num)
      have hw_ge : (1 / 2 : ℝ) ≤ polyWeight z₀ d (z m y) := by
        change (1 / 2 : ℝ) ≤ (1 + ((z m y - z₀) / d) ^ 2)⁻¹
        rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith only [hdiv]
      have hw2_ge : (1 / 4 : ℝ) ≤ polyWeight z₀ d (z m y) ^ 2 := by nlinarith only [hw_ge]
      rw [sub_zero, max_eq_left (hv_nn m y)]
      nlinarith only [hw2_ge, sq_nonneg (v m y)]
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ |z m y - z₀| ≤ 2 * r_inf),
          max (v m y - 0) 0 ^ 2
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ |z m y - z₀| ≤ 2 * r_inf),
            4 * (polyWeight z₀ d (z m y) ^ 2 * v m y ^ 2) := Finset.sum_le_sum hpt
      _ ≤ ∑ y : Fin N, 4 * (polyWeight z₀ d (z m y) ^ 2 * v m y ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = 4 * ∑ y : Fin N, polyWeight z₀ d (z m y) ^ 2 * v m y ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (C_E2_raw * R * q ^ 2) := mul_le_mul_of_nonneg_left (hE2_all m hm) (by norm_num)
      _ = 4 * C_E2_raw * R * q ^ 2 := by ring
  have hDG_E1 : ∀ m < L, ∑ y : Fin N, polyWeight z₀ d (z m y) * max (v m y - 0) 0 ≤
      C_E1_raw * (R * (C_t * q)) := fun m hm ↦ by
    have heq : ∑ y : Fin N, polyWeight z₀ d (z m y) * max (v m y - 0) 0 =
        ∑ y : Fin N, polyWeight z₀ d (z m y) * v m y :=
      Finset.sum_congr rfl fun y _ ↦ by rw [sub_zero, max_eq_left (hv_nn m y)]
    rw [heq]
    calc ∑ y : Fin N, polyWeight z₀ d (z m y) * v m y ≤ C_E1_raw * R * q := hE1_all m hm
      _ ≤ C_E1_raw * R * (C_t * q) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hCt_ge1, hq_pos]) (by positivity)
      _ = C_E1_raw * (R * (C_t * q)) := by ring
  have hDG_S0 : ∀ m < L,
      ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ |z m y - z₀| ≤ 2 * r_inf),
        max (v m y - 0) 0 ^ 2 ≤ 1 * ((C_t * q) ^ 2 * R) := fun m hm ↦ by
    calc _ ≤ 4 * C_E2_raw * R * q ^ 2 := hloc_L2 m hm
      _ ≤ C_t ^ 2 * R * q ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCt_sq_4 hR_pos.le) (sq_nonneg q)
      _ = 1 * ((C_t * q) ^ 2 * R) := by ring
  have hDG_I0 : ∑ m ∈ Finset.range L, h *
      (∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ |z m y - z₀| ≤ 2 * r_inf),
        max (v m y - 0) 0 ^ 2) ≤ V₀_thr * ((C_t * q) ^ 2 * R * r_inf) := by
    calc ∑ m ∈ Finset.range L, h * _
        ≤ ∑ _m ∈ Finset.range L, h * (4 * C_E2_raw * R * q ^ 2) :=
          Finset.sum_le_sum fun m hm ↦
            mul_le_mul_of_nonneg_left (hloc_L2 m (Finset.mem_range.mp hm)) hh0.le
      _ = ((L : ℝ) * h) * (4 * C_E2_raw * R * q ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (4 * r_inf) * (4 * C_E2_raw * R * q ^ 2) :=
          mul_le_mul_of_nonneg_right hLh_hi (by positivity)
      _ = V₀_thr * ((16 * C_E2_raw / V₀_thr) * q ^ 2 * R * r_inf) := by
          field_simp [hV₀_pos.ne']; ring
      _ ≤ V₀_thr * (C_t ^ 2 * q ^ 2 * R * r_inf) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCt_sq_16 (sq_nonneg q)) hR_pos.le) hr_inf_pos.le)
            hV₀_pos.le
      _ = V₀_thr * ((C_t * q) ^ 2 * R * r_inf) := by ring
  have hDG_out := hDG_imp hDG_E1 hDG_S0 hDG_I0
  have hx_spec : |z n x - z₀| ≤ r_inf := by
    rw [hr_inf_eq]
    exact idxBall_subset_spectralBall hκ' (by linarith only [hκN16])
      (by nlinarith only [hRin_out, hRout_top, hκp, hN_pos]) hNδ_le_Rin (hrig_half n hn2)
      hi1 hi2 hx
  have hv_le : v n x ≤ 0 + C_t * q := hDG_out n hn1 hn2 x hx_spec
  have hv_eq : v n x = ∑ y ∈ Finset.univ \ idxBall i R_out,
      dysonProp (fun j ↦ dysonRate (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j))
        h k₀ (k₀ + n) x y := by
    dsimp only [v, f₀]
    rw [Matrix.mulVec, dotProduct]
    calc ∑ y : Fin N, dysonProp (fun j ↦ dysonRate
            (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + n) x y *
            (if y ∈ Finset.univ \ idxBall i R_out then 1 else 0)
        = ∑ y : Fin N, if y ∈ Finset.univ \ idxBall i R_out then
            dysonProp (fun j ↦ dysonRate
              (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + n) x y else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
      _ = ∑ y ∈ Finset.univ \ idxBall i R_out, dysonProp (fun j ↦ dysonRate
            (dysonChain (1 - Real.exp (-h)) (extendNoise g) x₀ j)) h k₀ (k₀ + n) x y :=
          (Finset.sum_ite_mem Finset.univ (Finset.univ \ idxBall i R_out) _).trans
            (by rw [Finset.univ_inter])
  rw [← hv_eq, ← hq_eq]
  linarith only [hv_le]

/-- Step-1 energy and variance cap helper for `prob_dysonProp_shell_tail_compl_le`. -/
private lemma shell_tail_energy1_caps {N L : ℕ}
    {h d r_inf r_gap R_G R q C_w C_10 C_h C_E1_raw E₀ lam_d1 lam_e1 V_cap1 rem1 : ℝ}
    (hN_ge1 : (1 : ℝ) ≤ N) (hh0 : 0 < h) (hd_pos : 0 < d) (hr : 0 < r_gap) (hRG : 0 ≤ R_G)
    (hd_eq : d = 8 * r_inf) (hR_def : R = (N : ℝ) * r_inf)
    (hR_ge1 : 1 ≤ R) (hq_pos : 0 < q) (hinv_q_le : 1 / q ≤ (N : ℝ))
    (hCw_pos : 0 < C_w) (hC10_pos : 0 < C_10)
    (hCE1_eq : C_E1_raw = Real.exp (C_w / 2) * (3 * C_10))
    (hCh1 : 256 * (10 : ℝ) ^ 11 / C_10 ≤ C_h)
    (hE0_eq : E₀ = C_10 * R * q) (hlamd1_eq : lam_d1 = E₀) (hlame1_eq : lam_e1 = E₀ / 4)
    (hVcap1_eq : V_cap1 = (C_E1_raw / 16) * q)
    (hLh_hi : (L : ℝ) * h ≤ 4 * r_inf) (hLh_div_d : (L : ℝ) * h / d ≤ 1 / 2)
    (herr1 : C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 ≤ 1)
    (hrem1_le : (L : ℝ) * rem1 ≤ 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 *
      (N : ℝ) ^ 4 * (1 + 1 / r_gap) ^ 6) :
    Real.exp (C_w * (L : ℝ) * h / d) * (E₀ + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1)) ≤
        C_E1_raw * R * q ∧
      ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (1 : ℝ) *
        (Real.exp (C_w * (L : ℝ) * h / d) * (E₀ + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1))) ≤
        V_cap1 := by
  have hN_pos : (0 : ℝ) < N := by linarith only [hN_ge1]
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hE0_pos : 0 < E₀ := by rw [hE0_eq]; positivity
  have hCE1_pos : 0 < C_E1_raw := by rw [hCE1_eq]; positivity
  have hN517 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
  have hRem1_half : (L : ℝ) * rem1 ≤ E₀ / 2 := by
    have h2E : 2 / E₀ ≤ (2 / C_10) * (N : ℝ) := by
      rw [hE0_eq]
      calc 2 / (C_10 * R * q) = (2 / C_10) * (1 / R) * (1 / q) := by
            field_simp [hC10_pos.ne', hR_pos.ne', hq_pos.ne']
        _ ≤ (2 / C_10) * 1 * (N : ℝ) := by
            have h1R : 1 / R ≤ 1 := div_le_one_of_le₀ hR_ge1 hR_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1R (by positivity)) hinv_q_le
              (by positivity) (by positivity)
        _ = (2 / C_10) * (N : ℝ) := by ring
    have hquot : 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 4 *
        (1 + 1 / r_gap) ^ 6 * (2 / E₀) ≤ 1 := by
      calc _ ≤ 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 4 *
            (1 + 1 / r_gap) ^ 6 * ((2 / C_10) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h2E (by positivity)
        _ = (256 * (10 : ℝ) ^ 11 / C_10) * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 5 *
            (1 + 1 / r_gap) ^ 6 := by
          rw [show (256 * (10 : ℝ) ^ 11) / C_10 = 128 * (10 : ℝ) ^ 11 * (2 / C_10) by ring,
            show (N : ℝ) ^ 5 = (N : ℝ) ^ 4 * (N : ℝ) by ring]
          ac_rfl
        _ ≤ C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
          have hm := mul_le_mul hCh1 hN517 (by positivity)
            ((by positivity : 0 ≤ 256 * (10 : ℝ) ^ 11 / C_10).trans hCh1)
          have hnn : 0 ≤ Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6 := by positivity
          calc _ = ((256 * (10 : ℝ) ^ 11 / C_10) * (N : ℝ) ^ 5) *
                (Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6) := by ac_rfl
            _ ≤ (C_h * (N : ℝ) ^ 17) *
                (Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6) :=
                mul_le_mul_of_nonneg_right hm hnn
            _ = _ := by ac_rfl
        _ ≤ 1 := herr1
    rw [show 2 / E₀ = (E₀ / 2)⁻¹ by field_simp [hE0_pos.ne']] at hquot
    exact hrem1_le.trans
      (((mul_inv_le_iff₀ (by positivity : 0 < E₀ / 2)).mp hquot).trans_eq (one_mul _))
  have hexp : Real.exp (C_w * (L : ℝ) * h / d) ≤ Real.exp (C_w / 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_assoc C_w, mul_div_assoc]
    calc C_w * ((L : ℝ) * h / d) ≤ C_w * (1 / 2) := mul_le_mul_of_nonneg_left hLh_div_d hCw_pos.le
      _ = C_w / 2 := by ring
  have hE1 : Real.exp (C_w * (L : ℝ) * h / d) * (E₀ + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1)) ≤
      C_E1_raw * R * q := by
    have hsum : E₀ + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1) ≤ 3 * E₀ := by
      rw [hlamd1_eq, hlame1_eq]; linarith only [hRem1_half]
    calc Real.exp (C_w * (L : ℝ) * h / d) * (E₀ + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1))
        ≤ Real.exp (C_w * (L : ℝ) * h / d) * (3 * E₀) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ ≤ Real.exp (C_w / 2) * (3 * E₀) := mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = C_E1_raw * R * q := by rw [hCE1_eq, hE0_eq]; ring
  have hV1 : ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (1 : ℝ) *
      (Real.exp (C_w * (L : ℝ) * h / d) * (E₀ + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1))) ≤
      V_cap1 := by
    have hcoeff : (L : ℝ) * h / ((N : ℝ) * d ^ 2) ≤ 1 / (16 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (L : ℝ) * h * (16 * R) ≤ (4 * r_inf) * (16 * R) :=
            mul_le_mul_of_nonneg_right hLh_hi (by positivity)
        _ = 1 * ((N : ℝ) * d ^ 2) := by rw [hd_eq, hR_def]; ring
    calc ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * 1 * _
        ≤ ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (C_E1_raw * R * q) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ ≤ (1 / (16 * R)) * (C_E1_raw * R * q) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = V_cap1 := by rw [hVcap1_eq]; field_simp [hR_pos.ne']
  exact ⟨hE1, hV1⟩

/-- Step-2 energy and variance cap helper for `prob_dysonProp_shell_tail_compl_le`. -/
private lemma shell_tail_energy2_caps {N L : ℕ}
    {h d r_inf r_gap R_G R_in R_out R q c_r C_2 C_e C_20 C_2base C_h C_E1_raw C_E2_raw
      E1_cap E2_0 lam_d2 lam_e2 V_cap2 rem2 : ℝ}
    (hN_ge1 : (1 : ℝ) ≤ N) (hh0 : 0 < h) (hd_pos : 0 < d) (hr : 0 < r_gap) (hRG : 0 ≤ R_G)
    (hRin_pos : 0 < R_in) (hRout_pos : 0 < R_out) (hRout_le_N : R_out ≤ (N : ℝ))
    (hr_inf_pos : 0 < r_inf) (hr_inf_eq : r_inf = c_r * (R_in / (N : ℝ)))
    (hd_eq : d = 8 * r_inf) (hR_def : R = (N : ℝ) * r_inf) (hR_ge1 : 1 ≤ R)
    (hq_eq : q = R_in / R_out) (hq_pos : 0 < q) (hinv_q_le : 1 / q ≤ (N : ℝ))
    (hC2_pos : 0 < C_2) (hCe_pos : 0 < C_e) (hC2base_pos : 0 < C_2base)
    (hC2base_eq : C_2base = C_20 + C_E1_raw ^ 2 / 4 + 256 * C_e * c_r ^ 2)
    (hCE2_eq : C_E2_raw = Real.exp (C_2 / 2) * (3 * C_2base))
    (hCh2 : 256 * (10 : ℝ) ^ 11 / C_2base ≤ C_h)
    (hE1cap_eq : E1_cap = C_E1_raw * R * q) (hE20_eq : E2_0 = C_20 * R * q ^ 2)
    (hlamd2_eq : lam_d2 = C_2base * R * q ^ 2) (hlame2_eq : lam_e2 = lam_d2 / 4)
    (hVcap2_eq : V_cap2 = (C_E2_raw / 4) * q ^ 2)
    (hLh_hi : (L : ℝ) * h ≤ 4 * r_inf) (hLh_div_d : (L : ℝ) * h / d ≤ 1 / 2)
    (herr1 : C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 ≤ 1)
    (hrem2_le : (L : ℝ) * rem2 ≤ 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 *
      (N : ℝ) ^ 4 * (1 + 1 / r_gap) ^ 6) :
    Real.exp (C_2 * (L : ℝ) * h / d) *
        (E2_0 + (lam_d2 + 2 * lam_e2 + (L : ℝ) *
          (rem2 + h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
            C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2)))) ≤ C_E2_raw * R * q ^ 2 ∧
      (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (1 : ℝ) ^ 2 *
        (Real.exp (C_2 * (L : ℝ) * h / d) *
          (E2_0 + (lam_d2 + 2 * lam_e2 + (L : ℝ) *
            (rem2 + h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
              C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2))))) ≤ V_cap2 := by
  have hN_pos : (0 : ℝ) < N := by linarith only [hN_ge1]
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hlamd2_pos : 0 < lam_d2 := by rw [hlamd2_eq]; positivity
  have hCE2_pos : 0 < C_E2_raw := by rw [hCE2_eq]; positivity
  have hLh_Fadd : (L : ℝ) * (h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
      C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2)) ≤
      (C_E1_raw ^ 2 / 4 + 256 * C_e * c_r ^ 2) * R * q ^ 2 := by
    have ht1 : ((L : ℝ) * h) * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2) ≤
        (C_E1_raw ^ 2 / 4) * R * q ^ 2 := by
      have h1 : ((L : ℝ) * h) * (4 / ((N : ℝ) * d ^ 2)) ≤ 1 / (4 * R) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc ((L : ℝ) * h) * 4 * (4 * R) ≤ (4 * r_inf) * 4 * (4 * R) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hLh_hi (by norm_num)) (by positivity)
          _ = 1 * ((N : ℝ) * d ^ 2) := by rw [hd_eq, hR_def]; ring
      calc ((L : ℝ) * h) * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2)
          = (((L : ℝ) * h) * (4 / ((N : ℝ) * d ^ 2))) * E1_cap ^ 2 := by ring
        _ ≤ (1 / (4 * R)) * (C_E1_raw * R * q) ^ 2 := by
            rw [hE1cap_eq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (C_E1_raw ^ 2 / 4) * R * q ^ 2 := by field_simp [hR_pos.ne']
    have ht2 : ((L : ℝ) * h) * (C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2) ≤
        (256 * C_e * c_r ^ 2) * R * q ^ 2 := by
      have hrinN_q : R_in / (N : ℝ) ≤ q := by
        rw [hq_eq]; exact div_le_div_of_nonneg_left hRin_pos.le hRout_pos hRout_le_N
      have hsq : (R_in / (N : ℝ)) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hrinN_q 2
      calc ((L : ℝ) * h) * (C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2)
          ≤ (4 * r_inf) * (C_e * (N : ℝ) * (8 * r_inf) ^ 2) := by
            rw [hd_eq, one_pow, mul_one]; exact mul_le_mul_of_nonneg_right hLh_hi (by positivity)
        _ = 256 * C_e * ((N : ℝ) * r_inf) * r_inf ^ 2 := by ring
        _ = 256 * C_e * c_r ^ 2 * R * (R_in / (N : ℝ)) ^ 2 := by
            rw [hR_def, hr_inf_eq]; ring
        _ ≤ 256 * C_e * c_r ^ 2 * R * q ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (256 * C_e * c_r ^ 2) * R * q ^ 2 := by ring
    have heq : (L : ℝ) * (h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
        C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2)) =
        ((L : ℝ) * h) * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2) +
        ((L : ℝ) * h) * (C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2) := by ring
    linarith only [heq, ht1, ht2]
  have hRem2_half : (L : ℝ) * rem2 ≤ lam_d2 / 2 := by
    have hN617 : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
    have h2lam : 2 / lam_d2 ≤ (2 / C_2base) * (N : ℝ) ^ 2 := by
      rw [hlamd2_eq]
      calc 2 / (C_2base * R * q ^ 2) = (2 / C_2base) * (1 / R) * (1 / q) ^ 2 := by
            field_simp [hC2base_pos.ne', hR_pos.ne', hq_pos.ne']
        _ ≤ (2 / C_2base) * 1 * (N : ℝ) ^ 2 := by
            have h1R : 1 / R ≤ 1 := div_le_one_of_le₀ hR_ge1 hR_pos.le
            have hq2 : (1 / q) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_q_le 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1R (by positivity)) hq2
              (by positivity) (by positivity)
        _ = (2 / C_2base) * (N : ℝ) ^ 2 := by ring
    have hquot : 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 4 *
        (1 + 1 / r_gap) ^ 6 * (2 / lam_d2) ≤ 1 := by
      calc _ ≤ 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 4 *
            (1 + 1 / r_gap) ^ 6 * ((2 / C_2base) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2lam (by positivity)
        _ = (256 * (10 : ℝ) ^ 11 / C_2base) * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 6 *
            (1 + 1 / r_gap) ^ 6 := by
          rw [show (256 * (10 : ℝ) ^ 11) / C_2base = 128 * (10 : ℝ) ^ 11 * (2 / C_2base) by ring,
            show (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) ^ 2 by ring]
          ac_rfl
        _ ≤ C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
          have hm := mul_le_mul hCh2 hN617 (by positivity)
            ((by positivity : 0 ≤ 256 * (10 : ℝ) ^ 11 / C_2base).trans hCh2)
          have hnn : 0 ≤ Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6 := by positivity
          calc _ = ((256 * (10 : ℝ) ^ 11 / C_2base) * (N : ℝ) ^ 6) *
                (Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6) := by ac_rfl
            _ ≤ (C_h * (N : ℝ) ^ 17) *
                (Real.sqrt h * (1 + R_G) ^ 9 * (1 + 1 / r_gap) ^ 6) :=
                mul_le_mul_of_nonneg_right hm hnn
            _ = _ := by ac_rfl
        _ ≤ 1 := herr1
    rw [show 2 / lam_d2 = (lam_d2 / 2)⁻¹ by field_simp [hlamd2_pos.ne']] at hquot
    exact hrem2_le.trans
      (((mul_inv_le_iff₀ (by positivity : 0 < lam_d2 / 2)).mp hquot).trans_eq (one_mul _))
  have hexp : Real.exp (C_2 * (L : ℝ) * h / d) ≤ Real.exp (C_2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_assoc C_2, mul_div_assoc]
    calc C_2 * ((L : ℝ) * h / d) ≤ C_2 * (1 / 2) := mul_le_mul_of_nonneg_left hLh_div_d hC2_pos.le
      _ = C_2 / 2 := by ring
  have hE2 : Real.exp (C_2 * (L : ℝ) * h / d) *
      (E2_0 + (lam_d2 + 2 * lam_e2 + (L : ℝ) *
        (rem2 + h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
          C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2)))) ≤ C_E2_raw * R * q ^ 2 := by
    have hsum : E2_0 + (lam_d2 + 2 * lam_e2 + (L : ℝ) *
        (rem2 + h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
          C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2))) ≤ 3 * lam_d2 := by
      rw [mul_add]
      have hbase : E2_0 + (C_E1_raw ^ 2 / 4 + 256 * C_e * c_r ^ 2) * R * q ^ 2 = lam_d2 := by
        rw [hE20_eq, hlamd2_eq, hC2base_eq]; ring
      rw [hlame2_eq]; linarith only [hRem2_half, hLh_Fadd, hbase]
    calc Real.exp (C_2 * (L : ℝ) * h / d) * _
        ≤ Real.exp (C_2 * (L : ℝ) * h / d) * (3 * lam_d2) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ ≤ Real.exp (C_2 / 2) * (3 * lam_d2) := mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = C_E2_raw * R * q ^ 2 := by rw [hCE2_eq, hlamd2_eq]; ring
  have hV2 : (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (1 : ℝ) ^ 2 *
      (Real.exp (C_2 * (L : ℝ) * h / d) *
        (E2_0 + (lam_d2 + 2 * lam_e2 + (L : ℝ) *
          (rem2 + h * ((4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 +
            C_e * (N : ℝ) * d ^ 2 * (1 : ℝ) ^ 2))))) ≤ V_cap2 := by
    have hcoeff : 4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2) ≤ 1 / (4 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * (L : ℝ) * h * (4 * R) ≤ 4 * (4 * r_inf) * (4 * R) := by
            rw [mul_assoc 4 (L : ℝ) h]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLh_hi (by norm_num)) (by positivity)
        _ = 1 * ((N : ℝ) * d ^ 2) := by rw [hd_eq, hR_def]; ring
    calc (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (1 : ℝ) ^ 2 * _
        ≤ (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (C_E2_raw * R * q ^ 2) := by
          rw [show (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * (1 : ℝ) ^ 2 =
            4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ ≤ (1 / (4 * R)) * (C_E2_raw * R * q ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = V_cap2 := by rw [hVcap2_eq]; field_simp [hR_pos.ne']
  exact ⟨hE2, hV2⟩

/-- **High-probability geometric outer-shell tail decay** for the discrete Dyson semigroup
`dysonProp` along `dysonChain`: for `8 * R_in ≤ R_out ≤ (κ'/8) * N`, outside an event of
probability `≤ 5 * exp(-c_st * min(R_in³/R_out, R_in⁴/R_out², R_in^(1/5))) + err_h`, the total
propagator mass from `idxBall i R_in` to `Finset.univ \ idxBall i R_out` at every time
`n ∈ [L / 2, L]` is at most `C_t * (R_in / R_out)`, with `C_t` depending ONLY on `κ'`. -/
theorem prob_dysonProp_shell_tail_compl_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_t > (0 : ℝ), ∃ c_st > (0 : ℝ), ∃ C_st > (0 : ℝ), ∃ C_h > (0 : ℝ),
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig R_in R_out R_min r_gap R_G : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        C_st ≤ R_in → 8 * R_in ≤ R_out → R_out ≤ (κ' / 8) * (N : ℝ) →
        R_in ≤ (κ' * bulkMinDensity κ' / 200) * (N : ℝ) →
        1 ≤ R_min → R_min ≤ R_in ^ ((3 : ℝ) / 4) → (N : ℝ) * δ_rig ≤ R_min →
        let r_inf : ℝ := (2 / bulkMinDensity κ') * (R_in / (N : ℝ))
        2 * r_inf ≤ (L : ℝ) * h → (L : ℝ) * h ≤ 4 * r_inf →
        0 < r_gap → 0 ≤ R_G →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        let err_h : ℝ :=
          C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6
        err_h ≤ 1 →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          let δ : ℝ := 1 - Real.exp (-h)
          ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
            (dysonChainMeasure N K).real Bad ≤
              5 * Real.exp (-c_st * min (R_in ^ 3 / R_out)
                (min (R_in ^ 4 / R_out ^ 2) (R_in ^ ((1 : ℝ) / 5)))) + err_h ∧
            ∀ g, g ∉ Bad →
              dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
              ∀ n, L / 2 ≤ n → n ≤ L → ∀ x ∈ idxBall i R_in,
                ∑ y ∈ Finset.univ \ idxBall i R_out,
                  dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                    h k₀ (k₀ + n) x y ≤ C_t * (R_in / R_out) := by
  have hκp : 0 < κ' := hκ'.1
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hρ_le1 : bulkMinDensity κ' ≤ 1 :=
    (bulkMinDensity_le_inv_pi κ').trans (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi]))
  set c_r : ℝ := 2 / bulkMinDensity κ'
  have hcr_ge2 : 2 ≤ c_r := by
    dsimp only [c_r]; rw [le_div_iff₀ hρ_pos]; linarith only [hρ_le1]
  have hcr_pos : 0 < c_r := by linarith only [hcr_ge2]
  obtain ⟨C_w, hCw_pos, N₁, hN₁, hE1_thm⟩ := prob_energy1_bounds_compl_le hκ'
  obtain ⟨C_2, hC2_pos, C_e, hCe_pos, N₂, hN₂, hE2_thm⟩ := prob_energy2_upper_compl_le hκ'
  set C_10 : ℝ := 64 * (4 + 8 / κ') * c_r
  have hC10_pos : 0 < C_10 := by dsimp only [C_10]; positivity
  set C_E1_raw : ℝ := Real.exp (C_w / 2) * (3 * C_10)
  have hCE1_pos : 0 < C_E1_raw := by dsimp only [C_E1_raw]; positivity
  set C_20 : ℝ := 4096 * (4 + 8 / κ') * c_r ^ 3
  have hC20_pos : 0 < C_20 := by dsimp only [C_20]; positivity
  set C_2base : ℝ := C_20 + C_E1_raw ^ 2 / 4 + 256 * C_e * c_r ^ 2
  have hC2base_pos : 0 < C_2base := by dsimp only [C_2base]; positivity
  set C_E2_raw : ℝ := Real.exp (C_2 / 2) * (3 * C_2base)
  have hCE2_pos : 0 < C_E2_raw := by dsimp only [C_E2_raw]; positivity
  obtain ⟨V₀_thr, hV₀_pos, c_dg, hcdg_pos, C_dg, hCdg_pos, C_h_dg, hChdg_pos, N₃, hN₃, hDG_thm⟩ :=
    PaperLib.ProbabilityTheory.prob_degiorgi_linfty_compl_le hκ' hCE1_pos.le zero_lt_one
      (α := 1 / 4) (β := 1 / 5) (by norm_num) (by norm_num)
  set C_t : ℝ := max 1 (Real.sqrt (max (4 * C_E2_raw) (16 * C_E2_raw / V₀_thr)))
  have hCt_ge1 : 1 ≤ C_t := le_max_left _ _
  have hCt_pos : 0 < C_t := by linarith only [hCt_ge1]
  have hCt_sq_4 : 4 * C_E2_raw ≤ C_t ^ 2 := by
    have h1 : Real.sqrt (max (4 * C_E2_raw) (16 * C_E2_raw / V₀_thr)) ≤ C_t := le_max_right _ _
    have h2 : max (4 * C_E2_raw) (16 * C_E2_raw / V₀_thr) ≤ C_t ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    exact (le_max_left _ _).trans h2
  have hCt_sq_16 : 16 * C_E2_raw / V₀_thr ≤ C_t ^ 2 := by
    have h1 : Real.sqrt (max (4 * C_E2_raw) (16 * C_E2_raw / V₀_thr)) ≤ C_t := le_max_right _ _
    have h2 : max (4 * C_E2_raw) (16 * C_E2_raw / V₀_thr) ≤ C_t ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    exact (le_max_right _ _).trans h2
  set c_az1 : ℝ := 8 * C_10 ^ 2 * c_r ^ 2 / C_E1_raw
  have hcaz1_pos : 0 < c_az1 := by dsimp only [c_az1]; positivity
  set c_az2 : ℝ := 2 * C_2base ^ 2 * c_r ^ 2 / C_E2_raw
  have hcaz2_pos : 0 < c_az2 := by dsimp only [c_az2]; positivity
  set c_st : ℝ := min c_az1 (min c_az2 c_dg)
  have hcst_pos : 0 < c_st := by dsimp only [c_st]; positivity
  set C_st : ℝ := max 1 C_dg
  have hCst_ge1 : 1 ≤ C_st := le_max_left _ _
  have hCst_pos : 0 < C_st := by linarith only [hCst_ge1]
  set C_rem : ℝ := 256 * (10 : ℝ) ^ 11
  set C_var : ℝ := 3 * (16384 * (10 : ℝ) ^ 4)
  set C_h : ℝ := max (max (C_rem / C_10) (C_rem / C_2base))
    (max (max (C_var / C_10 ^ 2) (C_var / C_2base ^ 2)) (3 * 4096 * C_h_dg))
  have hCh_pos : 0 < C_h := by dsimp only [C_h, C_rem, C_var]; positivity
  refine ⟨C_t, hCt_pos, c_st, hcst_pos, C_st, hCst_pos, C_h, hCh_pos,
    max (max N₁ N₂) (max N₃ (Nat.ceil (16 / κ') + 1)),
    le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N K k₀ L hN hkL h δ_rig R_in R_out R_min r_gap R_G
    hh0 hh1 hδ0 hδκ hRin_lo hRin_out hRout_top hRin_top hRmin1 hRmin_le hNδ
    r_inf hLh_lo hLh_hi hr hRG hsmall err_h herr1 x₀ i hi1 hi2 δ
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans hN₁ hN₁'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hκN16 : 16 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (16 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    linarith only [(div_le_iff₀ hκp).mp (le_trans (Nat.le_ceil _) h1)]
  have hRin_ge1 : 1 ≤ R_in := le_trans hCst_ge1 hRin_lo
  have hRin_pos : 0 < R_in := by linarith only [hRin_ge1]
  have hRout_ge8 : 8 ≤ R_out := by linarith only [hRin_ge1, hRin_out]
  have hRout_pos : 0 < R_out := by linarith only [hRout_ge8]
  have hRout_le_N : R_out ≤ (N : ℝ) := by
    have h1 : κ' / 8 ≤ 1 := by linarith only [hκ'.2]
    nlinarith only [hRout_top, h1, hN_pos]
  let R : ℝ := (N : ℝ) * r_inf
  have hR_eq : R = c_r * R_in := by
    dsimp only [R, r_inf, c_r]; field_simp [hN_pos.ne']
  have hR_ge_Rin : R_in ≤ R := by rw [hR_eq]; nlinarith only [hcr_ge2, hRin_pos]
  have hR_ge_Cdg : C_dg ≤ R := (le_trans (le_max_right _ _) hRin_lo).trans hR_ge_Rin
  have hR_ge1 : 1 ≤ R := hRin_ge1.trans hR_ge_Rin
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hr_inf_pos : 0 < r_inf := by dsimp only [r_inf]; positivity
  have hr_inf_κ : r_inf ≤ κ' / 100 := by
    dsimp only [r_inf]
    rw [show (2 / bulkMinDensity κ') * (R_in / (N : ℝ)) =
      2 * R_in / ((N : ℝ) * bulkMinDensity κ') by ring, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hRin_top (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (κ' * bulkMinDensity κ' / 200 * (N : ℝ)) =
        κ' / 100 * ((N : ℝ) * bulkMinDensity κ') := by ring
    linarith only [h1, h2]
  let d : ℝ := 8 * r_inf
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith only [hr_inf_κ, hκ'.2]
  have hNd_eq : (N : ℝ) * d = 8 * R := by dsimp only [d, R]; ring
  have hNd_ge1 : 1 ≤ (N : ℝ) * d := by rw [hNd_eq]; linarith only [hR_ge1]
  have hRmin_le_Rin : R_min ≤ R_in := hRmin_le.trans (by
    conv_rhs => rw [← Real.rpow_one R_in]
    exact Real.rpow_le_rpow_of_exponent_le hRin_ge1 (by norm_num))
  have hRmin_le_R34 : R_min ≤ R ^ ((3 : ℝ) / 4) :=
    hRmin_le.trans (Real.rpow_le_rpow hRin_pos.le hR_ge_Rin (by norm_num))
  have hNδ_le_Rin : (N : ℝ) * δ_rig ≤ R_in := hNδ.trans hRmin_le_Rin
  have hδ_le_rinf : δ_rig ≤ r_inf := by
    have h1 : (N : ℝ) * δ_rig ≤ (N : ℝ) * r_inf := hNδ_le_Rin.trans hR_ge_Rin
    exact le_of_mul_le_mul_left h1 hN_pos
  have hδd : 8 * δ_rig ≤ d := by dsimp only [d]; linarith only [hδ_le_rinf]
  have h2Nδ_Rout : 2 * (N : ℝ) * δ_rig ≤ R_out := by
    rw [mul_assoc]; linarith only [hNδ_le_Rin, hRin_out, hRin_pos]
  let q : ℝ := R_in / R_out
  have hq_pos : 0 < q := div_pos hRin_pos hRout_pos
  have hq_le1 : q ≤ 1 := (div_le_one hRout_pos).mpr (by linarith only [hRin_out, hRin_pos])
  have hinv_q_le : 1 / q ≤ (N : ℝ) := by
    dsimp only [q]; rw [one_div_div, div_le_iff₀ hRin_pos]
    nlinarith only [hRout_le_N, hRin_ge1]
  have hinv_rinf_le : 1 / r_inf ≤ (N : ℝ) := by
    rw [div_le_iff₀ hr_inf_pos]; linarith only [hR_ge1]
  have h1_rinf_le : 1 + 1 / r_inf ≤ 2 * (N : ℝ) := by linarith only [hinv_rinf_le, hN_ge1]
  have h1_d_le : 1 + 1 / d ≤ 2 * (N : ℝ) := by
    have h1 : 1 / d ≤ 1 / r_inf :=
      div_le_div_of_nonneg_left zero_le_one hr_inf_pos
        (by dsimp only [d]; linarith only [hr_inf_pos])
    linarith only [h1, h1_rinf_le]
  have hsh_le1 : Real.sqrt h ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hh1])
  have hh_le_sh : h ≤ Real.sqrt h := by
    have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    nlinarith only [this, hsh_le1, Real.sqrt_nonneg h]
  have hLh_le_4 : (L : ℝ) * h ≤ 4 := by
    have hr1 : r_inf ≤ 1 := by linarith only [hr_inf_κ, hκ'.2]
    linarith only [hLh_hi, hr1]
  have hLh_div_d : (L : ℝ) * h / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd_pos]; dsimp only [d]; linarith only [hLh_hi]
  let f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ :=
    fun _ y ↦ if y ∈ Finset.univ \ idxBall i R_out then 1 else 0
  have hf₀_meas : ∀ x : Fin N, Measurable fun g ↦ f₀ g x := fun _ ↦ measurable_const
  have hf₀_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂ := fun _ _ _ ↦ rfl
  have hf₀_bd : ∀ g x, 0 ≤ f₀ g x ∧ f₀ g x ≤ 1 := fun _ y ↦ by
    dsimp only [f₀]; split_ifs <;> norm_num
  set z₀ : ℝ := semicircleClassicalLocation N i.rev
  let z (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) := dysonChain δ (extendNoise g) x₀ (k₀ + m)
  let v (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) :=
    dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀ g
  obtain ⟨hRem1_bd, hRem2_bd, hVar1_bd, hVar2_bd⟩ := energy12_rem_var_le hN1 hh0 hh1 hd_pos hr hRG
  have hL_Prem_le : (L : ℝ) * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h *
      (1 + R_G) ^ 9 * (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6) ≤
      128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 4 * (1 + 1 / r_gap) ^ 6 := by
    have hd3 : (1 + 1 / d) ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
      calc (1 + 1 / d) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1_d_le 3
        _ = 8 * (N : ℝ) ^ 3 := by ring
    calc (L : ℝ) * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h *
            (1 + R_G) ^ 9 * (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6)
        = ((L : ℝ) * h) * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * Real.sqrt h *
            (1 + R_G) ^ 9 * (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6) := by ac_rfl
      _ ≤ 4 * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * Real.sqrt h *
            (1 + R_G) ^ 9 * (8 * (N : ℝ) ^ 3) * (1 + 1 / r_gap) ^ 6) :=
          mul_le_mul hLh_le_4 (by
            have hnn : 0 ≤ 4 * (10 : ℝ) ^ 11 * (N : ℝ) * Real.sqrt h * (1 + R_G) ^ 9 *
                (1 + 1 / r_gap) ^ 6 := by positivity
            calc 4 * (10 : ℝ) ^ 11 * (N : ℝ) * Real.sqrt h * (1 + R_G) ^ 9 *
                  (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6
                = (4 * (10 : ℝ) ^ 11 * (N : ℝ) * Real.sqrt h * (1 + R_G) ^ 9 *
                    (1 + 1 / r_gap) ^ 6) * (1 + 1 / d) ^ 3 := by ac_rfl
              _ ≤ (4 * (10 : ℝ) ^ 11 * (N : ℝ) * Real.sqrt h * (1 + R_G) ^ 9 *
                    (1 + 1 / r_gap) ^ 6) * (8 * (N : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left hd3 hnn
              _ = _ := by ac_rfl)
            (by positivity) (by norm_num)
      _ = 128 * (10 : ℝ) ^ 11 * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 4 *
            (1 + 1 / r_gap) ^ 6 := by
          rw [show (128 : ℝ) = 4 * 4 * 8 by norm_num,
            show (N : ℝ) ^ 4 = (N : ℝ) * (N : ℝ) ^ 3 by ring]
          ac_rfl
  have hL_Pvar_le : (L : ℝ) * h ^ 2 * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 *
      (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2) ≤
      1024 * (10 : ℝ) ^ 4 * Real.sqrt h * (N : ℝ) ^ 6 * (1 + 1 / r_gap) ^ 2 := by
    have hd4 : (1 + 1 / d) ^ 4 ≤ 16 * (N : ℝ) ^ 4 := by
      calc (1 + 1 / d) ^ 4 ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1_d_le 4
        _ = 16 * (N : ℝ) ^ 4 := by ring
    have hLh2 : (L : ℝ) * h ^ 2 ≤ 4 * Real.sqrt h := by
      calc (L : ℝ) * h ^ 2 = ((L : ℝ) * h) * h := by ring
        _ ≤ 4 * Real.sqrt h := mul_le_mul hLh_le_4 hh_le_sh hh0.le (by norm_num)
    calc (L : ℝ) * h ^ 2 * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 *
            (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2)
        ≤ (4 * Real.sqrt h) * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 *
            (16 * (N : ℝ) ^ 4) * (1 + 1 / r_gap) ^ 2) :=
          mul_le_mul hLh2 (by
            have hnn : 0 ≤ 16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / r_gap) ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hd4 hnn
            linarith only [hmul, show 16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / d) ^ 4 *
                (1 + 1 / r_gap) ^ 2 =
                16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / r_gap) ^ 2 * (1 + 1 / d) ^ 4 by ring,
              show 16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) * (1 + 1 / r_gap) ^ 2 =
                16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / r_gap) ^ 2 * (16 * (N : ℝ) ^ 4) by ring])
            (by positivity) (by positivity)
      _ = 1024 * (10 : ℝ) ^ 4 * Real.sqrt h * (N : ℝ) ^ 6 * (1 + 1 / r_gap) ^ 2 := by ring
  -- Step 1: Weighted `L¹` energy bound via `prob_energy1_bounds_compl_le`
  let E₀ : ℝ := C_10 * R * q
  have hE0_pos : 0 < E₀ := by dsimp only [E₀]; positivity
  let lam_d1 : ℝ := E₀
  let lam_e1 : ℝ := E₀ / 4
  let V_cap1 : ℝ := (C_E1_raw / 16) * q
  obtain ⟨hE1_cap_le, hV1_cond⟩ := shell_tail_energy1_caps hN_ge1 hh0 hd_pos hr hRG
    rfl rfl hR_ge1 hq_pos hinv_q_le hCw_pos hC10_pos rfl
    (le_trans (le_max_left _ _) (le_max_left _ _)) rfl rfl rfl rfl hLh_hi hLh_div_d herr1
    ((mul_le_mul_of_nonneg_left hRem1_bd (Nat.cast_nonneg L)).trans hL_Prem_le)
  obtain ⟨Bad₁, hBad₁_prob, hBad₁_good⟩ := hE1_thm N K k₀ L hN₁' hkL hh0 hh1 hδ0 hδκ hd_pos hd_le1
    hNd_ge1 hδd hr hRG zero_le_one hE0_pos.le (by positivity)
    (by positivity) (by positivity) hsmall x₀ i hi1 hi2
    hf₀_meas hf₀_adapt hf₀_bd hV1_cond
  -- Step 2: Weighted `L²` energy bound via `prob_energy2_upper_compl_le`
  let E1_cap : ℝ := C_E1_raw * R * q
  let E2_0 : ℝ := C_20 * R * q ^ 2
  have hE2_0_pos : 0 < E2_0 := by dsimp only [E2_0]; positivity
  let lam_d2 : ℝ := C_2base * R * q ^ 2
  have hlamd2_pos : 0 < lam_d2 := by dsimp only [lam_d2]; positivity
  let lam_e2 : ℝ := lam_d2 / 4
  let V_cap2 : ℝ := (C_E2_raw / 4) * q ^ 2
  obtain ⟨hE2_cap_le, hV2_cond⟩ := shell_tail_energy2_caps hN_ge1 hh0 hd_pos hr hRG hRin_pos
    hRout_pos hRout_le_N hr_inf_pos rfl rfl rfl hR_ge1 rfl hq_pos hinv_q_le hC2_pos hCe_pos
    hC2base_pos rfl rfl (le_trans (le_max_right _ _) (le_max_left _ _)) rfl rfl rfl rfl rfl
    hLh_hi hLh_div_d herr1
    ((mul_le_mul_of_nonneg_left hRem2_bd (Nat.cast_nonneg L)).trans hL_Prem_le)
  obtain ⟨Bad₂, hBad₂_prob, hBad₂_good⟩ := hE2_thm N K k₀ L hN₂' hkL hh0 hh1 hδ0 hδκ hd_pos hd_le1
    hNd_ge1 hδd hr hRG zero_le_one (by positivity) hE2_0_pos.le
    (by positivity) hlamd2_pos.le (by positivity) hsmall
    x₀ i hi1 hi2 hf₀_meas hf₀_adapt hf₀_bd hV2_cond
  -- Step 3: De Giorgi `L² → L^∞` iteration via `prob_degiorgi_linfty_compl_le`
  let A_scale : ℝ := C_t * q
  have hA_pos : 0 < A_scale := by dsimp only [A_scale]; positivity
  have h1_A_le : 1 + 1 / A_scale ≤ 2 * (N : ℝ) := by
    have h1 : 1 / A_scale ≤ 1 / q := by
      dsimp only [A_scale]; exact div_le_div_of_nonneg_left zero_le_one hq_pos
        (by nlinarith only [hCt_ge1, hq_pos])
    linarith only [h1, hinv_q_le, hN_ge1]
  have herr_dg_le : C_h_dg * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 9 * (1 + 1 / r_inf) ^ 4 *
      (1 + 1 / r_gap) ^ 6 * (1 + 1 / A_scale) ^ 4 * (1 + (1 : ℝ)) ^ 4 ≤ err_h / 3 := by
    have hCh_dg : 3 * 4096 * C_h_dg ≤ C_h := le_trans (le_max_right _ _) (le_max_right _ _)
    have hr4 : (1 + 1 / r_inf) ^ 4 ≤ 16 * (N : ℝ) ^ 4 := by
      calc (1 + 1 / r_inf) ^ 4 ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1_rinf_le 4
        _ = 16 * (N : ℝ) ^ 4 := by ring
    have hA4 : (1 + 1 / A_scale) ^ 4 ≤ 16 * (N : ℝ) ^ 4 := by
      calc (1 + 1 / A_scale) ^ 4 ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1_A_le 4
        _ = 16 * (N : ℝ) ^ 4 := by ring
    have hm1 := mul_le_mul hr4 hA4 (by positivity) (by positivity)
    calc C_h_dg * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 9 * (1 + 1 / r_inf) ^ 4 *
          (1 + 1 / r_gap) ^ 6 * (1 + 1 / A_scale) ^ 4 * (1 + (1 : ℝ)) ^ 4
        = (16 * C_h_dg * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 9 * (1 + 1 / r_gap) ^ 6) *
            ((1 + 1 / r_inf) ^ 4 * (1 + 1 / A_scale) ^ 4) := by
          rw [show (1 + (1 : ℝ)) ^ 4 = 16 by norm_num]; ac_rfl
      _ ≤ (16 * C_h_dg * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 9 * (1 + 1 / r_gap) ^ 6) *
            ((16 * (N : ℝ) ^ 4) * (16 * (N : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = (4096 * C_h_dg) * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
          rw [show (4096 : ℝ) = 16 * 16 * 16 by norm_num,
            show (N : ℝ) ^ 17 = (N : ℝ) ^ 9 * (N : ℝ) ^ 4 * (N : ℝ) ^ 4 by ring]
          ac_rfl
      _ ≤ (C_h / 3) * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
          have hnn : 0 ≤ Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 := by
            positivity
          have hle : 4096 * C_h_dg ≤ C_h / 3 := by linarith only [hCh_dg]
          calc _ = (4096 * C_h_dg) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
                (1 + 1 / r_gap) ^ 6) := by ac_rfl
            _ ≤ (C_h / 3) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
                (1 + 1 / r_gap) ^ 6) := mul_le_mul_of_nonneg_right hle hnn
            _ = _ := by ac_rfl
      _ = err_h / 3 := by dsimp only [err_h]; ring
  obtain ⟨Bad₃, hBad₃_prob, hBad₃_good⟩ := hDG_thm N K k₀ L hN₃' hkL (d := d) (M_v := 1)
    (lam_base := 0) hh0 hh1 hδ0 hδκ hr_inf_pos (by dsimp only [d]; linarith only [hr_inf_pos])
    hr_inf_κ hLh_lo hLh_hi hR_ge_Cdg hRmin1
    (hRmin_le_R34.trans_eq (by dsimp only [R]; norm_num)) hNδ hr hRG
    zero_le_one le_rfl hA_pos hsmall (herr_dg_le.trans (by
      linarith only [herr1, show (0 : ℝ) ≤ err_h by dsimp only [err_h]; positivity]))
    x₀ i hi1 hi2 hf₀_meas hf₀_adapt hf₀_bd
  -- Step 4: Combine bad sets, probabilities, and deterministic conclusion
  have hlam1_rat : lam_d1 ^ 2 / (2 * V_cap1) = c_az1 * (R_in ^ 3 / R_out) := by
    dsimp only [lam_d1, E₀, V_cap1, c_az1, q]; rw [hR_eq]
    field_simp [hCE1_pos.ne', hRout_pos.ne', hRin_pos.ne']; ring
  have hlam2_rat : lam_d2 ^ 2 / (2 * V_cap2) = c_az2 * (R_in ^ 4 / R_out ^ 2) := by
    dsimp only [lam_d2, V_cap2, c_az2, q]; rw [hR_eq]
    field_simp [hCE2_pos.ne', hRout_pos.ne', hRin_pos.ne']; ring
  refine ⟨Bad₁ ∪ Bad₂ ∪ Bad₃, ?_, ?_⟩
  · exact shell_tail_prob_combine hN_ge1 hh0 hr hRG hRin_pos hRout_pos hR_pos hR_ge1 hR_ge_Rin
      hq_pos hinv_q_le hC10_pos hC2base_pos hcaz1_pos hcaz2_pos hcdg_pos
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (by dsimp only [C_var]; ring) hL_Pvar_le hVar1_bd hVar2_bd rfl rfl
      hlam1_rat hlam2_rat rfl rfl herr_dg_le hBad₁_prob hBad₂_prob hBad₃_prob
  · intro g hg htraj
    have hg1 : g ∉ Bad₁ := fun h ↦ hg (Or.inl (Or.inl h))
    have hg2 : g ∉ Bad₂ := fun h ↦ hg (Or.inl (Or.inr h))
    have hg3 : g ∉ Bad₃ := fun h ↦ hg (Or.inr h)
    exact shell_tail_det_conclusion hkL hκ' hκN16 hh0 hδκ hr hRin_pos hRin_out hRout_ge8
      hRout_top hr_inf_pos rfl rfl hR_pos hR_eq hNd_eq rfl hq_pos hq_le1 hLh_hi hNδ_le_Rin
      h2Nδ_Rout rfl rfl hV₀_pos hCt_ge1 hCt_sq_4 hCt_sq_16 hCE1_pos hCE2_pos x₀ i hi1 hi2 g htraj
      (fun h0 m hm ↦ ((hBad₁_good g hg1 htraj h0).1 m hm).trans hE1_cap_le)
      (fun h1 h2 m hm ↦ (hBad₂_good g hg2 htraj h1 h2 m hm).trans hE2_cap_le)
      (hBad₃_good g hg3 htraj)

end DysonShellTail

end ProbabilityTheory
