module

public import PaperLib.Analysis.Sobolev.IntervalInterpolation.Basic

/-!
# Pointwise Grid Supremum Bound from Grid Averages and `H^m` Energy

Establishes the pointwise grid supremum bound (`Sobolev.exists_norm_sq_uniformGridNode_le`) for
`C^m` Banach-valued functions on bounded closed intervals `Set.Icc a b` (`a < b`).

## Main declarations

* `Sobolev.exists_norm_sq_uniformGridNode_le`: for `m ≥ 1` and `a < b`, there exists `C ≥ 0`
  depending only on `m`, `a`, and `b` such that every `M : ℕ` and `u ∈ C^m([a, b]; E)` satisfies
  `‖u (uniformGridNode a b M j)‖ ^ 2 ≤ C * (gridAvgNormSq u a b M) ^ (1 - 1 / (2 * m)) *`
  `(sobolevDerivEnergy m u a b) ^ (1 / m) + 4 * gridAvgNormSq u a b M` for all `j : Fin (M + 1)`.
-/

@[expose] public section

noncomputable section

namespace Sobolev

open MeasureTheory Set

private lemma lebesgueSum_natNodes_le (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 0) :
    Lagrange.lebesgueSum (fun i : Fin (n + 1) ↦ (i : ℝ)) τ ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  rw [Lagrange.lebesgueSum_apply]
  have hterm : ∀ i : Fin (n + 1),
      |(Lagrange.basis Finset.univ (fun k : Fin (n + 1) ↦ (k : ℝ)) i).eval τ| ≤
        ((n : ℝ) + 1) ^ n := fun i ↦ by
    rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
    have hfac : ∀ j ∈ Finset.univ.erase i,
        |(Lagrange.basisDivisor (i : ℝ) (j : ℝ)).eval τ| ≤ (n : ℝ) + 1 := fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, abs_mul, abs_inv]
      have hden : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
          have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
          have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      have hnum : |τ - (j : ℝ)| ≤ (n : ℝ) + 1 := by
        have hj_le : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)]
      calc |(i : ℝ) - (j : ℝ)|⁻¹ * |τ - (j : ℝ)|
          ≤ 1 * ((n : ℝ) + 1) :=
            mul_le_mul (inv_le_one_of_one_le₀ hden) hnum (abs_nonneg _) zero_le_one
        _ = (n : ℝ) + 1 := one_mul _
    calc ∏ j ∈ Finset.univ.erase i, |(Lagrange.basisDivisor (i : ℝ) (j : ℝ)).eval τ|
        ≤ ∏ _j ∈ Finset.univ.erase i, ((n : ℝ) + 1) := by
          gcongr with j hj; exact hfac j hj
      _ = ((n : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
      _ = ((n : ℝ) + 1) ^ n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel]
  calc ∑ i : Fin (n + 1), |(Lagrange.basis Finset.univ (fun k : Fin (n + 1) ↦ (k : ℝ)) i).eval τ|
      ≤ ∑ _i : Fin (n + 1), ((n : ℝ) + 1) ^ n := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
    _ = ((n : ℝ) + 1) ^ (n + 1) := by rw [pow_succ']

private lemma pointwise_step_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) {M : ℕ} {u : ℝ → E}
    (hu : ContDiffOn ℝ m u (Set.Icc a b)) {j₀ : Fin (M + 1)}
    (hgt : 4 * gridAvgNormSq u a b M < ‖u (uniformGridNode a b M j₀)‖ ^ 2) :
    0 < gridAvgNormSq u a b M ∧ 4 ≤ M ∧ 0 < sobolevDerivEnergy m u a b ∧
      ‖u (uniformGridNode a b M j₀)‖ ^ 2 < 4 * (b - a) * sobolevDerivEnergy m u a b ^ 2 ∧
      ‖u (uniformGridNode a b M j₀)‖ ^ 2 ≤
        Real.sqrt (32 * (b - a)) * Real.sqrt (gridAvgNormSq u a b M) *
          sobolevDerivEnergy m u a b := by
  set σ : ℝ := gridAvgNormSq u a b M
  set D : ℝ := sobolevDerivEnergy m u a b
  set L : ℝ := b - a
  set s : Fin (M + 1) → ℝ := uniformGridNode a b M
  have hL : 0 < L := sub_pos.mpr hab
  have hσ_nn : 0 ≤ σ := gridAvgNormSq_nonneg u a b M
  have hnorm_pos : 0 < ‖u (s j₀)‖ ^ 2 := lt_of_le_of_lt (mul_nonneg (by norm_num) hσ_nn) hgt
  have hle_mul := norm_sq_uniformGridNode_le_mul_gridAvgNormSq u a b M j₀
  have hσ_pos : 0 < σ := by
    by_contra hle
    have hσ0 : σ = 0 := le_antisymm (not_lt.mp hle) hσ_nn
    change ‖u (s j₀)‖ ^ 2 ≤ ((M : ℝ) + 1) * σ at hle_mul
    rw [hσ0, mul_zero] at hle_mul; linarith
  have hM4 : 4 ≤ M := by
    have hlt : 4 * σ < ((M : ℝ) + 1) * σ := lt_of_lt_of_le hgt hle_mul
    have h4lt : (4 : ℝ) < (M : ℝ) + 1 := lt_of_mul_lt_mul_right hlt hσ_pos.le
    have h4lt' : 4 < M + 1 := by exact_mod_cast h4lt
    omega
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc a b) := hu.of_le (by exact_mod_cast hm)
  set I₁ : ℝ := ∫ t in a..b, ‖iteratedDerivWithin 1 u (Set.Icc a b) t‖ ^ 2
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hI₁_le : I₁ ≤ D ^ 2 := by
    rw [sq_sobolevDerivEnergy m u hab.le]
    exact integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq u hab.le le_rfl hm
  have hI₁_pos : 0 < I₁ := by
    by_contra hle
    have hI₁0 : I₁ = 0 := le_antisymm (not_lt.mp hle) hI₁_nn
    have hconst : ∀ j : Fin (M + 1), u (s j) = u (s j₀) := fun j ↦ by
      have hosc : ‖u (s j) - u (s j₀)‖ ^ 2 ≤ |s j - s j₀| * I₁ :=
        norm_sub_sq_le_abs_sub_mul_energy hab hu1
          (uniformGridNode_mem_Icc hab.le M j₀) (uniformGridNode_mem_Icc hab.le M j)
      rw [hI₁0, mul_zero] at hosc
      have h0 : ‖u (s j) - u (s j₀)‖ = 0 :=
        le_antisymm (by nlinarith [sq_nonneg ‖u (s j) - u (s j₀)‖]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hσ_eq : σ = ‖u (s j₀)‖ ^ 2 := by
      rw [← gridAvgNormSq_const (u (s j₀)) a b M]
      dsimp [σ]; rw [gridAvgNormSq_def, gridAvgNormSq_def]
      congr 2; ext j; rw [hconst j]
    linarith
  have hD_pos : 0 < D := by
    dsimp [D]; rw [sobolevDerivEnergy_def, Real.sqrt_pos]
    exact lt_of_lt_of_le hI₁_pos
      (integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq u hab.le le_rfl hm)
  set η : ℝ := ‖u (s j₀)‖ ^ 2 / (4 * I₁)
  have hη_lb : ∀ j : Fin (M + 1), |s j - s j₀| ≤ η →
      ‖u (s j₀)‖ ^ 2 / 4 ≤ ‖u (s j)‖ ^ 2 := fun j hj ↦ by
    have hosc := norm_sub_sq_le_abs_sub_mul_energy hab hu1
      (uniformGridNode_mem_Icc hab.le M j₀) (uniformGridNode_mem_Icc hab.le M j)
    have hdiff_sq : ‖u (s j) - u (s j₀)‖ ^ 2 ≤ (‖u (s j₀)‖ / 2) ^ 2 := by
      calc ‖u (s j) - u (s j₀)‖ ^ 2 ≤ |s j - s j₀| * I₁ := hosc
        _ ≤ η * I₁ := mul_le_mul_of_nonneg_right hj hI₁_nn
        _ = (‖u (s j₀)‖ / 2) ^ 2 := by dsimp [η]; field_simp [hI₁_pos.ne']; ring
    have hdiff_norm : ‖u (s j) - u (s j₀)‖ ≤ ‖u (s j₀)‖ / 2 := by
      have hsq := sq_le_sq.mp hdiff_sq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hsq
    have htri : ‖u (s j₀)‖ ≤ ‖u (s j)‖ + ‖u (s j) - u (s j₀)‖ := by
      calc ‖u (s j₀)‖ = ‖u (s j) - (u (s j) - u (s j₀))‖ := by abel_nf
        _ ≤ ‖u (s j)‖ + ‖u (s j) - u (s j₀)‖ := norm_sub_le _ _
    calc ‖u (s j₀)‖ ^ 2 / 4 = (‖u (s j₀)‖ / 2) ^ 2 := by ring
      _ ≤ ‖u (s j)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hη_lt_L : ‖u (s j₀)‖ ^ 2 < 4 * L * D ^ 2 := by
    have hex : ∃ j₁ : Fin (M + 1), η < |s j₁ - s j₀| := by
      by_contra hnot
      push Not at hnot
      have hsum : ((M : ℝ) + 1) * (‖u (s j₀)‖ ^ 2 / 4) ≤
          ∑ j : Fin (M + 1), ‖u (s j)‖ ^ 2 := by
        calc ((M : ℝ) + 1) * (‖u (s j₀)‖ ^ 2 / 4)
            = ∑ _j : Fin (M + 1), (‖u (s j₀)‖ ^ 2 / 4) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
          _ ≤ ∑ j : Fin (M + 1), ‖u (s j)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hη_lb j (hnot j)
      have havg : ‖u (s j₀)‖ ^ 2 / 4 ≤ σ := by
        dsimp [σ]; rw [gridAvgNormSq_def]
        exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mpr hsum
      linarith
    obtain ⟨j₁, hj₁⟩ := hex
    have hm1 := uniformGridNode_mem_Icc hab.le M j₁
    have hm0 := uniformGridNode_mem_Icc hab.le M j₀
    have hdist : |s j₁ - s j₀| ≤ L := by
      rw [abs_le]; constructor <;> linarith [hm1.1, hm1.2, hm0.1, hm0.2]
    have hη_lt : η < L := lt_of_lt_of_le hj₁ hdist
    have h1 : ‖u (s j₀)‖ ^ 2 < 4 * L * I₁ := by
      have := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hI₁_pos)).mp hη_lt
      linarith
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hI₁_le (by positivity))
  have hsqrt_bd : ‖u (s j₀)‖ ^ 2 ≤ Real.sqrt (32 * L) * Real.sqrt σ * D := by
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < M := by positivity
    set h : ℝ := L / M
    have hh_pos : 0 < h := div_pos hL hM_pos
    set M_side : ℕ := max (j₀ : ℕ) (M - j₀)
    let K : ℕ := Nat.floor (η / h)
    let N₀ : ℕ := min K M_side
    let idx : ℕ → Fin (M + 1) := fun k ↦
      if hdir : (j₀ : ℕ) ≤ M - j₀ then ⟨(j₀ : ℕ) + min k M_side, by omega⟩
      else ⟨(j₀ : ℕ) - min k M_side, by omega⟩
    have hidx_inj : Set.InjOn idx (Finset.range (N₀ + 1) : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have hk₁' : k₁ ≤ M_side := by have := Finset.mem_range.mp hk₁; omega
      have hk₂' : k₂ ≤ M_side := by have := Finset.mem_range.mp hk₂; omega
      dsimp [idx] at heq
      split_ifs at heq with hdir <;>
        · have hv := congrArg Fin.val heq
          simp only [min_eq_left hk₁', min_eq_left hk₂'] at hv; omega
    have hidx_dist : ∀ k ∈ Finset.range (N₀ + 1), |s (idx k) - s j₀| = (k : ℝ) * h := fun k hk ↦ by
      have hk' : k ≤ M_side := by have := Finset.mem_range.mp hk; omega
      dsimp [idx, s]
      split_ifs with hdir
      · rw [uniformGridNode_eq_add_mul_step hM1, uniformGridNode_eq_add_mul_step hM1]
        simp only [min_eq_left hk', Nat.cast_add]
        rw [show a + ((j₀ : ℝ) + (k : ℝ)) * h - (a + (j₀ : ℝ) * h) = (k : ℝ) * h by ring,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)]
      · rw [uniformGridNode_eq_add_mul_step hM1, uniformGridNode_eq_add_mul_step hM1]
        have hk_le_j₀ : k ≤ j₀ := by omega
        simp only [min_eq_left hk', Nat.cast_sub hk_le_j₀]
        rw [show a + ((j₀ : ℝ) - (k : ℝ)) * h - (a + (j₀ : ℝ) * h) = -((k : ℝ) * h) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)]
    have hsum_idx : ((N₀ : ℝ) + 1) * (‖u (s j₀)‖ ^ 2 / 4) ≤ ((M : ℝ) + 1) * σ := by
      have hsum_le : ∑ k ∈ Finset.range (N₀ + 1), (‖u (s j₀)‖ ^ 2 / 4) ≤
          ∑ k ∈ Finset.range (N₀ + 1), ‖u (s (idx k))‖ ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ hη_lb (idx k) ?_
        rw [hidx_dist k hk]
        have hk_le_K : k ≤ K := by have := Finset.mem_range.mp hk; omega
        exact (le_div_iff₀ hh_pos).mp
          ((Nat.cast_le.mpr hk_le_K).trans (Nat.floor_le (by positivity)))
      have himg : ∑ k ∈ Finset.range (N₀ + 1), ‖u (s (idx k))‖ ^ 2 ≤
          ∑ j : Fin (M + 1), ‖u (s j)‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun j : Fin (M + 1) ↦ ‖u (s j)‖ ^ 2)
          (g := idx) (fun x hx y hy hxy ↦ hidx_inj hx hy hxy)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hcard : ∑ _k ∈ Finset.range (N₀ + 1), (‖u (s j₀)‖ ^ 2 / 4) =
          ((N₀ : ℝ) + 1) * (‖u (s j₀)‖ ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have htot : ∑ j : Fin (M + 1), ‖u (s j)‖ ^ 2 = ((M : ℝ) + 1) * σ := by
        dsimp [σ]; rw [gridAvgNormSq_def, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    have hsq_sq : (‖u (s j₀)‖ ^ 2) ^ 2 ≤ 32 * L * σ * D ^ 2 := by
      by_cases hKM : M_side ≤ K
      · have hN₀ : N₀ = M_side := min_eq_right hKM
        have hN₀_ge : (M : ℝ) + 1 ≤ 2 * ((N₀ : ℝ) + 1) := by
          have : M + 1 ≤ 2 * (N₀ + 1) := by omega
          exact_mod_cast this
        have h8σ : ‖u (s j₀)‖ ^ 2 ≤ 8 * σ := by
          have h1 : ((M : ℝ) + 1) * (‖u (s j₀)‖ ^ 2 / 8) ≤ ((M : ℝ) + 1) * σ :=
            (mul_le_mul_of_nonneg_right hN₀_ge (by positivity)).trans (by linarith [hsum_idx])
          linarith [le_of_mul_le_mul_left h1 (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
        calc (‖u (s j₀)‖ ^ 2) ^ 2 = ‖u (s j₀)‖ ^ 2 * ‖u (s j₀)‖ ^ 2 := sq _
          _ ≤ (8 * σ) * (4 * L * D ^ 2) := mul_le_mul h8σ hη_lt_L.le hnorm_pos.le (by positivity)
          _ = 32 * L * σ * D ^ 2 := by ring
      · have hK_lt : K < M_side := not_le.mp hKM
        have hN₀ : N₀ = K := min_eq_left hK_lt.le
        have hη_lt_N : η / h < (N₀ : ℝ) + 1 := by rw [hN₀]; exact Nat.lt_floor_add_one (η / h)
        have hM_le_2M : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
          have : M + 1 ≤ 2 * M := by omega
          exact_mod_cast this
        have h1 : (η / h) * (‖u (s j₀)‖ ^ 2 / 4) ≤ 2 * (M : ℝ) * σ :=
          (mul_le_mul_of_nonneg_right hη_lt_N.le (by positivity)).trans
            (hsum_idx.trans (mul_le_mul_of_nonneg_right hM_le_2M hσ_nn))
        have hM_h : (M : ℝ) * h = L := by dsimp [h]; field_simp [hM_pos.ne']
        have hmul : (η / h) * (‖u (s j₀)‖ ^ 2 / 4) =
            (‖u (s j₀)‖ ^ 2) ^ 2 / (16 * I₁ * h) := by
          dsimp [η]; field_simp [hI₁_pos.ne', hh_pos.ne']; ring
        rw [hmul, div_le_iff₀ (by positivity)] at h1
        calc (‖u (s j₀)‖ ^ 2) ^ 2
            ≤ 2 * (M : ℝ) * σ * (16 * I₁ * h) := h1
          _ = 32 * L * σ * I₁ := by rw [← hM_h]; ring
          _ ≤ 32 * L * σ * D ^ 2 := mul_le_mul_of_nonneg_left hI₁_le (by positivity)
    calc ‖u (s j₀)‖ ^ 2
        = Real.sqrt ((‖u (s j₀)‖ ^ 2) ^ 2) := (Real.sqrt_sq hnorm_pos.le).symm
      _ ≤ Real.sqrt (32 * L * σ * D ^ 2) := Real.sqrt_le_sqrt hsq_sq
      _ = Real.sqrt (32 * L) * Real.sqrt σ * D := by
          rw [mul_assoc (32 * L) σ (D ^ 2), Real.sqrt_mul (by positivity),
            Real.sqrt_mul hσ_nn, Real.sqrt_sq hD_pos.le, mul_assoc]
  exact ⟨hσ_pos, hM4, hD_pos, hη_lt_L, hsqrt_bd⟩

private lemma pointwise_step_two_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 4 ≤ M) {u : ℝ → E}
    (hu : ContDiffOn ℝ (n + 2 : ℕ) u (Set.Icc a b)) {j₀ : Fin (M + 1)} {B : ℕ} (hB1 : 1 ≤ B)
    (hBM : (n + 2) * B ≤ max (j₀ : ℕ) (M - j₀)) :
    let L : ℝ := b - a
    let δ : ℝ := (B : ℝ) * (L / M)
    let Λ : ℝ := ((n : ℝ) + 2) ^ (n + 2)
    let K_sq : ℝ := Λ ^ 2 * ((n + 2 : ℝ) ^ (2 * n + 3) /
      (((n + 1).factorial : ℝ) ^ 2 * (2 * n + 3)))
    ‖u (uniformGridNode a b M j₀)‖ ^ 2 ≤
      4 * Λ ^ 2 * L * (gridAvgNormSq u a b M / δ) +
        2 * K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := by
  intro L δ Λ K_sq
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have hL_pos : 0 < L := sub_pos.mpr hab
  set h : ℝ := L / M
  have hh_pos : 0 < h := div_pos hL_pos hM_pos
  have hB_pos : (0 : ℝ) < B := by positivity
  have hδ_pos : 0 < δ := mul_pos hB_pos hh_pos
  set s : Fin (M + 1) → ℝ := uniformGridNode a b M
  set M_side : ℕ := max (j₀ : ℕ) (M - j₀)
  let dir : ℝ := if (j₀ : ℕ) ≤ M - j₀ then 1 else -1
  have hdir_ne : dir ≠ 0 := by dsimp [dir]; split_ifs <;> norm_num
  let idx : Fin B → Fin (n + 2) → Fin (M + 1) := fun r i ↦
    let k : ℕ := (r : ℕ) + 1 + (i : ℕ) * B
    have hk_le : k ≤ M_side := by
      have hr : (r : ℕ) + 1 ≤ B := r.isLt
      have hi : (i : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp i.isLt
      have hprod : k ≤ (n + 2) * B := by
        calc (r : ℕ) + 1 + (i : ℕ) * B
            ≤ B + (n + 1) * B := Nat.add_le_add hr (Nat.mul_le_mul_right B hi)
          _ = (n + 2) * B := by ring
      exact hprod.trans hBM
    if hdir : (j₀ : ℕ) ≤ M - j₀ then
      ⟨(j₀ : ℕ) + k, by dsimp [M_side] at hk_le; omega⟩
    else
      ⟨(j₀ : ℕ) - k, by dsimp [M_side] at hk_le; omega⟩
  have hidx_inj : Function.Injective (fun p : Fin B × Fin (n + 2) ↦ idx p.1 p.2) := by
    rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
    have hk_eq : (r₁ : ℕ) + 1 + (i₁ : ℕ) * B = (r₂ : ℕ) + 1 + (i₂ : ℕ) * B := by
      dsimp [idx] at heq
      split_ifs at heq with hdir
      · have hv := congrArg Fin.val heq; simp only at hv; omega
      · have hv := congrArg Fin.val heq
        simp only at hv
        dsimp [M_side] at hBM
        have hBM_j : (n + 2) * B ≤ (j₀ : ℕ) := by omega
        have h1 : (r₁ : ℕ) + 1 + (i₁ : ℕ) * B ≤ j₀ := by
          have hr : (r₁ : ℕ) + 1 ≤ B := r₁.isLt
          have hi : (i₁ : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp i₁.isLt
          calc (r₁ : ℕ) + 1 + (i₁ : ℕ) * B
              ≤ B + (n + 1) * B := Nat.add_le_add hr (Nat.mul_le_mul_right B hi)
            _ = (n + 2) * B := by ring
            _ ≤ j₀ := hBM_j
        have h2 : (r₂ : ℕ) + 1 + (i₂ : ℕ) * B ≤ j₀ := by
          have hr : (r₂ : ℕ) + 1 ≤ B := r₂.isLt
          have hi : (i₂ : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp i₂.isLt
          calc (r₂ : ℕ) + 1 + (i₂ : ℕ) * B
              ≤ B + (n + 1) * B := Nat.add_le_add hr (Nat.mul_le_mul_right B hi)
            _ = (n + 2) * B := by ring
            _ ≤ j₀ := hBM_j
        omega
    have hk_eq' : (i₁ : ℕ) * B + (r₁ : ℕ) = (i₂ : ℕ) * B + (r₂ : ℕ) := by omega
    have hdiv : i₁ = i₂ := Fin.ext (by
      have hB_lt : 0 < B := Nat.lt_of_lt_of_le Nat.zero_lt_one hB1
      have hq1 : ((i₁ : ℕ) * B + (r₁ : ℕ)) / B = (i₁ : ℕ) := by
        rw [mul_comm _ B, Nat.mul_add_div hB_lt, Nat.div_eq_of_lt r₁.isLt, add_zero]
      have hq2 : ((i₂ : ℕ) * B + (r₂ : ℕ)) / B = (i₂ : ℕ) := by
        rw [mul_comm _ B, Nat.mul_add_div hB_lt, Nat.div_eq_of_lt r₂.isLt, add_zero]
      rw [← hq1, ← hq2, hk_eq'])
    subst hdiv
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr; rfl
  have hs_idx : ∀ (r : Fin B) (i : Fin (n + 2)),
      s (idx r i) = s j₀ + dir * (((r : ℝ) + 1) + (i : ℝ) * (B : ℝ)) * h := fun r i ↦ by
    dsimp [idx, dir, s]
    split_ifs with hdir
    · rw [uniformGridNode_eq_add_mul_step hM1, uniformGridNode_eq_add_mul_step hM1]; push_cast; ring
    · have hk_le : (r : ℕ) + 1 + (i : ℕ) * B ≤ j₀ := by
        dsimp [M_side] at hBM
        have hr : (r : ℕ) + 1 ≤ B := r.isLt
        have hi : (i : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp i.isLt
        have hprod : (r : ℕ) + 1 + (i : ℕ) * B ≤ (n + 2) * B := by
          calc (r : ℕ) + 1 + (i : ℕ) * B
              ≤ B + (n + 1) * B := Nat.add_le_add hr (Nat.mul_le_mul_right B hi)
            _ = (n + 2) * B := by ring
        omega
      rw [uniformGridNode_eq_add_mul_step hM1, uniformGridNode_eq_add_mul_step hM1,
        Nat.cast_sub hk_le]
      push_cast; ring
  let c : ℝ := min (s j₀) (s j₀ + dir * ((n + 2 : ℝ) * δ))
  let d : ℝ := max (s j₀) (s j₀ + dir * ((n + 2 : ℝ) * δ))
  have hcd : c ≤ d := min_le_max
  have hend_ab : s j₀ + dir * ((n + 2 : ℝ) * δ) ∈ Set.Icc a b := by
    dsimp [dir]
    dsimp [M_side] at hBM
    split_ifs with hdir
    · have hle : (j₀ : ℕ) + (n + 2) * B ≤ M := by omega
      have hmem := uniformGridNode_mem_Icc hab.le M ⟨(j₀ : ℕ) + (n + 2) * B, by omega⟩
      rwa [show uniformGridNode a b M ⟨(j₀ : ℕ) + (n + 2) * B, by omega⟩ =
          s j₀ + 1 * ((n + 2 : ℝ) * δ) by
        dsimp [s]
        rw [uniformGridNode_eq_add_mul_step hM1, uniformGridNode_eq_add_mul_step hM1]
        push_cast; dsimp [δ, h]; ring] at hmem
    · have hle : (n + 2) * B ≤ (j₀ : ℕ) := by omega
      have hmem := uniformGridNode_mem_Icc hab.le M ⟨(j₀ : ℕ) - (n + 2) * B, by omega⟩
      rwa [show uniformGridNode a b M ⟨(j₀ : ℕ) - (n + 2) * B, by omega⟩ =
          s j₀ + (-1) * ((n + 2 : ℝ) * δ) by
        dsimp [s]
        rw [uniformGridNode_eq_add_mul_step hM1, uniformGridNode_eq_add_mul_step hM1,
          Nat.cast_sub hle]
        push_cast; dsimp [δ, h]; ring] at hmem
  have hc_ab : c ∈ Set.Icc a b := by
    dsimp [c]
    rcases min_cases (s j₀) (s j₀ + dir * ((n + 2 : ℝ) * δ)) with ⟨hc1, _⟩ | ⟨hc1, _⟩
    · rw [hc1]; exact uniformGridNode_mem_Icc hab.le M j₀
    · rwa [hc1]
  have hd_ab : d ∈ Set.Icc a b := by
    dsimp [d]
    rcases max_cases (s j₀) (s j₀ + dir * ((n + 2 : ℝ) * δ)) with ⟨hd1, _⟩ | ⟨hd1, _⟩
    · rw [hd1]; exact uniformGridNode_mem_Icc hab.le M j₀
    · rwa [hd1]
  have hcd_len : d - c = (n + 2 : ℝ) * δ := by
    dsimp [c, d]; rw [max_sub_min_eq_abs]
    rw [show (s j₀ + dir * ((n + 2 : ℝ) * δ)) - s j₀ = dir * ((n + 2 : ℝ) * δ) by ring,
      abs_mul, show |dir| = 1 from by dsimp [dir]; split_ifs <;> norm_num,
      one_mul, abs_of_nonneg (by positivity)]
  have hP_bound : ∀ r : Fin B,
      let ξ : Fin (n + 2) → ℝ := fun i ↦ s (idx r i)
      let P : ℝ → E := Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i))
      ‖P (s j₀)‖ ^ 2 ≤ Λ ^ 2 * ∑ i : Fin (n + 2), ‖u (s (idx r i))‖ ^ 2 ∧
        ‖u (s j₀) - P (s j₀)‖ ^ 2 ≤
          K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := fun r ↦ by
    intro ξ P
    set t₀ : ℝ := s j₀ + dir * ((r : ℝ) + 1) * h
    set dt : ℝ := dir * δ
    have hdt : dt ≠ 0 := mul_ne_zero hdir_ne hδ_pos.ne'
    have hξ_aff : ξ = fun i : Fin (n + 2) ↦ t₀ + dt * (i : ℝ) := by
      ext i; dsimp [ξ, t₀, dt]; rw [hs_idx r i]; dsimp [δ]; ring
    have hξ_inj : Function.Injective ξ := by
      rw [hξ_aff]
      exact fun i₁ i₂ h12 ↦ Fin.ext (Nat.cast_injective
        (mul_left_cancel₀ hdt (add_left_cancel h12)))
    let τ : ℝ := -(((r : ℝ) + 1) / (B : ℝ))
    have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 0 := by
      have hrB : (r : ℝ) + 1 ≤ B := by exact_mod_cast r.isLt
      have hnn : 0 ≤ (r : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
      exact ⟨by dsimp [τ]; linarith [(div_le_one hB_pos).mpr hrB],
        by dsimp [τ]; linarith [div_nonneg hnn hB_pos.le]⟩
    have hsj₀_aff : s j₀ = t₀ + dt * τ := by
      dsimp [t₀, dt, τ, δ]
      have heq : dir * (B : ℝ) * h * (-(((r : ℝ) + 1) / (B : ℝ))) =
          -(dir * ((r : ℝ) + 1) * h) := by field_simp [hB_pos.ne']
      linarith
    have hleb : Lagrange.lebesgueSum ξ (s j₀) ≤ Λ := by
      have heq_leb : Lagrange.lebesgueSum ξ (s j₀) =
          Lagrange.lebesgueSum (fun i : Fin (n + 2) ↦ (i : ℝ)) τ := by
        rw [hξ_aff, hsj₀_aff, Lagrange.lebesgueSum_apply, Lagrange.lebesgueSum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Lagrange.eval_basis_affine hdt i τ]
      rw [heq_leb]
      exact (lebesgueSum_natNodes_le (n + 1) hτ_mem).trans_eq (by dsimp [Λ]; push_cast; ring)
    have hP_norm : ‖P (s j₀)‖ ^ 2 ≤ Λ ^ 2 * ∑ i : Fin (n + 2), ‖u (s (idx r i))‖ ^ 2 := by
      have htri : ‖P (s j₀)‖ ≤
          ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).eval (s j₀)| * ‖u (ξ i)‖ := by
        change ‖Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i)) (s j₀)‖ ≤ _
        rw [Lagrange.nodalReconstruct_apply]
        calc ‖∑ i : Fin (n + 2), (Lagrange.basis Finset.univ ξ i).eval (s j₀) • u (ξ i)‖
            ≤ ∑ i : Fin (n + 2), ‖(Lagrange.basis Finset.univ ξ i).eval (s j₀) • u (ξ i)‖ :=
              norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      have hsum_sq : ∑ i : Fin (n + 2),
            |(Lagrange.basis Finset.univ ξ i).eval (s j₀)| ^ 2 ≤ Λ ^ 2 := by
        calc ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).eval (s j₀)| ^ 2
            ≤ (∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).eval (s j₀)|) ^ 2 :=
              sum_sq_le_sq_sum_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
          _ = Lagrange.lebesgueSum ξ (s j₀) ^ 2 := by rw [Lagrange.lebesgueSum_apply]
          _ ≤ Λ ^ 2 := pow_le_pow_left₀ (Lagrange.lebesgueSum_nonneg _ _) hleb 2
      calc ‖P (s j₀)‖ ^ 2
          ≤ (∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).eval (s j₀)| * ‖u (ξ i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).eval (s j₀)| ^ 2) *
              (∑ i : Fin (n + 2), ‖u (ξ i)‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ Λ ^ 2 * ∑ i : Fin (n + 2), ‖u (ξ i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hξ_cd : ∀ i : Fin (n + 2), ξ i ∈ Set.Icc c d := fun i ↦ by
      have hk_le : ((r : ℝ) + 1 + (i : ℝ) * (B : ℝ)) * h ≤ (n + 2 : ℝ) * δ := by
        have hr : (r : ℝ) + 1 ≤ B := by exact_mod_cast r.isLt
        have hi : (i : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        dsimp [δ]; nlinarith [hh_pos.le]
      dsimp [ξ]; rw [hs_idx r i]; dsimp [c, d, dir] at *
      split_ifs with hdir
      · exact ⟨(min_le_left _ _).trans (by nlinarith [hh_pos.le]),
          (by nlinarith : s j₀ + 1 * ((r : ℝ) + 1 + (i : ℝ) * (B : ℝ)) * h ≤
            s j₀ + 1 * ((n + 2 : ℝ) * δ)).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (by nlinarith),
          (by nlinarith : s j₀ + (-1) * ((r : ℝ) + 1 + (i : ℝ) * (B : ℝ)) * h ≤
            s j₀).trans (le_max_left _ _)⟩
    have herr := norm_sub_nodalReconstruct_taylor_sq_le (n := n + 1) hab hu hc_ab hd_ab hcd
      hξ_inj hξ_cd ⟨min_le_left _ _, le_max_left _ _⟩
    have hleb_sq : Lagrange.lebesgueSum ξ (s j₀) ^ 2 ≤ Λ ^ 2 :=
      pow_le_pow_left₀ (Lagrange.lebesgueSum_nonneg _ _) hleb 2
    have hint_le : ∫ t in c..d, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 ≤
        sobolevDerivEnergy (n + 2) u a b ^ 2 := by
      rw [sq_sobolevDerivEnergy (n + 2) u hab.le]
      exact (intervalIntegral_mono_sub hab.le hcd hc_ab.1 hd_ab.2 (fun _ ↦ sq_nonneg _)
        (intervalIntegrable_norm_iteratedDerivWithin_sq le_rfl hab hu
          (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le))).trans
        (integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq u hab.le (by omega) le_rfl)
    have herr' : ‖u (s j₀) - P (s j₀)‖ ^ 2 ≤
        K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := by
      have hR_le : ((d - c) ^ (2 * (n + 1) + 1) /
            (((n + 1).factorial : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1))) *
          ∫ t in c..d, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 ≤
          ((n + 2 : ℝ) ^ (2 * n + 3) / (((n + 1).factorial : ℝ) ^ 2 * (2 * n + 3))) *
            δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := by
        rw [hcd_len, mul_pow, show 2 * (n + 1) + 1 = 2 * n + 3 by ring,
          show (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 3 by push_cast; ring]
        calc ((n + 2 : ℝ) ^ (2 * n + 3) * δ ^ (2 * n + 3) /
              (((n + 1).factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 3))) *
              ∫ t in c..d, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2
            = ((n + 2 : ℝ) ^ (2 * n + 3) / (((n + 1).factorial : ℝ) ^ 2 * (2 * n + 3))) *
                δ ^ (2 * n + 3) *
                ∫ t in c..d, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hint_le (by positivity)
      calc ‖u (s j₀) - P (s j₀)‖ ^ 2
          ≤ Lagrange.lebesgueSum ξ (s j₀) ^ 2 *
              ((d - c) ^ (2 * (n + 1) + 1) /
                (((n + 1).factorial : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1))) *
              ∫ t in c..d, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by
            change ‖u (s j₀) - Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i)) (s j₀)‖ ^ 2 ≤ _
            simpa only [Nat.cast_add, Nat.cast_one] using herr
        _ ≤ Λ ^ 2 * (((n + 2 : ℝ) ^ (2 * n + 3) / (((n + 1).factorial : ℝ) ^ 2 * (2 * n + 3))) *
              δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul hleb_sq hR_le (mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _)) (by positivity)
        _ = K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := by
            dsimp [K_sq]; ring
    exact ⟨hP_norm, herr'⟩
  have hsum_P : ∑ r : Fin B, ‖Lagrange.nodalReconstruct (fun i ↦ s (idx r i))
        (fun i ↦ u (s (idx r i))) (s j₀)‖ ^ 2 ≤
      Λ ^ 2 * (((M : ℝ) + 1) * gridAvgNormSq u a b M) := by
    have h1 : ∑ r : Fin B, ‖Lagrange.nodalReconstruct (fun i ↦ s (idx r i))
          (fun i ↦ u (s (idx r i))) (s j₀)‖ ^ 2 ≤
        Λ ^ 2 * ∑ r : Fin B, ∑ i : Fin (n + 2), ‖u (s (idx r i))‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ (hP_bound r).1
    have h2 : ∑ r : Fin B, ∑ i : Fin (n + 2), ‖u (s (idx r i))‖ ^ 2 ≤
        ∑ j : Fin (M + 1), ‖u (s j)‖ ^ 2 := by
      rw [← Fintype.sum_prod_type',
        ← Finset.sum_image (f := fun j : Fin (M + 1) ↦ ‖u (s j)‖ ^ 2)
          (g := fun p : Fin B × Fin (n + 2) ↦ idx p.1 p.2) (fun x _ y _ hxy ↦ hidx_inj hxy)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h3 : ∑ j : Fin (M + 1), ‖u (s j)‖ ^ 2 = ((M : ℝ) + 1) * gridAvgNormSq u a b M := by
      rw [gridAvgNormSq_def, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (by rw [h3]))
  have hsum_step : (B : ℝ) * ‖u (s j₀)‖ ^ 2 ≤
      2 * Λ ^ 2 * ((M : ℝ) + 1) * gridAvgNormSq u a b M +
        2 * (B : ℝ) * (K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2) := by
    calc (B : ℝ) * ‖u (s j₀)‖ ^ 2
        = ∑ _r : Fin B, ‖u (s j₀)‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin B, (2 * ‖Lagrange.nodalReconstruct (fun i ↦ s (idx r i))
            (fun i ↦ u (s (idx r i))) (s j₀)‖ ^ 2 +
            2 * ‖u (s j₀) - Lagrange.nodalReconstruct (fun i ↦ s (idx r i))
            (fun i ↦ u (s (idx r i))) (s j₀)‖ ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ norm_sq_le_two_mul_add _ _
      _ ≤ ∑ r : Fin B, (2 * ‖Lagrange.nodalReconstruct (fun i ↦ s (idx r i))
            (fun i ↦ u (s (idx r i))) (s j₀)‖ ^ 2 +
            2 * (K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2)) :=
          Finset.sum_le_sum fun r _ ↦
            add_le_add_right (mul_le_mul_of_nonneg_left (hP_bound r).2 (by norm_num)) _
      _ = 2 * ∑ r : Fin B, ‖Lagrange.nodalReconstruct (fun i ↦ s (idx r i))
            (fun i ↦ u (s (idx r i))) (s j₀)‖ ^ 2 +
            2 * (B : ℝ) * (K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * Λ ^ 2 * ((M : ℝ) + 1) * gridAvgNormSq u a b M +
            2 * (B : ℝ) * (K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hsum_P (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiv := div_le_div_of_nonneg_right hsum_step hB_pos.le
  rw [mul_div_cancel_left₀ _ hB_pos.ne'] at hdiv
  have hM_le : ((M : ℝ) + 1) / (B : ℝ) ≤ 2 * L / δ := by
    have hM2 : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : M + 1 ≤ 2 * M := by omega
      exact_mod_cast this
    calc ((M : ℝ) + 1) / (B : ℝ) ≤ (2 * (M : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right hM2 hB_pos.le
      _ = 2 * L / δ := by dsimp [δ, h]; field_simp [hB_pos.ne', hM_pos.ne', hL_pos.ne']
  calc ‖u (s j₀)‖ ^ 2
      ≤ (2 * Λ ^ 2 * ((M : ℝ) + 1) * gridAvgNormSq u a b M +
          2 * (B : ℝ) * (K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2)) /
          (B : ℝ) := hdiv
    _ = 2 * Λ ^ 2 * gridAvgNormSq u a b M * (((M : ℝ) + 1) / (B : ℝ)) +
          2 * K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := by
        field_simp [hB_pos.ne']
    _ ≤ 2 * Λ ^ 2 * gridAvgNormSq u a b M * (2 * L / δ) +
          2 * K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hM_le
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Λ))
            (gridAvgNormSq_nonneg u a b M))) le_rfl
    _ = 4 * Λ ^ 2 * L * (gridAvgNormSq u a b M / δ) +
          2 * K_sq * δ ^ (2 * n + 3) * sobolevDerivEnergy (n + 2) u a b ^ 2 := by ring

/-- **Pointwise Grid Supremum from Grid Average and `H^m` Energy.**
For every `m ≥ 1` and `a < b`, there exists a constant `C ≥ 0` depending only on `m`, `a`, and
`b` (independent of the Banach space `E`, the grid size `M`, and the function `u`) such that for
every `M : ℕ` and every `u ∈ C^m([a, b]; E)`,
`‖u (uniformGridNode a b M j)‖ ^ 2 ≤ C * (gridAvgNormSq u a b M) ^ (1 - 1 / (2 * m)) *`
`(sobolevDerivEnergy m u a b) ^ (1 / m) + 4 * gridAvgNormSq u a b M` for all `j : Fin (M + 1)`.
-/
theorem exists_norm_sq_uniformGridNode_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) :
    ∃ C ≥ 0, ∀ {E : Type*} (M : ℕ) (u : ℝ → E)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ContDiffOn ℝ m u (Set.Icc a b) →
      ∀ j : Fin (M + 1),
        ‖u (uniformGridNode a b M j)‖ ^ 2 ≤
          C * (gridAvgNormSq u a b M) ^ (1 - 1 / (2 * (m : ℝ))) *
            (sobolevDerivEnergy m u a b) ^ (1 / (m : ℝ)) + 4 * gridAvgNormSq u a b M := by
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨Real.sqrt (32 * L), Real.sqrt_nonneg _, fun M u _ _ _ hu j₀ ↦ ?_⟩
    set σ : ℝ := gridAvgNormSq u a b M
    set D : ℝ := sobolevDerivEnergy 1 u a b
    by_cases hgt : 4 * σ < ‖u (uniformGridNode a b M j₀)‖ ^ 2
    · obtain ⟨_, _, _, _, hbd⟩ := pointwise_step_one le_rfl hab hu hgt
      have hr1 : Real.sqrt σ = σ ^ (1 - 1 / (2 * ((1 : ℕ) : ℝ))) := by
        rw [Real.sqrt_eq_rpow]; congr 1; norm_num
      have hr2 : D = D ^ (1 / ((1 : ℕ) : ℝ)) := by simp
      calc ‖u (uniformGridNode a b M j₀)‖ ^ 2
          ≤ Real.sqrt (32 * L) * Real.sqrt σ * D := hbd
        _ = Real.sqrt (32 * L) * σ ^ (1 - 1 / (2 * ((1 : ℕ) : ℝ))) * D ^ (1 / ((1 : ℕ) : ℝ)) := by
            rw [← hr1, ← hr2]
        _ ≤ Real.sqrt (32 * L) * σ ^ (1 - 1 / (2 * ((1 : ℕ) : ℝ))) * D ^ (1 / ((1 : ℕ) : ℝ)) +
              4 * σ :=
            le_add_of_nonneg_right (mul_nonneg (by norm_num) (gridAvgNormSq_nonneg u a b M))
    · have hle : ‖u (uniformGridNode a b M j₀)‖ ^ 2 ≤ 4 * σ := not_lt.mp hgt
      have hterm_nn : 0 ≤ Real.sqrt (32 * L) * σ ^ (1 - 1 / (2 * (1 : ℝ))) * D ^ (1 / (1 : ℝ)) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg (gridAvgNormSq_nonneg u a b M) _))
          (Real.rpow_nonneg (sobolevDerivEnergy_nonneg 1 u a b) _)
      linarith
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    let Λ : ℝ := ((n : ℝ) + 2) ^ (n + 2)
    let K_sq : ℝ := Λ ^ 2 * ((n + 2 : ℝ) ^ (2 * n + 3) /
      (((n + 1).factorial : ℝ) ^ 2 * (2 * n + 3)))
    let C : ℝ := max (2 * L) (max (4 * L * (4 * ((n : ℝ) + 2) / L) ^ (2 * n + 3))
      (8 * Λ ^ 2 * L + 2 * K_sq))
    have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
    refine ⟨C, hC_nn, fun M u _ _ _ hu j₀ ↦ ?_⟩
    set σ : ℝ := gridAvgNormSq u a b M
    set D : ℝ := sobolevDerivEnergy (n + 2) u a b
    by_cases hgt : 4 * σ < ‖u (uniformGridNode a b M j₀)‖ ^ 2
    · obtain ⟨hσ_pos, hM4, hD_pos, hη_lt_L, _⟩ := pointwise_step_one (by omega) hab hu hgt
      obtain ⟨hδ_pos, hδ_pow, hδ_rat, _⟩ :=
        rpow_scale_identities (m := n + 2) (by omega) hσ_pos hD_pos
      set δ : ℝ := (σ / D ^ 2) ^ (1 / (2 * ((n + 2 : ℕ) : ℝ)))
      have hM_pos : (0 : ℝ) < M := by positivity
      set h : ℝ := L / M
      have hh_pos : 0 < h := div_pos hL_pos hM_pos
      set M_side : ℕ := max (j₀ : ℕ) (M - j₀)
      have hDδ : D ^ 2 * δ ^ (2 * n + 4) = σ := by
        dsimp [δ, σ, D]; rw [show 2 * n + 4 = 2 * (n + 2) by ring, hδ_pow]
        field_simp [hD_pos.ne']
      have hC_step : ‖u (uniformGridNode a b M j₀)‖ ^ 2 ≤ C * (σ / δ) := by
        by_cases hδ_big : L / (4 * ((n : ℝ) + 2)) < δ
        · have hpow_lt : (L / (4 * ((n : ℝ) + 2))) ^ (2 * n + 3) < δ ^ (2 * n + 3) :=
            pow_lt_pow_left₀ hδ_big (by positivity) (by positivity)
          have hD_lt : D ^ 2 < (4 * ((n : ℝ) + 2) / L) ^ (2 * n + 3) * (σ / δ) := by
            have hD_eq : D ^ 2 = (σ / δ) / δ ^ (2 * n + 3) := by
              have hpow_ne : δ ^ (2 * n + 3) ≠ 0 := (pow_pos hδ_pos _).ne'
              field_simp [hδ_pos.ne', hpow_ne]
              rw [mul_assoc (D ^ 2), show δ * δ ^ (2 * n + 3) = δ ^ (2 * n + 4) by ring, hDδ]
            rw [hD_eq, div_eq_mul_inv]
            calc (σ / δ) * (δ ^ (2 * n + 3))⁻¹
                < (σ / δ) * ((L / (4 * ((n : ℝ) + 2))) ^ (2 * n + 3))⁻¹ := by gcongr
              _ = (4 * ((n : ℝ) + 2) / L) ^ (2 * n + 3) * (σ / δ) := by
                  rw [← inv_pow, inv_div]; ring
          have hC_ge : 4 * L * (4 * ((n : ℝ) + 2) / L) ^ (2 * n + 3) ≤ C :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          calc ‖u (uniformGridNode a b M j₀)‖ ^ 2 ≤ 4 * L * D ^ 2 := hη_lt_L.le
            _ ≤ 4 * L * ((4 * ((n : ℝ) + 2) / L) ^ (2 * n + 3) * (σ / δ)) :=
                mul_le_mul_of_nonneg_left hD_lt.le (by positivity)
            _ ≤ C * (σ / δ) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hC_ge (div_pos hσ_pos hδ_pos).le
        · have hδ_le : δ ≤ L / (4 * ((n : ℝ) + 2)) := not_lt.mp hδ_big
          by_cases hM_small : M_side < n + 2
          · have hM1_le : (M : ℝ) + 1 ≤ 2 * ((n : ℝ) + 2) := by
              have : M ≤ 2 * M_side := by omega
              have : M + 1 ≤ 2 * (n + 2) := by omega
              exact_mod_cast this
            have h2 : 2 * ((n : ℝ) + 2) * δ ≤ 2 * L := by
              calc 2 * ((n : ℝ) + 2) * δ ≤ 2 * ((n : ℝ) + 2) * (L / (4 * ((n : ℝ) + 2))) :=
                    mul_le_mul_of_nonneg_left hδ_le (by positivity)
                _ = L / 2 := by field_simp; ring
                _ ≤ 2 * L := by linarith
            calc ‖u (uniformGridNode a b M j₀)‖ ^ 2
                ≤ ((M : ℝ) + 1) * σ :=
                  norm_sq_uniformGridNode_le_mul_gridAvgNormSq u a b M j₀
              _ ≤ (2 * ((n : ℝ) + 2)) * σ := mul_le_mul_of_nonneg_right hM1_le hσ_pos.le
              _ = (2 * ((n : ℝ) + 2) * δ) * (σ / δ) := by field_simp [hδ_pos.ne']
              _ ≤ (2 * L) * (σ / δ) :=
                  mul_le_mul_of_nonneg_right h2 (div_pos hσ_pos hδ_pos).le
              _ ≤ C * (σ / δ) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hσ_pos hδ_pos).le
          · have hM_large : n + 2 ≤ M_side := not_lt.mp hM_small
            by_cases hδ_small : δ < h
            · have hM2 : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
                have : M + 1 ≤ 2 * M := by omega
                exact_mod_cast this
              calc ‖u (uniformGridNode a b M j₀)‖ ^ 2
                  ≤ ((M : ℝ) + 1) * σ :=
                    norm_sq_uniformGridNode_le_mul_gridAvgNormSq u a b M j₀
                _ ≤ (2 * (M : ℝ)) * σ := mul_le_mul_of_nonneg_right hM2 hσ_pos.le
                _ = (2 * L) * (σ / h) := by dsimp [h]; field_simp [hM_pos.ne', hL_pos.ne']
                _ ≤ (2 * L) * (σ / δ) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_left hσ_pos.le hδ_pos hδ_small.le) (by positivity)
                _ ≤ C * (σ / δ) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hσ_pos hδ_pos).le
            · have hh_le : h ≤ δ := not_lt.mp hδ_small
              set B : ℕ := Nat.floor (δ / h)
              have hB1 : 1 ≤ B := (Nat.le_floor_iff (div_nonneg hδ_pos.le hh_pos.le)).mpr
                (by simpa using (one_le_div hh_pos).mpr hh_le)
              have hBM : (n + 2) * B ≤ M_side := by
                have hB_le : (B : ℝ) ≤ δ / h := Nat.floor_le (div_nonneg hδ_pos.le hh_pos.le)
                have hM_le_side : (M : ℝ) ≤ 2 * (M_side : ℝ) := by
                  have : M ≤ 2 * M_side := by omega
                  exact_mod_cast this
                have hBM_real : ((n + 2 : ℝ) * (B : ℝ)) ≤ (M_side : ℝ) := by
                  calc (n + 2 : ℝ) * (B : ℝ)
                      ≤ (n + 2 : ℝ) * (δ / h) := mul_le_mul_of_nonneg_left hB_le (by positivity)
                    _ ≤ (n + 2 : ℝ) * ((L / (4 * ((n : ℝ) + 2))) / h) :=
                        mul_le_mul_of_nonneg_left
                          (div_le_div_of_nonneg_right hδ_le hh_pos.le) (by positivity)
                    _ = (M : ℝ) / 4 := by dsimp [h]; field_simp
                    _ ≤ (M_side : ℝ) := by linarith
                exact_mod_cast (by push_cast; exact hBM_real :
                  (((n + 2) * B : ℕ) : ℝ) ≤ (M_side : ℝ))
              set δ_B : ℝ := (B : ℝ) * h
              have hδB_pos : 0 < δ_B := mul_pos (by positivity) hh_pos
              have hδB_le : δ_B ≤ δ :=
                (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hδ_pos.le hh_pos.le))
              have hδ_lt_2δB : δ < 2 * δ_B := by
                have hlt : δ / h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
                have hB2 : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by
                  have : B + 1 ≤ 2 * B := by omega
                  exact_mod_cast this
                have := (div_lt_iff₀ hh_pos).mp (lt_of_lt_of_le hlt hB2)
                dsimp [δ_B]; linarith
              have hD_term : D ^ 2 * δ ^ (2 * n + 3) = σ / δ :=
                eq_div_of_mul_eq hδ_pos.ne' (by rw [mul_assoc, ← hDδ]; ring)
              have hinv : 1 / δ_B ≤ 2 / δ := by rw [div_le_div_iff₀ hδB_pos hδ_pos]; linarith
              have hterm1 : 4 * Λ ^ 2 * L * (σ / δ_B) ≤ 8 * Λ ^ 2 * L * (σ / δ) := by
                calc 4 * Λ ^ 2 * L * (σ / δ_B) = 4 * Λ ^ 2 * L * σ * (1 / δ_B) := by ring
                  _ ≤ 4 * Λ ^ 2 * L * σ * (2 / δ) := mul_le_mul_of_nonneg_left hinv (by positivity)
                  _ = 8 * Λ ^ 2 * L * (σ / δ) := by ring
              have hterm2 : 2 * K_sq * δ_B ^ (2 * n + 3) * D ^ 2 ≤ 2 * K_sq * (σ / δ) := by
                have hpow_le : δ_B ^ (2 * n + 3) ≤ δ ^ (2 * n + 3) :=
                  pow_le_pow_left₀ hδB_pos.le hδB_le _
                have hK_nn : 0 ≤ K_sq := by dsimp [K_sq]; positivity
                calc 2 * K_sq * δ_B ^ (2 * n + 3) * D ^ 2
                    ≤ 2 * K_sq * δ ^ (2 * n + 3) * D ^ 2 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) hK_nn))
                        (sq_nonneg D)
                  _ = 2 * K_sq * (D ^ 2 * δ ^ (2 * n + 3)) := by ring
                  _ = 2 * K_sq * (σ / δ) := by rw [hD_term]
              have hC_ge : 8 * Λ ^ 2 * L + 2 * K_sq ≤ C :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              calc ‖u (uniformGridNode a b M j₀)‖ ^ 2
                  ≤ 4 * Λ ^ 2 * L * (σ / δ_B) + 2 * K_sq * δ_B ^ (2 * n + 3) * D ^ 2 :=
                    pointwise_step_two_avg hab hM4 hu hB1 hBM
                _ ≤ 8 * Λ ^ 2 * L * (σ / δ) + 2 * K_sq * (σ / δ) := add_le_add hterm1 hterm2
                _ = (8 * Λ ^ 2 * L + 2 * K_sq) * (σ / δ) := by ring
                _ ≤ C * (σ / δ) := mul_le_mul_of_nonneg_right hC_ge (div_pos hσ_pos hδ_pos).le
      calc ‖u (uniformGridNode a b M j₀)‖ ^ 2
          ≤ C * (σ / δ) := hC_step
        _ = C * σ ^ (1 - 1 / (2 * ((n + 2 : ℕ) : ℝ))) * D ^ (1 / ((n + 2 : ℕ) : ℝ)) := by
            rw [hδ_rat, mul_assoc]
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by norm_num) (gridAvgNormSq_nonneg u a b M))
    · have hle : ‖u (uniformGridNode a b M j₀)‖ ^ 2 ≤ 4 * σ := not_lt.mp hgt
      have hterm_nn : 0 ≤ C * σ ^ (1 - 1 / (2 * ((n + 2 : ℕ) : ℝ))) *
          D ^ (1 / ((n + 2 : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg (gridAvgNormSq_nonneg u a b M) _))
          (Real.rpow_nonneg (sobolevDerivEnergy_nonneg (n + 2) u a b) _)
      linarith

end Sobolev

end
