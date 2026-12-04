module

public import PaperLib.Dynamics.Billiard.LazutkinAction
public import PaperLib.Dynamics.Billiard.LazutkinTwistBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform `C^{334}` Proximity of Rescaled Lazutkin Iterates

This module takes the smooth near-boundary action-angle map `(T_act, S_act)` produced by
`PaperLib.Dynamics.Billiard.exists_smooth_lazutkin_action_map`, rescales the transverse action
coordinate by `δ² = N⁻²`, and establishes uniform `C^{334}` proximity (`O(1 / N)`) of the `N`-fold
iterate `T_δ^[N]` to the integrable square-root twist `(ξ, y) ↦ (ξ + 2π √y, y)` together with
`2π`-equivariance and exactness of the summed action potential `S_N` on `ℝ × (5/8, 37/8)`.

## Main results

- `PaperLib.Dynamics.Billiard.exists_rescaled_lazutkin_iterate_bounds`: produces `N₁ ≥ 1` and
  constants `C_E, K_iter ≥ 0` such that for all `N ≥ N₁`, `T_δ` and `T_δ^[N]` satisfy uniform
  single-step `O(δ²)` and `N`-fold `O(δ)` derivative bounds up to order `334`, exactness, and
  `2π`-equivariance.

## References

- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* **37** (1973), 186–216; English transl.
  *Math. USSR-Izv.* **7** (1973), 185–214, §§1–3.
-/

public section

namespace PaperLib.Dynamics.Billiard

open Filter Function MeasureTheory Set Topology

/-- Uniform `C^{334}` single-step remainder bound `‖D^m E_δ z‖ ≤ C_E` on `ℝ × [1/2, 5]`. -/
private lemma exists_rescaled_single_step_bounds
    {y₀ : ℝ} {R_X R_Y : ℝ × ℝ → ℝ}
    (hy₀ : 0 < y₀)
    (hRX_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_X ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hRY_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_Y ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hR_per : ∀ x y : ℝ, |y| < y₀ → R_X (x + 1, y) = R_X (x, y) ∧ R_Y (x + 1, y) = R_Y (x, y)) :
    ∃ (N₁ : ℕ) (C_E : ℝ), 1 ≤ N₁ ∧ 0 ≤ C_E ∧
      ∀ N : ℕ, N₁ ≤ N →
        let δ : ℝ := (N : ℝ)⁻¹
        let E_δ : ℝ × ℝ → ℝ × ℝ := fun w ↦
          (2 * Real.pi * w.2 * R_X (w.1 / (2 * Real.pi), δ * √w.2),
            2 * w.2 ^ 2 * R_Y (w.1 / (2 * Real.pi), δ * √w.2) +
              δ ^ 2 * w.2 ^ 3 * (R_Y (w.1 / (2 * Real.pi), δ * √w.2)) ^ 2)
        δ ≤ 1 ∧ C_E * δ ≤ 1 / 8 ∧ 6 * δ ^ 2 < y₀ ^ 2 ∧
        ContDiffOn ℝ (⊤ : ℕ∞) E_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
        ∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
          ‖iteratedFDeriv ℝ m E_δ z‖ ≤ C_E := by
  let U₀ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6
  have hU₀_open : IsOpen U₀ := isOpen_univ.prod isOpen_Ioo
  have hU_per_X : ∀ x y : ℝ, y ∈ Set.Ioo (-y₀) y₀ → R_X (x + 1, y) = R_X (x, y) :=
    fun x y hy ↦ (hR_per x y (abs_lt.mpr hy)).1
  have hU_per_Y : ∀ x y : ℝ, y ∈ Set.Ioo (-y₀) y₀ → R_Y (x + 1, y) = R_Y (x, y) :=
    fun x y hy ↦ (hR_per x y (abs_lt.mpr hy)).2
  obtain ⟨C_RX, hCRX_nn, hCRX⟩ := exists_bound_iteratedFDeriv_periodic_strip (M := 334)
    zero_lt_one (by linarith : -y₀ < -(y₀ / 2)) (by linarith : y₀ / 2 < y₀) hRX_cd hU_per_X
  obtain ⟨C_RY, hCRY_nn, hCRY⟩ := exists_bound_iteratedFDeriv_periodic_strip (M := 334)
    zero_lt_one (by linarith : -y₀ < -(y₀ / 2)) (by linarith : y₀ / 2 < y₀) hRY_cd hU_per_Y
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) Real.sqrt (Set.Ioo (1 / 8 : ℝ) 7) := fun t ht ↦
    (Real.contDiffAt_sqrt (by linarith [ht.1])).contDiffWithinAt
  obtain ⟨C_sq, hCsq_nn, hCsq⟩ := exists_bound_iteratedDeriv_Icc (M := 335)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num : (6 : ℝ) < 7) hsqrt_cd
  obtain ⟨C_p1, hCp1_nn, hCp1⟩ := exists_bound_iteratedDeriv_Icc (h := fun t : ℝ ↦ 2 * Real.pi * t)
    (M := 334) (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num : (6 : ℝ) < 7)
    ((contDiffOn_const (c := 2 * Real.pi)).mul contDiffOn_id)
  obtain ⟨C_p2, hCp2_nn, hCp2⟩ := exists_bound_iteratedDeriv_Icc (h := fun t : ℝ ↦ 2 * t ^ 2)
    (M := 334) (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num : (6 : ℝ) < 7)
    ((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_id.pow 2))
  obtain ⟨C_p3, hCp3_nn, hCp3⟩ := exists_bound_iteratedDeriv_Icc (h := fun t : ℝ ↦ t ^ 3)
    (M := 334) (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num : (6 : ℝ) < 7)
    (contDiffOn_id.pow 3)
  set M_ψ : ℝ := max 1 (1 / (2 * Real.pi) + C_sq)
  have hMψ_ge : 1 ≤ M_ψ := le_max_left _ _
  have hψ_bound : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ i, 1 ≤ i → i ≤ 334 → ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
        ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ (w.1 / (2 * Real.pi), δ * √w.2)) z‖ ≤ M_ψ ^ i := by
    intro δ hδ0 hδ1 i hi1 hi334 z hz
    have hz0 : z ∈ U₀ := ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hf1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ ↦ w.1 / (2 * Real.pi)) U₀ :=
      (contDiff_fst.div_const (2 * Real.pi)).contDiffOn
    have hsq2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ ↦ √u.2) U₀ :=
      hsqrt_cd.comp contDiffOn_snd fun w hw ↦ ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hf2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ ↦ δ * √w.2) U₀ :=
      (contDiffOn_const (c := δ)).mul hsq2_cd
    have hsplit := norm_iteratedFDeriv_prodMk_le i hU₀_open hz0 hf1_cd hf2_cd
    have h1 : ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ w.1 / (2 * Real.pi)) z‖ ≤ 1 / (2 * Real.pi) := by
      let L : ℝ × ℝ →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
      have hL : (fun w : ℝ × ℝ ↦ w.1 / (2 * Real.pi)) = fun w ↦ L w := by
        ext w; simp [L, div_eq_inv_mul]
      rw [hL]
      refine (norm_iteratedFDeriv_clm_le_opNorm L hi1 z).trans ?_
      calc ‖L‖ = ‖(2 * Real.pi)⁻¹‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := norm_smul _ _
        _ ≤ ‖(2 * Real.pi)⁻¹‖ * 1 := by gcongr; exact opNorm_fst_real_le_one
        _ = 1 / (2 * Real.pi) := by
            rw [mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos), one_div]
    have h2 : ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ δ * √w.2) z‖ ≤ C_sq := by
      have hsc : (fun w : ℝ × ℝ ↦ δ * √w.2) = fun w ↦ δ • (fun u : ℝ × ℝ ↦ √u.2) w := by
        ext w; simp
      rw [hsc, norm_iteratedFDeriv_const_smul_eq δ i hU₀_open hz0 hsq2_cd, abs_of_pos hδ0]
      have hsnd := norm_iteratedFDeriv_comp_snd_le (h := Real.sqrt) (a := 1 / 8) (b := 7) (z := z) i
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ hsqrt_cd
      have hC := hCsq i (by omega) z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact (mul_le_mul hδ1 (hsnd.trans hC) (norm_nonneg _) zero_le_one).trans (one_mul C_sq).le
    calc ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ (w.1 / (2 * Real.pi), δ * √w.2)) z‖
        ≤ 1 / (2 * Real.pi) + C_sq := hsplit.trans (add_le_add h1 h2)
      _ ≤ M_ψ := le_max_right _ _
      _ ≤ M_ψ ^ i := le_self_pow₀ hMψ_ge (by omega)
  set B_RX : ℝ := ((334 : ℕ).factorial : ℝ) * C_RX * M_ψ ^ 334
  set B_RY : ℝ := ((334 : ℕ).factorial : ℝ) * C_RY * M_ψ ^ 334
  set B_RY2 : ℝ := ((2 : ℝ) ^ 334) * B_RY ^ 2
  set C_E : ℝ := ((2 : ℝ) ^ 334) * (C_p1 * B_RX + C_p2 * B_RY + C_p3 * B_RY2)
  have hBRX_nn : 0 ≤ B_RX := by positivity
  have hBRY_nn : 0 ≤ B_RY := by positivity
  have hBRY2_nn : 0 ≤ B_RY2 := by positivity
  have hCE_nn : 0 ≤ C_E := by positivity
  set δ₀ : ℝ := min 1 (min (y₀ / (2 * √6)) (1 / (8 * (C_E + 1))))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (lt_min (div_pos hy₀ (by positivity)) (by positivity))
  obtain ⟨N₁_raw, hN₁_raw⟩ := exists_nat_gt δ₀⁻¹
  set N₁ : ℕ := max 1 N₁_raw
  have hN₁_ge : 1 ≤ N₁ := le_max_left _ _
  refine ⟨N₁, C_E, hN₁_ge, hCE_nn, fun N hN ↦ ?_⟩
  dsimp only
  set δ : ℝ := (N : ℝ)⁻¹
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (hN₁_ge.trans hN))
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  have hδ_le : δ ≤ δ₀ := by
    have hlt : δ₀⁻¹ < (N : ℝ) := hN₁_raw.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    rw [inv_le_comm₀ hN_pos hδ₀_pos]
    exact hlt.le
  have hδ1 : δ ≤ 1 := hδ_le.trans (min_le_left _ _)
  have hδ_y₀ : δ ≤ y₀ / (2 * √6) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCEδ : C_E * δ ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (8 * (C_E + 1)) :=
      hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : δ * (8 * (C_E + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_E + 1))).mp h1
    have h3 : C_E * δ ≤ (C_E + 1) * δ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ_pos.le
    have h4 : (C_E + 1) * δ ≤ 1 / 8 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by
        have heq : (C_E + 1) * δ * 8 = δ * (8 * (C_E + 1)) := by
          rw [mul_comm (C_E + 1) δ, mul_assoc, mul_comm (C_E + 1) 8]
        exact heq.le.trans h2)
    exact h3.trans h4
  have h6δ2 : 6 * δ ^ 2 < y₀ ^ 2 := by
    have h1 : δ * √6 ≤ y₀ / 2 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * √6)).mp hδ_y₀
      linarith
    have hsq : (δ * √6) ^ 2 ≤ (y₀ / 2) ^ 2 := by
      nlinarith [mul_nonneg hδ_pos.le (Real.sqrt_nonneg 6), hy₀]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq
    nlinarith [hy₀]
  let ψ_δ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1 / (2 * Real.pi), δ * √w.2)
  have hψ_maps : MapsTo ψ_δ U₀ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) := by
    rintro ⟨x, y⟩ ⟨_, hy1, hy2⟩
    have hsq_pos : 0 < √y := Real.sqrt_pos.mpr (by linarith)
    have hsq_lt : √y < √6 := Real.sqrt_lt_sqrt (by linarith) hy2
    have h2 : δ * √6 ≤ y₀ / 2 := by
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * √6)).mp hδ_y₀
      linarith
    have hprod_lt : δ * √y < y₀ := by
      have h1 : δ * √y < δ * √6 := mul_lt_mul_of_pos_left hsq_lt hδ_pos
      linarith
    exact ⟨trivial, by linarith [mul_pos hδ_pos hsq_pos], hprod_lt⟩
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ_δ U₀ :=
    (contDiff_fst.div_const (2 * Real.pi)).contDiffOn.prodMk
      ((contDiffOn_const (c := δ)).mul (hsqrt_cd.comp contDiffOn_snd fun w hw ↦
        ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩))
  have hRXψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (R_X ∘ ψ_δ) U₀ := hRX_cd.comp hψ_cd hψ_maps
  have hRYψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (R_Y ∘ ψ_δ) U₀ := hRY_cd.comp hψ_cd hψ_maps
  have hE1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ ↦ 2 * Real.pi * w.2 * R_X (ψ_δ w)) U₀ :=
    ((contDiffOn_const (c := 2 * Real.pi)).mul contDiffOn_snd).mul hRXψ_cd
  have hE2a_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ ↦ 2 * w.2 ^ 2 * R_Y (ψ_δ w)) U₀ :=
    ((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_snd.pow 2)).mul hRYψ_cd
  have hE2b_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × ℝ ↦ δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) U₀ :=
    ((contDiffOn_const (c := δ ^ 2)).mul (contDiffOn_snd.pow 3)).mul (hRYψ_cd.pow 2)
  have hE_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × ℝ ↦ (2 * Real.pi * w.2 * R_X (ψ_δ w),
        2 * w.2 ^ 2 * R_Y (ψ_δ w) + δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2)) U₀ :=
    hE1_cd.prodMk (hE2a_cd.add hE2b_cd)
  refine ⟨hδ1, hCEδ, h6δ2, hE_cd, fun m hm z hz ↦ ?_⟩
  have hz0 : z ∈ U₀ := ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hψz_mem : ψ_δ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (-(y₀ / 2)) (y₀ / 2) := by
    have hsq_nn : 0 ≤ √z.2 := Real.sqrt_nonneg _
    have hsq_le : √z.2 ≤ √6 := Real.sqrt_le_sqrt (by linarith [hz.2.2])
    have h2 : δ * √6 ≤ y₀ / 2 := by
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * √6)).mp hδ_y₀
      linarith
    exact ⟨trivial, by nlinarith [mul_nonneg hδ_pos.le hsq_nn],
      (mul_le_mul_of_nonneg_left hsq_le hδ_pos.le).trans h2⟩
  have hRXψ_b : ∀ k ≤ 334, ‖iteratedFDeriv ℝ k (R_X ∘ ψ_δ) z‖ ≤ B_RX := by
    intro k hk
    have hb := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k)
      (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hRX_cd hψ_cd (by simp)
      (isOpen_univ.prod isOpen_Ioo).uniqueDiffOn hU₀_open.uniqueDiffOn hψ_maps hz0
      (C := C_RX) (D := M_ψ)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen i (isOpen_univ.prod isOpen_Ioo) (hψ_maps hz0)]
        exact hCRX i (by omega) (ψ_δ z) hψz_mem)
      (fun i hi1 hik ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hU₀_open hz0]
        exact hψ_bound δ hδ_pos hδ1 i hi1 (by omega) z hz)
    rw [iteratedFDerivWithin_of_isOpen k hU₀_open hz0] at hb
    have hfac : (k.factorial : ℝ) ≤ ((334 : ℕ).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hk)
    have hpow : M_ψ ^ k ≤ M_ψ ^ 334 := pow_le_pow_right₀ hMψ_ge hk
    calc ‖iteratedFDeriv ℝ k (R_X ∘ ψ_δ) z‖ ≤ (k.factorial : ℝ) * C_RX * M_ψ ^ k := hb
      _ ≤ ((334 : ℕ).factorial : ℝ) * C_RX * M_ψ ^ 334 := by gcongr
  have hRYψ_b : ∀ k ≤ 334, ‖iteratedFDeriv ℝ k (R_Y ∘ ψ_δ) z‖ ≤ B_RY := by
    intro k hk
    have hb := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k)
      (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hRY_cd hψ_cd (by simp)
      (isOpen_univ.prod isOpen_Ioo).uniqueDiffOn hU₀_open.uniqueDiffOn hψ_maps hz0
      (C := C_RY) (D := M_ψ)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen i (isOpen_univ.prod isOpen_Ioo) (hψ_maps hz0)]
        exact hCRY i (by omega) (ψ_δ z) hψz_mem)
      (fun i hi1 hik ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hU₀_open hz0]
        exact hψ_bound δ hδ_pos hδ1 i hi1 (by omega) z hz)
    rw [iteratedFDerivWithin_of_isOpen k hU₀_open hz0] at hb
    have hfac : (k.factorial : ℝ) ≤ ((334 : ℕ).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hk)
    have hpow : M_ψ ^ k ≤ M_ψ ^ 334 := pow_le_pow_right₀ hMψ_ge hk
    calc ‖iteratedFDeriv ℝ k (R_Y ∘ ψ_δ) z‖ ≤ (k.factorial : ℝ) * C_RY * M_ψ ^ k := hb
      _ ≤ ((334 : ℕ).factorial : ℝ) * C_RY * M_ψ ^ 334 := by gcongr
  have hsum_choose : ∀ k ≤ 334, (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ (2 : ℝ) ^ 334 := by
    intro k hk
    have heq : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [heq]
    exact pow_le_pow_right₀ (by norm_num) hk
  have hRY2_b : ∀ k ≤ 334, ‖iteratedFDeriv ℝ k (fun w ↦ (R_Y (ψ_δ w)) ^ 2) z‖ ≤ B_RY2 := by
    intro k hk
    have hsq : (fun w ↦ (R_Y (ψ_δ w)) ^ 2) = fun w ↦ (R_Y ∘ ψ_δ) w * (R_Y ∘ ψ_δ) w := by
      ext w; simp [sq]
    rw [hsq]
    refine (norm_iteratedFDeriv_mul_le k hU₀_open hz0 hRYψ_cd hRYψ_cd).trans ?_
    calc ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (R_Y ∘ ψ_δ) z‖ *
              ‖iteratedFDeriv ℝ (k - i) (R_Y ∘ ψ_δ) z‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_RY * B_RY := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hRYψ_b i (by omega)
            have h2 := hRYψ_b (k - i) (by omega)
            gcongr
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * B_RY ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ (2 : ℝ) ^ 334 * B_RY ^ 2 := by gcongr; exact hsum_choose k hk
  have hE1_b : ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ 2 * Real.pi * w.2 * R_X (ψ_δ w)) z‖ ≤
      (2 : ℝ) ^ 334 * (C_p1 * B_RX) := by
    refine (norm_iteratedFDeriv_mul_le m hU₀_open hz0
      ((contDiffOn_const (c := 2 * Real.pi)).mul contDiffOn_snd) hRXψ_cd).trans ?_
    calc ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ 2 * Real.pi * w.2) z‖ *
              ‖iteratedFDeriv ℝ (m - i) (R_X ∘ ψ_δ) z‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_p1 * B_RX := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hp := (norm_iteratedFDeriv_comp_snd_le (h := fun t : ℝ ↦ 2 * Real.pi * t)
              (a := 1 / 8) (b := 7) i ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
              ((contDiffOn_const (c := 2 * Real.pi)).mul contDiffOn_id)).trans
              (hCp1 i (by omega) z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
            have hr := hRXψ_b (m - i) (by omega)
            gcongr
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_p1 * B_RX) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ (2 : ℝ) ^ 334 * (C_p1 * B_RX) := by gcongr; exact hsum_choose m hm
  have hE2a_b : ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ 2 * w.2 ^ 2 * R_Y (ψ_δ w)) z‖ ≤
      (2 : ℝ) ^ 334 * (C_p2 * B_RY) := by
    refine (norm_iteratedFDeriv_mul_le m hU₀_open hz0
      ((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_snd.pow 2)) hRYψ_cd).trans ?_
    calc ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ 2 * w.2 ^ 2) z‖ *
              ‖iteratedFDeriv ℝ (m - i) (R_Y ∘ ψ_δ) z‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_p2 * B_RY := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hp := (norm_iteratedFDeriv_comp_snd_le (h := fun t : ℝ ↦ 2 * t ^ 2)
              (a := 1 / 8) (b := 7) i ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
              ((contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_id.pow 2))).trans
              (hCp2 i (by omega) z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
            have hr := hRYψ_b (m - i) (by omega)
            gcongr
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_p2 * B_RY) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ (2 : ℝ) ^ 334 * (C_p2 * B_RY) := by gcongr; exact hsum_choose m hm
  have hE2b_b : ‖iteratedFDeriv ℝ m
      (fun w : ℝ × ℝ ↦ δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) z‖ ≤
      (2 : ℝ) ^ 334 * (C_p3 * B_RY2) := by
    have hsc : (fun w : ℝ × ℝ ↦ δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) =
        fun w ↦ δ ^ 2 • (w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) := by ext w; simp [mul_assoc]
    have hinner_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ ↦ w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) U₀ :=
      (contDiffOn_snd.pow 3).mul (hRYψ_cd.pow 2)
    rw [hsc, norm_iteratedFDeriv_const_smul_eq (δ ^ 2) m hU₀_open hz0 hinner_cd,
      abs_of_nonneg (sq_nonneg δ)]
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
    have hinner_b : ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) z‖ ≤
        (2 : ℝ) ^ 334 * (C_p3 * B_RY2) := by
      refine (norm_iteratedFDeriv_mul_le m hU₀_open hz0
        (contDiffOn_snd.pow 3) (hRYψ_cd.pow 2)).trans ?_
      calc ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ ↦ w.2 ^ 3) z‖ *
                ‖iteratedFDeriv ℝ (m - i) (fun w ↦ (R_Y (ψ_δ w)) ^ 2) z‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_p3 * B_RY2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hp := (norm_iteratedFDeriv_comp_snd_le (h := fun t : ℝ ↦ t ^ 3)
                (a := 1 / 8) (b := 7) i ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
                (contDiffOn_id.pow 3)).trans
                (hCp3 i (by omega) z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
              have hr := hRY2_b (m - i) (by omega)
              gcongr
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_p3 * B_RY2) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_assoc]
        _ ≤ (2 : ℝ) ^ 334 * (C_p3 * B_RY2) := by gcongr; exact hsum_choose m hm
    exact (mul_le_mul hδ2_le hinner_b (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hE2_b : ‖iteratedFDeriv ℝ m
      (fun w : ℝ × ℝ ↦ 2 * w.2 ^ 2 * R_Y (ψ_δ w) +
        δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) z‖ ≤
      (2 : ℝ) ^ 334 * (C_p2 * B_RY) + (2 : ℝ) ^ 334 * (C_p3 * B_RY2) :=
    (norm_iteratedFDeriv_add_le m hU₀_open hz0 hE2a_cd hE2b_cd).trans (add_le_add hE2a_b hE2b_b)
  calc ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ (2 * Real.pi * w.2 * R_X (ψ_δ w),
          2 * w.2 ^ 2 * R_Y (ψ_δ w) + δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2)) z‖
      ≤ ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ 2 * Real.pi * w.2 * R_X (ψ_δ w)) z‖ +
        ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ 2 * w.2 ^ 2 * R_Y (ψ_δ w) +
          δ ^ 2 * w.2 ^ 3 * (R_Y (ψ_δ w)) ^ 2) z‖ :=
        norm_iteratedFDeriv_prodMk_le m hU₀_open hz0 hE1_cd (hE2a_cd.add hE2b_cd)
    _ ≤ (2 : ℝ) ^ 334 * (C_p1 * B_RX) +
          ((2 : ℝ) ^ 334 * (C_p2 * B_RY) + (2 : ℝ) ^ 334 * (C_p3 * B_RY2)) :=
        add_le_add hE1_b hE2_b
    _ = C_E := by
        dsimp only [C_E]
        rw [← mul_add, ← mul_add, add_assoc]

/-- Strip invariance, smoothness, `2π`-equivariance, and exactness of the rescaled iterates
`T_δ^[j]` and summed potential `S_N` for a single `N ≥ 1`. -/
private lemma rescaled_iterate_basic_properties
    {y₀ C_E : ℝ} {R_X R_Y : ℝ × ℝ → ℝ} {T_act : ℝ × ℝ → ℝ × ℝ} {S_act : ℝ × ℝ → ℝ} {N : ℕ}
    (hN_pos_nat : 1 ≤ N)
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hT_nf : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      T_act (ξ, η) =
        (ξ + 2 * Real.pi * √η + 2 * Real.pi * η * R_X (ξ / (2 * Real.pi), √η),
          (√η + η * √η * R_Y (ξ / (2 * Real.pi), √η)) ^ 2))
    (hT_per : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      (T_act (ξ + 2 * Real.pi, η)).1 = (T_act (ξ, η)).1 + 2 * Real.pi ∧
      (T_act (ξ + 2 * Real.pi, η)).2 = (T_act (ξ, η)).2 ∧
      S_act (ξ + 2 * Real.pi, η) = S_act (ξ, η))
    (hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2), ∀ dz : ℝ × ℝ,
      fderiv ℝ S_act z dz = (T_act z).2 * fderiv ℝ (Prod.fst ∘ T_act) z dz - z.2 * dz.1)
    (hCEδ : C_E * (N : ℝ)⁻¹ ≤ 1 / 8)
    (h6δ2 : 6 * (N : ℝ)⁻¹ ^ 2 < y₀ ^ 2)
    (hE_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × ℝ ↦ (2 * Real.pi * w.2 * R_X (w.1 / (2 * Real.pi), (N : ℝ)⁻¹ * √w.2),
        2 * w.2 ^ 2 * R_Y (w.1 / (2 * Real.pi), (N : ℝ)⁻¹ * √w.2) +
          (N : ℝ)⁻¹ ^ 2 * w.2 ^ 3 * (R_Y (w.1 / (2 * Real.pi), (N : ℝ)⁻¹ * √w.2)) ^ 2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6))
    (hE_b : ∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
      ‖iteratedFDeriv ℝ m
        (fun w : ℝ × ℝ ↦ (2 * Real.pi * w.2 * R_X (w.1 / (2 * Real.pi), (N : ℝ)⁻¹ * √w.2),
          2 * w.2 ^ 2 * R_Y (w.1 / (2 * Real.pi), (N : ℝ)⁻¹ * √w.2) +
            (N : ℝ)⁻¹ ^ 2 * w.2 ^ 3 * (R_Y (w.1 / (2 * Real.pi), (N : ℝ)⁻¹ * √w.2)) ^ 2)) z‖ ≤
        C_E) :
    let δ : ℝ := (N : ℝ)⁻¹
    let T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
      ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
    let S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
    let S_N : ℝ × ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range N, S_δ (T_δ^[j] z)
    ContDiffOn ℝ (⊤ : ℕ∞) T_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) S_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
    (∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
      ‖iteratedFDeriv ℝ m
        (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) z‖ ≤ δ ^ 2 * C_E) ∧
    (∀ j ≤ N, MapsTo (T_δ^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (T_δ^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) S_N ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8)) ∧
    (∀ ξ : ℝ, ∀ y ∈ Set.Ioo (5 / 8 : ℝ) (37 / 8),
      (T_δ^[N] (ξ + 2 * Real.pi, y)).1 = (T_δ^[N] (ξ, y)).1 + 2 * Real.pi ∧
      (T_δ^[N] (ξ + 2 * Real.pi, y)).2 = (T_δ^[N] (ξ, y)).2 ∧
      S_N (ξ + 2 * Real.pi, y) = S_N (ξ, y)) ∧
    (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8), ∀ dz : ℝ × ℝ,
      fderiv ℝ S_N z dz =
        (T_δ^[N] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[N]) z dz - z.2 * dz.1) := by
  dsimp only
  let U₀ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6
  let U₁ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5
  let U₂ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8)
  have hU₀_open : IsOpen U₀ := isOpen_univ.prod isOpen_Ioo
  have hU₂_open : IsOpen U₂ := isOpen_univ.prod isOpen_Ioo
  have hU₁_sub : U₁ ⊆ U₀ := fun w hw ↦ ⟨trivial, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  set δ : ℝ := (N : ℝ)⁻¹
  set T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
    ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
  set S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
  set S_N : ℝ × ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range N, S_δ (T_δ^[j] z)
  set E_δ : ℝ × ℝ → ℝ × ℝ := fun w ↦
    (2 * Real.pi * w.2 * R_X (w.1 / (2 * Real.pi), δ * √w.2),
      2 * w.2 ^ 2 * R_Y (w.1 / (2 * Real.pi), δ * √w.2) +
        δ ^ 2 * w.2 ^ 3 * (R_Y (w.1 / (2 * Real.pi), δ * √w.2)) ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN_pos_nat)
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  let sc : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, δ ^ 2 * z.2)
  have hsc_maps : MapsTo sc U₀ ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) := by
    rintro ⟨x, y⟩ ⟨_, hy1, hy2⟩
    exact ⟨trivial, mul_pos hδ2_pos (by linarith), by nlinarith⟩
  have hsc_cd : ContDiffOn ℝ (⊤ : ℕ∞) sc U₀ :=
    contDiffOn_fst.prodMk ((contDiffOn_const (c := δ ^ 2)).mul contDiffOn_snd)
  have hTδ_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_δ U₀ :=
    (contDiffOn_fst.comp (hT_cd.comp hsc_cd hsc_maps) (mapsTo_univ _ _)).prodMk
      ((contDiffOn_snd.comp (hT_cd.comp hsc_cd hsc_maps) (mapsTo_univ _ _)).div_const (δ ^ 2))
  have hSδ_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_δ U₀ :=
    (hS_cd.comp hsc_cd hsc_maps).div_const (δ ^ 2)
  have hTδ_eq : ∀ z ∈ U₀, T_δ z = (z.1 + δ * (2 * Real.pi * √z.2), z.2) + δ ^ 2 • E_δ z := by
    intro z hz
    have hη : δ ^ 2 * z.2 ∈ Set.Ioo 0 (y₀ ^ 2) := (hsc_maps hz).2
    have hnf := hT_nf z.1 (δ ^ 2 * z.2) hη
    have hsq : √(δ ^ 2 * z.2) = δ * √z.2 := by
      rw [Real.sqrt_mul hδ2_pos.le, Real.sqrt_sq hδ_pos.le]
    have hsq2 : (√z.2) ^ 2 = z.2 := Real.sq_sqrt (by linarith [hz.2.1])
    ext
    · dsimp only [T_δ, E_δ]
      rw [hnf, hsq]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · dsimp only [T_δ, E_δ]
      rw [hnf, hsq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hcalc : (δ * √z.2 + δ ^ 2 * z.2 * (δ * √z.2) *
            R_Y (z.1 / (2 * Real.pi), δ * √z.2)) ^ 2 / δ ^ 2 =
          (√z.2) ^ 2 + δ ^ 2 * (2 * (√z.2) ^ 2 * z.2 * R_Y (z.1 / (2 * Real.pi), δ * √z.2) +
            δ ^ 2 * (√z.2) ^ 2 * z.2 ^ 2 * (R_Y (z.1 / (2 * Real.pi), δ * √z.2)) ^ 2) := by
        field_simp [hδ_pos.ne']; ring
      rw [hcalc, hsq2]; ring
  have hTδ_diff_b : ∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
      ‖iteratedFDeriv ℝ m
        (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) z‖ ≤
        δ ^ 2 * C_E := by
    intro m hm z hz
    have hz0 : z ∈ U₀ := ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hev : (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) =ᶠ[𝓝 z]
        fun w ↦ δ ^ 2 • E_δ w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₀, hU₀_open.mem_nhds hz0, fun w hw ↦ by
        dsimp only
        rw [hTδ_eq w hw, add_sub_cancel_left]⟩
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
      norm_iteratedFDeriv_const_smul_eq (δ ^ 2) m hU₀_open hz0 hE_cd, abs_of_pos hδ2_pos]
    exact mul_le_mul_of_nonneg_left (hE_b m hm z hz) hδ2_pos.le
  have hTδ_per : ∀ ξ : ℝ, ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 6,
      (T_δ (ξ + 2 * Real.pi, y)).1 = (T_δ (ξ, y)).1 + 2 * Real.pi ∧
      (T_δ (ξ + 2 * Real.pi, y)).2 = (T_δ (ξ, y)).2 ∧
      S_δ (ξ + 2 * Real.pi, y) = S_δ (ξ, y) := by
    intro ξ y hy
    have hη : δ ^ 2 * y ∈ Set.Ioo 0 (y₀ ^ 2) := (hsc_maps (x := (ξ, y)) ⟨trivial, hy⟩).2
    have hp := hT_per ξ (δ ^ 2 * y) hη
    refine ⟨hp.1, ?_, ?_⟩
    · dsimp only [T_δ]; rw [hp.2.1]
    · dsimp only [S_δ]; rw [hp.2.2]
  have hSδ_exact : ∀ z ∈ U₀, ∀ dz : ℝ × ℝ,
      fderiv ℝ S_δ z dz = (T_δ z).2 * fderiv ℝ (Prod.fst ∘ T_δ) z dz - z.2 * dz.1 := by
    intro z hz dz
    let Lsc : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (δ ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hsc_fd : HasFDerivAt sc Lsc z :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (δ ^ 2))
    have hSact_fd := ((hS_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (hsc_maps hz))).differentiableAt (by simp)).hasFDerivAt
    have hTact_fd := ((hT_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (hsc_maps hz))).differentiableAt (by simp)).hasFDerivAt
    have hT1act_fd : HasFDerivAt (Prod.fst ∘ T_act)
        (fderiv ℝ (Prod.fst ∘ T_act) (sc z)) (sc z) := by
      have hf := hasFDerivAt_fst.comp (sc z) hTact_fd
      exact hf.fderiv ▸ hf
    have hSδ_fd : HasFDerivAt S_δ ((δ ^ 2)⁻¹ • ((fderiv ℝ S_act (sc z)).comp Lsc)) z := by
      simpa [S_δ, div_eq_inv_mul] using (hSact_fd.comp z hsc_fd).const_mul (δ ^ 2)⁻¹
    have hT1_fd : HasFDerivAt (Prod.fst ∘ T_δ)
        ((fderiv ℝ (Prod.fst ∘ T_act) (sc z)).comp Lsc) z := by
      have hcomp : Prod.fst ∘ T_δ = (Prod.fst ∘ T_act) ∘ sc := rfl
      rw [hcomp]
      exact hT1act_fd.comp z hsc_fd
    rw [hSδ_fd.fderiv, hT1_fd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [hS_exact (sc z) (hsc_maps hz)]
    have hLsc1 : (Lsc dz).1 = dz.1 := rfl
    rw [hLsc1]
    dsimp only [sc, T_δ]
    field_simp [hδ2_pos.ne']
  have hiter_strip : ∀ j ≤ N,
      (∀ z ∈ U₂, |(T_δ^[j] z).2 - z.2| ≤ (j : ℝ) * δ ^ 2 * C_E ∧ T_δ^[j] z ∈ U₁) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (T_δ^[j]) U₂ ∧
      (∀ ξ : ℝ, ∀ y ∈ Set.Ioo (5 / 8 : ℝ) (37 / 8),
        (T_δ^[j] (ξ + 2 * Real.pi, y)).1 = (T_δ^[j] (ξ, y)).1 + 2 * Real.pi ∧
        (T_δ^[j] (ξ + 2 * Real.pi, y)).2 = (T_δ^[j] (ξ, y)).2) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun z hz ↦ ?_, contDiffOn_id, fun ξ y _ ↦ ⟨rfl, rfl⟩⟩
      dsimp only [Function.iterate_zero, id_eq]
      exact ⟨by simp, trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    | succ k ih =>
      obtain ⟨hmap_k, hcd_k, hper_k⟩ := ih (Nat.le_of_succ_le hj)
      have hmap_succ : ∀ z ∈ U₂,
          |(T_δ^[k + 1] z).2 - z.2| ≤ ((k + 1 : ℕ) : ℝ) * δ ^ 2 * C_E ∧ T_δ^[k + 1] z ∈ U₁ := by
        intro z hz
        obtain ⟨hdist_k, hmem_k⟩ := hmap_k z hz
        have hmem_k_Icc : T_δ^[k] z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5 :=
          ⟨trivial, hmem_k.2.1.le, hmem_k.2.2.le⟩
        have hstep0 := hTδ_diff_b 0 (by omega) (T_δ^[k] z) hmem_k_Icc
        rw [norm_iteratedFDeriv_zero] at hstep0
        have hstep_y : |(T_δ^[k + 1] z).2 - (T_δ^[k] z).2| ≤ δ ^ 2 * C_E := by
          rw [Function.iterate_succ_apply']
          have hle : ‖(T_δ (T_δ^[k] z) - ((T_δ^[k] z).1 + δ * (2 * Real.pi * √(T_δ^[k] z).2),
              (T_δ^[k] z).2)).2‖ ≤
            ‖T_δ (T_δ^[k] z) - ((T_δ^[k] z).1 + δ * (2 * Real.pi * √(T_δ^[k] z).2),
              (T_δ^[k] z).2)‖ := norm_snd_le _
          simpa [Real.norm_eq_abs] using hle.trans hstep0
        have hdist_succ : |(T_δ^[k + 1] z).2 - z.2| ≤ ((k + 1 : ℕ) : ℝ) * δ ^ 2 * C_E := by
          calc |(T_δ^[k + 1] z).2 - z.2|
              = |((T_δ^[k + 1] z).2 - (T_δ^[k] z).2) + ((T_δ^[k] z).2 - z.2)| := by ring_nf
            _ ≤ |(T_δ^[k + 1] z).2 - (T_δ^[k] z).2| + |(T_δ^[k] z).2 - z.2| := abs_add_le _ _
            _ ≤ δ ^ 2 * C_E + (k : ℝ) * δ ^ 2 * C_E := add_le_add hstep_y hdist_k
            _ = ((k + 1 : ℕ) : ℝ) * δ ^ 2 * C_E := by push_cast; ring
        have hCE_nn : 0 ≤ C_E := by
          have := norm_nonneg (iteratedFDeriv ℝ 0 E_δ (0, 1))
          exact this.trans (hE_b 0 (by omega) (0, 1) ⟨trivial, by norm_num, by norm_num⟩)
        have hbound_eighth : ((k + 1 : ℕ) : ℝ) * δ ^ 2 * C_E ≤ 1 / 8 := by
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
          have hNδ : (N : ℝ) * δ = 1 := mul_inv_cancel₀ hN_pos.ne'
          calc ((k + 1 : ℕ) : ℝ) * δ ^ 2 * C_E
              ≤ (N : ℝ) * δ ^ 2 * C_E := by gcongr
            _ = ((N : ℝ) * δ) * (C_E * δ) := by ring
            _ = C_E * δ := by rw [hNδ, one_mul]
            _ ≤ 1 / 8 := hCEδ
        have habs := abs_le.mp (hdist_succ.trans hbound_eighth)
        exact ⟨hdist_succ, trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hcd_succ : ContDiffOn ℝ (⊤ : ℕ∞) (T_δ^[k + 1]) U₂ := by
        rw [Function.iterate_succ']
        exact hTδ_cd.comp hcd_k fun z hz ↦ hU₁_sub (hmap_k z hz).2
      have hper_succ : ∀ ξ : ℝ, ∀ y ∈ Set.Ioo (5 / 8 : ℝ) (37 / 8),
          (T_δ^[k + 1] (ξ + 2 * Real.pi, y)).1 = (T_δ^[k + 1] (ξ, y)).1 + 2 * Real.pi ∧
          (T_δ^[k + 1] (ξ + 2 * Real.pi, y)).2 = (T_δ^[k + 1] (ξ, y)).2 := by
        intro ξ y hy
        have hpk := hper_k ξ y hy
        have hmem := hU₁_sub (hmap_k (ξ, y) ⟨trivial, hy⟩).2
        have heq_pt : T_δ^[k] (ξ + 2 * Real.pi, y) =
            ((T_δ^[k] (ξ, y)).1 + 2 * Real.pi, (T_δ^[k] (ξ, y)).2) := Prod.ext hpk.1 hpk.2
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq_pt]
        exact ⟨(hTδ_per _ _ hmem.2).1, (hTδ_per _ _ hmem.2).2.1⟩
      exact ⟨hmap_succ, hcd_succ, hper_succ⟩
  have hSN_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_N U₂ := by
    refine ContDiffOn.sum fun j hj ↦ ?_
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le
    exact hSδ_cd.comp (hiter_strip j hjN).2.1 fun z hz ↦ hU₁_sub ((hiter_strip j hjN).1 z hz).2
  have hSN_per : ∀ ξ : ℝ, ∀ y ∈ Set.Ioo (5 / 8 : ℝ) (37 / 8),
      S_N (ξ + 2 * Real.pi, y) = S_N (ξ, y) := by
    intro ξ y hy
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le
    have hpk := (hiter_strip j hjN).2.2 ξ y hy
    have hmem := hU₁_sub ((hiter_strip j hjN).1 (ξ, y) ⟨trivial, hy⟩).2
    have heq_pt : T_δ^[j] (ξ + 2 * Real.pi, y) =
        ((T_δ^[j] (ξ, y)).1 + 2 * Real.pi, (T_δ^[j] (ξ, y)).2) := Prod.ext hpk.1 hpk.2
    rw [heq_pt]
    exact (hTδ_per _ _ hmem.2).2.2
  have hSN_exact : ∀ z ∈ U₂, ∀ dz : ℝ × ℝ,
      fderiv ℝ S_N z dz =
        (T_δ^[N] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[N]) z dz - z.2 * dz.1 := by
    intro z hz dz
    have hterm : ∀ j ∈ Finset.range N,
        HasFDerivAt (fun w ↦ S_δ (T_δ^[j] w))
          ((T_δ^[j + 1] z).2 • fderiv ℝ (Prod.fst ∘ T_δ^[j + 1]) z -
            (T_δ^[j] z).2 • fderiv ℝ (Prod.fst ∘ T_δ^[j]) z) z := by
      intro j hj
      have hjN : j ≤ N := (Finset.mem_range.mp hj).le
      have hmem_j := hU₁_sub ((hiter_strip j hjN).1 z hz).2
      have hTj_fd := (((hiter_strip j hjN).2.1.contDiffAt (hU₂_open.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
      have hSδ_fd := ((hSδ_cd.contDiffAt (hU₀_open.mem_nhds hmem_j)).differentiableAt
        (by simp)).hasFDerivAt
      have hTδ_fd := ((hTδ_cd.contDiffAt (hU₀_open.mem_nhds hmem_j)).differentiableAt
        (by simp)).hasFDerivAt
      refine (hSδ_fd.comp z hTj_fd).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, smul_eq_mul]
      rw [hSδ_exact (T_δ^[j] z) hmem_j]
      have hfst_j : (fderiv ℝ (Prod.fst ∘ T_δ^[j]) z) v = (fderiv ℝ (T_δ^[j]) z v).1 := by
        have hf1 := hasFDerivAt_fst.comp z hTj_fd
        rw [hf1.fderiv]; rfl
      have hfst_j1 : (fderiv ℝ (Prod.fst ∘ T_δ^[j + 1]) z) v =
          (fderiv ℝ (Prod.fst ∘ T_δ) (T_δ^[j] z)) (fderiv ℝ (T_δ^[j]) z v) := by
        have hf1 := (hasFDerivAt_fst.comp (T_δ^[j] z) hTδ_fd).comp z hTj_fd
        have heq1 : (Prod.fst ∘ T_δ) ∘ T_δ^[j] = Prod.fst ∘ T_δ^[j + 1] := by
          ext w; exact congrArg Prod.fst (Function.iterate_succ_apply' T_δ j w).symm
        rw [← heq1, hf1.fderiv, ContinuousLinearMap.comp_apply,
          (hasFDerivAt_fst.comp (T_δ^[j] z) hTδ_fd).fderiv]
      rw [hfst_j, hfst_j1, Function.iterate_succ_apply']
    have hSN_eq : S_N = ∑ j ∈ Finset.range N, fun w ↦ S_δ (T_δ^[j] w) := by
      ext w; simp [S_N]
    have hsum_fd := HasFDerivAt.sum hterm
    rw [hSN_eq, hsum_fd.fderiv, sum_apply]
    have htele := Finset.sum_range_sub
      (fun j ↦ (T_δ^[j] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[j]) z dz) N
    have heq_sum : (∑ j ∈ Finset.range N,
          ((T_δ^[j + 1] z).2 • fderiv ℝ (Prod.fst ∘ T_δ^[j + 1]) z -
            (T_δ^[j] z).2 • fderiv ℝ (Prod.fst ∘ T_δ^[j]) z) dz) =
        ∑ j ∈ Finset.range N,
          ((T_δ^[j + 1] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[j + 1]) z dz -
            (T_δ^[j] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[j]) z dz) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [heq_sum, htele]
    have hf0 : fderiv ℝ (Prod.fst ∘ T_δ^[0]) z dz = dz.1 := by
      have h0 : Prod.fst ∘ T_δ^[0] = Prod.fst := rfl
      rw [h0, hasFDerivAt_fst.fderiv]; rfl
    rw [hf0]
    rfl
  exact ⟨hTδ_cd, hSδ_cd, hTδ_diff_b,
    fun j hj ↦ ⟨fun z hz ↦ ((hiter_strip j hj).1 z hz).2, (hiter_strip j hj).2.1⟩,
    hSN_cd, fun ξ y hy ↦ ⟨((hiter_strip N le_rfl).2.2 ξ y hy).1,
      ((hiter_strip N le_rfl).2.2 ξ y hy).2, hSN_per ξ y hy⟩,
    hSN_exact⟩

/-- Uniform `C^{334}` iterate proximity induction for a family of near-integrable maps
`T_δ` parameterized by `N ≥ N₁` (`δ = 1 / N`). -/
private lemma exists_rescaled_iterate_c334_proximity
    {N₁ : ℕ} {C_E : ℝ} (hN₁_ge : 1 ≤ N₁) (hCE_nn : 0 ≤ C_E)
    (T_fam : ℕ → ℝ × ℝ → ℝ × ℝ)
    (hT_cd : ∀ N ≥ N₁,
      ContDiffOn ℝ (⊤ : ℕ∞) (T_fam N) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6))
    (hT_diff : ∀ N ≥ N₁, ∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
      ‖iteratedFDeriv ℝ m
        (fun w : ℝ × ℝ ↦ T_fam N w - (w.1 + (N : ℝ)⁻¹ * (2 * Real.pi * √w.2), w.2)) z‖ ≤
        (N : ℝ)⁻¹ ^ 2 * C_E)
    (hmap_cd : ∀ N ≥ N₁, ∀ j ≤ N,
      MapsTo ((T_fam N)^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ((T_fam N)^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))) :
    ∃ K_iter : ℝ, 0 ≤ K_iter ∧
      ∀ N ≥ N₁, ∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8),
        ‖iteratedFDeriv ℝ m
          (fun w : ℝ × ℝ ↦ (T_fam N)^[N] w - (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ ≤
          K_iter * (N : ℝ)⁻¹ := by
  let U₀ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6
  let U₁ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5
  let U₂ : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8)
  have hU₀_open : IsOpen U₀ := isOpen_univ.prod isOpen_Ioo
  have hU₁_open : IsOpen U₁ := isOpen_univ.prod isOpen_Ioo
  have hU₂_open : IsOpen U₂ := isOpen_univ.prod isOpen_Ioo
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) Real.sqrt (Set.Ioo (1 / 8 : ℝ) 7) := fun t ht ↦
    (Real.contDiffAt_sqrt (by linarith [ht.1])).contDiffWithinAt
  have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 2 * Real.pi * √t) (Set.Ioo (1 / 8 : ℝ) 7) :=
    (contDiffOn_const (c := 2 * Real.pi)).mul hsqrt_cd
  obtain ⟨C_h, hCh_nn, hCh⟩ := exists_bound_iteratedDeriv_Icc (M := 335)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num : (6 : ℝ) < 7) hh_cd
  have hh2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ ↦ 2 * Real.pi * √u.2) U₀ :=
    hh_cd.comp contDiffOn_snd fun w hw ↦ ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  set K_Φ : ℝ := 2 + C_h
  have hΦ_bound : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ k, 1 ≤ k → k ≤ 334 → ∀ z ∈ U₂,
      ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ ↦ (w.1 + t * (2 * Real.pi * √w.2), w.2)) z‖ ≤ K_Φ := by
    intro t ht0 ht1 k hk1 hk334 z hz
    have hz0 : z ∈ U₀ := ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hf1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ ↦ w.1 + t * (2 * Real.pi * √w.2)) U₀ :=
      contDiffOn_fst.add ((contDiffOn_const (c := t)).mul hh2_cd)
    have hsplit := norm_iteratedFDeriv_prodMk_le k hU₀_open hz0 hf1_cd contDiffOn_snd
    have hfst : ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ ↦ w.1) z‖ ≤ 1 :=
      (norm_iteratedFDeriv_clm_le_opNorm (ContinuousLinearMap.fst ℝ ℝ ℝ) hk1 z).trans
        opNorm_fst_real_le_one
    have hsnd : ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ ↦ w.2) z‖ ≤ 1 :=
      (norm_iteratedFDeriv_clm_le_opNorm (ContinuousLinearMap.snd ℝ ℝ ℝ) hk1 z).trans
        opNorm_snd_real_le_one
    have hht : ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ ↦ t * (2 * Real.pi * √w.2)) z‖ ≤ C_h := by
      have hsc : (fun w : ℝ × ℝ ↦ t * (2 * Real.pi * √w.2)) =
          fun w ↦ t • (fun u : ℝ × ℝ ↦ 2 * Real.pi * √u.2) w := by ext w; simp
      rw [hsc, norm_iteratedFDeriv_const_smul_eq t k hU₀_open hz0 hh2_cd, abs_of_nonneg ht0]
      have h1 := (norm_iteratedFDeriv_comp_snd_le (h := fun u : ℝ ↦ 2 * Real.pi * √u)
        (a := 1 / 8) (b := 7) k ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ hh_cd).trans
        (hCh k (by omega) z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
      exact (mul_le_mul ht1 h1 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hadd1 : ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ ↦ w.1 + t * (2 * Real.pi * √w.2)) z‖ ≤
        1 + C_h :=
      (norm_iteratedFDeriv_add_le k hU₀_open hz0 contDiffOn_fst
        ((contDiffOn_const (c := t)).mul hh2_cd)).trans (add_le_add hfst hht)
    calc ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ ↦ (w.1 + t * (2 * Real.pi * √w.2), w.2)) z‖
        ≤ (1 + C_h) + 1 := hsplit.trans (add_le_add hadd1 hsnd)
      _ = K_Φ := by dsimp only [K_Φ]; ring
  have hind : ∀ m ≤ 334, ∃ K : ℝ, 0 ≤ K ∧
      ∀ N ≥ N₁, ∀ k ≤ m, ∀ j ≤ N, ∀ z ∈ U₂,
        ‖iteratedFDeriv ℝ k
          (fun w : ℝ × ℝ ↦
            (T_fam N)^[j] w - (w.1 + (j : ℝ) * (N : ℝ)⁻¹ * (2 * Real.pi * √w.2), w.2))
          z‖ ≤ K * (N : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero =>
      intro _
      set C_gr : ℝ := max 1 C_h
      set K₀ : ℝ := (C_E / C_gr) * (Real.exp C_gr - 1)
      have hCgr_pos : 0 < C_gr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hK₀_nn : 0 ≤ K₀ := by
        have h1 : 0 ≤ Real.exp C_gr - 1 := by linarith [Real.add_one_le_exp C_gr]
        positivity
      refine ⟨K₀, hK₀_nn, fun N hN k hk j hj z hz ↦ ?_⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      set δ : ℝ := (N : ℝ)⁻¹
      set T_δ : ℝ × ℝ → ℝ × ℝ := T_fam N
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        (hN₁_ge.trans hN))
      have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
      have hNδ : (N : ℝ) * δ ≤ 1 := by rw [mul_inv_cancel₀ hN_pos.ne']
      let u : ℕ → ℝ := fun i ↦
        ‖T_δ^[i] z - (z.1 + (i : ℝ) * δ * (2 * Real.pi * √z.2), z.2)‖
      have hu0 : u 0 = 0 := by simp [u]
      have hstep : ∀ i < N, u (i + 1) ≤ (1 + C_gr * δ) * u i + C_E * δ ^ 2 := by
        intro i hi
        have hmem_i : T_δ^[i] z ∈ U₁ := (hmap_cd N hN i hi.le).1 hz
        have hmem_i_Icc : T_δ^[i] z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5 :=
          ⟨trivial, hmem_i.2.1.le, hmem_i.2.2.le⟩
        have hE0 := hT_diff N hN 0 (by omega) (T_δ^[i] z) hmem_i_Icc
        rw [norm_iteratedFDeriv_zero] at hE0
        have hmv : |2 * Real.pi * √(T_δ^[i] z).2 - 2 * Real.pi * √z.2| ≤
            C_h * |(T_δ^[i] z).2 - z.2| := by
          have hconv : Convex ℝ (Set.Icc (1 / 2 : ℝ) 5) := convex_Icc (1 / 2 : ℝ) 5
          have hm1 := hconv.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ ↦ 2 * Real.pi * √t)
            (x := z.2) (y := (T_δ^[i] z).2)
            (fun t ht ↦ ((hh_cd.contDiffAt (isOpen_Ioo.mem_nhds
              ⟨by linarith [ht.1], by linarith [ht.2]⟩)).differentiableAt (by simp)))
            (fun t ht ↦ by
              have hb := hCh 1 (by omega) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
              rwa [iteratedDeriv_one] at hb)
            ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ ⟨hmem_i.2.1.le, hmem_i.2.2.le⟩
          simpa [Real.norm_eq_abs] using hm1
        have hsplit : T_δ^[i + 1] z - (z.1 + ((i + 1 : ℕ) : ℝ) * δ * (2 * Real.pi * √z.2), z.2) =
            (T_δ^[i] z - (z.1 + (i : ℝ) * δ * (2 * Real.pi * √z.2), z.2)) +
            (δ * (2 * Real.pi * √(T_δ^[i] z).2 - 2 * Real.pi * √z.2), 0) +
            (T_δ (T_δ^[i] z) -
              ((T_δ^[i] z).1 + δ * (2 * Real.pi * √(T_δ^[i] z).2), (T_δ^[i] z).2)) := by
          rw [Function.iterate_succ_apply']
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;>
            push_cast <;> ring
        have hmid : ‖(δ * (2 * Real.pi * √(T_δ^[i] z).2 - 2 * Real.pi * √z.2), (0 : ℝ))‖ ≤
            C_gr * δ * u i := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs,
            abs_mul, abs_of_pos hδ_pos]
          have hy_le : |(T_δ^[i] z).2 - z.2| ≤ u i := by
            have := norm_snd_le (T_δ^[i] z - (z.1 + (i : ℝ) * δ * (2 * Real.pi * √z.2), z.2))
            simpa [u, Real.norm_eq_abs] using this
          calc δ * |2 * Real.pi * √(T_δ^[i] z).2 - 2 * Real.pi * √z.2|
              ≤ δ * (C_h * |(T_δ^[i] z).2 - z.2|) := by gcongr
            _ ≤ δ * (C_gr * u i) := by gcongr; exact le_max_right _ _
            _ = C_gr * δ * u i := by ring
        calc u (i + 1)
            ≤ ‖T_δ^[i] z - (z.1 + (i : ℝ) * δ * (2 * Real.pi * √z.2), z.2)‖ +
              ‖(δ * (2 * Real.pi * √(T_δ^[i] z).2 - 2 * Real.pi * √z.2), (0 : ℝ))‖ +
              ‖T_δ (T_δ^[i] z) -
                ((T_δ^[i] z).1 + δ * (2 * Real.pi * √(T_δ^[i] z).2), (T_δ^[i] z).2)‖ := by
              dsimp only [u]; rw [hsplit]
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ u i + C_gr * δ * u i + δ ^ 2 * C_E := add_le_add (add_le_add le_rfl hmid) hE0
          _ = (1 + C_gr * δ) * u i + C_E * δ ^ 2 := by ring
      rw [norm_iteratedFDeriv_zero]
      exact discrete_gronwall hCgr_pos hCE_nn hδ_pos hNδ hu0 hstep j hj
    | succ m ih =>
      intro hm334
      obtain ⟨K_prev, hKp_nn, hKp⟩ := ih (by omega)
      set M_f : ℝ := max 1 (K_Φ + K_prev)
      have hMf_ge : 1 ≤ M_f := le_max_left _ _
      obtain ⟨K_hsub, hKhsub_nn, hKhsub⟩ := exists_const_norm_iteratedFDeriv_comp_sub
        (E := ℝ × ℝ) (m + 1) C_h M_f hCh_nn hMf_ge
      set C_comp : ℝ := (((m + 1).factorial : ℝ) * C_E)
      set C_gr : ℝ := max 1 (K_hsub + C_comp)
      set D_gr : ℝ := K_hsub * K_prev + C_comp * (M_f ^ (m + 1) + K_Φ)
      set K_next : ℝ := max K_prev ((D_gr / C_gr) * (Real.exp C_gr - 1))
      have hCgr_pos : 0 < C_gr := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hDgr_nn : 0 ≤ D_gr := by positivity
      have hKnext_nn : 0 ≤ K_next := le_max_of_le_left hKp_nn
      refine ⟨K_next, hKnext_nn, fun N hN k hk j hj z hz ↦ ?_⟩
      set δ : ℝ := (N : ℝ)⁻¹
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        (hN₁_ge.trans hN))
      have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
      have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (hN₁_ge.trans hN))
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact (hKp N hN k (by omega) j hj z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
      · set T_δ : ℝ × ℝ → ℝ × ℝ := T_fam N
        have hNδ : (N : ℝ) * δ ≤ 1 := by rw [mul_inv_cancel₀ hN_pos.ne']
        let Φ : ℕ → ℝ × ℝ → ℝ × ℝ := fun i w ↦
          (w.1 + (i : ℝ) * δ * (2 * Real.pi * √w.2), w.2)
        let u : ℕ → ℝ := fun i ↦ ‖iteratedFDeriv ℝ (m + 1) (fun w ↦ T_δ^[i] w - Φ i w) z‖
        have hu0 : u 0 = 0 := by
          dsimp only [u, Φ]
          have h0 : (fun w : ℝ × ℝ ↦ T_δ^[0] w - (w.1 + (0 : ℕ) * δ * (2 * Real.pi * √w.2), w.2)) =
              fun _ ↦ (0 : ℝ × ℝ) := by ext w <;> simp
          rw [h0, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
        have hstep : ∀ i < N, u (i + 1) ≤ (1 + C_gr * δ) * u i + D_gr * δ ^ 2 := by
          intro i hi
          have hmem_i : MapsTo (T_δ^[i]) U₂ U₁ := (hmap_cd N hN i hi.le).1
          have hcd_i : ContDiffOn ℝ (⊤ : ℕ∞) (T_δ^[i]) U₂ := (hmap_cd N hN i hi.le).2
          have hΦ_cd : ∀ r : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ r) U₂ := fun r ↦
            (contDiffOn_fst.add ((contDiffOn_const (c := (r : ℝ) * δ)).mul
              (hh_cd.comp contDiffOn_snd fun w hw ↦
                ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩))).prodMk contDiffOn_snd
          have hdiff_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ T_δ^[i] w - Φ i w) U₂ :=
            hcd_i.sub (hΦ_cd i)
          let G_δ : ℝ × ℝ → ℝ × ℝ := fun w ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)
          have hGδ_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_δ U₁ :=
            ((hT_cd N hN).mono fun w hw ↦ ⟨trivial, by linarith [hw.2.1], by linarith [hw.2.2]⟩).sub
              ((contDiffOn_fst.add ((contDiffOn_const (c := δ)).mul (hh_cd.comp contDiffOn_snd
                fun w hw ↦ ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩))).prodMk contDiffOn_snd)
          have hsnd_i_maps : MapsTo (fun w : ℝ × ℝ ↦ (T_δ^[i] w).2) U₂ (Set.Ioo (1 / 8 : ℝ) 7) :=
            fun w hw ↦ ⟨by linarith [(hmem_i hw).2.1], by linarith [(hmem_i hw).2.2]⟩
          have hcd_h : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun w : ℝ × ℝ ↦ 2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2) U₂ :=
            (hh_cd.comp (contDiffOn_snd.comp hcd_i (mapsTo_univ _ _)) hsnd_i_maps).sub
              (hh_cd.comp contDiffOn_snd fun w hw ↦ ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
          have hmid_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun w : ℝ × ℝ ↦ (δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2), (0 : ℝ)))
              U₂ :=
            ((contDiffOn_const (c := δ)).mul hcd_h).prodMk contDiffOn_const
          have hGcomp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (G_δ ∘ T_δ^[i]) U₂ := hGδ_cd.comp hcd_i hmem_i
          have hev_split : (fun w ↦ T_δ^[i + 1] w - Φ (i + 1) w) =ᶠ[𝓝 z]
              fun w ↦ ((T_δ^[i] w - Φ i w) +
                (δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2), (0 : ℝ))) +
                (G_δ ∘ T_δ^[i]) w :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₂, hU₂_open.mem_nhds hz, fun w _ ↦ by
              dsimp only [Φ, G_δ, Function.comp_apply]
              rw [Function.iterate_succ_apply']
              ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;>
                push_cast <;> ring⟩
          have hadd_step : ‖iteratedFDeriv ℝ (m + 1) (fun w ↦ T_δ^[i + 1] w - Φ (i + 1) w) z‖ ≤
              u i +
              ‖iteratedFDeriv ℝ (m + 1)
                (fun w : ℝ × ℝ ↦ (δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2),
                  (0 : ℝ))) z‖ +
              ‖iteratedFDeriv ℝ (m + 1) (G_δ ∘ T_δ^[i]) z‖ := by
            rw [(hev_split.iteratedFDeriv ℝ (m + 1)).eq_of_nhds]
            exact (norm_iteratedFDeriv_add_le (m + 1) hU₂_open hz (hdiff_cd.add hmid_cd)
              hGcomp_cd).trans (add_le_add
                (norm_iteratedFDeriv_add_le (m + 1) hU₂_open hz hdiff_cd hmid_cd) le_rfl)
          have hTi_prev : ∀ r, 1 ≤ r → r < m + 1 → ‖iteratedFDeriv ℝ r (T_δ^[i]) z‖ ≤ M_f := by
            intro r hr1 hrm
            have ht0 : 0 ≤ (i : ℝ) * δ := by positivity
            have ht1 : (i : ℝ) * δ ≤ 1 := by
              have hiN : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi.le
              calc (i : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hiN hδ_pos.le
                _ ≤ 1 := hNδ
            have hΦr := hΦ_bound ((i : ℝ) * δ) ht0 ht1 r hr1 (by omega) z hz
            have hDr := hKp N hN r (by omega) i hi.le z hz
            have hsum_eq : T_δ^[i] = fun w ↦ (T_δ^[i] w - Φ i w) + Φ i w := by ext w <;> simp
            rw [hsum_eq]
            have hKδ : K_prev * δ ≤ K_prev := mul_le_of_le_one_right hKp_nn hδ1
            exact ((norm_iteratedFDeriv_add_le r hU₂_open hz hdiff_cd (hΦ_cd i)).trans
              (add_le_add (hDr.trans hKδ) hΦr)).trans
              (by linarith [le_max_right (1 : ℝ) (K_Φ + K_prev)])
          have hmid_bound : ‖iteratedFDeriv ℝ (m + 1)
              (fun w : ℝ × ℝ ↦ (δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2),
                (0 : ℝ))) z‖ ≤
              δ * (K_hsub * (u i + K_prev * δ)) := by
            have hpm := norm_iteratedFDeriv_prodMk_le (m + 1) hU₂_open hz
              ((contDiffOn_const (c := δ)).mul hcd_h) (contDiffOn_const (c := (0 : ℝ)))
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero,
              add_zero] at hpm
            have hsc_h : ‖iteratedFDeriv ℝ (m + 1)
                (fun w : ℝ × ℝ ↦ δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2)) z‖ =
                δ * ‖iteratedFDeriv ℝ (m + 1)
                  (fun w : ℝ × ℝ ↦ 2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2) z‖ := by
              have hfun :
                  (fun w : ℝ × ℝ ↦ δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2)) =
                  fun w ↦ δ • (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2) := by
                ext w; simp
              rw [hfun, norm_iteratedFDeriv_const_smul_eq δ (m + 1) hU₂_open hz hcd_h,
                abs_of_pos hδ_pos]
            have hsub_b := hKhsub (h := fun t : ℝ ↦ 2 * Real.pi * √t)
              (f := fun w : ℝ × ℝ ↦ (T_δ^[i] w).2) (g := fun w : ℝ × ℝ ↦ w.2)
              hU₂_open hz (by norm_num : (1 / 8 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 5)
              (by norm_num : (5 : ℝ) < 7) hh_cd (contDiffOn_snd.comp hcd_i (mapsTo_univ _ _))
              contDiffOn_snd (fun w hw ↦ ⟨(hmem_i hw).2.1.le, (hmem_i hw).2.2.le⟩)
              (fun w hw ↦ ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
              (fun r hr t ht ↦ hCh r (by omega) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
              (fun r hr1 hrm ↦ (norm_iteratedFDeriv_snd_le r hU₂_open hz hcd_i).trans
                (hTi_prev r hr1 hrm))
              (fun r hr1 _ ↦
                ((norm_iteratedFDeriv_clm_le_opNorm (ContinuousLinearMap.snd ℝ ℝ ℝ) hr1 z).trans
                  opNorm_snd_real_le_one).trans hMf_ge)
              (δ := u i + K_prev * δ) (add_nonneg (norm_nonneg _) (by positivity))
              (fun r hr ↦ by
                have hle := norm_iteratedFDeriv_snd_le r hU₂_open hz hdiff_cd
                have heq_s : (fun w : ℝ × ℝ ↦ (T_δ^[i] w - Φ i w).2) =
                    fun w ↦ (T_δ^[i] w).2 - w.2 := by ext w; simp [Φ]
                rw [heq_s] at hle
                rcases lt_or_eq_of_le hr with hlt | rfl
                · exact hle.trans ((hKp N hN r (by omega) i hi.le z hz).trans
                    (le_add_of_nonneg_left (norm_nonneg _)))
                · exact hle.trans (le_add_of_nonneg_right (by positivity)))
              (m + 1) le_rfl
            calc ‖iteratedFDeriv ℝ (m + 1)
                    (fun w : ℝ × ℝ ↦ (δ * (2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2),
                      (0 : ℝ))) z‖
                ≤ δ * ‖iteratedFDeriv ℝ (m + 1)
                    (fun w : ℝ × ℝ ↦ 2 * Real.pi * √(T_δ^[i] w).2 - 2 * Real.pi * √w.2) z‖ := by
                  rwa [← hsc_h]
              _ ≤ δ * (K_hsub * (u i + K_prev * δ)) := by gcongr
          have hG_bound : ‖iteratedFDeriv ℝ (m + 1) (G_δ ∘ T_δ^[i]) z‖ ≤
              δ ^ 2 * (C_comp * (M_f ^ (m + 1) + K_Φ + u i)) := by
            have hlin := norm_iteratedFDeriv_comp_linear_top (m := m + 1) (Nat.succ_pos m)
              hU₂_open hU₁_open hz hmem_i hGδ_cd hcd_i (C := δ ^ 2 * C_E) (M := M_f)
              (fun r hr ↦ hT_diff N hN r (by omega) (T_δ^[i] z)
                ⟨trivial, (hmem_i hz).2.1.le, (hmem_i hz).2.2.le⟩)
              hMf_ge (fun r hr1 hrm ↦ (hTi_prev r hr1 hrm).trans (le_self_pow₀ hMf_ge (by omega)))
            have htop : ‖iteratedFDeriv ℝ (m + 1) (T_δ^[i]) z‖ ≤ u i + K_Φ := by
              have ht0 : 0 ≤ (i : ℝ) * δ := by positivity
              have ht1 : (i : ℝ) * δ ≤ 1 := by
                have hiN : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi.le
                calc (i : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hiN hδ_pos.le
                  _ ≤ 1 := hNδ
              have hΦm := hΦ_bound ((i : ℝ) * δ) ht0 ht1 (m + 1) (Nat.succ_pos m) hm334 z hz
              have hsum_eq : T_δ^[i] = fun w ↦ (T_δ^[i] w - Φ i w) + Φ i w := by ext w <;> simp
              rw [hsum_eq]
              exact (norm_iteratedFDeriv_add_le (m + 1) hU₂_open hz hdiff_cd (hΦ_cd i)).trans
                (add_le_add le_rfl hΦm)
            calc ‖iteratedFDeriv ℝ (m + 1) (G_δ ∘ T_δ^[i]) z‖
                ≤ ((m + 1).factorial : ℝ) * (δ ^ 2 * C_E) *
                    (M_f ^ (m + 1) + ‖iteratedFDeriv ℝ (m + 1) (T_δ^[i]) z‖) := hlin
              _ ≤ ((m + 1).factorial : ℝ) * (δ ^ 2 * C_E) * (M_f ^ (m + 1) + (u i + K_Φ)) := by
                    gcongr
              _ = δ ^ 2 * (C_comp * (M_f ^ (m + 1) + K_Φ + u i)) := by dsimp only [C_comp]; ring
          have hC_comp_δ : δ ^ 2 * (C_comp * u i) ≤ δ * (C_comp * u i) := by
            have h1 : 0 ≤ C_comp * u i := mul_nonneg (by positivity) (norm_nonneg _)
            have hδ2_le : δ ^ 2 ≤ δ := by
              rw [sq]
              exact mul_le_of_le_one_right hδ_pos.le hδ1
            exact mul_le_mul_of_nonneg_right hδ2_le h1
          have hCgr_ge : K_hsub + C_comp ≤ C_gr := le_max_right _ _
          have hu_nn : 0 ≤ u i := norm_nonneg _
          calc u (i + 1)
              ≤ u i + δ * (K_hsub * (u i + K_prev * δ)) +
                  δ ^ 2 * (C_comp * (M_f ^ (m + 1) + K_Φ + u i)) :=
                hadd_step.trans (add_le_add (add_le_add le_rfl hmid_bound) hG_bound)
            _ = u i + δ * (K_hsub * u i) + δ ^ 2 * (C_comp * u i) +
                  (K_hsub * K_prev + C_comp * (M_f ^ (m + 1) + K_Φ)) * δ ^ 2 := by ring
            _ ≤ u i + δ * (K_hsub * u i) + δ * (C_comp * u i) + D_gr * δ ^ 2 := by
                dsimp only [D_gr]; linarith
            _ = (1 + (K_hsub + C_comp) * δ) * u i + D_gr * δ ^ 2 := by ring
            _ ≤ (1 + C_gr * δ) * u i + D_gr * δ ^ 2 := by gcongr
        exact (discrete_gronwall hCgr_pos hDgr_nn hδ_pos hNδ hu0 hstep j hj).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pos.le)
  obtain ⟨K_iter, hKiter_nn, hKiter⟩ := hind 334 le_rfl
  refine ⟨K_iter, hKiter_nn, fun N hN m hm z hz ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (hN₁_ge.trans hN))
  have hNδ : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
  have hbound := hKiter N hN m hm N le_rfl z hz
  simpa only [hNδ, one_mul] using hbound

/-- **Uniform `C^{334}` iterate proximity, exactness, and equivariance of the rescaled Lazutkin
`N`-fold iterate.** For a smooth near-boundary action-angle map `(T_act, S_act)` in Lazutkin
normal form, there exist `N₁ ≥ 1` and constants `C_E, K_iter ≥ 0` such that for all `N ≥ N₁`
(with `δ = (N : ℝ)⁻¹`, `T_δ(ξ, y) = ((T_act (ξ, δ² y)).1, (T_act (ξ, δ² y)).2 / δ²)`,
`S_δ(ξ, y) = S_act (ξ, δ² y) / δ²`), the `N`-fold iterate `T_δ^[N]` and summed potential
`S_N(z) = ∑ j ∈ Finset.range N, S_δ (T_δ^[j] z)` are `C^∞`, `2π`-equivariant, and exact on
`ℝ × (5/8, 37/8)`, map `ℝ × (5/8, 37/8)` into `ℝ × (1/2, 5)`, and satisfy
`‖iteratedFDeriv ℝ m (T_δ^[N] - F₀) z‖ ≤ K_iter / N` for all `m ≤ 334`. -/
theorem exists_rescaled_lazutkin_iterate_bounds
    {y₀ : ℝ} {R_X R_Y : ℝ × ℝ → ℝ} {T_act : ℝ × ℝ → ℝ × ℝ} {S_act : ℝ × ℝ → ℝ}
    (hy₀ : 0 < y₀)
    (hRX_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_X ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hRY_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_Y ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hR_per : ∀ x y : ℝ, |y| < y₀ → R_X (x + 1, y) = R_X (x, y) ∧ R_Y (x + 1, y) = R_Y (x, y))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)))
    (hT_nf : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      T_act (ξ, η) =
        (ξ + 2 * Real.pi * √η + 2 * Real.pi * η * R_X (ξ / (2 * Real.pi), √η),
          (√η + η * √η * R_Y (ξ / (2 * Real.pi), √η)) ^ 2))
    (hT_per : ∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
      (T_act (ξ + 2 * Real.pi, η)).1 = (T_act (ξ, η)).1 + 2 * Real.pi ∧
      (T_act (ξ + 2 * Real.pi, η)).2 = (T_act (ξ, η)).2 ∧
      S_act (ξ + 2 * Real.pi, η) = S_act (ξ, η))
    (hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2), ∀ dz : ℝ × ℝ,
      fderiv ℝ S_act z dz = (T_act z).2 * fderiv ℝ (Prod.fst ∘ T_act) z dz - z.2 * dz.1) :
    ∃ (N₁ : ℕ) (C_E K_iter : ℝ), 1 ≤ N₁ ∧ 0 ≤ C_E ∧ 0 ≤ K_iter ∧
      ∀ N : ℕ, N₁ ≤ N →
        let δ : ℝ := (N : ℝ)⁻¹
        let T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
          ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
        let S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
        let S_N : ℝ × ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range N, S_δ (T_δ^[j] z)
        6 * δ ^ 2 < y₀ ^ 2 ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) S_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
        (∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
          ‖iteratedFDeriv ℝ m
            (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) z‖ ≤
            δ ^ 2 * C_E) ∧
        (∀ j ≤ N, MapsTo (T_δ^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))
          ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (T_δ^[N]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) S_N ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8)) ∧
        (∀ ξ : ℝ, ∀ y ∈ Set.Ioo (5 / 8 : ℝ) (37 / 8),
          (T_δ^[N] (ξ + 2 * Real.pi, y)).1 = (T_δ^[N] (ξ, y)).1 + 2 * Real.pi ∧
          (T_δ^[N] (ξ + 2 * Real.pi, y)).2 = (T_δ^[N] (ξ, y)).2 ∧
          S_N (ξ + 2 * Real.pi, y) = S_N (ξ, y)) ∧
        (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8), ∀ dz : ℝ × ℝ,
          fderiv ℝ S_N z dz =
            (T_δ^[N] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[N]) z dz - z.2 * dz.1) ∧
        (∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8),
          ‖iteratedFDeriv ℝ m
            (fun w : ℝ × ℝ ↦ T_δ^[N] w - (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ ≤
            K_iter * δ) := by
  obtain ⟨N₁, C_E, hN₁_ge, hCE_nn, hstep⟩ :=
    exists_rescaled_single_step_bounds hy₀ hRX_cd hRY_cd hR_per
  let T_fam : ℕ → ℝ × ℝ → ℝ × ℝ := fun N z ↦
    ((T_act (z.1, (N : ℝ)⁻¹ ^ 2 * z.2)).1, (T_act (z.1, (N : ℝ)⁻¹ ^ 2 * z.2)).2 / (N : ℝ)⁻¹ ^ 2)
  have hbasic : ∀ N ≥ N₁,
      let δ : ℝ := (N : ℝ)⁻¹
      let T_δ : ℝ × ℝ → ℝ × ℝ := T_fam N
      let S_δ : ℝ × ℝ → ℝ := fun z ↦ S_act (z.1, δ ^ 2 * z.2) / δ ^ 2
      let S_N : ℝ × ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range N, S_δ (T_δ^[j] z)
      6 * δ ^ 2 < y₀ ^ 2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) ∧
      (∀ m ≤ 334, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
        ‖iteratedFDeriv ℝ m
          (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)) z‖ ≤ δ ^ 2 * C_E) ∧
      (∀ j ≤ N, MapsTo (T_δ^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (T_δ^[j]) ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_N ((Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8)) ∧
      (∀ ξ : ℝ, ∀ y ∈ Set.Ioo (5 / 8 : ℝ) (37 / 8),
        (T_δ^[N] (ξ + 2 * Real.pi, y)).1 = (T_δ^[N] (ξ, y)).1 + 2 * Real.pi ∧
        (T_δ^[N] (ξ + 2 * Real.pi, y)).2 = (T_δ^[N] (ξ, y)).2 ∧
        S_N (ξ + 2 * Real.pi, y) = S_N (ξ, y)) ∧
      (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (5 / 8 : ℝ) (37 / 8), ∀ dz : ℝ × ℝ,
        fderiv ℝ S_N z dz =
          (T_δ^[N] z).2 * fderiv ℝ (Prod.fst ∘ T_δ^[N]) z dz - z.2 * dz.1) := by
    intro N hN
    obtain ⟨_, hCEδ, h6δ2, hE_cd, hE_b⟩ := hstep N hN
    have hb := rescaled_iterate_basic_properties (hN₁_ge.trans hN) hT_cd hS_cd hT_nf hT_per
      hS_exact hCEδ h6δ2 hE_cd hE_b
    exact ⟨h6δ2, hb⟩
  obtain ⟨K_iter, hKiter_nn, hKiter⟩ := exists_rescaled_iterate_c334_proximity hN₁_ge hCE_nn T_fam
    (fun N hN ↦ (hbasic N hN).2.1) (fun N hN ↦ (hbasic N hN).2.2.2.1)
    (fun N hN ↦ (hbasic N hN).2.2.2.2.1)
  refine ⟨N₁, C_E, K_iter, hN₁_ge, hCE_nn, hKiter_nn, fun N hN ↦ ?_⟩
  obtain ⟨h6δ2, hTδ_cd, hSδ_cd, hTδ_diff, hmap_cd, hSN_cd, hper, hexact⟩ := hbasic N hN
  exact ⟨h6δ2, hTδ_cd, hSδ_cd, hTδ_diff, fun j hj ↦ (hmap_cd j hj).1, (hmap_cd N le_rfl).2,
    hSN_cd, hper, hexact, hKiter N hN⟩

end PaperLib.Dynamics.Billiard

end
