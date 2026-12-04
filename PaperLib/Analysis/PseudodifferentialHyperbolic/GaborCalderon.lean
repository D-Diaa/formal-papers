/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.GaborReproducing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Fourier.Decay

/-!
# Uniform-in-`τ ∈ [0, 1]` `S^0_{0,0}` Calderón–Vaillancourt Theorem

Using the Gabor reproducing formula and phase-space shift identity from `GaborReproducing`, we
prove the quantitative `S^0_{0,0}` Calderón–Vaillancourt bound for `quadTau τ`, uniform in
`τ ∈ [0, 1]`:

- `exists_bound_quadTau_gaborAtom_S00`: off-diagonal decay of Gabor matrix elements
  `‖Q_τ(f; g_w, g_{w'})‖ ≤ C_n · B · (1 + ‖w - w'‖)^{-(2n + 1)}`.
- `exists_bound_quadTau_S00`: Schur's test on Gabor coefficients yields
  `‖Q_τ(f; u, v)‖ ≤ C_n · B · ‖u‖_{L²} · ‖v‖_{L²}` for `f ∈ C^{2n+1}` with
  `‖D^k f‖_∞ ≤ B`.
-/

public section

open MeasureTheory Complex Real Filter Topology
open scoped FourierTransform ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap
  NNReal ENNReal

namespace TauCeti.Symbol

section CalderonVaillancourt

/-- Off-diagonal decay of Gabor matrix elements `Q_τ(f; g_w, g_{w'})`, uniform in
`τ ∈ [0, 1]`. -/
theorem exists_bound_quadTau_gaborAtom_S00 (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (f : CoordinateSpace (n + n) → ℂ), ContDiff ℝ (2 * n + 1) f →
      ∀ (B : ℝ), 0 ≤ B →
      (∀ k ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ w w' : CoordinateSpace (n + n),
        ‖quadTau τ f (gaborAtom w) (gaborAtom w')‖ ≤
          C * B * (1 + ‖w - w'‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
  set N : ℕ := 2 * n + 1
  have hW : ∀ k ≤ N, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n))) ∧
      ∫ z : CoordinateSpace (n + n),
        ‖iteratedFDeriv ℝ k (wignerTau τ (gaborWindow n) (gaborWindow n)) z‖ ≤ Ck :=
    fun k _ ↦ exists_uniform_L1_iteratedFDeriv_wignerTau_gaborWindow n k
  choose Cw hCw0 hCw using hW
  set CW : ℝ := ∑ k ∈ Finset.range (N + 1), if hk : k ≤ N then Cw k hk else 0
  have hCW0 : 0 ≤ CW := Finset.sum_nonneg fun k _ ↦ by
    split_ifs with hk
    · exact hCw0 k hk
    · exact le_rfl
  have hCw_le : ∀ k (hk : k ≤ N), Cw k hk ≤ CW := fun k hk ↦ by
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc Cw k hk = (if h : k ≤ N then Cw k h else 0) := by simp [hk]
      _ ≤ CW := Finset.single_le_sum
          (f := fun i ↦ if hi : i ≤ N then Cw i hi else 0)
          (fun i _ ↦ by
            split_ifs with hi
            · exact hCw0 i hi
            · exact le_rfl) hmem
  set Csum : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * CW
  set C₀ : ℝ := (2 : ℝ) ^ N * (CW + (2 * π)⁻¹ ^ N * Csum)
  refine ⟨C₀, by positivity, fun τ hτ f hf B hB0 hB w w' ↦ ?_⟩
  rw [norm_quadTau_gaborAtom_eq_norm_fourier]
  set c := w' + phaseJoin n ((1 - τ) • phaseFst (w - w'), τ • phaseSnd (w - w'))
  set W := wignerTau τ (gaborWindow n) (gaborWindow n)
  let g : CoordinateSpace (n + n) → ℂ := fun z ↦ f (z + c) * W z
  obtain ⟨_, _, hW_smooth_raw⟩ := exists_uniform_decay_iteratedFDeriv_wignerTau_gaborWindow n 0 0
  have hW_smooth : ContDiff ℝ ∞ W := (hW_smooth_raw τ hτ).1
  have hf_shift : ContDiff ℝ N (fun z ↦ f (z + c)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hg_smooth : ContDiff ℝ N g :=
    hf_shift.mul (hW_smooth.of_le (mod_cast le_top))
  have hg_int : ∀ m ≤ N, Integrable (iteratedFDeriv ℝ m g) := fun m hm ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ m g) :=
      hg_smooth.continuous_iteratedFDeriv (mod_cast hm)
    have hdom : Integrable (fun z : CoordinateSpace (n + n) ↦
        ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * B) * ‖iteratedFDeriv ℝ (m - i) W z‖) :=
      integrable_finsetSum _ fun i _ ↦
        ((hCw (m - i) ((Nat.sub_le m i).trans hm) τ hτ).1.norm).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    refine (norm_iteratedFDeriv_mul_le hf_shift (hW_smooth.of_le (mod_cast le_top)) z
      (mod_cast hm)).trans ?_
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDeriv_comp_add_right]
    have hfi : ‖iteratedFDeriv ℝ i f (z + c)‖ ≤ B := hB i (him.trans hm) (z + c)
    gcongr
  have h0_bd : ‖𝓕 g (sympJ n (w - w'))‖ ≤ B * CW := by
    calc ‖𝓕 g (sympJ n (w - w'))‖
        ≤ ∫ z : CoordinateSpace (n + n), ‖g z‖ := Real.norm_fourier_le_integral_norm _ _
      _ ≤ ∫ z : CoordinateSpace (n + n), B * ‖W z‖ := by
          have hint0 : Integrable g := by
            have := hg_int 0 (Nat.zero_le N)
            simpa [integrable_norm_iff hg_smooth.continuous.aestronglyMeasurable,
              norm_iteratedFDeriv_zero] using this.norm
          refine integral_mono hint0.norm
            ((integrable_wignerTau τ (gaborWindow n) (gaborWindow n)).norm.const_mul B)
            fun z ↦ ?_
          dsimp only [g]
          rw [norm_mul]
          have hfz : ‖f (z + c)‖ ≤ B := by
            simpa [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le N) (z + c)
          exact mul_le_mul_of_nonneg_right hfz (norm_nonneg _)
      _ = B * ∫ z : CoordinateSpace (n + n), ‖W z‖ := integral_const_mul _ _
      _ ≤ B * Cw 0 (Nat.zero_le N) := by
          gcongr
          simpa [norm_iteratedFDeriv_zero] using (hCw 0 (Nat.zero_le N) τ hτ).2
      _ ≤ B * CW := by gcongr; exact hCw_le 0 (Nat.zero_le N)
  have hN_bd : ‖w - w'‖ ^ N * ‖𝓕 g (sympJ n (w - w'))‖ ≤
      (2 * π)⁻¹ ^ N * Csum * B := by
    have hibp :=
      TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
        (fun m hm ↦ hg_smooth.differentiable_iteratedFDeriv (by exact_mod_cast hm)) hg_int
        (sympJ n (w - w'))
    rw [LinearIsometryEquiv.norm_map] at hibp
    have hD_int : ∫ z : CoordinateSpace (n + n), ‖iteratedFDeriv ℝ N g z‖ ≤ Csum * B := by
      have hdom : Integrable (fun z : CoordinateSpace (n + n) ↦
          ∑ i ∈ Finset.range (N + 1),
            ((N.choose i : ℝ) * B) * ‖iteratedFDeriv ℝ (N - i) W z‖) :=
        integrable_finsetSum _ fun i _ ↦
          ((hCw (N - i) (Nat.sub_le N i) τ hτ).1.norm).const_mul _
      calc ∫ z : CoordinateSpace (n + n), ‖iteratedFDeriv ℝ N g z‖
          ≤ ∫ z : CoordinateSpace (n + n), ∑ i ∈ Finset.range (N + 1),
              ((N.choose i : ℝ) * B) * ‖iteratedFDeriv ℝ (N - i) W z‖ := by
            refine integral_mono (hg_int N le_rfl).norm hdom fun z ↦ ?_
            refine (norm_iteratedFDeriv_mul_le hf_shift (hW_smooth.of_le (mod_cast le_top)) z
              le_rfl).trans ?_
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDeriv_comp_add_right]
            have hfi : ‖iteratedFDeriv ℝ i f (z + c)‖ ≤ B := hB i hiN (z + c)
            gcongr
        _ = ∑ i ∈ Finset.range (N + 1),
              ((N.choose i : ℝ) * B) *
                ∫ z : CoordinateSpace (n + n), ‖iteratedFDeriv ℝ (N - i) W z‖ := by
            rw [integral_finsetSum _ fun i _ ↦
              ((hCw (N - i) (Nat.sub_le N i) τ hτ).1.norm).const_mul _]
            refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        _ ≤ ∑ i ∈ Finset.range (N + 1), ((N.choose i : ℝ) * B) * CW := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := (hCw (N - i) (Nat.sub_le N i) τ hτ).2
            have h2 := hCw_le (N - i) (Nat.sub_le N i)
            gcongr; exact h1.trans h2
        _ = Csum * B := by
            dsimp only [Csum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [mul_pow, mul_assoc] at hibp
    have h2pi : 0 < (2 * π) ^ N := by positivity
    calc ‖w - w'‖ ^ N * ‖𝓕 g (sympJ n (w - w'))‖
        = ((2 * π) ^ N)⁻¹ *
            ((2 * π) ^ N * (‖w - w'‖ ^ N * ‖𝓕 g (sympJ n (w - w'))‖)) := by
          field_simp [h2pi.ne']
      _ ≤ ((2 * π) ^ N)⁻¹ * (Csum * B) :=
          mul_le_mul_of_nonneg_left (hibp.trans hD_int) (by positivity)
      _ = (2 * π)⁻¹ ^ N * Csum * B := by rw [inv_pow]; ring
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have hpow : (1 + ‖w - w'‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖w - w'‖ ^ N) := by
    rcases le_total 1 ‖w - w'‖ with h1 | h1
    · calc (1 + ‖w - w'‖) ^ N ≤ (2 * ‖w - w'‖) ^ N := by gcongr; linarith
        _ = (2 : ℝ) ^ N * ‖w - w'‖ ^ N := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ N * (1 + ‖w - w'‖ ^ N) := by gcongr; linarith
    · calc (1 + ‖w - w'‖) ^ N ≤ (2 : ℝ) ^ N := by gcongr; linarith
        _ = (2 : ℝ) ^ N * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ N * (1 + ‖w - w'‖ ^ N) := by
            gcongr; linarith [pow_nonneg (norm_nonneg (w - w')) N]
  calc ‖𝓕 g (sympJ n (w - w'))‖ * (1 + ‖w - w'‖) ^ N
      ≤ ‖𝓕 g (sympJ n (w - w'))‖ * ((2 : ℝ) ^ N * (1 + ‖w - w'‖ ^ N)) := by gcongr
    _ = (2 : ℝ) ^ N * (‖𝓕 g (sympJ n (w - w'))‖ +
          ‖w - w'‖ ^ N * ‖𝓕 g (sympJ n (w - w'))‖) := by ring
    _ ≤ (2 : ℝ) ^ N * (B * CW + (2 * π)⁻¹ ^ N * Csum * B) := by gcongr
    _ = C₀ * B := by dsimp only [C₀]; ring

private theorem integrable_norm_sq_gaborTransform {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    Integrable (fun w : CoordinateSpace (n + n) ↦ ‖gaborTransform u w‖ ^ 2) := by
  obtain ⟨Cu, _, hCu⟩ := exists_one_add_norm_pow_mul_norm_gaborTransform_le u 0
  refine ((integrable_gaborTransform u).norm.const_mul Cu).mono'
    ((continuous_gaborTransform u).norm.pow 2).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (by simpa using hCu w) (norm_nonneg _)

private theorem gaborTransform_eq_zero_of_norm_toLp_eq_zero {n : ℕ}
    (u : 𝓢(CoordinateSpace n, ℂ))
    (hu : ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ = 0)
    (w : CoordinateSpace (n + n)) :
    gaborTransform u w = 0 := by
  have hsq : ∫ w' : CoordinateSpace (n + n), ‖gaborTransform u w'‖ ^ 2 = 0 := by
    rw [integral_norm_sq_gaborTransform, hu, sq, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_norm_sq_gaborTransform u)).mp hsq
  have hzero_ae : ∀ᵐ w' ∂(volume : Measure (CoordinateSpace (n + n))),
      gaborTransform u w' = 0 := hae.mono fun w' hw' ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hw')
  exact congrFun
    (((continuous_gaborTransform u).ae_eq_iff_eq volume continuous_const).mp hzero_ae) w

/-- **Quantitative `S^0_{0,0}` Calderón–Vaillancourt theorem**, uniform in `τ ∈ [0, 1]`:
if `f ∈ C^{2n+1}(ℝ^{2n}, ℂ)` satisfies `‖D^k f‖_∞ ≤ B` for all `k ≤ 2n + 1`, then
`‖Q_τ(f; u, v)‖ ≤ C_n · B · ‖u‖_{L²} · ‖v‖_{L²}`. -/
theorem exists_bound_quadTau_S00 (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (f : CoordinateSpace (n + n) → ℂ), ContDiff ℝ (2 * n + 1) f →
      ∀ (B : ℝ), 0 ≤ B →
      (∀ k ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ u v : 𝓢(CoordinateSpace n, ℂ),
        ‖quadTau τ f u v‖ ≤
          C * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ *
            ‖v.toLp 2 (volume : Measure (CoordinateSpace n))‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_quadTau_gaborAtom_S00 n
  have hK_int : Integrable (fun z : CoordinateSpace (n + n) ↦
      (1 + ‖z‖) ^ (-((2 * n + 1 : ℕ) : ℝ))) :=
    integrable_one_add_norm (E := CoordinateSpace (n + n)) (r := ((2 * n + 1 : ℕ) : ℝ)) (by
      change (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + n))) : ℝ) < _
      rw [finrank_euclideanSpace_fin]
      push_cast; linarith)
  set IK := ∫ z : CoordinateSpace (n + n), (1 + ‖z‖) ^ (-((2 * n + 1 : ℕ) : ℝ))
  have hIK0 : 0 ≤ IK := integral_nonneg fun _ ↦ by positivity
  refine ⟨C₁ * IK, mul_nonneg hC₁0 hIK0, fun τ hτ f hf B hB0 hB u v ↦ ?_⟩
  set au := ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖
  set bv := ‖v.toLp 2 (volume : Measure (CoordinateSpace n))‖
  have hf_bd0 : ∀ z : CoordinateSpace (n + n), ‖f z‖ ≤ B := fun z ↦ by
    simpa [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le _) z
  by_cases hau : au = 0
  · have hu0 := gaborTransform_eq_zero_of_norm_toLp_eq_zero u hau
    have hq0 : quadTau τ f u v = 0 := by
      rw [quadTau_eq_double_integral_gabor τ hf.continuous.aestronglyMeasurable hf_bd0]
      simp [hu0]
    rw [hq0, norm_zero, hau, mul_zero, zero_mul]
  by_cases hbv : bv = 0
  · have hv0 := gaborTransform_eq_zero_of_norm_toLp_eq_zero v hbv
    have hq0 : quadTau τ f u v = 0 := by
      rw [quadTau_eq_double_integral_gabor τ hf.continuous.aestronglyMeasurable hf_bd0]
      simp [hv0]
    rw [hq0, norm_zero, hbv, mul_zero]
  have hau_pos : 0 < au := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hau)
  have hbv_pos : 0 < bv := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hbv)
  set t : ℝ := bv / au
  have ht_pos : 0 < t := div_pos hbv_pos hau_pos
  rw [quadTau_eq_double_integral_gabor τ hf.continuous.aestronglyMeasurable hf_bd0]
  let K : CoordinateSpace (n + n) → ℝ := fun z ↦ (1 + ‖z‖) ^ (-((2 * n + 1 : ℕ) : ℝ))
  have hK_nn : ∀ z, 0 ≤ K z := fun _ ↦ by positivity
  have hK_le1 : ∀ z, K z ≤ 1 := fun z ↦ by
    dsimp only [K]
    rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
    right; exact Real.one_le_rpow (by linarith [norm_nonneg z]) (by positivity)
  have hu2_int := integrable_norm_sq_gaborTransform u
  have hv2_int := integrable_norm_sq_gaborTransform v
  have hq_joint : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      quadTau τ f (gaborAtom q.1) (gaborAtom q.2)) :=
    continuous_quadTau_gaborAtom_uncurry τ hf.continuous hf_bd0
  have hprod_bound : ∀ w : CoordinateSpace (n + n),
      ‖∫ w' : CoordinateSpace (n + n),
        gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
          quadTau τ f (gaborAtom w) (gaborAtom w')‖ ≤
      (C₁ * B / 2) * (t * IK * ‖gaborTransform u w‖ ^ 2 +
        t⁻¹ * ∫ w' : CoordinateSpace (n + n),
          K (w - w') * ‖gaborTransform v w'‖ ^ 2) := fun w ↦ by
    have hrow_int : Integrable (fun w' : CoordinateSpace (n + n) ↦
        ‖gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
          quadTau τ f (gaborAtom w) (gaborAtom w')‖) := by
      have hdom : Integrable (fun w' : CoordinateSpace (n + n) ↦
          (‖gaborTransform u w‖ * (C₁ * B)) * ‖gaborTransform v w'‖) :=
        (integrable_gaborTransform v).norm.const_mul _
      have hq_cont : Continuous (fun w' : CoordinateSpace (n + n) ↦
          quadTau τ f (gaborAtom w) (gaborAtom w')) :=
        hq_joint.comp (continuous_const.prodMk continuous_id)
      refine hdom.mono' ((continuous_const.mul (continuous_conj.comp
        (continuous_gaborTransform v))).mul hq_cont).norm.aestronglyMeasurable
        (.of_forall fun w' ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, RCLike.norm_conj]
      calc ‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
              ‖quadTau τ f (gaborAtom w) (gaborAtom w')‖
          ≤ ‖gaborTransform u w‖ * ‖gaborTransform v w'‖ * (C₁ * B * K (w - w')) := by
            gcongr; exact hC₁ τ hτ f hf B hB0 hB w w'
        _ ≤ ‖gaborTransform u w‖ * ‖gaborTransform v w'‖ * (C₁ * B * 1) := by
            gcongr; exact hK_le1 _
        _ = ‖gaborTransform u w‖ * (C₁ * B) * ‖gaborTransform v w'‖ := by ring
    have hb_int : Integrable (fun w' : CoordinateSpace (n + n) ↦
        t⁻¹ * (K (w - w') * ‖gaborTransform v w'‖ ^ 2)) := by
      refine (hv2_int.const_mul t⁻¹).mono'
        (continuous_const.mul (((continuous_const.add
          (continuous_const.sub continuous_id).norm).rpow_const
          (fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖w - x‖).ne')).mul
          ((continuous_gaborTransform v).norm.pow 2))).aestronglyMeasurable
        (.of_forall fun w' ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc t⁻¹ * (K (w - w') * ‖gaborTransform v w'‖ ^ 2)
          ≤ t⁻¹ * (1 * ‖gaborTransform v w'‖ ^ 2) := by gcongr; exact hK_le1 _
        _ = t⁻¹ * ‖gaborTransform v w'‖ ^ 2 := by ring
    have ha_int : Integrable (fun w' : CoordinateSpace (n + n) ↦
        t * (K (w - w') * ‖gaborTransform u w‖ ^ 2)) :=
      ((hK_int.comp_sub_left w).mul_const _).const_mul t
    have hdom2 : Integrable (fun w' : CoordinateSpace (n + n) ↦
        (C₁ * B / 2) * (t * (K (w - w') * ‖gaborTransform u w‖ ^ 2) +
          t⁻¹ * (K (w - w') * ‖gaborTransform v w'‖ ^ 2))) :=
      (ha_int.add hb_int).const_mul _
    calc ‖∫ w' : CoordinateSpace (n + n),
            gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
              quadTau τ f (gaborAtom w) (gaborAtom w')‖
        ≤ ∫ w' : CoordinateSpace (n + n),
            ‖gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
              quadTau τ f (gaborAtom w) (gaborAtom w')‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w' : CoordinateSpace (n + n),
            (C₁ * B / 2) * (t * (K (w - w') * ‖gaborTransform u w‖ ^ 2) +
              t⁻¹ * (K (w - w') * ‖gaborTransform v w'‖ ^ 2)) := by
          refine integral_mono hrow_int hdom2 fun w' ↦ ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have hamgm : ‖gaborTransform u w‖ * ‖gaborTransform v w'‖ ≤
              (1 / 2) * (t * ‖gaborTransform u w‖ ^ 2 +
                t⁻¹ * ‖gaborTransform v w'‖ ^ 2) := by
            have hsq : 0 ≤ (Real.sqrt t * ‖gaborTransform u w‖ -
                (Real.sqrt t)⁻¹ * ‖gaborTransform v w'‖) ^ 2 := sq_nonneg _
            have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
            have hst2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht_pos.le
            have hst2' : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by
              rw [inv_pow, Real.sq_sqrt ht_pos.le]
            have hexp : (Real.sqrt t * ‖gaborTransform u w‖ -
                (Real.sqrt t)⁻¹ * ‖gaborTransform v w'‖) ^ 2 =
                t * ‖gaborTransform u w‖ ^ 2 + t⁻¹ * ‖gaborTransform v w'‖ ^ 2 -
                  2 * (‖gaborTransform u w‖ * ‖gaborTransform v w'‖) := by
              calc _ = (Real.sqrt t) ^ 2 * ‖gaborTransform u w‖ ^ 2 +
                        ((Real.sqrt t)⁻¹) ^ 2 * ‖gaborTransform v w'‖ ^ 2 -
                        2 * (Real.sqrt t * (Real.sqrt t)⁻¹) *
                          (‖gaborTransform u w‖ * ‖gaborTransform v w'‖) := by ring
                _ = _ := by rw [hst, hst2, hst2']; ring
            linarith
          calc ‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
                  ‖quadTau τ f (gaborAtom w) (gaborAtom w')‖
              ≤ ‖gaborTransform u w‖ * ‖gaborTransform v w'‖ *
                  (C₁ * B * K (w - w')) := by
                gcongr; exact hC₁ τ hτ f hf B hB0 hB w w'
            _ ≤ ((1 / 2) * (t * ‖gaborTransform u w‖ ^ 2 +
                    t⁻¹ * ‖gaborTransform v w'‖ ^ 2)) *
                  (C₁ * B * K (w - w')) := by gcongr
            _ = _ := by ring
      _ = (C₁ * B / 2) * (t * IK * ‖gaborTransform u w‖ ^ 2 +
            t⁻¹ * ∫ w' : CoordinateSpace (n + n),
              K (w - w') * ‖gaborTransform v w'‖ ^ 2) := by
          rw [integral_const_mul, integral_add ha_int hb_int,
            integral_const_mul, integral_const_mul, integral_mul_const]
          have hIK_eq : ∫ w' : CoordinateSpace (n + n), K (w - w') = IK :=
            MeasureTheory.integral_sub_left_eq_self K volume w
          rw [hIK_eq]; ring
  have hprodK : Integrable (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      K (p.1 - p.2) * ‖gaborTransform v p.2‖ ^ 2) (volume.prod volume) := by
    have hcont : Continuous (fun p : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        K (p.1 - p.2) * ‖gaborTransform v p.2‖ ^ 2) :=
      ((continuous_const.add (continuous_fst.sub continuous_snd).norm).rpow_const
        (fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖p.1 - p.2‖).ne')).mul
        (((continuous_gaborTransform v).comp continuous_snd).norm.pow 2)
    rw [MeasureTheory.integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨.of_forall fun w' ↦ by
      simpa only [K] using (hK_int.comp_sub_right w').mul_const _, ?_⟩
    have heq : (fun w' : CoordinateSpace (n + n) ↦
        ∫ w : CoordinateSpace (n + n), ‖K (w - w') * ‖gaborTransform v w'‖ ^ 2‖) =
        fun w' ↦ IK * ‖gaborTransform v w'‖ ^ 2 := by
      funext w'
      simp_rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (sq_nonneg _)), integral_mul_const]
      rw [MeasureTheory.integral_sub_right_eq_self K w']
    rw [heq]
    exact hv2_int.const_mul IK
  have hconv_int : Integrable (fun w : CoordinateSpace (n + n) ↦
      ∫ w' : CoordinateSpace (n + n), K (w - w') * ‖gaborTransform v w'‖ ^ 2) :=
    hprodK.integral_prod_left
  have hconv_val : ∫ w : CoordinateSpace (n + n),
      ∫ w' : CoordinateSpace (n + n), K (w - w') * ‖gaborTransform v w'‖ ^ 2 =
      IK * bv ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hprodK]
    simp_rw [integral_mul_const, MeasureTheory.integral_sub_right_eq_self K, integral_const_mul,
      integral_norm_sq_gaborTransform]
    rfl
  have houter_dom : Integrable (fun w : CoordinateSpace (n + n) ↦
      (C₁ * B / 2) * (t * IK * ‖gaborTransform u w‖ ^ 2 +
        t⁻¹ * ∫ w' : CoordinateSpace (n + n), K (w - w') * ‖gaborTransform v w'‖ ^ 2)) :=
    ((hu2_int.const_mul (t * IK)).add (hconv_int.const_mul t⁻¹)).const_mul _
  have houter_meas : AEStronglyMeasurable (fun w : CoordinateSpace (n + n) ↦
      ‖∫ w' : CoordinateSpace (n + n),
        gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
          quadTau τ f (gaborAtom w) (gaborAtom w')‖) volume := by
    have hcont : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        gaborTransform u q.1 * starRingEnd ℂ (gaborTransform v q.2) *
          quadTau τ f (gaborAtom q.1) (gaborAtom q.2)) :=
      (((continuous_gaborTransform u).comp continuous_fst).mul
        (continuous_conj.comp ((continuous_gaborTransform v).comp continuous_snd))).mul hq_joint
    exact hcont.aestronglyMeasurable.integral_prod_right'.norm
  have houter_int : Integrable (fun w : CoordinateSpace (n + n) ↦
      ‖∫ w' : CoordinateSpace (n + n),
        gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
          quadTau τ f (gaborAtom w) (gaborAtom w')‖) :=
    houter_dom.mono' houter_meas (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hprod_bound w)
  calc ‖∫ w : CoordinateSpace (n + n), ∫ w' : CoordinateSpace (n + n),
          gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
            quadTau τ f (gaborAtom w) (gaborAtom w')‖
      ≤ ∫ w : CoordinateSpace (n + n),
          ‖∫ w' : CoordinateSpace (n + n),
            gaborTransform u w * starRingEnd ℂ (gaborTransform v w') *
              quadTau τ f (gaborAtom w) (gaborAtom w')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : CoordinateSpace (n + n),
          (C₁ * B / 2) * (t * IK * ‖gaborTransform u w‖ ^ 2 +
            t⁻¹ * ∫ w' : CoordinateSpace (n + n),
              K (w - w') * ‖gaborTransform v w'‖ ^ 2) :=
        integral_mono houter_int houter_dom hprod_bound
    _ = (C₁ * B / 2) * (t * IK * au ^ 2 + t⁻¹ * (IK * bv ^ 2)) := by
        rw [integral_const_mul, integral_add (hu2_int.const_mul _) (hconv_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_norm_sq_gaborTransform, hconv_val]
    _ = C₁ * IK * B * au * bv := by
        dsimp only [t]
        field_simp [hau_pos.ne', hbv_pos.ne']
        ring

end CalderonVaillancourt

end TauCeti.Symbol
