module

public import PaperLib.Analysis.LongRangeQuantumDynamics.MultiscaleLDTCube

import PaperLib.Analysis.LongRangeQuantumDynamics.MultiscaleLDTThresholds

/-!
# Multiscale Schur–Cartan Induction for 1D Dynamically-Defined Complexified LDT

Multiscale large deviation theorem (LDT) engine (proved under standard Lean axioms) for 1D
long-range lattice Hamiltonians $H_x = A + v(f(\cdot, x))$ driven by a measure-preserving,
separately holomorphic, polynomially Lipschitz torus dynamical system with uniform polynomial
approximation and sublinear semialgebraic visiting bounds.

## Main declarations

- **Flagship 1D multiscale complexified LDT**:
  `exists_multiscale_complexLDT_of_sublinear_and_base`.
- **Non-vacuity witness**: `exists_multiscale_complexLDT_witness`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory Metric PaperLib.Analysis.LongRangeQuantumDynamics
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Dynamics
open PaperLib.Dynamics

/-! ### 1. Multiscale Single-Cube Step -/

private lemma multiscale_single_cube_step {b N N₁ M_sc d_lip : ℕ}
    {C₁ c₁ ρ M_V L_V C_lip K ε₀ c_mid η c_out c_M σ₁ r E ε
      B_max K_G K_S K_inv_M D_cart K_tot_max : ℝ}
    (hb : 1 ≤ b) {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ}
    (hA : IsLongRangeKernel C₁ c₁ A) (hA_tr : IsTranslationInvariantKernel A)
    {v : (Fin b → ℝ) → ℝ} (hv : IsRealAnalyticPeriodic b v)
    {V : (Fin b → ℂ) → ℂ} (hρ : 0 < ρ) (hLV : 0 ≤ L_V)
    (hV_diff : DifferentiableOn ℂ V {w | ∀ i, |(w i).im| < ρ})
    (hV_bdd : ∀ w, (∀ i, |(w i).im| < ρ) → ‖V w‖ ≤ M_V)
    (hV_real : ∀ x : Fin b → ℝ, V (fun i ↦ (x i : ℂ)) = (v x : ℂ))
    (hV_lip : ∀ (w₁ w₂ : Fin b → ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ ρ / 4 →
      (∀ i, |(w₁ i).im| ≤ ρ / 2) → (∀ i, |(w₂ i).im| ≤ ρ / 2) →
      (∀ i, ‖w₁ i - w₂ i‖ ≤ δ) → ‖V w₁ - V w₂‖ ≤ L_V * δ)
    {f : (Fin 1 → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    {fC : (Fin 1 → ℤ) → (Fin b → ℂ) → (Fin b → ℂ)}
    (hf_add : ∀ m n x, UnitAddTorus.torusMk (f (m + n) x) = UnitAddTorus.torusMk (f m (f n x)))
    (hfC_real : ∀ n (x : Fin b → ℝ) i, fC n (fun j ↦ (x j : ℂ)) i = (f n x i : ℂ))
    (hfC_cont : ∀ n (x_c : Fin b → ℝ) (r : ℝ) i, 0 < r → 2 * r ≤ 1 →
      ContinuousOn (fun w ↦ fC n w i)
        {w : Fin b → ℂ | ∀ j, w j ∈ Metric.closedBall (x_c j : ℂ) (3 * r / 2)})
    (hfC_diff : ∀ n (x_c : Fin b → ℝ) (r : ℝ) i (w : Fin b → ℂ), 0 < r → 2 * r ≤ 1 →
      (∀ j, w j ∈ Metric.closedBall (x_c j : ℂ) (3 * r / 2)) →
      ∀ j : Fin b, DifferentiableOn ℂ (fun z ↦ fC n (Function.update w j z) i)
        (Metric.ball (x_c j : ℂ) (2 * r)))
    (hClip : 0 < C_lip)
    (hfC_lip : ∀ n (x_c : Fin b → ℝ) (r : ℝ) (w : Fin b → ℂ), 0 < r → 2 * r ≤ 1 →
      (∀ j, w j ∈ Metric.ball (x_c j : ℂ) (2 * r)) →
      ∀ i, ‖fC n w i - fC n (fun j ↦ (x_c j : ℂ)) i‖ ≤ C_lip * (1 + ‖n‖) ^ d_lip * (2 * r))
    (hE : |E| ≤ K) (hε0 : 0 < ε) (hε_le : ε ≤ ε₀)
    (hN₁ : 1 ≤ N₁) (h2N₁ : 2 * N₁ ≤ N) (hMsc : 1 ≤ M_sc) (h2Msc : 2 * M_sc ≤ N)
    (hc_out0 : 0 < c_out) (hc_out_η : c_out < η) (hη_mid : η < c_mid) (hcmid_c1 : c_mid ≤ c₁ / 2)
    (hcM0 : 0 < c_M) (hcM_c1 : c_M ≤ c₁ / 2) (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1)
    (x_c : Fin b → ℝ) (hr0 : 0 < r) (h2r : 2 * r ≤ 1)
    (hr_strip : 2 * (C_lip * (1 + (N : ℝ)) ^ d_lip) * r ≤ ρ / 4)
    (B_bad : Finset (Fin 1 → ℤ))
    (hB_bad : ∀ c ∈ latticeBox 1 N, c ∉ B_bad →
      IsStronglyGoodRegion c_mid ((1 + σ₁) / 2) (longRangeOp A (fun m ↦ v (f m (f c x_c))))
        (E + ε * Complex.I) N₁ (latticeBox 1 N₁))
    (x₀ : Fin b → ℝ) (hx₀_cube : ∀ i, x₀ i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3))
    (hx₀_good : ∀ c ∈ latticeBox 1 N,
      IsStronglyGoodRegion c_M σ₁ (longRangeOp A (fun m ↦ v (f m (f c x₀))))
        (E + ε * Complex.I) M_sc (latticeBox 1 M_sc))
    (hcontr_N₁ : (2 * (N₁ : ℝ) + 1) * C₁ * (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
      (Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) *
          Real.exp (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + η * ((N₁ : ℝ) / 10)) +
        1 * Real.exp (-(c_mid - η) * ((N₁ : ℝ) / 10))) ≤ 1 / 2)
    (hcontr_M : (2 * (M_sc : ℝ) + 1) * C₁ * (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
      (Real.exp ((M_sc : ℝ) ^ σ₁) *
          Real.exp (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_M / 2) * ((M_sc : ℝ) / 10)) +
        1 * Real.exp (-(c_M - c_M / 2) * ((M_sc : ℝ) / 10))) ≤ 1 / 2)
    (hB_max : 8 * (N₁ : ℝ) * ((B_bad.card : ℝ) + 1) ≤ B_max)
    (hKG : 2 * (Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) * Real.exp (η * ((N₁ : ℝ) / 10)) + 1) ≤ K_G)
    (hKS : (M_V + (K + ε₀) + C₁) + C₁ +
      (2 * (N : ℝ) + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤ K_S)
    (hKM : 2 * (Real.exp ((M_sc : ℝ) ^ σ₁) * Real.exp ((c_M / 2) * ((M_sc : ℝ) / 10)) + 1) ≤
      K_inv_M)
    (hDcart : B_max * (Real.log (max 1 (B_max * K_S)) + Real.log (max 1 (B_max * K_inv_M))) + 1 ≤
      D_cart)
    (hKtot : 2 * K_G + (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 *
      Real.exp (D_cart + (1 / 4 : ℝ) * (N : ℝ) ^ σ₁ + η * B_max) ≤ K_tot_max)
    (hpert : (2 * (N : ℝ) + 1) * K_G * (L_V * (2 * (C_lip * (1 + (N : ℝ)) ^ d_lip) * r)) ≤ 1 / 2)
    (hK_op : (2 * (N : ℝ) + 1) * K_tot_max ≤ Real.exp ((N : ℝ) ^ σ₁))
    (hK_dec : K_tot_max * Real.exp (-(η - c_out) * ((N : ℝ) / 10)) ≤ 1) :
    ∃ E_k ⊆ {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3)},
      volume E_k ≤ ENNReal.ofReal (200 * (b : ℝ) * r ^ b *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
          (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹))) ∧
      ∀ x : Fin b → ℝ, (∀ i, x i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3)) → x ∉ E_k →
        IsStronglyGoodRegion c_out σ₁ (longRangeOp A (fun n ↦ v (f n x)))
          (E + ε * Complex.I) N (latticeBox 1 N) := by
  classical
  obtain ⟨hC₁, hc₁, hAdec, _⟩ := isLongRangeKernel_iff.1 hA
  let z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I
  have hz : z.im ≠ 0 := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]; exact hε0.ne'
  have hη0 : 0 ≤ η := (hc_out0.trans hc_out_η).le
  have hη_c1 : η ≤ c₁ / 2 := hη_mid.le.trans hcmid_c1
  have hη_le_c1 : η ≤ c₁ := hη_c1.trans (half_le_self hc₁.le)
  have hKG0 : 0 ≤ K_G := le_trans (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) zero_le_one)) hKG
  have hBmax0 : 0 ≤ B_max := le_trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hB_max
  have hKM_pos : 0 < K_inv_M := lt_of_lt_of_le (mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) zero_lt_one)) hKM
  let M_mat : ℝ := M_V + (K + ε₀) + C₁
  have hK0 : 0 ≤ K := (abs_nonneg E).trans hE
  have hε₀0 : 0 ≤ ε₀ := hε0.le.trans hε_le
  have hMV0 : 0 ≤ M_V := (norm_nonneg (V 0)).trans (hV_bdd 0 fun _ ↦ by simpa using hρ)
  have hMmat0 : 0 ≤ M_mat := add_nonneg (add_nonneg hMV0 (add_nonneg hK0 hε₀0)) hC₁.le
  let L_f : ℝ := C_lip * (1 + (N : ℝ)) ^ d_lip
  have hLf0 : 0 ≤ L_f := mul_nonneg hClip.le (pow_nonneg (by linarith) _)
  have hKS_nn : 0 ≤ K_S := le_trans (add_nonneg (add_nonneg hMmat0 hC₁.le)
    (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 2) (sq_nonneg C₁))
      (mul_nonneg (by norm_num) hKG0))) hKS
  have hlogKS0 : 0 ≤ Real.log (max 1 (B_max * K_S)) := Real.log_nonneg (le_max_left _ _)
  have hlogKM0 : 0 ≤ Real.log (max 1 (B_max * K_inv_M)) := Real.log_nonneg (le_max_left _ _)
  have hDcart_pos : 0 < D_cart := lt_of_lt_of_le (by nlinarith) hDcart
  have hH_pos : 0 < (1 / 4 : ℝ) * (N : ℝ) ^ σ₁ :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) σ₁)
  have hKtot0 : 0 ≤ K_tot_max := le_trans (add_nonneg (mul_nonneg (by norm_num) hKG0)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg B_max)) (Real.exp_pos _).le)) hKtot
  obtain ⟨M_v_bd, _, hMv_bd⟩ := hv.exists_forall_abs_le
  have hVbdd (x : Fin b → ℝ) : BddAbove (Set.range fun n ↦ |v (f n x)|) :=
    ⟨M_v_bd, by rintro _ ⟨n, rfl⟩; exact hMv_bd (f n x)⟩
  obtain ⟨G, B, hGB, hdisj, hBcard, _, hGcover⟩ := exists_goodUnion_decomp hN₁ h2N₁ B_bad
  have hBcard_le : (B.card : ℝ) ≤ B_max :=
    (by exact_mod_cast hBcard : (B.card : ℝ) ≤ 8 * (N₁ : ℝ) * ((B_bad.card : ℝ) + 1)).trans hB_max
  have hG_sub : G ⊆ latticeBox 1 N := hGB ▸ Finset.subset_union_left
  have hB_sub : B ⊆ latticeBox 1 N := hGB ▸ Finset.subset_union_right
  have hGcard_le : (G.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    have h1 := Finset.card_le_card hG_sub; rw [card_latticeBox_one] at h1; exact_mod_cast h1
  have hG_xc : ∀ u ∈ G, ∀ u' ∈ G,
      ‖greenEntry (longRangeOp A (fun n ↦ v (f n x_c))) (G : Set (Fin 1 → ℤ)) z u u'‖ ≤
        K_G * Real.exp (-η * ‖u - u'‖) := fun u hu u' hu' ↦ by
    refine (greenEntry_goodUnion_le (δ := (N₁ : ℝ) / 10) hA (hVbdd x_c) hz G N₁
      (Real.exp_pos _).le zero_le_one hη0 (le_min hη_c1 hη_mid.le) (fun k hk ↦ ?_)
      (by simpa only [show (N₁ : ℝ) - (N₁ : ℝ) / 10 = 9 * (N₁ : ℝ) / 10 by ring] using hcontr_N₁)
      u hu u' hu').trans (mul_le_mul_of_nonneg_right hKG (Real.exp_pos _).le)
    obtain ⟨c, hcN, hc_not, hQc_sub, hk_Qc, hsep⟩ := hGcover k hk
    have htr := isStronglyGoodRegion_translate_of_dynamics hA hA_tr hv hf_add hz x_c c
      (hB_bad c hcN hc_not)
    exact ⟨(latticeBox 1 N₁).image (fun q ↦ c + q), hQc_sub, hk_Qc,
      Finset.card_image_le.trans (card_latticeBox_one N₁).le, hsep, htr.1,
      fun a ha c' hc' hd ↦ (htr.2 a ha c' hc' hd).trans_eq (one_mul _).symm⟩
  have hG_xc0 : ∀ u ∈ G, ∀ u' ∈ G,
      ‖greenEntry (longRangeOp A (fun n ↦ v (f n x_c))) (G : Set (Fin 1 → ℤ)) z u u'‖ ≤ K_G :=
    fun u hu u' hu' ↦ (hG_xc u hu u' hu').trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη0) (norm_nonneg _)))
      hKG0).trans_eq (mul_one _))
  let δ_pert : ℝ := L_V * (2 * L_f * r)
  have hδ0 : 0 ≤ δ_pert := mul_nonneg hLV (mul_nonneg (mul_nonneg (by norm_num) hLf0) hr0.le)
  have hf_real : ∀ n : Fin 1 → ℤ, ∀ x : Fin b → ℝ,
      fC n (fun i ↦ (x i : ℂ)) = fun i ↦ (f n x i : ℂ) :=
    fun n x ↦ funext fun i ↦ hfC_real n x i
  have hfC_cont' : ∀ n ∈ latticeBox 1 N, ContinuousOn (fC n)
      {w : Fin b → ℂ | ∀ i, w i ∈ Metric.closedBall (x_c i : ℂ) (3 * r / 2)} := fun n _ ↦
    continuousOn_pi.2 fun i ↦ hfC_cont n x_c r i hr0 h2r
  have hfC_diff' : ∀ n ∈ latticeBox 1 N, ∀ w : Fin b → ℂ,
      (∀ i, w i ∈ Metric.closedBall (x_c i : ℂ) (3 * r / 2)) →
      ∀ i : Fin b, DifferentiableOn ℂ (fun ζ ↦ fC n (Function.update w i ζ))
        (Metric.ball (x_c i : ℂ) (2 * r)) := fun n _ w hw i ζ hζ ↦
    differentiableWithinAt_pi.2 fun j ↦ hfC_diff n x_c r j w hr0 h2r hw i ζ hζ
  have hfC_lip' : ∀ n ∈ latticeBox 1 N, ∀ w : Fin b → ℂ,
      (∀ i, w i ∈ Metric.ball (x_c i : ℂ) (2 * r)) →
      ∀ i, ‖fC n w i - fC n (fun j ↦ (x_c j : ℂ)) i‖ ≤ L_f * (2 * r) := by
    intro n hn w hw i
    have h1 := hfC_lip n x_c r w hr0 h2r hw i
    have hn_le : (1 + ‖n‖) ^ d_lip ≤ (1 + (N : ℝ)) ^ d_lip :=
      pow_le_pow_left₀ (by linarith [norm_nonneg n])
        (by linarith [mem_latticeBox_iff_norm_le.1 hn]) d_lip
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn_le hClip.le) (mul_nonneg (by norm_num) hr0.le))
  have hsmall_G : (G.card : ℝ) * K_G * δ_pert ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGcard_le hKG0) hδ0).trans hpert
  have hz_le : ‖z‖ ≤ K + ε₀ := by
    have h1 : ‖z‖ ≤ ‖(E : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos hε0] at h1
    linarith
  have hdiag_le : ∀ x : Fin b → ℝ, ∀ u ∈ latticeBox 1 N,
      ‖greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z u u‖ ≤ M_mat := fun x u _ ↦ by
    rw [greenMatrix_apply, ite_eq_left rfl]
    have hAu : ‖A u u‖ ≤ C₁ := by
      simpa [sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one] using hAdec u u
    have hVu : ‖(v (f u x) : ℂ)‖ ≤ M_V := by
      rw [← hV_real (f u x)]
      exact hV_bdd _ fun i ↦ by simp only [Complex.ofReal_im, abs_zero]; exact hρ
    have htri := (norm_add_le (A u u) ((v (f u x) : ℂ) - z)).trans
      (add_le_add hAu (norm_sub_le _ _))
    dsimp only [M_mat]; linarith
  have hgood_of_det : ∀ x : Fin b → ℝ,
      (∀ i, x i ∈ Set.Icc (x_c i - r / 3) (x_c i + r / 3)) →
      Real.exp (-((B.card : ℝ) * Real.log (max 1 (B_max * K_inv_M))) - (1 / 4 : ℝ) * (N : ℝ) ^ σ₁) ≤
        ‖(schurComp (greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z) G B).det‖ →
      IsStronglyGoodRegion c_out σ₁ (longRangeOp A (fun n ↦ v (f n x))) z N (latticeBox 1 N) := by
    intro x hx_cube hdet_lb
    let det_lb := Real.exp (-((B.card : ℝ) * Real.log (max 1 (B_max * K_inv_M))) -
      (1 / 4 : ℝ) * (N : ℝ) ^ σ₁)
    have hG_pert_x : ∀ u ∈ G, ∀ u' ∈ G,
        ‖greenEntry (longRangeOp A (fun n ↦ v (f n x))) (G : Set (Fin 1 → ℤ)) z u u'‖ ≤
          2 * K_G * Real.exp (-η * ‖u - u'‖) := by
      let M₀ : Matrix G G ℂ :=
        (greenMatrix A (fun n ↦ (v (f n x_c) : ℂ)) z).submatrix Subtype.val Subtype.val
      let M₁ : Matrix G G ℂ :=
        (greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z).submatrix Subtype.val Subtype.val
      have hM₀_det := det_greenMatrix_ne_zero hA (hVbdd x_c) hz G
      have hM₀_inv : ∀ a c : G, ‖M₀⁻¹ a c‖ ≤ K_G * Real.exp (-η * ‖a.1 - c.1‖) := fun a c ↦ by
        rw [greenMatrix_inv_eq_greenEntry hA (hVbdd x_c) hz G a c]; exact hG_xc a.1 a.2 c.1 c.2
      have hM_diag : ∀ a c : G, a ≠ c → M₁ a c = M₀ a c := fun a c hne ↦ by
        have hne' : a.1 ≠ c.1 := fun h ↦ hne (Subtype.ext h)
        simp [M₁, M₀, greenMatrix_apply, hne']
      have hM_pert : ∀ a : G, ‖M₁ a a - M₀ a a‖ ≤ δ_pert := fun a ↦ by
        have hdiff : M₁ a a - M₀ a a =
            V (fun i ↦ (f a.1 x i : ℂ)) - V (fun i ↦ (f a.1 x_c i : ℂ)) := by
          simp only [M₁, M₀, Matrix.submatrix_apply, greenMatrix_apply, ↓reduceIte, hV_real]
          ring
        rw [hdiff]
        have hx_ball : ∀ i, (x i : ℂ) ∈ Metric.ball (x_c i : ℂ) (2 * r) := fun i ↦ by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [(hx_cube i).1, (hx_cube i).2]
        have hfc_dist : ∀ i, ‖(f a.1 x i : ℂ) - (f a.1 x_c i : ℂ)‖ ≤ 2 * L_f * r := fun i ↦ by
          have := hfC_lip' a.1 (hG_sub a.2) (fun j ↦ (x j : ℂ)) hx_ball i
          rw [hf_real a.1 x, hf_real a.1 x_c] at this
          exact this.trans_eq (by ring)
        exact hV_lip _ _ (2 * L_f * r) (mul_nonneg (mul_nonneg (by norm_num) hLf0) hr0.le)
          (by dsimp only [L_f]; linarith only [hr_strip])
          (fun i ↦ by rw [Complex.ofReal_im, abs_zero]; exact (half_pos hρ).le)
          (fun i ↦ by rw [Complex.ofReal_im, abs_zero]; exact (half_pos hρ).le) hfc_dist
      have hgp := (greenEntry_goodUnion_perturb M₀ M₁ hM₀_det hη0 hKG0 hM₀_inv hM_diag hM_pert
        hsmall_G).2
      intro u hu u' hu'
      have hgp' := hgp ⟨u, hu⟩ ⟨u', hu'⟩
      dsimp only [M₁] at hgp'
      rwa [greenMatrix_inv_eq_greenEntry hA (hVbdd x) hz G ⟨u, hu⟩ ⟨u', hu'⟩] at hgp'
    have h2KG0 : 0 ≤ 2 * K_G := mul_nonneg (by norm_num) hKG0
    have hrec := greenEntry_union_le_of_goodUnion_and_schurDet hA (hVbdd x) hz hGB hdisj
      hMmat0 (hdiag_le x) hη0 hη_le_c1 h2KG0 hG_pert_x (Real.exp_pos _) hdet_lb
    let K_S_act := M_mat + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G)
    let K_full := 2 * K_G + (1 + (G.card : ℝ) * C₁ * (2 * K_G)) ^ 2 * (B.card : ℝ) ^ 2 *
      (((B.card : ℝ) * K_S_act) ^ (B.card - 1) / det_lb * Real.exp (η * (B.card : ℝ)))
    have hKS_le : K_S_act ≤ K_S := by
      have h1 : (G.card : ℝ) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hGcard_le 2
      have h2 : K_S_act ≤ M_mat + C₁ + (2 * (N : ℝ) + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) := by
        dsimp only [K_S_act]; gcongr
      exact h2.trans hKS
    have hKS_act_nn : 0 ≤ K_S_act := add_nonneg (add_nonneg hMmat0 hC₁.le)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg C₁)) h2KG0)
    have hnum_le : ((B.card : ℝ) * K_S_act) ^ (B.card - 1) ≤
        Real.exp ((B.card : ℝ) * Real.log (max 1 (B_max * K_S))) := by
      have hmul : (B.card : ℝ) * K_S_act ≤ max 1 (B_max * K_S) :=
        (mul_le_mul hBcard_le hKS_le hKS_act_nn hBmax0).trans (le_max_right _ _)
      have hpow : ((B.card : ℝ) * K_S_act) ^ (B.card - 1) ≤ (max 1 (B_max * K_S)) ^ B.card :=
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hKS_act_nn) hmul _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _))
      refine hpow.trans_eq ?_
      rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    have hfrac_le : ((B.card : ℝ) * K_S_act) ^ (B.card - 1) / det_lb ≤
        Real.exp (D_cart + (1 / 4 : ℝ) * (N : ℝ) ^ σ₁) := by
      refine (div_le_div_of_nonneg_right hnum_le (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.2 ?_
      have hD_le : (B.card : ℝ) * (Real.log (max 1 (B_max * K_S)) +
          Real.log (max 1 (B_max * K_inv_M))) ≤ D_cart := by
        have := mul_le_mul_of_nonneg_right hBcard_le (add_nonneg hlogKS0 hlogKM0)
        linarith only [this, hDcart]
      change (B.card : ℝ) * Real.log (max 1 (B_max * K_S)) -
          (-((B.card : ℝ) * Real.log (max 1 (B_max * K_inv_M))) - (1 / 4 : ℝ) * (N : ℝ) ^ σ₁) ≤
        D_cart + (1 / 4 : ℝ) * (N : ℝ) ^ σ₁
      linarith only [hD_le]
    have hKfull_le : K_full ≤ K_tot_max := by
      have hX_le : 1 + (G.card : ℝ) * C₁ * (2 * K_G) ≤ 1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G) := by
        gcongr
      have hX2_le : (1 + (G.card : ℝ) * C₁ * (2 * K_G)) ^ 2 ≤
          (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          hC₁.le) h2KG0)) hX_le 2
      have hB2_le : (B.card : ℝ) ^ 2 ≤ B_max ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBcard_le 2
      have hXB_le : (1 + (G.card : ℝ) * C₁ * (2 * K_G)) ^ 2 * (B.card : ℝ) ^ 2 ≤
          (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 :=
        mul_le_mul hX2_le hB2_le (sq_nonneg _) (sq_nonneg _)
      have hE_le : Real.exp (η * (B.card : ℝ)) ≤ Real.exp (η * B_max) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hBcard_le hη0)
      have hFE_le : ((B.card : ℝ) * K_S_act) ^ (B.card - 1) / det_lb * Real.exp (η * (B.card : ℝ)) ≤
          Real.exp (D_cart + (1 / 4 : ℝ) * (N : ℝ) ^ σ₁) * Real.exp (η * B_max) :=
        mul_le_mul hfrac_le hE_le (Real.exp_pos _).le (Real.exp_pos _).le
      have hprod_le := mul_le_mul hXB_le hFE_le
        (mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hKS_act_nn) _)
          (Real.exp_pos _).le) (Real.exp_pos _).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      refine (add_le_add le_rfl hprod_le).trans ?_
      change 2 * K_G + (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 *
          (Real.exp (D_cart + (1 / 4 : ℝ) * (N : ℝ) ^ σ₁) * Real.exp (η * B_max)) ≤ K_tot_max
      rw [← Real.exp_add]
      exact hKtot
    have hentry_box : ∀ u ∈ latticeBox 1 N, ∀ v' ∈ latticeBox 1 N,
        ‖greenEntry (longRangeOp A (fun n ↦ v (f n x))) (latticeBox 1 N : Set (Fin 1 → ℤ)) z u v'‖ ≤
          K_tot_max * Real.exp (-η * ‖u - v'‖) := fun u hu v' hv' ↦
      (hrec u hu v' hv').trans (mul_le_mul_of_nonneg_right hKfull_le (Real.exp_pos _).le)
    rw [isStronglyGoodRegion_iff]
    refine ⟨?_, fun a ha c hc hdist ↦ ?_⟩
    · refine (norm_greenOp_le_card_mul_entry _ (latticeBox 1 N) z (M := K_tot_max)
        fun u hu v' hv' ↦ (hentry_box u hu v' hv').trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη0)
            (norm_nonneg _))) hKtot0).trans_eq (mul_one _))).trans ?_
      rw [card_latticeBox_one]; push_cast; exact hK_op
    · refine (hentry_box a ha c hc).trans ?_
      have hsplit : Real.exp (-η * ‖a - c‖) =
          Real.exp (-(η - c_out) * ‖a - c‖) * Real.exp (-c_out * ‖a - c‖) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have hexp_le : Real.exp (-(η - c_out) * ‖a - c‖) ≤ Real.exp (-(η - c_out) * ((N : ℝ) / 10)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hdist (by linarith only [hc_out_η]))
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hKtot0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right hK_dec (Real.exp_pos _).le)).trans_eq
        (one_mul _)
  by_cases hBempty : B = ∅
  · subst hBempty
    refine ⟨∅, Set.empty_subset _, by rw [measure_empty]; exact bot_le, fun x hx _ ↦
      hgood_of_det x hx ?_⟩
    have hdet1 : (schurComp (greenMatrix A (fun n ↦ (v (f n x) : ℂ)) z) G ∅).det = 1 :=
      Matrix.det_isEmpty
    rw [hdet1, norm_one]
    refine Real.exp_le_one_iff.2 ?_
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, neg_zero, zero_sub, neg_nonpos]
    exact hH_pos.le
  · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.2 hBempty
    have hBpos : 1 ≤ B.card := Finset.card_pos.2 hBne
    obtain ⟨G_M, _, _, _, _, hM_empty, hM_cover⟩ := exists_goodUnion_decomp hMsc h2Msc ∅
    have hGM_eq : G_M = latticeBox 1 N := (hM_empty rfl).2
    have hcM_nn : 0 ≤ c_M / 2 := (half_pos hcM0).le
    have hcM_min : c_M / 2 ≤ min (c₁ / 2) c_M :=
      le_min (by linarith only [hcM_c1, hcM0]) (half_le_self hcM0.le)
    have hG_x0 : ∀ a ∈ latticeBox 1 N, ∀ c ∈ latticeBox 1 N,
        ‖greenEntry (longRangeOp A (fun n ↦ v (f n x₀))) (latticeBox 1 N : Set (Fin 1 → ℤ))
          z a c‖ ≤ K_inv_M := by
      have hstep_good : ∀ k ∈ G_M, ∃ Q ⊆ G_M, k ∈ Q ∧ Q.card ≤ 2 * M_sc + 1 ∧
          (∀ w ∈ G_M, w ∉ Q → (M_sc : ℝ) < ‖k - w‖) ∧
          ‖greenOp (longRangeOp A fun n ↦ v (f n x₀)) (↑Q) z‖ ≤ Real.exp ((M_sc : ℝ) ^ σ₁) ∧
          ∀ a' ∈ Q, ∀ c'' ∈ Q, (M_sc : ℝ) / 10 ≤ ‖a' - c''‖ →
            ‖greenEntry (longRangeOp A fun n ↦ v (f n x₀)) (↑Q) z a' c''‖ ≤
              1 * Real.exp (-c_M * ‖a' - c''‖) := fun k hk ↦ by
        obtain ⟨c', hc'N, _, hQc_sub, hk_Qc, hsep⟩ := hM_cover k hk
        have htr := isStronglyGoodRegion_translate_of_dynamics hA hA_tr hv hf_add hz x₀ c'
          (hx₀_good c' hc'N)
        exact ⟨(latticeBox 1 M_sc).image (fun q ↦ c' + q), hQc_sub, hk_Qc,
          Finset.card_image_le.trans (card_latticeBox_one M_sc).le, hsep, htr.1,
          fun a' ha' c'' hc'' hd ↦ (htr.2 a' ha' c'' hc'' hd).trans_eq (one_mul _).symm⟩
      have hG_main := greenEntry_goodUnion_le (δ := (M_sc : ℝ) / 10) hA (hVbdd x₀) hz G_M M_sc
        (Real.exp_pos _).le zero_le_one hcM_nn hcM_min hstep_good
        (by
          simpa only [show (M_sc : ℝ) - (M_sc : ℝ) / 10 = 9 * (M_sc : ℝ) / 10 by ring] using
            hcontr_M)
      intro a ha c hc
      have h1 := hG_main a (hGM_eq ▸ ha) c (hGM_eq ▸ hc)
      rw [hGM_eq] at h1
      have hexp_le : Real.exp (-(c_M / 2) * ‖a - c‖) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hcM_nn) (norm_nonneg _))
      exact (h1.trans (mul_le_mul_of_nonneg_right hKM (Real.exp_pos _).le)).trans
        ((mul_le_mul_of_nonneg_left hexp_le hKM_pos.le).trans_eq (mul_one _))
    let M_up : ℝ := (B.card : ℝ) * Real.log (max 1 (B_max * K_S))
    let m_lo : ℝ := -((B.card : ℝ) * Real.log (max 1 (B_max * K_inv_M)))
    have hmM : m_lo ≤ M_up := by
      have h1 : 0 ≤ M_up := mul_nonneg (Nat.cast_nonneg _) hlogKS0
      have h2 : m_lo ≤ 0 := neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hlogKM0)
      linarith only [h1, h2]
    have hMup_le : ((B.card : ℝ) *
        (M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G))) ^ B.card ≤ Real.exp M_up := by
      have h1 : M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤ K_S := by
        have hG2 : (G.card : ℝ) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hGcard_le 2
        have h2 : M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤
            (M_V + (K + ε₀) + C₁) + C₁ + (2 * (N : ℝ) + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) := by
          have h3 : (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤
              (2 * (N : ℝ) + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) := by gcongr
          linarith only [hz_le, hC₁, h3]
        exact h2.trans hKS
      have hdiag_nn : 0 ≤ M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G) :=
        add_nonneg (add_nonneg (add_nonneg hMV0 (norm_nonneg z)) hC₁.le)
          (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg C₁)) (mul_nonneg zero_le_two hKG0))
      have hmul : (B.card : ℝ) * (M_V + ‖z‖ + C₁ + (G.card : ℝ) ^ 2 * C₁ ^ 2 * (2 * K_G)) ≤
          max 1 (B_max * K_S) :=
        (mul_le_mul hBcard_le h1 hdiag_nn hBmax0).trans (le_max_right _ _)
      refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hdiag_nn) hmul B.card).trans_eq ?_
      dsimp only [M_up]
      rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    have hm_low : Real.exp m_lo ≤ ((B.card : ℝ) * K_inv_M) ^ (-(B.card : ℤ)) := by
      have hpos1 : 0 < (B.card : ℝ) * K_inv_M := mul_pos (Nat.cast_pos.2 hBpos) hKM_pos
      have hexp_eq : Real.exp m_lo = (max 1 (B_max * K_inv_M)) ^ (-(B.card : ℤ)) := by
        dsimp only [m_lo]
        rw [Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (B_max * K_inv_M))),
          zpow_neg, zpow_natCast]
      rw [hexp_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hpos1 _) (pow_le_pow_left₀ hpos1.le
        ((mul_le_mul_of_nonneg_right hBcard_le hKM_pos.le).trans (le_max_right _ _)) _)
    obtain ⟨E_k, hEk_sub, hEk_vol, hEk_good⟩ :=
      exists_cube_badSet_of_goodUnion_and_goodPoint (b := b) (N := N) hb hA hρ hV_diff hV_bdd
        hV_real hV_lip x_c hr0 hLf0 (by dsimp only [L_f]; linarith only [hr_strip])
        hf_real hfC_cont' hfC_diff' hfC_lip' hz hGB hdisj hBne hKG0 hG_xc0
        (by dsimp only [L_f]; exact hsmall_G.trans_eq (by ring))
        x₀ hx₀_cube hKM_pos hG_x0 hmM hH_pos hMup_le hm_low
    have hD_le : M_up - m_lo + 1 ≤ D_cart := by
      have heq : M_up - m_lo + 1 = (B.card : ℝ) *
          (Real.log (max 1 (B_max * K_S)) + Real.log (max 1 (B_max * K_inv_M))) + 1 := by
        dsimp only [M_up, m_lo]; ring
      rw [heq]
      exact (add_le_add (mul_le_mul_of_nonneg_right hBcard_le (add_nonneg hlogKS0 hlogKM0))
        le_rfl).trans hDcart
    have hMm1 : 0 < M_up - m_lo + 1 := add_pos_of_nonneg_of_pos (sub_nonneg.2 hmM) zero_lt_one
    have hrpow := Real.rpow_le_rpow (div_nonneg hH_pos.le hDcart_pos.le)
      (div_le_div_of_nonneg_left hH_pos.le hMm1 hD_le) (inv_nonneg.2 (Nat.cast_nonneg b))
    have hc0 : (0 : ℝ) ≤ (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1) :=
      mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
    have hpref_nn : (0 : ℝ) ≤ 200 * (b : ℝ) * r ^ b :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg b)) (pow_nonneg hr0.le b)
    have hexp_le_cart :
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
          (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / (M_up - m_lo + 1)) ^ ((b : ℝ)⁻¹)) ≤
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
          (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹)) := by
      rw [Real.exp_le_exp, neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hrpow hc0)
    refine ⟨E_k, hEk_sub, hEk_vol.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hexp_le_cart hpref_nn)),
      fun x hx hx_not ↦ hgood_of_det x hx (hEk_good x ⟨hx, hx_not⟩)⟩

/-! ### 2. Flagship 1D Multiscale Complexified LDT -/

private lemma fC_continuousOn_closedBall {b d_lip : ℕ} {C_lip : ℝ}
    {fC : (Fin 1 → ℤ) → (Fin b → ℂ) → (Fin b → ℂ)} (hClip : 0 < C_lip)
    (hfC_lip : ∀ n (w₁ w₂ : Fin b → ℂ), (∀ i, |(w₁ i).im| ≤ 1) → (∀ i, |(w₂ i).im| ≤ 1) →
      ‖fC n w₁ - fC n w₂‖ ≤ C_lip * (1 + (‖n‖ : ℝ)) ^ d_lip * ‖w₁ - w₂‖)
    (n : Fin 1 → ℤ) (xc : Fin b → ℝ) (r' : ℝ) (i : Fin b) (h2r' : 2 * r' ≤ 1) :
    ContinuousOn (fun w ↦ fC n w i)
      {w : Fin b → ℂ | ∀ j, w j ∈ Metric.closedBall (xc j : ℂ) (3 * r' / 2)} := by
  intro w hw
  refine ContinuousWithinAt.comp (f := fC n) (g := fun u : Fin b → ℂ ↦ u i)
    ((continuous_apply i).continuousWithinAt) ?_ (Set.mapsTo_image _ _)
  rw [Metric.continuousWithinAt_iff]
  intro ε' hε'
  let L_n : ℝ := C_lip * (1 + (‖n‖ : ℝ)) ^ d_lip + 1
  have hLn_pos : 0 < L_n := by dsimp only [L_n]; positivity
  refine ⟨ε' / L_n, div_pos hε' hLn_pos, fun w' hw'_mem hdist ↦ ?_⟩
  have him (u : Fin b → ℂ)
      (hu : ∀ j, u j ∈ Metric.closedBall (xc j : ℂ) (3 * r' / 2)) (j : Fin b) :
      |(u j).im| ≤ 1 := by
    have h1 : ‖u j - (xc j : ℂ)‖ ≤ 3 * r' / 2 := by
      rw [← Complex.dist_eq]; exact Metric.mem_closedBall.1 (hu j)
    have h32 : 3 * r' / 2 ≤ 1 := by linarith only [h2r']
    have him_eq : |(u j).im| = |(u j - (xc j : ℂ)).im| := by simp
    rw [him_eq]
    exact (Complex.abs_im_le_norm _).trans (h1.trans h32)
  have hlip := hfC_lip n w' w (him w' hw'_mem) (him w hw)
  have hle1 : C_lip * (1 + (‖n‖ : ℝ)) ^ d_lip * ‖w' - w‖ ≤ L_n * ‖w' - w‖ :=
    mul_le_mul_of_nonneg_right (by dsimp only [L_n]; linarith only) (norm_nonneg _)
  have hlt2 : L_n * ‖w' - w‖ < ε' := by
    rw [dist_eq_norm] at hdist
    exact (mul_lt_mul_of_pos_left hdist hLn_pos).trans_eq (mul_div_cancel₀ _ hLn_pos.ne')
  rw [dist_eq_norm]
  exact (hlip.trans hle1).trans_lt hlt2

private lemma fC_lip_ball {b d_lip : ℕ} {C_lip : ℝ}
    {fC : (Fin 1 → ℤ) → (Fin b → ℂ) → (Fin b → ℂ)} (hClip : 0 < C_lip)
    (hfC_lip : ∀ n (w₁ w₂ : Fin b → ℂ), (∀ i, |(w₁ i).im| ≤ 1) → (∀ i, |(w₂ i).im| ≤ 1) →
      ‖fC n w₁ - fC n w₂‖ ≤ C_lip * (1 + (‖n‖ : ℝ)) ^ d_lip * ‖w₁ - w₂‖)
    (n : Fin 1 → ℤ) (xc : Fin b → ℝ) (r' : ℝ) (w : Fin b → ℂ) (hr' : 0 < r') (h2r' : 2 * r' ≤ 1)
    (hw : ∀ j, w j ∈ Metric.ball (xc j : ℂ) (2 * r')) (i : Fin b) :
    ‖fC n w i - fC n (fun j ↦ (xc j : ℂ)) i‖ ≤ C_lip * (1 + ‖n‖) ^ d_lip * (2 * r') := by
  have him1 : ∀ j, |(w j).im| ≤ 1 := fun j ↦ by
    have h1 : ‖w j - (xc j : ℂ)‖ < 2 * r' := by
      rw [← Complex.dist_eq]; exact Metric.mem_ball.1 (hw j)
    have him_eq : |(w j).im| = |(w j - (xc j : ℂ)).im| := by simp
    rw [him_eq]
    exact (Complex.abs_im_le_norm _).trans (h1.le.trans h2r')
  have him2 : ∀ j, |((xc j : ℂ)).im| ≤ 1 := fun j ↦ by simp
  have hnorm_w : ‖w - (fun j ↦ (xc j : ℂ))‖ ≤ 2 * r' :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
      rw [Pi.sub_apply, ← Complex.dist_eq]; exact (Metric.mem_ball.1 (hw j)).le
  have h1 := (norm_le_pi_norm (fC n w - fC n (fun j ↦ (xc j : ℂ))) i).trans
    ((hfC_lip n w (fun j ↦ (xc j : ℂ)) him1 him2).trans
      (mul_le_mul_of_nonneg_left hnorm_w (by positivity)))
  simpa [Pi.sub_apply] using h1

private lemma exists_good_point_in_cube {b M M_sc : ℕ} {r σ₂ : ℝ}
    {f : (Fin 1 → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    (hf_mp : ∀ n : Fin 1 → ℤ, ∃ T_n : UnitAddTorus (Fin b) → UnitAddTorus (Fin b),
      MeasurePreserving T_n volume volume ∧
      ∀ x : Fin b → ℝ, UnitAddTorus.torusMk (f n x) = T_n (UnitAddTorus.torusMk x))
    {X_M : Set (Fin b → ℝ)}
    (hXMsub : X_M ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1))
    (hXMvol : volume X_M ≤ ENNReal.ofReal (Real.exp (-((M_sc : ℝ) ^ σ₂))))
    (hr_pos : 0 < r) (hr_le1 : r ≤ 1)
    (xc : Fin b → ℝ) (hxc_cube : ∀ i, xc i ∈ Set.Icc (0 : ℝ) 1)
    (hx0_bd : (3 : ℝ) ^ b * (2 * (M : ℝ) + 1) * Real.exp (-((M_sc : ℝ) ^ σ₂)) < (2 * r / 3) ^ b) :
    ∃ x₀ : Fin b → ℝ, (∀ i, x₀ i ∈ Set.Icc (xc i - r / 3) (xc i + r / 3)) ∧
      ∀ c ∈ latticeBox 1 M, ∀ m : Fin b → ℤ, (fun i ↦ f c x₀ i - (m i : ℝ)) ∉ X_M := by
  let Q_k : Set (Fin b → ℝ) :=
    {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc (xc i - r / 3) (xc i + r / 3)}
  have hQk_sub : Q_k ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Ioo (-1 : ℝ) 2) := fun x hx i _ ↦
    ⟨by linarith only [(hx i).1, (hxc_cube i).1, hr_le1],
      by linarith only [(hx i).2, (hxc_cube i).2, hr_le1]⟩
  let Bad_k : Set (Fin b → ℝ) :=
    Q_k ∩ ⋃ n ∈ latticeBox 1 M,
      {x : Fin b → ℝ | ∃ m : Fin b → ℤ, (fun i ↦ f n x i - (m i : ℝ)) ∈ X_M}
  have hBadk_vol : volume Bad_k ≤
      ENNReal.ofReal ((3 : ℝ) ^ b * (2 * (M : ℝ) + 1) * Real.exp (-((M_sc : ℝ) ^ σ₂))) := by
    have hcov_eq : Bad_k = ⋃ n ∈ latticeBox 1 M,
        (Q_k ∩ {x : Fin b → ℝ | ∃ m : Fin b → ℤ, (fun i ↦ f n x i - (m i : ℝ)) ∈ X_M}) := by
      ext x; simp [Bad_k]
    rw [hcov_eq]
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hpiece : ∀ n ∈ latticeBox 1 M,
        volume (Q_k ∩ {x : Fin b → ℝ | ∃ m : Fin b → ℤ, (fun i ↦ f n x i - (m i : ℝ)) ∈ X_M}) ≤
          (3 : ℝ≥0∞) ^ b * ENNReal.ofReal (Real.exp (-((M_sc : ℝ) ^ σ₂))) := fun n _ ↦ by
      obtain ⟨T_n, hTn_mp, hTn_mk⟩ := hf_mp n
      exact (volume_cube_inter_orbit_bad_le (fun x ↦ (hTn_mk x).symm)
        hTn_mp hXMsub hQk_sub).trans (mul_le_mul_right hXMvol _)
    refine (Finset.sum_le_sum hpiece).trans_eq ?_
    rw [Finset.sum_const, card_latticeBox_one, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      show (3 : ℝ≥0∞) ^ b = ENNReal.ofReal ((3 : ℝ) ^ b) by
        rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) by norm_num],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    push_cast; congr 1; ring
  have hQk_vol : volume Q_k = ENNReal.ofReal ((2 * r / 3) ^ b) := by
    rw [show Q_k = Set.pi Set.univ (fun i ↦ Set.Icc (xc i - r / 3) (xc i + r / 3)) by
      ext x; simp only [Q_k, Set.mem_ofPred_eq, Set.mem_univ_pi], MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, show ∀ i : Fin b,
        (xc i + r / 3) - (xc i - r / 3) = 2 * r / 3 by intro i; ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r / 3)]
  have hBadk_lt_Qk : volume Bad_k < volume Q_k :=
    hBadk_vol.trans_lt (hQk_vol ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hx0_bd)
  have hgood_ne : (Q_k \ Bad_k).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact not_le_of_gt hBadk_lt_Qk (measure_mono hempty)
  obtain ⟨x₀, hx₀_Q, hx₀_notBad⟩ := hgood_ne
  exact ⟨x₀, hx₀_Q, fun c hc m hm ↦
    hx₀_notBad ⟨hx₀_Q, Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hc, m, hm⟩⟩⟩⟩

private lemma c_sched_gap_ge {c_base : ℝ} {N_base N₁ M : ℕ}
    (hc_base0 : 0 < c_base) (hNbase_ge1 : 1 ≤ N_base) (hN1_pos : (0 : ℝ) < (N₁ : ℝ))
    (hM_pos : (0 : ℝ) < (M : ℝ)) (h4N1 : 4 * N₁ ≤ M) :
    (c_base / 4) * (1 / (N₁ : ℝ)) ^ (1 / 2 : ℝ) ≤
      (c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ)) -
      (c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) := by
  have h4 : (4 : ℝ) * (N₁ : ℝ) ≤ (M : ℝ) := by
    have h4' : ((4 * N₁ : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 h4N1
    push_cast at h4'; exact h4'
  have hdiv_le : (N_base : ℝ) / (M : ℝ) ≤ ((N_base : ℝ) / (N₁ : ℝ)) / 4 := by
    rw [div_div, div_le_div_iff₀ hM_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h4]) (Nat.cast_nonneg _)
  have hrp_le : ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤
      (1 / 2 : ℝ) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 : ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤
        (((N_base : ℝ) / (N₁ : ℝ)) / 4) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hM_pos.le) hdiv_le
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [div_eq_mul_inv _ (4 : ℝ), mul_comm _ (4 : ℝ)⁻¹,
      Real.mul_rpow (by norm_num) (by positivity)] at h1
    have hhalf : ((4 : ℝ)⁻¹) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
      rw [show (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hhalf] at h1
  have hdiff_eq : (c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ)) -
      (c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) = (c_base / 2) *
      (((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) - ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) := by
    ring
  have hdiff_ge : (c_base / 4) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) ≤
      (c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ)) -
      (c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) := by
    rw [hdiff_eq]
    have h1 : (1 / 2 : ℝ) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) ≤
        ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) -
          ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by linarith only [hrp_le]
    calc (c_base / 4) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ)
        = (c_base / 2) * ((1 / 2 : ℝ) * ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (c_base / 2) * (((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) -
          ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hc_base0])
  have hNb_rpow : (1 / (N₁ : ℝ)) ^ (1 / 2 : ℝ) ≤ ((N_base : ℝ) / (N₁ : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hNbase_ge1) hN1_pos.le) (by positivity)
  exact (mul_le_mul_of_nonneg_left hNb_rpow (by positivity : 0 ≤ c_base / 4)).trans hdiff_ge

private lemma multiscale_ks_poly_bound {M_V K ε₀ C₁ c₁ α M K_G : ℝ}
    (hMV0 : 0 ≤ M_V) (hK : 0 < K) (hε₀ : 0 < ε₀) (hC₁ : 0 < C₁)
    (hM_ge1 : 1 ≤ M) (hKG_ge1 : 1 ≤ K_G)
    (hKG_exp_alpha : K_G ≤ 4 * Real.exp ((1 + c₁ / 40) * M ^ α)) :
    (M_V + (K + ε₀) + C₁) + C₁ + (2 * M + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤
      (M_V + K + ε₀ + 2 * C₁ + 18 * C₁ ^ 2) * M ^ (2 : ℕ) *
        (4 * Real.exp ((1 + c₁ / 40) * M ^ α)) := by
  have hM2_ge1 : 1 ≤ M ^ (2 : ℕ) := one_le_pow₀ hM_ge1
  have h2M1 : (2 * M + 1) ^ 2 ≤ 9 * M ^ (2 : ℕ) := by nlinarith only [hM_ge1]
  have h1 : (M_V + (K + ε₀) + C₁) + C₁ ≤ (M_V + K + ε₀ + 2 * C₁) * M ^ (2 : ℕ) * K_G := by
    have hbase : 0 ≤ M_V + K + ε₀ + 2 * C₁ := by positivity
    calc (M_V + (K + ε₀) + C₁) + C₁
        = (M_V + K + ε₀ + 2 * C₁) * 1 * 1 := by ring
      _ ≤ (M_V + K + ε₀ + 2 * C₁) * M ^ (2 : ℕ) * K_G :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM2_ge1 hbase) hKG_ge1 zero_le_one
          (mul_nonneg hbase (pow_nonneg (by linarith only [hM_ge1]) 2))
  have h2 : (2 * M + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤ 18 * C₁ ^ 2 * M ^ (2 : ℕ) * K_G := by
    have hC2 : 0 ≤ C₁ ^ 2 := sq_nonneg C₁
    have hKG0 : 0 ≤ 2 * K_G := by linarith only [hKG_ge1]
    calc (2 * M + 1) ^ 2 * C₁ ^ 2 * (2 * K_G)
        ≤ 9 * M ^ (2 : ℕ) * C₁ ^ 2 * (2 * K_G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2M1 hC2) hKG0
      _ = 18 * C₁ ^ 2 * M ^ (2 : ℕ) * K_G := by ring
  have hKS_KG : (M_V + (K + ε₀) + C₁) + C₁ + (2 * M + 1) ^ 2 * C₁ ^ 2 * (2 * K_G) ≤
      (M_V + K + ε₀ + 2 * C₁ + 18 * C₁ ^ 2) * M ^ (2 : ℕ) * K_G := by linarith only [h1, h2]
  exact hKS_KG.trans (mul_le_mul_of_nonneg_left hKG_exp_alpha (by positivity))

/-- **Flagship 1D Multiscale Schur–Cartan Complexified LDT**:
for any real-analytic $\mathbb{Z}^b$-periodic potential `v` and measure-preserving, separately
holomorphic, polynomially Lipschitz torus dynamical system `(f, fC)` satisfying uniform polynomial
approximability (`happrox`) and a sublinear semialgebraic visiting bound (`hsub`), there exists a
universal scale threshold `N_thres ≥ 1` (independent of the long-range kernel `A`) such that for
every `N_base ≥ N_thres` there exists `N_step ≥ N_base` (also independent of `A`) where
initial-scale LDT on `[N_base, N_step]` at decay `c_base` implies `HasComplexLDT` at all scales
`N ≥ N_base` with exponents `(1 - δ_sub / 8, δ_sub / (8b))` and decay `c_base / 2`. -/
theorem exists_multiscale_complexLDT_of_sublinear_and_base {b : ℕ} (hb : 1 ≤ b)
    {C₁ c₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    {v : (Fin b → ℝ) → ℝ} (hv : IsRealAnalyticPeriodic b v)
    {f : (Fin 1 → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    {fC : (Fin 1 → ℤ) → (Fin b → ℂ) → (Fin b → ℂ)}
    (hf_add : ∀ m n x, UnitAddTorus.torusMk (f (m + n) x) = UnitAddTorus.torusMk (f m (f n x)))
    (hf_per : ∀ m x y, UnitAddTorus.torusMk x = UnitAddTorus.torusMk y →
      UnitAddTorus.torusMk (f m x) = UnitAddTorus.torusMk (f m y))
    (hfC_real : ∀ n (x : Fin b → ℝ) i, fC n (fun j ↦ (x j : ℂ)) i = (f n x i : ℂ))
    (hfC_diff : ∀ n (w : Fin b → ℂ) (i : Fin b) (j : Fin b),
      Differentiable ℂ (fun z : ℂ ↦ fC n (Function.update w i z) j))
    {C_lip : ℝ} {d_lip : ℕ} (hClip : 0 < C_lip)
    (hfC_lip : ∀ n (w₁ w₂ : Fin b → ℂ), (∀ i, |(w₁ i).im| ≤ 1) → (∀ i, |(w₂ i).im| ≤ 1) →
      ‖fC n w₁ - fC n w₂‖ ≤ C_lip * (1 + (‖n‖ : ℝ)) ^ d_lip * ‖w₁ - w₂‖)
    (hf_mp : ∀ n : Fin 1 → ℤ, ∃ T_n : UnitAddTorus (Fin b) → UnitAddTorus (Fin b),
      MeasurePreserving T_n volume volume ∧
      ∀ x : Fin b → ℝ, UnitAddTorus.torusMk (f n x) = T_n (UnitAddTorus.torusMk x))
    (C_p C_e : ℕ)
    (happrox : ∀ (N : ℕ) (B : ℝ), 1 ≤ B →
      ∃ P : (Fin 1 → ℤ) → MvPolynomial (Fin b) ℝ,
        (∀ n ∈ latticeBox 1 N, (P n).totalDegree ≤ C_p * (N + 1) ^ C_e * (Nat.ceil B + 1)) ∧
        (∀ n ∈ latticeBox 1 N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          |v (f n x) - MvPolynomial.eval x (P n)| ≤ Real.exp (-B)))
    {δ_sub C_sub M_sub : ℝ} {C_b : ℕ} (hδ_sub0 : 0 < δ_sub) (hδ_sub1 : δ_sub ≤ 1)
    (hC_sub : 0 < C_sub) (hM_sub : 0 < M_sub) (hCb : 0 < C_b)
    (hsub : ∀ {B : ℕ} {S : Set (Fin b → ℝ)} {η : ℝ} (x : Fin b → ℝ) (N : ℕ)
      [DecidablePred fun n : Fin 1 → ℤ ↦ UnitAddTorus.torusMk (f n x) ∈ UnitAddTorus.torusMk '' S],
      1 ≤ B → S ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) →
      MvPolynomial.IsSemialgebraicOfDegree b B S → 0 < η →
      MeasureTheory.volume S < ENNReal.ofReal η → 1 ≤ N →
      Real.log (N : ℝ) < M_sub * Real.log (1 / η) →
      (((latticeBox 1 N).filter fun n ↦
        UnitAddTorus.torusMk (f n x) ∈ UnitAddTorus.torusMk '' S).card : ℝ) ≤
        C_sub * (B : ℝ) ^ C_b * (N : ℝ) ^ (1 - δ_sub))
    {c_base K ε₀ : ℝ} (hc_base0 : 0 < c_base) (hc_base_le : c_base ≤ c₁ / 4)
    (hK : 0 < K) (hε₀ : 0 < ε₀) :
    let σ₁ : ℝ := 1 - δ_sub / 8
    let σ₂ : ℝ := δ_sub / (8 * (b : ℝ))
    ∃ N_thres : ℕ, 1 ≤ N_thres ∧ ∀ N_base : ℕ, N_thres ≤ N_base →
      ∃ N_step : ℕ, N_base ≤ N_step ∧
        ∀ {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ},
          IsLongRangeKernel C₁ c₁ A → IsTranslationInvariantKernel A →
          (∀ E ε : ℝ, |E| ≤ K → 0 < ε → ε ≤ ε₀ → ∀ N : ℕ, N_base ≤ N → N ≤ N_step →
            ∃ X ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
              volume X ≤ ENNReal.ofReal (Real.exp (-((N : ℝ) ^ σ₂))) ∧
              ∀ x : Fin b → ℝ, (∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X) →
                ∀ Q ∈ centeredElementaryRegions 1 N,
                  IsStronglyGoodRegion c_base σ₁
                    (longRangeOp A (fun n ↦ v (f n x))) (E + ε * Complex.I) N Q) →
          HasComplexLDT A f v σ₁ σ₂ (c_base / 2) K ε₀ N_base := by
  classical
  intro σ₁ σ₂
  obtain ⟨ρ, hρ, M_V, hMV, L_V, hLV, V, hV_diff, hV_bdd, hV_real, _, hV_lip⟩ :=
    hv.exists_holomorphic_strip_lipschitz
  have hσ₁0 : 0 < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁1 : σ₁ < 1 := by dsimp only [σ₁]; linarith
  have hσ₂0 : 0 < σ₂ := by dsimp only [σ₂]; positivity
  obtain ⟨C_deg, C_exp, N_as, hCdeg, hNas, hCexp, hred⟩ :=
    exists_semialgebraic_badSet_of_single_scale hv C_p C_e happrox hσ₁0 hσ₁1 hc_base0
  let β : ℝ := δ_sub / 16
  let α : ℝ := min (δ_sub / (8 * (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ)))) (β * σ₂ / 2)
  have hα0 : 0 < α := by dsimp only [α, β]; positivity
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hα_lt_β : α < β := by
    refine (min_le_right _ _).trans_lt ?_
    have hσ₂_lt1 : σ₂ < 1 := by
      dsimp only [σ₂]; have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      exact (div_lt_one (by positivity)).2 (by nlinarith)
    nlinarith
  have hMV0 : 0 ≤ M_V := (norm_nonneg (V 0)).trans (hV_bdd 0 fun _ ↦ by simpa using hρ)
  have heB0 : 0 ≤ 1 - 3 * δ_sub / 4 := by linarith only [hδ_sub1]
  have heB1 : 1 - 3 * δ_sub / 4 ≤ 1 := by linarith only [hδ_sub0]
  have heBσ₁ : 1 - 3 * δ_sub / 4 < σ₁ := by dsimp only [σ₁]; linarith only [hδ_sub0]
  have heDσ₁ : 1 - 3 * δ_sub / 4 + β < σ₁ := by dsimp only [σ₁, β]; linarith only [hδ_sub0]
  have hασ₁ : α < σ₁ := by
    dsimp only [σ₁]
    have hβ_lt : β < 1 - δ_sub / 8 := by dsimp only [β]; linarith only [hδ_sub0, hδ_sub1]
    exact hα_lt_β.trans hβ_lt
  obtain ⟨N_t1, hNt1_ge, ht1⟩ := exists_thresholds_scales_contraction b C_e C_b hb hC₁ hc₁
    hδ_sub0 hδ_sub1 hM_sub hc_base0 hc_base_le
  obtain ⟨N_t2, hNt2_ge, ht2⟩ :=
    PaperLib.Analysis.LongRangeQuantumDynamics.exists_subscale_poly_rpow_le_rpow C_exp C_b
      (C₁ := (C_deg : ℝ)) (C₂ := C_sub) (C₃ := 8) (α := α)
      (e_base := 1 - δ_sub) (e_target := 1 - 3 * δ_sub / 4)
      (Nat.cast_nonneg _) hC_sub.le (by norm_num) hα0.le (sub_nonneg.2 hδ_sub1) (by
        have hα_le : α ≤ δ_sub / (8 * (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ))) := min_le_left _ _
        have hpos : 0 < 1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ) := by positivity
        have hCexpR : (C_exp : ℝ) = ((4 + C_e : ℕ) : ℝ) := by exact_mod_cast hCexp
        have hmul : α * (1 + (C_exp : ℝ) * (C_b : ℝ)) ≤ δ_sub / 8 := by
          rw [hCexpR]
          calc α * (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ))
              ≤ (δ_sub / (8 * (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ)))) *
                  (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ)) :=
                mul_le_mul_of_nonneg_right hα_le hpos.le
            _ = δ_sub / 8 := by field_simp [hpos.ne']
        linarith only [hmul, hδ_sub0])
  obtain ⟨N_t3, hNt3_ge, ht3⟩ :=
    PaperLib.Analysis.LongRangeQuantumDynamics.exists_cartan_complexity_le_rpow 2
      (C_S := M_V + K + ε₀ + 2 * C₁ + 18 * C₁ ^ 2) (C_G := 4) (C_M := 4)
      (c_G := 1 + c₁ / 40) (c_M := 1 + c_base / 20) (α := α) (γ := β)
      (e_B := 1 - 3 * δ_sub / 4)
      (by positivity) (by norm_num) (by norm_num) (by positivity) (by positivity)
      hα0.le hα_lt_β heB0 heB1
  obtain ⟨N_t4, hNt4_ge, ht4⟩ :=
    PaperLib.Analysis.LongRangeQuantumDynamics.exists_schurBlock_bound_le_exp
      (C₁ := C₁) (c_base := c_base) (C_G := 4) (c_G := 1 + c₁ / 40) (C_D := 5 + c_base / 20)
      (θ := 1 / 4) (α := α) (e_B := 1 - 3 * δ_sub / 4) (e_D := 1 - 3 * δ_sub / 4 + β) (σ₁ := σ₁)
      hC₁.le hc_base0.le (by norm_num) (by positivity) (by positivity)
      (by norm_num) (by norm_num) hα0.le hασ₁ heB0 heB1 heBσ₁
      (add_nonneg heB0 hβ0.le) heDσ₁
  obtain ⟨N_t5, hNt5_ge, ht5⟩ :=
    PaperLib.Analysis.LongRangeQuantumDynamics.exists_exp_rpow_mul_exp_neg_subscale_le_one
      (σ₁ := σ₁) (α := α) (p := 1 / 2) (c_rate := c_base / 120)
      (by positivity) (by norm_num) hα0.le (by
        have hα_le : α ≤ β / 2 := (min_le_right _ _).trans (by
          have hσ₂_le1 : σ₂ ≤ 1 := by
            dsimp only [σ₂]; have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
            exact (div_le_one (by positivity)).2 (by nlinarith)
          nlinarith only [hβ0, hσ₂_le1])
        dsimp only [σ₁, β] at hα_le ⊢
        linarith only [hα_le, hδ_sub0])
  obtain ⟨N_t6, hNt6_ge, ht6⟩ := exists_thresholds_cover_volume b C_e C_b d_lip hb hc₁
    hρ hLV.le hClip hδ_sub0 hc_base0
  let N_t0 : ℕ := max N_t1 (max N_t2 (max N_t3 (max N_t4 (max N_t5 N_t6))))
  have hNt0_1 : 1 ≤ N_t0 := le_trans hNt2_ge (le_trans (le_max_left _ _) (le_max_right _ _))
  let N_thres : ℕ := max N_t0 N_as
  have hNthres1 : 1 ≤ N_thres := le_trans hNt0_1 (le_max_left _ _)
  refine ⟨N_thres, hNthres1, fun N_base hNbase ↦ ?_⟩
  let N_step : ℕ := max N_base (Nat.ceil (((N_base : ℝ) + 1) ^ (1 / α)) + 1)
  refine ⟨N_step, le_max_left _ _, fun {A} hA hA_tr hinit ↦ ?_⟩
  refine hasComplexLDT_iff.2
    ⟨hσ₁0, hσ₁1, hσ₂0, half_pos hc_base0, hK, hε₀, fun E ε hE hε0 hεle N hN_base ↦ ?_⟩
  let c_sched : ℕ → ℝ := fun M ↦ c_base / 2 + (c_base / 2) * ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)
  have hc_sched_ge (M : ℕ) (hM : 1 ≤ M) : c_base / 2 ≤ c_sched M := by
    dsimp only [c_sched]
    have : 0 ≤ (c_base / 2) * ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by positivity
    linarith
  have hc_sched_le (M : ℕ) (hM : N_base ≤ M) : c_sched M ≤ c_base := by
    dsimp only [c_sched]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hM)
    have hdiv : (N_base : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).2 (by exact_mod_cast hM)
    have hrp : ((N_base : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) hMpos.le) hdiv (by positivity)
    nlinarith
  have hc_sched_pos (M : ℕ) (hM : 1 ≤ M) : 0 < c_sched M :=
    lt_of_lt_of_le (half_pos hc_base0) (hc_sched_ge M hM)
  have hv_modZ : ∀ n (x y : Fin b → ℝ), UnitAddTorus.torusMk x = UnitAddTorus.torusMk y →
      v (f n x) = v (f n y) := fun n x y hxy ↦ by
    obtain ⟨k, hk⟩ := UnitAddTorus.torusMk_eq_iff.1 (hf_per n x y hxy)
    rw [hk]; exact (hv.periodic (f n x) k).symm
  have hind : ∀ M : ℕ, N_base ≤ M →
      ∃ X ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
        volume X ≤ ENNReal.ofReal (Real.exp (-((M : ℝ) ^ σ₂))) ∧
        ∀ x : Fin b → ℝ, (∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X) →
          ∀ Q ∈ centeredElementaryRegions 1 M,
            IsStronglyGoodRegion (c_sched M) σ₁
              (longRangeOp A (fun n ↦ v (f n x))) (E + ε * Complex.I) M Q := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro hM_base
      by_cases hM_step : M ≤ N_step
      · obtain ⟨X, hXsub, hXvol, hXgood⟩ := hinit E ε hE hε0 hεle M hM_base hM_step
        refine ⟨X, hXsub, hXvol, fun x hx Q hQ ↦ ?_⟩
        exact isStronglyGoodRegion_mono_decay (hXgood x hx Q hQ) (hc_sched_le M hM_base)
      · have hM_gt_step : N_step < M := lt_of_not_ge hM_step
        have hM_ge_thres : N_thres ≤ M := le_trans hNbase hM_base
        have hM_ge_Nt0 : N_t0 ≤ M := le_trans (le_max_left _ _) hM_ge_thres
        have hM_ge_Nt1 : N_t1 ≤ M := le_trans (le_max_left _ _) hM_ge_Nt0
        have hM_ge_Nt2 : N_t2 ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM_ge_Nt0)
        have hM_ge_Nt3 : N_t3 ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hM_ge_Nt0))
        have hM_ge_Nt4 : N_t4 ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM_ge_Nt0)))
        have hM_ge_Nt5 : N_t5 ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) hM_ge_Nt0))))
        have hM_ge_Nt6 : N_t6 ≤ M :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) hM_ge_Nt0))))
        let N₁ : ℕ := Nat.floor ((M : ℝ) ^ α)
        let M_sc : ℕ := Nat.floor ((M : ℝ) ^ β)
        obtain ⟨h4N1, h2Msc, hN1_ge1, hMsc_ge1, _, hMsc_lb, h54_lt, hsub_cond, hcontr_N1,
          hcontr_M⟩ := ht1 M hM_ge_Nt1
        change 4 * N₁ ≤ M at h4N1
        change 2 * M_sc ≤ M at h2Msc
        change 1 ≤ N₁ at hN1_ge1
        change 1 ≤ M_sc at hMsc_ge1
        have hNbase_ge1 : 1 ≤ N_base := le_trans hNthres1 hNbase
        have hNbase_lt_N1 : N_base < N₁ := by
          have hceil_lt : (Nat.ceil (((N_base : ℝ) + 1) ^ (1 / α)) : ℝ) + 1 ≤ (M : ℝ) := by
            have h1 : Nat.ceil (((N_base : ℝ) + 1) ^ (1 / α)) + 1 ≤ N_step := le_max_right _ _
            exact_mod_cast h1.trans hM_gt_step.le
          have hpow_lt : ((N_base : ℝ) + 1) ^ (1 / α) < (M : ℝ) := by
            linarith only [hceil_lt, Nat.le_ceil (((N_base : ℝ) + 1) ^ (1 / α))]
          have hrp := Real.rpow_lt_rpow (by positivity) hpow_lt hα0
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at hrp
          have hfl : N_base + 1 ≤ N₁ := Nat.le_floor (by exact_mod_cast hrp.le)
          omega
        have hNbase_N1 : N_base ≤ N₁ := hNbase_lt_N1.le
        have hNas_N1 : N_as ≤ N₁ := le_trans (le_trans (le_max_right N_t0 N_as) hNbase) hNbase_N1
        have hN1_le_Msc : N₁ ≤ M_sc := by
          refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le ?_ hα_lt_β.le)
          exact_mod_cast (by omega : 1 ≤ M)
        have hNbase_Msc : N_base ≤ M_sc := hNbase_N1.trans hN1_le_Msc
        have hN1_lt_M : N₁ < M :=
          lt_of_lt_of_le (by linarith only [hN1_ge1] : N₁ < 4 * N₁) h4N1
        have hMsc_lt_M : M_sc < M :=
          lt_of_lt_of_le (by linarith only [hMsc_ge1] : M_sc < 2 * M_sc) h2Msc
        have h2N1 : 2 * N₁ ≤ M := le_trans (by linarith only [hN1_ge1]) h4N1
        obtain ⟨X₁, hX₁sub, hX₁vol, hX₁good⟩ := ih N₁ hN1_lt_M hNbase_N1
        obtain ⟨X_M, hXMsub, hXMvol, hXMgood⟩ := ih M_sc hMsc_lt_M hNbase_Msc
        let c_in : ℝ := c_sched N₁
        let c_out : ℝ := c_sched M
        let c_mid : ℝ := c_in - (c_in - c_out) / 3
        let η : ℝ := c_in - 2 * (c_in - c_out) / 3
        let Δc_min : ℝ := (c_base / 4) * (1 / (N₁ : ℝ)) ^ (1 / 2 : ℝ)
        have hN1_pos : (0 : ℝ) < (N₁ : ℝ) :=
          Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1_ge1)
        have hM_pos : (0 : ℝ) < (M : ℝ) :=
          Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (by omega))
        have hc_in_le : c_in ≤ c_base := hc_sched_le N₁ hNbase_N1
        have hgap_ge : Δc_min ≤ c_in - c_out :=
          c_sched_gap_ge hc_base0 hNbase_ge1 hN1_pos hM_pos h4N1
        have hΔc_pos : 0 < Δc_min := by dsimp only [Δc_min]; positivity
        have hc_out_pos : 0 < c_out := hc_sched_pos M (by omega)
        have hc_out_lt_η : c_out < η := by dsimp only [η]; linarith only [hΔc_pos, hgap_ge]
        have hη_lt_cmid : η < c_mid := by dsimp only [η, c_mid]; linarith only [hΔc_pos, hgap_ge]
        have hcmid_lt_cin : c_mid < c_in := by dsimp only [c_mid]; linarith only [hΔc_pos, hgap_ge]
        have hcmid_pos : 0 < c_mid := hc_out_pos.trans (hc_out_lt_η.trans hη_lt_cmid)
        have hc_mid_c1 : c_mid ≤ c₁ / 2 :=
          hcmid_lt_cin.le.trans (hc_in_le.trans (hc_base_le.trans (by linarith only [hc₁])))
        have hη_le_cbase : η ≤ c_base := (hη_lt_cmid.trans hcmid_lt_cin).le.trans hc_in_le
        have hgap_exp : (5 / 4 : ℝ) * Real.exp (-(c_in - c_mid) * ((N₁ : ℝ) / 10)) < 1 / 2 := by
          change (5 / 4 : ℝ) * Real.exp (-(Δc_min / 3) * ((N₁ : ℝ) / 10)) < 1 / 2 at h54_lt
          have h1 : c_in - c_mid = (c_in - c_out) / 3 := by dsimp only [c_mid]; ring
          have h2 : Δc_min / 3 ≤ c_in - c_mid := by linarith only [h1, hgap_ge]
          have h3 : Real.exp (-(c_in - c_mid) * ((N₁ : ℝ) / 10)) ≤
              Real.exp (-(Δc_min / 3) * ((N₁ : ℝ) / 10)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h2) (by positivity))
          linarith only [h3, h54_lt]
        obtain ⟨S, hSsub, hSdeg, hSvol, hSgood⟩ := hred hA hε0 hNas_N1 hcmid_pos hcmid_lt_cin
          hc_in_le hgap_exp hX₁sub hX₁good
        let B_1 : ℕ := C_deg * (N₁ + 1) ^ C_exp
        let B_bd_max : ℝ := C_sub * (B_1 : ℝ) ^ C_b * (M : ℝ) ^ (1 - δ_sub)
        let B_max : ℝ := 8 * (N₁ : ℝ) * (B_bd_max + 1)
        let K_G : ℝ := 2 * (Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) *
          Real.exp (c_base * ((N₁ : ℝ) / 10)) + 1)
        let K_S : ℝ := (M_V + (K + ε₀) + C₁) + C₁ + (2 * (M : ℝ) + 1) ^ 2 * C₁ ^ 2 * (2 * K_G)
        let K_inv_M : ℝ := 2 * (Real.exp ((M_sc : ℝ) ^ σ₁) *
          Real.exp ((c_base / 2) * ((M_sc : ℝ) / 10)) + 1)
        let D_cart : ℝ := B_max * (Real.log (max 1 (B_max * K_S)) +
          Real.log (max 1 (B_max * K_inv_M))) + 1
        let K_tot_max : ℝ := 2 * K_G + (1 + (2 * (M : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 *
          Real.exp (D_cart + (1 / 4 : ℝ) * (M : ℝ) ^ σ₁ + c_base * B_max)
        let r : ℝ := min (1 / 2) (min (ρ / (8 * (C_lip * (1 + (M : ℝ)) ^ d_lip)))
          (1 / (4 * (2 * (M : ℝ) + 1) * K_G * (L_V + 1) * (C_lip * (1 + (M : ℝ)) ^ d_lip))))
        have hKG_pos : 0 < K_G := by dsimp only [K_G]; positivity
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        have hN1_le_pow : (N₁ : ℝ) ≤ (M : ℝ) ^ α := Nat.floor_le (by positivity)
        have hMsc_le_pow : (M_sc : ℝ) ≤ (M : ℝ) ^ β := Nat.floor_le (by positivity)
        have hBmax_le : B_max ≤ (M : ℝ) ^ (1 - 3 * δ_sub / 4) := by
          refine ht2 M hM_ge_Nt2 (N₁ := N₁) (B₁ := (B_1 : ℝ)) (B_bd := B_bd_max)
            (B_max := B_max) hN1_ge1 hN1_le_pow (Nat.cast_nonneg _) ?_ ?_ ?_ le_rfl
          · dsimp only [B_1]; push_cast; exact le_rfl
          · dsimp only [B_bd_max]; positivity
          · exact le_rfl
        have hKG_exp_alpha : K_G ≤ 4 * Real.exp ((1 + c₁ / 40) * (M : ℝ) ^ α) := by
          have h1 := PaperLib.Analysis.LongRangeQuantumDynamics.mul_exp_rpow_add_linear_add_one_le
            (a := 2) (c₀ := c_base / 10) (c := c₁ / 40) (σ := (1 + σ₁) / 2) (γ := α)
            (m := (N₁ : ℝ)) (N := (M : ℝ))
            (by norm_num) (by exact_mod_cast hN1_ge1)
            (by dsimp only [σ₁]; linarith only [hδ_sub0])
            (by linarith only [hc_base_le]) (by positivity) hM_ge1 hα0.le hN1_le_pow
          rw [show (c_base / 10) * (N₁ : ℝ) = c_base * ((N₁ : ℝ) / 10) by ring,
            show (2 : ℝ) * 2 = 4 by norm_num] at h1
          exact h1
        have hKinvM_exp : K_inv_M ≤ 4 * Real.exp ((1 + c_base / 20) * (M : ℝ) ^ β) := by
          have h1 := PaperLib.Analysis.LongRangeQuantumDynamics.mul_exp_rpow_add_linear_add_one_le
            (a := 2) (c₀ := c_base / 20) (c := c_base / 20) (σ := σ₁) (γ := β)
            (m := (M_sc : ℝ)) (N := (M : ℝ))
            (by norm_num) (by exact_mod_cast hMsc_ge1) hσ₁1.le le_rfl (by positivity)
            hM_ge1 hβ0.le hMsc_le_pow
          rw [show (c_base / 20) * (M_sc : ℝ) = (c_base / 2) * ((M_sc : ℝ) / 10) by ring,
            show (2 : ℝ) * 2 = 4 by norm_num] at h1
          exact h1
        have hBmax_ge1 : 1 ≤ B_max := by
          have hN1_R : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_ge1
          have hBd_nn : 0 ≤ B_bd_max := by dsimp only [B_bd_max]; positivity
          dsimp only [B_max]; nlinarith only [hN1_R, hBd_nn]
        have hKG_ge1 : 1 ≤ K_G := by
          have hpe : 0 ≤ Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) *
              Real.exp (c_base * ((N₁ : ℝ) / 10)) := by positivity
          dsimp only [K_G]; linarith only [hpe]
        have hKS_le_poly : K_S ≤ (M_V + K + ε₀ + 2 * C₁ + 18 * C₁ ^ 2) * (M : ℝ) ^ (2 : ℕ) *
            (4 * Real.exp ((1 + c₁ / 40) * (M : ℝ) ^ α)) :=
          multiscale_ks_poly_bound hMV0 hK hε₀ hC₁ hM_ge1 hKG_ge1 hKG_exp_alpha
        have hDcart_le : D_cart ≤ (5 + c_base / 20) * (M : ℝ) ^ (1 - 3 * δ_sub / 4 + β) := by
          have h1 := ht3 M hM_ge_Nt3 (B_max := B_max) (K_S := K_S) (K_inv_M := K_inv_M)
            (D_cart := D_cart) hBmax_ge1 hBmax_le (by dsimp only [K_S]; positivity)
            hKS_le_poly (by dsimp only [K_inv_M]; positivity) hKinvM_exp le_rfl
          rw [show (4 : ℝ) + (1 + c_base / 20) = 5 + c_base / 20 by ring] at h1
          exact h1
        have hDcart_pos : 0 < D_cart := by
          have hB_nn : 0 ≤ B_max := by dsimp only [B_max, B_bd_max]; positivity
          have hlog_nn : 0 ≤ Real.log (max 1 (B_max * K_S)) +
              Real.log (max 1 (B_max * K_inv_M)) :=
            add_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (le_max_left _ _))
          have hmul_nn : 0 ≤ B_max * (Real.log (max 1 (B_max * K_S)) +
              Real.log (max 1 (B_max * K_inv_M))) := mul_nonneg hB_nn hlog_nn
          dsimp only [D_cart]; linarith only [hmul_nn]
        have hKop_le : (2 * (M : ℝ) + 1) * K_tot_max ≤ Real.exp ((M : ℝ) ^ σ₁) :=
          ht4 M hM_ge_Nt4 (K_G := K_G) (B_max := B_max) (D_cart := D_cart) (K_tot := K_tot_max)
            hKG_pos.le hKG_exp_alpha (by linarith only [hBmax_ge1]) hBmax_le
            hDcart_pos.le hDcart_le le_rfl
        have hKdec_le : K_tot_max * Real.exp (-(Δc_min / 3) * ((M : ℝ) / 10)) ≤ 1 := by
          have hKtot_le_exp : K_tot_max ≤ Real.exp ((M : ℝ) ^ σ₁) := by
            have hKtot_nn : 0 ≤ K_tot_max := by dsimp only [K_tot_max]; positivity
            have h2M1 : 1 ≤ 2 * (M : ℝ) + 1 := by linarith only [hM_ge1]
            exact (le_mul_of_one_le_left hKtot_nn h2M1).trans hKop_le
          have h1 := ht5 M hM_ge_Nt5 (N₁ := N₁) (K := K_tot_max) (rate := Δc_min / 30)
            hN1_ge1 hN1_le_pow (by dsimp only [K_tot_max]; positivity) hKtot_le_exp
            (by dsimp only [Δc_min]; linarith only)
          rw [show -(Δc_min / 30) * (M : ℝ) = -(Δc_min / 3) * ((M : ℝ) / 10) by ring] at h1
          exact h1
        obtain ⟨hx0_bd, hvol_tot⟩ := ht6 M hM_ge_Nt6 (M_sc := M_sc) (K_G := K_G)
          (D_cart := D_cart) (r := r) hKG_pos hDcart_pos hMsc_lb hKG_exp_alpha
          hDcart_le rfl
        have hr_pos : 0 < r := by dsimp only [r]; positivity
        have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
        have hr_le1 : r ≤ 1 := hr_le_half.trans (by norm_num)
        have h2r_le1 : 2 * r ≤ 1 := by linarith
        have hr_strip : 2 * (C_lip * (1 + (M : ℝ)) ^ d_lip) * r ≤ ρ / 4 := by
          have hr1 : r ≤ ρ / (8 * (C_lip * (1 + (M : ℝ)) ^ d_lip)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hpos : 0 < C_lip * (1 + (M : ℝ)) ^ d_lip := by positivity
          calc 2 * (C_lip * (1 + (M : ℝ)) ^ d_lip) * r
              ≤ 2 * (C_lip * (1 + (M : ℝ)) ^ d_lip) *
                  (ρ / (8 * (C_lip * (1 + (M : ℝ)) ^ d_lip))) := by gcongr
            _ = ρ / 4 := by field_simp [hpos.ne']; ring
        have hpert : (2 * (M : ℝ) + 1) * K_G * (L_V * (2 * (C_lip * (1 + (M : ℝ)) ^ d_lip) * r)) ≤
            1 / 2 := by
          have hr2 : r ≤ 1 / (4 * (2 * (M : ℝ) + 1) * K_G * (L_V + 1) *
              (C_lip * (1 + (M : ℝ)) ^ d_lip)) := (min_le_right _ _).trans (min_le_right _ _)
          have hden : 0 < 4 * (2 * (M : ℝ) + 1) * K_G * (L_V + 1) *
              (C_lip * (1 + (M : ℝ)) ^ d_lip) := by positivity
          have hL : L_V ≤ L_V + 1 := by linarith
          calc (2 * (M : ℝ) + 1) * K_G * (L_V * (2 * (C_lip * (1 + (M : ℝ)) ^ d_lip) * r))
              ≤ (2 * (M : ℝ) + 1) * K_G * ((L_V + 1) * (2 * (C_lip * (1 + (M : ℝ)) ^ d_lip) *
                  (1 / (4 * (2 * (M : ℝ) + 1) * K_G * (L_V + 1) *
                    (C_lip * (1 + (M : ℝ)) ^ d_lip))))) := by gcongr
            _ = 1 / 2 := by field_simp [hden.ne']; ring
        obtain ⟨x_c, hx_c_cube, hMgrid_le, hcover⟩ := exists_grid_cube_covering b hr_pos hr_le1
        let M_grid : ℕ := Nat.ceil (3 / r) + 1
        have hfC_cont' : ∀ n (xc : Fin b → ℝ) (r' : ℝ) i, 0 < r' → 2 * r' ≤ 1 →
            ContinuousOn (fun w ↦ fC n w i)
              {w : Fin b → ℂ | ∀ j, w j ∈ Metric.closedBall (xc j : ℂ) (3 * r' / 2)} :=
          fun n xc r' i _ h2r' ↦ fC_continuousOn_closedBall hClip hfC_lip n xc r' i h2r'
        have hfC_lip' : ∀ n (xc : Fin b → ℝ) (r' : ℝ) (w : Fin b → ℂ), 0 < r' → 2 * r' ≤ 1 →
            (∀ j, w j ∈ Metric.ball (xc j : ℂ) (2 * r')) →
            ∀ i, ‖fC n w i - fC n (fun j ↦ (xc j : ℂ)) i‖ ≤
              C_lip * (1 + ‖n‖) ^ d_lip * (2 * r') :=
          fun n xc r' w hr' h2r' hw i ↦ fC_lip_ball hClip hfC_lip n xc r' w hr' h2r' hw i
        have hB1_pos : 1 ≤ B_1 := Nat.mul_pos hCdeg (Nat.one_le_pow _ _ (Nat.succ_pos _))
        have hSvol_lt' : volume S < ENNReal.ofReal (2 * Real.exp (-((N₁ : ℝ) ^ σ₂))) :=
          (hSvol.trans hX₁vol).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
            (by linarith only [Real.exp_pos (-((N₁ : ℝ) ^ σ₂))]))
        have hcM_pos : 0 < c_sched M_sc := hc_sched_pos M_sc hMsc_ge1
        have hcM_le_cbase : c_sched M_sc ≤ c_base := hc_sched_le M_sc hNbase_Msc
        have hcM_c1 : c_sched M_sc ≤ c₁ / 2 :=
          hcM_le_cbase.trans (hc_base_le.trans (by linarith only [hc₁]))
        have hcontr_N1' : (2 * (N₁ : ℝ) + 1) * C₁ *
            (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
            (Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) *
                Real.exp (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + η * ((N₁ : ℝ) / 10)) +
              1 * Real.exp (-(c_mid - η) * ((N₁ : ℝ) / 10))) ≤ 1 / 2 := by
          have h1 : c_mid - η = (c_in - c_out) / 3 := by dsimp only [c_mid, η]; ring
          have h2 : Δc_min / 3 ≤ c_mid - η := by linarith only [h1, hgap_ge]
          refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hη_le_cbase (by positivity : 0 ≤ (N₁ : ℝ) / 10))))
              (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_right (neg_le_neg h2) (by positivity : 0 ≤ (N₁ : ℝ) / 10)))
              zero_le_one))
            (by positivity)) hcontr_N1
        have hcontr_M' : (2 * (M_sc : ℝ) + 1) * C₁ *
            (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
            (Real.exp ((M_sc : ℝ) ^ σ₁) *
                Real.exp (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) +
                  (c_sched M_sc / 2) * ((M_sc : ℝ) / 10)) +
              1 * Real.exp (-(c_sched M_sc - c_sched M_sc / 2) * ((M_sc : ℝ) / 10))) ≤ 1 / 2 := by
          have h1 : c_sched M_sc / 2 ≤ c_base / 2 := by linarith only [hcM_le_cbase]
          have h2 : c_base / 4 ≤ c_sched M_sc - c_sched M_sc / 2 := by
            have := hc_sched_ge M_sc hMsc_ge1; linarith only [this]
          refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (M_sc : ℝ) / 10))))
              (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_right (neg_le_neg h2) (by positivity : 0 ≤ (M_sc : ℝ) / 10)))
              zero_le_one))
            (by positivity)) hcontr_M
        have hKG' : 2 * (Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) *
            Real.exp (η * ((N₁ : ℝ) / 10)) + 1) ≤ K_G :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hη_le_cbase (by positivity)))
            (Real.exp_pos _).le) le_rfl) zero_le_two
        have hKM' : 2 * (Real.exp ((M_sc : ℝ) ^ σ₁) *
            Real.exp ((c_sched M_sc / 2) * ((M_sc : ℝ) / 10)) + 1) ≤ K_inv_M :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hcM_le_cbase zero_le_two) (by positivity)))
            (Real.exp_pos _).le) le_rfl) zero_le_two
        have hKtot' : 2 * K_G + (1 + (2 * (M : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 *
            Real.exp (D_cart + (1 / 4 : ℝ) * (M : ℝ) ^ σ₁ + η * B_max) ≤ K_tot_max := by
          have hBmax_nn : 0 ≤ B_max := by dsimp only [B_max, B_bd_max]; positivity
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le_cbase hBmax_nn))) (by positivity))
        have hKdec' : K_tot_max * Real.exp (-(η - c_out) * ((M : ℝ) / 10)) ≤ 1 := by
          have h1 : η - c_out = (c_in - c_out) / 3 := by dsimp only [η]; ring
          have h2 : Δc_min / 3 ≤ η - c_out := by linarith only [h1, hgap_ge]
          have hKtot_nn : 0 ≤ K_tot_max := by dsimp only [K_tot_max]; positivity
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (neg_le_neg h2) (by positivity))) hKtot_nn).trans hKdec_le
        have hcube_step : ∀ k : Fin b → Fin M_grid,
            ∃ E_k ⊆ {x : Fin b → ℝ | ∀ i, x i ∈ Set.Icc (x_c k i - r / 3) (x_c k i + r / 3)},
              volume E_k ≤ ENNReal.ofReal (200 * (b : ℝ) * r ^ b *
                Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
                  (((1 / 4 : ℝ) * (M : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹))) ∧
              ∀ x : Fin b → ℝ, (∀ i, x i ∈ Set.Icc (x_c k i - r / 3) (x_c k i + r / 3)) → x ∉ E_k →
                IsStronglyGoodRegion c_out σ₁ (longRangeOp A (fun n ↦ v (f n x)))
                  (E + ε * Complex.I) M (latticeBox 1 M) := by
          intro k
          let B_bad : Finset (Fin 1 → ℤ) :=
            (latticeBox 1 M).filter fun c ↦
              UnitAddTorus.torusMk (f c (x_c k)) ∈ UnitAddTorus.torusMk '' S
          have hBbad_card : (B_bad.card : ℝ) ≤ B_bd_max :=
            hsub (x_c k) M hB1_pos hSsub hSdeg (by positivity) hSvol_lt' (by omega) hsub_cond
          have hBbad_good : ∀ c ∈ latticeBox 1 M, c ∉ B_bad →
              IsStronglyGoodRegion c_mid ((1 + σ₁) / 2)
                (longRangeOp A (fun m ↦ v (f m (f c (x_c k)))))
                (E + ε * Complex.I) N₁ (latticeBox 1 N₁) := by
            intro c hc hc_not
            have htor_not : UnitAddTorus.torusMk (f c (x_c k)) ∉ UnitAddTorus.torusMk '' S :=
              fun h ↦ hc_not (Finset.mem_filter.2 ⟨hc, h⟩)
            let y : Fin b → ℝ := fun i ↦ f c (x_c k) i - (Int.floor (f c (x_c k) i) : ℝ)
            have hy_cube : y ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) := fun i _ ↦
              ⟨sub_nonneg.2 (Int.floor_le _), (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)).le⟩
            have hy_tor : UnitAddTorus.torusMk y = UnitAddTorus.torusMk (f c (x_c k)) := by
              have hfx : f c (x_c k) = y + fun i ↦ (Int.floor (f c (x_c k) i) : ℝ) := by
                ext i; dsimp only [y]; simp only [Pi.add_apply]; ring
              rw [hfx, UnitAddTorus.torusMk_add_intCast]
            have hy_notS : y ∉ S := fun hyS ↦ htor_not ⟨y, hyS, hy_tor⟩
            have hgood_y := hSgood y ⟨hy_cube, hy_notS⟩ (latticeBox 1 N₁)
              (mem_centeredElementaryRegions_one_iff.2 rfl)
            have hpot_eq : (fun m ↦ v (f m (f c (x_c k)))) = fun m ↦ v (f m y) :=
              funext fun m ↦ hv_modZ m (f c (x_c k)) y hy_tor.symm
            rwa [hpot_eq]
          obtain ⟨x₀, hx₀_Q, hx₀_notBad⟩ := exists_good_point_in_cube hf_mp hXMsub hXMvol hr_pos
            hr_le1 (x_c k) (hx_c_cube k) hx0_bd
          have hx₀_good : ∀ c ∈ latticeBox 1 M,
              IsStronglyGoodRegion (c_sched M_sc) σ₁ (longRangeOp A (fun m ↦ v (f m (f c x₀))))
                (E + ε * Complex.I) M_sc (latticeBox 1 M_sc) := fun c hc ↦
            hXMgood (f c x₀) (hx₀_notBad c hc) (latticeBox 1 M_sc)
              (mem_centeredElementaryRegions_one_iff.2 rfl)
          exact multiscale_single_cube_step hb hA hA_tr hv hρ hLV.le hV_diff hV_bdd hV_real hV_lip
            hf_add hfC_real hfC_cont' (fun n _ r' i w _ _ _ j ↦ (hfC_diff n w j i).differentiableOn)
            hClip hfC_lip' hE hε0 hεle hN1_ge1 h2N1 hMsc_ge1 h2Msc hc_out_pos hc_out_lt_η
            hη_lt_cmid hc_mid_c1 hcM_pos hcM_c1 hσ₁0 hσ₁1 (x_c k) hr_pos h2r_le1 hr_strip
            B_bad hBbad_good x₀ hx₀_Q hx₀_good hcontr_N1' hcontr_M'
            (mul_le_mul_of_nonneg_left (add_le_add hBbad_card le_rfl) (by positivity))
            hKG' le_rfl hKM' le_rfl hKtot' hpert hKop_le hKdec'
        choose E_k hEk_sub hEk_vol hEk_good using hcube_step
        let X_M : Set (Fin b → ℝ) :=
          Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) ∩ ⋃ k : Fin b → Fin M_grid, E_k k
        refine ⟨X_M, Set.inter_subset_left, ?_, fun x hx Q hQ ↦ ?_⟩
        · refine (measure_mono Set.inter_subset_right).trans
            ((measure_iUnion_fintype_le _ _).trans ?_)
          refine (Finset.sum_le_sum fun k _ ↦ hEk_vol k).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hMpow : ((M_grid ^ b : ℕ) : ℝ) ≤ (5 / r) ^ b := by
            push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hMgrid_le b
          exact (mul_le_mul_of_nonneg_right hMpow (by positivity)).trans hvol_tot
        · rw [mem_centeredElementaryRegions_one_iff.1 hQ]
          let y : Fin b → ℝ := fun i ↦ x i - (Int.floor (x i) : ℝ)
          have hy_cube : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
            ⟨sub_nonneg.2 (Int.floor_le _), (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)).le⟩
          have hy_notXM : y ∉ X_M := hx (fun i ↦ Int.floor (x i))
          have hy_notU : y ∉ ⋃ k : Fin b → Fin M_grid, E_k k := fun hyU ↦
            hy_notXM ⟨fun i _ ↦ hy_cube i, hyU⟩
          obtain ⟨k, hk⟩ := hcover y hy_cube
          have hy_notEk : y ∉ E_k k := fun hyEk ↦ hy_notU (Set.mem_iUnion.2 ⟨k, hyEk⟩)
          have hgood_y := hEk_good k y hk hy_notEk
          have hy_tor : UnitAddTorus.torusMk x = UnitAddTorus.torusMk y := by
            have hx_eq : x = y + fun i ↦ (Int.floor (x i) : ℝ) := by
              ext i; dsimp only [y]; simp only [Pi.add_apply]; ring
            rw [hx_eq, UnitAddTorus.torusMk_add_intCast]
          have hpot_eq : (fun n ↦ v (f n x)) = fun n ↦ v (f n y) :=
            funext fun n ↦ hv_modZ n x y hy_tor
          rwa [hpot_eq]
  obtain ⟨X, hXsub, hXvol, hXgood⟩ := hind N hN_base
  refine ⟨X, hXsub, hXvol, fun x hx Q hQ ↦ ?_⟩
  exact isStronglyGoodRegion_mono_decay (hXgood x hx Q hQ)
    (hc_sched_ge N (le_trans hNthres1 (le_trans hNbase hN_base)))

/-! ### 3. Non-Vacuity Witness -/

/-- Positive `[Nontrivial]` witness for `exists_multiscale_complexLDT_of_sublinear_and_base` on
`b = 1` with Kronecker shift `f n x = x + n * √2`, constant potential `v ≡ 2`, and `A = 0`. -/
theorem exists_multiscale_complexLDT_witness :
    let f : (Fin 1 → ℤ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun n x i ↦ x i + (n 0 : ℝ) * Real.sqrt 2
    ∃ N_thres : ℕ, 1 ≤ N_thres ∧ ∀ N_base : ℕ, N_thres ≤ N_base →
      HasComplexLDT (fun _ _ : Fin 1 → ℤ ↦ (0 : ℂ)) f (fun _ ↦ (2 : ℝ))
        (1 - (1 : ℝ) / 8) ((1 : ℝ) / (8 * 1)) ((1 / 4 : ℝ) / 2) 1 1 N_base := by
  intro f
  let fC : (Fin 1 → ℤ) → (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
    fun n w i ↦ w i + (n 0 : ℂ) * (Real.sqrt 2 : ℂ)
  have hdioph : ∀ k : ℤ, k ≠ 0 → ∀ m : ℤ,
      (1 / 4 : ℝ) / |(k : ℝ)| ^ (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
    intro k hk m
    rw [Real.rpow_one]
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hk_pos : (0 : ℝ) < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one hk_abs
    by_cases hlt : |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| < 1
    · have hsq2 : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hprod : |(k : ℝ) * Real.sqrt 2| ≤ (3 / 2 : ℝ) * |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
        exact (mul_le_mul_of_nonneg_left hsq2.le (abs_nonneg _)).trans_eq (mul_comm _ _)
      have hplus_bd : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ 4 * |(k : ℝ)| := by
        have hsum_eq : (k : ℝ) * Real.sqrt 2 + (m : ℝ) =
            2 * ((k : ℝ) * Real.sqrt 2) - ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) := by ring
        rw [hsum_eq]
        have htri := abs_sub (2 * ((k : ℝ) * Real.sqrt 2)) ((k : ℝ) * Real.sqrt 2 - (m : ℝ))
        rw [abs_mul, abs_two] at htri
        linarith
      have hZ_ne : k ^ 2 * 2 - m ^ 2 ≠ 0 := by
        intro h0
        have hR : ((k : ℝ) * Real.sqrt 2) ^ 2 = (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          exact_mod_cast sub_eq_zero.1 h0
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hR.symm with h | h
        · exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), by
            push_cast; exact ((eq_div_iff hkR).2 (by linarith [h])).symm⟩
        · exact irrational_sqrt_two ⟨-(m : ℚ) / (k : ℚ), by
            push_cast; exact ((eq_div_iff hkR).2 (by linarith [h])).symm⟩
      have hZ_ge1 : (1 : ℝ) ≤ |(k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2| := by
        exact_mod_cast Int.one_le_abs hZ_ne
      have hprod_eq : |(k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2| =
          |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
        calc |(k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2|
            = |((k : ℝ) * Real.sqrt 2) ^ 2 - (m : ℝ) ^ 2| := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
          _ = |((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ))| := by
              congr 1; ring
          _ = _ := abs_mul _ _
      rw [div_le_iff₀ hk_pos]
      have hmul : (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * |(k : ℝ)|) := by
        calc (1 : ℝ) ≤ |(k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2| := hZ_ge1
          _ = |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| := hprod_eq
          _ ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * |(k : ℝ)|) :=
              mul_le_mul_of_nonneg_left hplus_bd (abs_nonneg _)
      linarith
    · have hge : 1 ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := not_lt.1 hlt
      have hdiv : (1 / 4 : ℝ) / |(k : ℝ)| ≤ 1 := by
        rw [div_le_one hk_pos]; linarith
      exact hdiv.trans hge
  obtain ⟨C_sub, C₁_cov, hCsub_pos, hC₁_cov, hsub⟩ :=
    kronecker_diophantine_sublinear_visiting (α := Real.sqrt 2) (γ := 1 / 4) (τ := 1)
      (M_sub := 1 / 3) (by norm_num) zero_lt_one hdioph (by norm_num) (by norm_num)
  obtain ⟨N_thres, hNt, hmain⟩ := exists_multiscale_complexLDT_of_sublinear_and_base (b := 1) le_rfl
    zero_lt_one zero_lt_one (isRealAnalyticPeriodic_const 1 2) (f := f) (fC := fC)
    (fun m n x ↦ congrArg UnitAddTorus.torusMk (funext fun i ↦ by
      dsimp only [f]; simp only [Pi.add_apply, Int.cast_add]; ring))
    (fun m x y hxy ↦ by
      obtain ⟨k, hk⟩ := UnitAddTorus.torusMk_eq_iff.1 hxy
      rw [UnitAddTorus.torusMk_eq_iff]
      refine ⟨k, funext fun i ↦ ?_⟩
      have hi := congrFun hk i
      simp only [Pi.add_apply] at hi ⊢; dsimp only [f]; linarith only [hi])
    (fun n x i ↦ by dsimp only [fC, f]; simp)
    (fun n w i j ↦ by
      dsimp only [fC]
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self]; exact differentiable_id.add_const _
      · simp only [Function.update_of_ne (Ne.symm hij)]; exact differentiable_const _)
    zero_lt_one
    (fun n w₁ w₂ _ _ ↦ by
      rw [pow_zero, mul_one, one_mul]
      have heq : fC n w₁ - fC n w₂ = w₁ - w₂ := by ext i; dsimp only [fC, Pi.sub_apply]; ring
      rw [heq])
    (fun n ↦ ⟨fun z ↦ z + UnitAddTorus.torusMk (fun _ ↦ (n 0 : ℝ) * Real.sqrt 2),
      measurePreserving_add_right volume _,
      fun x ↦ by dsimp only [f]; rw [← UnitAddTorus.torusMk_add]; rfl⟩)
    1 0
    (fun N B _ ↦ ⟨fun _ ↦ MvPolynomial.C 2, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by
      simp only [MvPolynomial.eval_C, sub_self, abs_zero]; positivity⟩)
    (δ_sub := 1) (C_sub := C_sub) (M_sub := 1 / 3) (C_b := C₁_cov)
    zero_lt_one le_rfl hCsub_pos (by norm_num) hC₁_cov
    (fun x N _ hB hS hdeg hη hvol hN hlog ↦ by
      simpa only [sub_self, Real.rpow_zero, mul_one] using
        hsub x N hB hS hdeg hη hvol hN hlog)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4) zero_lt_one zero_lt_one
  refine ⟨N_thres, hNt, fun N_base hNbase ↦ ?_⟩
  obtain ⟨N_step, _, hstep⟩ := hmain N_base hNbase
  have hres : HasComplexLDT (fun _ _ : Fin 1 → ℤ ↦ (0 : ℂ)) f (fun _ ↦ (2 : ℝ))
      (1 - (1 : ℝ) / 8) ((1 : ℝ) / (8 * ((1 : ℕ) : ℝ))) ((1 / 4 : ℝ) / 2) 1 1 N_base := by
    refine hstep (isLongRangeKernel_zero 1) (isTranslationInvariantKernel_iff.2 fun _ _ _ ↦ rfl)
      fun E ε hE hε0 hε1 N hN1 hN2 ↦ ?_
    refine ⟨∅, Set.empty_subset _, by simp, fun x _ Q _ ↦ ?_⟩
    rw [isStronglyGoodRegion_iff]
    have hA := isLongRangeKernel_zero 1
    have hz : (E + ε * Complex.I).im ≠ 0 := by simp [hε0.ne']
    have hV2 : BddAbove (Set.range fun _ : Fin 1 → ℤ ↦ |(2 : ℝ)|) := ⟨2, by simp⟩
    refine ⟨?_, fun a ha c hc hdist ↦ ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun w ↦ ?_
      let u := greenOp (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
        (Q : Set (Fin 1 → ℤ)) (E + ε * Complex.I) w
      have hsub := sub_apply_saResolvent
        (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA fun _ ↦ (2 : ℝ)) (Q : Set _)) hz w
      rw [← greenOp_def] at hsub
      have hu_eq : ((2 : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)) • u = w := by
        ext q
        have hq := congrArg (fun g : lp (fun _ : (Q : Set (Fin 1 → ℤ)) ↦ ℂ) 2 ↦ g q) hsub
        rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, restrictedOp_apply, latticeRestriction_apply,
          longRangeOp_apply hA hV2, latticeSubspaceIncl_apply_of_mem _ q.2] at hq
        simp only [zero_mul, tsum_zero, zero_add] at hq
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        calc ((2 : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)) * u q
            = ((2 : ℝ) : ℂ) * u q - (E + ε * Complex.I) * u q := by simp; ring
          _ = w q := hq
      have hnorm_ge : 1 ≤ ‖(2 : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)‖ := by
        have hre : 1 ≤ |((2 : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)).re| := by
          simp only [Complex.sub_re, Complex.re_ofNat, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero]
          rw [abs_of_nonneg (by linarith [abs_le.1 hE])]; linarith [abs_le.1 hE]
        exact hre.trans (Complex.abs_re_le_norm _)
      have hnorm_u : ‖u‖ ≤ ‖w‖ := by
        have h1 : ‖(2 : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)‖ * ‖u‖ = ‖w‖ := by
          rw [← norm_smul, hu_eq]
        nlinarith [norm_nonneg u]
      exact hnorm_u.trans (le_mul_of_one_le_left (norm_nonneg w)
        (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    · have ha' : a ∈ (Q : Set (Fin 1 → ℤ)) := ha
      have hc' : c ∈ (Q : Set (Fin 1 → ℤ)) := hc
      have hmat := greenEntry_apply_of_mem (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
        (E + ε * Complex.I) ha' hc'
      have hsub := sub_apply_saResolvent
        (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA fun _ ↦ (2 : ℝ)) (Q : Set _)) hz
        (lp.single (E := fun _ : (Q : Set (Fin 1 → ℤ)) ↦ ℂ) 2 ⟨c, hc'⟩ 1)
      have hres := congrArg (fun g : lp (fun _ : (Q : Set (Fin 1 → ℤ)) ↦ ℂ) 2 ↦ g ⟨a, ha'⟩) hsub
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, restrictedOp_apply, latticeRestriction_apply,
        longRangeOp_apply hA hV2, latticeSubspaceIncl_apply_of_mem _ ha', ← greenOp_def,
        ← hmat] at hres
      simp only [zero_mul, tsum_zero, zero_add] at hres
      have hne : a ≠ c := by
        intro heq; rw [heq, sub_self, norm_zero] at hdist
        have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_trans hNt hNbase) hN1
        linarith
      have hsing : lp.single (E := fun _ : (Q : Set (Fin 1 → ℤ)) ↦ ℂ) 2 ⟨c, hc'⟩ (1 : ℂ) ⟨a, ha'⟩ =
          0 := lp.single_apply_ne _ _ _ (fun h ↦ hne (Subtype.mk.inj h))
      rw [hsing] at hres
      have hz0 : (2 : ℂ) - (E + ε * Complex.I) ≠ 0 := by
        intro h; have hi := congrArg Complex.im h; simp [hε0.ne'] at hi
      have hge0 : greenEntry (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
          (Q : Set (Fin 1 → ℤ)) (E + ε * Complex.I) a c = 0 := by
        have hmul : ((2 : ℂ) - (E + ε * Complex.I)) *
            greenEntry (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
              (Q : Set (Fin 1 → ℤ)) (E + ε * Complex.I) a c = 0 := by
          calc ((2 : ℂ) - (E + ε * Complex.I)) *
                greenEntry (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
                  (Q : Set (Fin 1 → ℤ)) (E + ε * Complex.I) a c
              = ((2 : ℝ) : ℂ) * greenEntry _ _ _ a c -
                  (E + ε * Complex.I) * greenEntry _ _ _ a c := by simp; ring
            _ = 0 := by simpa using hres
        exact (mul_eq_zero.1 hmul).resolve_left hz0
      rw [hge0]; simp only [norm_zero]; positivity
  rw [Nat.cast_one] at hres; exact hres

end Dynamics
