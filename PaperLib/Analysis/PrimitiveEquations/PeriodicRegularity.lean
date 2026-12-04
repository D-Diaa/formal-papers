module

public import PaperLib.Analysis.PrimitiveEquations.LaplacianBound

/-!
# Cao–Titi Stage 5: Global `H³` Regularity and Master A Priori Bundle

This module proves:

1. Sharp zero-frequency-free `H²` bounds `baroclinic_h2_le_deriv` and
   `convect3DCoeff_h2_bound_deriv`.
2. **Cao–Titi Stage 5 (`peLocalSol_h3_bound`)**: uniform-in-`T` bounds on `sup ‖∇ Δ v(t)‖₂²` and
   `∫₀ᵀ ‖Δ² v‖₂²`.
3. **Master global a priori bundle (`peLocalSol_global_aPriori`)**: uniform-in-`T` constants `M₃`
   and `C_glob` bounding `sup ‖a t‖_{H³}²`, `∫₀ᵀ ‖∇ a‖_{H³}²`, and the zero-mean `∫₀ᵀ ‖∂_t a‖_{H²}²`
   forcing needed for global PE chaining and the Li–Titi hydrostatic velocity limit.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

section Stage5H3

/-- Sharp zero-frequency-free `H²` bound on `baroclinicCoeff`: no zero-mode `L²` term appears. -/
theorem baroclinic_h2_le_deriv {L₁ L₂ h : ℝ} (hh : 0 < h) {a : Fin 2 → Mode3 → ℂ}
    (ha3 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2) ≤
      h ^ 2 * (∑ j : Fin 2, ∑' k : Mode3,
        modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) := by
  have hd : ∀ j : Fin 2,
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
    fun j ↦ Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k)) (sq_nonneg _))
      (fun k ↦ by
        have hmw : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
          have heq : modeWeight L₁ L₂ h 3 k =
              modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
            rw [modeWeight_def, modeWeight_def, pow_succ]
          nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]
        exact mul_le_mul_of_nonneg_right hmw (sq_nonneg _)) (ha3 j)
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 ≤
      h ^ 2 * (modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) := fun k ↦ by
    have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh a k
    have hmw := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    have h1 := mul_le_mul_of_nonneg_left hb hmw
    linarith
  have hdom := ((hd 0).add (hd 1)).mul_left (h ^ 2)
  have hws : Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hws, ?_⟩
  calc ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2
      ≤ ∑' k : Mode3, h ^ 2 * (modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) :=
        hws.tsum_le_tsum hpt hdom
    _ = h ^ 2 * (∑ j : Fin 2, ∑' k : Mode3,
          modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) := by
        rw [tsum_mul_left, (hd 0).tsum_add (hd 1), Fin.sum_univ_two]

/-- Sharp zero-frequency-free `H²` bound on `convect3DCoeff`: the derivative factor carries
`modeWeight 2 k * modeFreqSq k` instead of `modeWeight 3 k`. -/
theorem convect3DCoeff_h2_bound_deriv {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (hg : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      192 * sobolevConst L₁ L₂ h *
        ((∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2) := by
  have hg_d : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k)) (sq_nonneg _))
      (fun k ↦ by
        have hmw : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
          have heq : modeWeight L₁ L₂ h 3 k =
              modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
            rw [modeWeight_def, modeWeight_def, pow_succ]
          nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]
        exact mul_le_mul_of_nonneg_right hmw (sq_nonneg _)) hg
  have hd : ∀ j : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ∧
      (∑' k, modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2 := fun j ↦ by
    have hs := summable_modeWeight_fourierDerivCoeff (L₁ := L₁) (L₂ := L₂) (h := h) (s := 2) j hg
    refine ⟨hs, hs.tsum_le_tsum (fun k ↦ ?_) hg_d⟩
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hmf : modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def]
      exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ j)
    have h1 := mul_le_mul_of_nonneg_left hmf (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g k‖)
    linarith
  obtain ⟨hs0, hb0⟩ := summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (huh 0) (hd 0).1
  obtain ⟨hs1, hb1⟩ := summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (huh 1) (hd 1).1
  obtain ⟨hs2, hb2⟩ := summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh hu3 (hd 2).1
  have hpt : ∀ k, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k *
          ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := fun k ↦ by
    have hsq : ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
        3 * (‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
          ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
          ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := by
      rw [convect3DCoeff_def]
      set x := fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k
      set y := fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k
      set z := fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k
      have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
        (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]
    have hmw := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    nlinarith [mul_le_mul_of_nonneg_left hsq hmw]
  have hdom := ((hs0.add hs1).add hs2).mul_left 3
  have hs := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hs, ?_⟩
  have hsc := sobolevConst_nonneg L₁ L₂ h
  have hu0_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hu1_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hu3_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have h0' := hb0.trans (mul_le_mul_of_nonneg_left (hd 0).2 (by positivity))
  have h1' := hb1.trans (mul_le_mul_of_nonneg_left (hd 1).2 (by positivity))
  have h2' := hb2.trans (mul_le_mul_of_nonneg_left (hd 2).2 (by positivity))
  have hsum_le : (∑' k, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * ((∑' k, modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k *
          ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2)) := by
    calc _ ≤ ∑' k, 3 * (modeWeight L₁ L₂ h 2 k *
            ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k *
            ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k *
            ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := hs.tsum_le_tsum hpt hdom
      _ = _ := by rw [tsum_mul_left, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
  linarith

/-- **Cao–Titi Stage 5**: uniform-in-`T` a priori bound on `sup_{t ∈ [0, T]} ‖∇ Δ v(t)‖₂²` and
`∫₀ᵀ ‖Δ² v‖₂²` for every spectral local strong solution with initial datum `a₀`. -/
theorem peLocalSol_h3_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ} :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ (a : ℝ → Fin 2 → Mode3 → ℂ),
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a →
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a t i k‖ ^ 2) ≤ C₃) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) ≤ C₃ := by
  obtain ⟨C₁, hC₁_nn, h1⟩ :=
    peLocalSol_h1_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  obtain ⟨C₂, hC₂_nn, h2⟩ :=
    peLocalSol_h2_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hsc_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  let E0_zm : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
  let M0_mean : ℝ := ∑ i : Fin 2, ‖a₀ i 0‖ ^ 2
  let M0 : ℝ := M0_mean + E0_zm
  have hE0_nn : 0 ≤ E0_zm := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by
    split_ifs <;> positivity
  have hM0_nn : 0 ≤ M0 := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE0_nn
  let Y3_0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a₀ i k‖ ^ 2
  have hY3_0_nn : 0 ≤ Y3_0 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
  let B₂ : ℝ := M0 + 2 * C₁ + C₂
  let K_c : ℝ := 192 * sobolevConst L₁ L₂ h / νmin
  let C_b : ℝ := K_c * (B₂ + h ^ 2 * (C₁ + 2 * C₂))
  let C_a : ℝ := K_c * h ^ 2
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hKc_nn : 0 ≤ K_c := by dsimp only [K_c]; positivity
  have hCb_nn : 0 ≤ C_b := by dsimp only [C_b]; positivity
  have hCa_nn : 0 ≤ C_a := by dsimp only [C_a]; positivity
  let I_tot : ℝ := E0_zm / (2 * νmin) + 2 * C₁ + C₂
  have hI_nn : 0 ≤ I_tot := by dsimp only [I_tot]; positivity
  let M₃ : ℝ := (Y3_0 + C_b * I_tot) * Real.exp (C_a * I_tot)
  have hM₃_nn : 0 ≤ M₃ := by dsimp only [M₃]; positivity
  refine ⟨max M₃ (M₃ / νmin), le_trans hM₃_nn (le_max_left _ _), fun T hT a hsol ↦ ?_⟩
  obtain ⟨hG1_bdd, hY2_int, hY2_int_le⟩ := h1 T hT a hsol
  obtain ⟨hY2_bdd, hY3_int, hY3_int_le⟩ := h2 T hT a hsol
  have hmean := peLocalSol_mean_energy_eq hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  obtain ⟨hzm_bdd, hG1_int, hG1_int_le, _⟩ :=
    peLocalSol_zeroMean_l2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  let G1 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  let Y2 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2
  let Y3 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2
  let D4 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2
  have hD4_int : IntegrableOn D4 (Icc 0 T) volume :=
    integrableOn_weighted_sum_of_le_h4 (C_W := 1) hsol
      (fun k ↦ pow_nonneg (modeFreqSq_nonneg k) 4)
      (fun k ↦ by rw [one_mul]; exact modeFreqSq_pow_le_modeWeight L₁ L₂ h 4 k)
  obtain ⟨_, hE, hvisc_int, hconv_int⟩ := peLocalSol_weighted_energy hν₁ hν₂ hν₃ hL₁ hL₂ hh
    hT zero_le_one hsol (W := fun k ↦ modeFreqSq L₁ L₂ h k ^ 3)
    (fun k ↦ pow_nonneg (modeFreqSq_nonneg k) 3)
    (fun k ↦ by rw [one_mul]; exact modeFreqSq_pow_le_modeWeight L₁ L₂ h 3 k)
  have hH2_t : ∀ s ∈ Icc 0 T,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s 1 k‖ ^ 2) ≤ B₂ := fun s hs ↦ by
    have hsplit : ∀ i : Fin 2, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2) =
        ‖a s i 0‖ ^ 2 +
        (∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a s i k‖ ^ 2) +
        2 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) +
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) := fun i ↦ by
      have hs0 : Summable fun k : Mode3 ↦ ‖a s i k‖ ^ 2 := by
        simpa only [modeWeight_def, pow_zero, one_mul] using
          summable_modeWeight_mono (by decide : 0 ≤ 3) (hsol.h3 s hs i)
      have hs0a : Summable fun k : Mode3 ↦ (if k = 0 then (1 : ℝ) else 0) * ‖a s i k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [hk]
      have hs0b : Summable fun k : Mode3 ↦ (if k = 0 then (0 : ℝ) else 1) * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> linarith [sq_nonneg ‖a s i k‖]) hs0
      have hs1 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            have h1 := modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 1 ≤ 3) k
            rwa [pow_one] at h1) (sq_nonneg _)) (hsol.h3 s hs i)
      have hs2 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 2 ≤ 3) k) (sq_nonneg _))
          (hsol.h3 s hs i)
      have h0eq : (∑' k : Mode3, (if k = 0 then (1 : ℝ) else 0) * ‖a s i k‖ ^ 2) =
          ‖a s i 0‖ ^ 2 := by
        rw [tsum_eq_single (0 : Mode3)]
        · simp
        · intro k hk; simp [hk]
      rw [← h0eq, ← tsum_mul_left, ← hs0a.tsum_add hs0b,
        ← (hs0a.add hs0b).tsum_add (hs1.mul_left 2),
        ← ((hs0a.add hs0b).add (hs1.mul_left 2)).tsum_add hs2]
      refine tsum_congr fun k ↦ ?_
      rw [modeWeight_def]; by_cases hk : k = 0 <;> simp [hk] <;> ring
    have hsum_eq : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s 1 k‖ ^ 2) =
        (∑ i : Fin 2, ‖a s i 0‖ ^ 2) +
        (∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a s i k‖ ^ 2) +
        2 * G1 s + Y2 s := by
      dsimp only [G1, Y2]
      simp_rw [Fin.sum_univ_two, hsplit 0, hsplit 1]; ring
    rw [hsum_eq]
    have h0 := hmean s hs
    have hzm := hzm_bdd s hs
    have hg1 := hG1_bdd s hs
    have hy2 := hY2_bdd s hs
    dsimp only [B₂, M0, M0_mean, E0_zm, G1, Y2] at h0 hzm hg1 hy2 ⊢
    linarith
  let Q : ℝ → ℝ := fun s ↦ G1 s + 2 * Y2 s + Y3 s
  let bFun : ℝ → ℝ := fun s ↦ C_b * Q s
  let aFun : ℝ → ℝ := fun s ↦ C_a * Q s
  have hQ_int : IntegrableOn Q (Icc 0 T) volume :=
    (hG1_int.add (hY2_int.const_mul 2)).add hY3_int
  have hb_int : IntegrableOn bFun (Icc 0 T) volume := hQ_int.const_mul C_b
  have ha_int : IntegrableOn aFun (Icc 0 T) volume := hQ_int.const_mul C_a
  have hY3_bdd_s : ∃ MY : ℝ, ∀ s ∈ Icc 0 T, Y3 s ≤ MY := by
    obtain ⟨B, hB⟩ := hsol.h3_bdd
    refine ⟨B, fun s hs ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans (hB s hs)⟩
    have hs3 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (modeFreqSq_pow_le_modeWeight L₁ L₂ h 3 k) (sq_nonneg _))
        (hsol.h3 s hs i)
    exact hs3.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (modeFreqSq_pow_le_modeWeight L₁ L₂ h 3 k) (sq_nonneg _)) (hsol.h3 s hs i)
  obtain ⟨MY, hMY⟩ := hY3_bdd_s
  have haY3_int : IntegrableOn (fun s ↦ aFun s * Y3 s) (Icc 0 T) volume := by
    refine Integrable.mono' (ha_int.const_mul (max MY 0))
      (ha_int.aestronglyMeasurable.mul hY3_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hQ_nn : 0 ≤ Q s := by
      have hg : 0 ≤ G1 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
      have hy2 : 0 ≤ Y2 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hy3 : 0 ≤ Y3 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
      dsimp only [Q]; linarith
    have ha_nn : 0 ≤ aFun s := mul_nonneg hCa_nn hQ_nn
    have hY_nn : 0 ≤ Y3 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg ha_nn hY_nn)]
    have h1 := mul_le_mul_of_nonneg_left ((hMY s hs).trans (le_max_left MY 0)) ha_nn
    linarith
  have hstep_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      2 * (-(∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 *
          (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re)) ≤
        νmin * D4 s + (bFun s + aFun s * Y3 s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs hs4
    have ha3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a s j k‖ ^ 2 :=
      fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hs4 j)
    have ha2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2 :=
      fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
    obtain ⟨hw2, hw2_le⟩ := baroclinic_h2_le_deriv (L₁ := L₁) (L₂ := L₂) hh ha3
    have hderiv_eq : (∑ j : Fin 2, ∑' k : Mode3,
        modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a s j k‖ ^ 2) = Q s := by
      have hi_eq : ∀ j : Fin 2, (∑' k : Mode3,
          modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a s j k‖ ^ 2) =
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s j k‖ ^ 2) +
          2 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s j k‖ ^ 2) +
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a s j k‖ ^ 2) := fun j ↦ by
        have hs1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a s j k‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right (by
              have h1 := modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 1 ≤ 3) k
              rwa [pow_one] at h1) (sq_nonneg _)) (ha3 j)
        have hs2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k ^ 2 * ‖a s j k‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right
              (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 2 ≤ 3) k) (sq_nonneg _))
            (ha3 j)
        have hs3 : Summable fun k ↦ modeFreqSq L₁ L₂ h k ^ 3 * ‖a s j k‖ ^ 2 :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) 3) (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_pow_le_modeWeight L₁ L₂ h 3 k)
              (sq_nonneg _)) (ha3 j)
        rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left 2),
          ← (hs1.add (hs2.mul_left 2)).tsum_add hs3]
        refine tsum_congr fun k ↦ ?_
        rw [modeWeight_def]; ring
      dsimp only [Q, G1, Y2, Y3]
      simp_rw [Fin.sum_univ_two, hi_eq 0, hi_eq 1]; ring
    have hw2_le_Q : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (a s) k‖ ^ 2) ≤
        h ^ 2 * (C₁ + 2 * C₂ + Y3 s) := by
      rw [hderiv_eq] at hw2_le
      have hg1 := hG1_bdd s hs
      have hy2 := hY2_bdd s hs
      have hQ_le : Q s ≤ C₁ + 2 * C₂ + Y3 s := by dsimp only [Q, G1, Y2] at hg1 hy2 ⊢; linarith
      exact hw2_le.trans (mul_le_mul_of_nonneg_left hQ_le (sq_nonneg h))
    have hvel_le : (∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 1 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (a s) k‖ ^ 2) ≤
        B₂ + h ^ 2 * (C₁ + 2 * C₂) + h ^ 2 * Y3 s := by
      have h1 := hH2_t s hs
      linarith
    have hconv_i : ∀ i : Fin 2,
        2 * (-(∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 *
            (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re)) ≤
          νmin * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) +
          (1 / νmin) * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ ^ 2) :=
      fun i ↦ by
        have hcs := (convect3DCoeff_h2_bound_deriv hL₁ hL₂ hh ha2 hw2 (ha3 i)).1
        have hD4_s : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2 :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) 4) (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_pow_le_modeWeight L₁ L₂ h 4 k)
              (sq_nonneg _)) (hs4 i)
        have hpt_abs : ∀ k : Mode3,
            2 * (modeFreqSq L₁ L₂ h k ^ 3 *
              |(convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
                starRingEnd ℂ (a s i k)).re|) ≤
              νmin * (modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) +
              (1 / νmin) * (modeWeight L₁ L₂ h 2 k *
                ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ ^ 2) :=
          fun k ↦ by
            set x : ℝ := modeFreqSq L₁ L₂ h k
            set u : ℝ := ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖
            set v : ℝ := ‖a s i k‖
            have hx : 0 ≤ x := modeFreqSq_nonneg k
            have hre : |(convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
                starRingEnd ℂ (a s i k)).re| ≤ u * v := by
              calc _ ≤ ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
                    starRingEnd ℂ (a s i k)‖ := Complex.abs_re_le_norm _
                _ = u * v := by rw [norm_mul, Complex.norm_conj]
            have hsq := sq_nonneg (νmin * (x ^ 2 * v) - x * u)
            have h1 : 2 * x ^ 3 * (u * v) ≤
                νmin * (x ^ 4 * v ^ 2) + (1 / νmin) * (x ^ 2 * u ^ 2) := by
              have hmul : νmin * (2 * x ^ 3 * (u * v)) ≤
                  νmin * (νmin * (x ^ 4 * v ^ 2) + (1 / νmin) * (x ^ 2 * u ^ 2)) := by
                have hc : νmin * ((1 / νmin) * (x ^ 2 * u ^ 2)) = x ^ 2 * u ^ 2 := by
                  field_simp [hνmin.ne']
                have hexp : νmin * (νmin * (x ^ 4 * v ^ 2) + (1 / νmin) * (x ^ 2 * u ^ 2)) -
                    νmin * (2 * x ^ 3 * (u * v)) =
                    (νmin * (x ^ 2 * v) - x * u) ^ 2 +
                      (νmin * ((1 / νmin) * (x ^ 2 * u ^ 2)) - x ^ 2 * u ^ 2) := by ring
                linarith only [hsq, hc, hexp]
              exact le_of_mul_le_mul_left hmul hνmin
            have hmw2 : x ^ 2 ≤ modeWeight L₁ L₂ h 2 k := modeFreqSq_pow_le_modeWeight L₁ L₂ h 2 k
            have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmw2 (sq_nonneg u))
              (show 0 ≤ 1 / νmin by positivity)
            have h3 := mul_le_mul_of_nonneg_left hre (show 0 ≤ 2 * x ^ 3 by positivity)
            linarith only [h1, h2, h3]
        have hdom := (hD4_s.mul_left νmin).add (hcs.mul_left (1 / νmin))
        have habs_s : Summable fun k : Mode3 ↦ 2 * (modeFreqSq L₁ L₂ h k ^ 3 *
            |(convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re|) :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (by norm_num)
              (mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) 3) (abs_nonneg _))) hpt_abs hdom
        have hpt : ∀ k : Mode3,
            2 * -(modeFreqSq L₁ L₂ h k ^ 3 *
              (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
                starRingEnd ℂ (a s i k)).re) ≤
              νmin * (modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) +
              (1 / νmin) * (modeWeight L₁ L₂ h 2 k *
                ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ ^ 2) :=
          fun k ↦ by
            have hneg : 2 * -(modeFreqSq L₁ L₂ h k ^ 3 *
                (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
                  starRingEnd ℂ (a s i k)).re) ≤
                2 * (modeFreqSq L₁ L₂ h k ^ 3 *
                  |(convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
                    starRingEnd ℂ (a s i k)).re|) := by
              have h1 := mul_le_mul_of_nonneg_left
                (neg_le_abs (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s))
                  (a s i) k * starRingEnd ℂ (a s i k)).re)
                (show 0 ≤ 2 * modeFreqSq L₁ L₂ h k ^ 3 from
                  mul_nonneg (by norm_num) (pow_nonneg (modeFreqSq_nonneg k) 3))
              linarith only [h1]
            exact hneg.trans (hpt_abs k)
        have hneg_s : Summable fun k : Mode3 ↦ 2 * -(modeFreqSq L₁ L₂ h k ^ 3 *
            (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re) :=
          Summable.of_norm_bounded habs_s fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num),
              abs_of_nonneg (pow_nonneg (modeFreqSq_nonneg k) 3)]
        rw [← tsum_neg, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
          ← (hD4_s.mul_left νmin).tsum_add (hcs.mul_left (1 / νmin))]
        exact hneg_s.tsum_le_tsum hpt hdom
    have hsum_conv : (1 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ ^ 2) ≤
        bFun s + aFun s * Y3 s := by
      have hb0 := (convect3DCoeff_h2_bound_deriv hL₁ hL₂ hh ha2 hw2 (ha3 0)).2
      have hb1 := (convect3DCoeff_h2_bound_deriv hL₁ hL₂ hh ha2 hw2 (ha3 1)).2
      have htot : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ ^ 2) ≤
          192 * sobolevConst L₁ L₂ h *
            ((∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 0 k‖ ^ 2) +
              (∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 1 k‖ ^ 2) +
              (∑' k, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (a s) k‖ ^ 2)) * Q s := by
        rw [Fin.sum_univ_two, ← hderiv_eq, Fin.sum_univ_two]
        linarith
      have hQ_nn : 0 ≤ Q s := by
        rw [← hderiv_eq]
        exact Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (modeWeight_pos 2 _).le (modeFreqSq_nonneg _)) (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / νmin by positivity)
      have h2 : (1 / νmin) * (192 * sobolevConst L₁ L₂ h *
          ((∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 0 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 1 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (a s) k‖ ^ 2)) * Q s) ≤
          (1 / νmin) * (192 * sobolevConst L₁ L₂ h *
            (B₂ + h ^ 2 * (C₁ + 2 * C₂) + h ^ 2 * Y3 s) * Q s) := by
        have hcoeff : 0 ≤ (1 / νmin) * (192 * sobolevConst L₁ L₂ h) := by positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvel_le hcoeff) hQ_nn
        linarith
      have hrhs : (1 / νmin) * (192 * sobolevConst L₁ L₂ h *
          (B₂ + h ^ 2 * (C₁ + 2 * C₂) + h ^ 2 * Y3 s) * Q s) = bFun s + aFun s * Y3 s := by
        dsimp only [bFun, aFun, C_b, C_a, K_c]; ring
      linarith
    have hD4_eq : D4 s = (∑' k, modeFreqSq L₁ L₂ h k ^ 4 * ‖a s 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k ^ 4 * ‖a s 1 k‖ ^ 2) := by
      dsimp only [D4]; rw [Fin.sum_univ_two]
    rw [Fin.sum_univ_two] at hsum_conv ⊢
    rw [hD4_eq]
    linarith [hconv_i 0, hconv_i 1]
  have hvisc_ge : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      νmin * D4 s ≤ ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k ^ 3 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
    filter_upwards [hsol.h4_ae] with s hs4
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hD4_s : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) 4) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_pow_le_modeWeight L₁ L₂ h 4 k)
          (sq_nonneg _)) (hs4 i)
    have hvisc_s : Summable fun k : Mode3 ↦
        modeFreqSq L₁ L₂ h k ^ 3 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
        (mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) 3)
          (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)) (sq_nonneg _)) (fun k ↦ ?_)
        (hD4_s.mul_left (max ν₁ (max ν₂ ν₃)))
      have hhi := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
      have hm := mul_le_mul_of_nonneg_left hhi
        (pow_nonneg (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k) 3)
      have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖a s i k‖)
      have h4 : modeFreqSq L₁ L₂ h k ^ 4 = modeFreqSq L₁ L₂ h k ^ 3 * modeFreqSq L₁ L₂ h k := by
        ring
      rw [h4]; linarith only [hm2]
    rw [← tsum_mul_left]
    refine (hD4_s.mul_left νmin).tsum_le_tsum (fun k ↦ ?_) hvisc_s
    have hlo := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
    have hm := mul_le_mul_of_nonneg_left hlo
      (pow_nonneg (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k) 3)
    have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖a s i k‖)
    have h4 : modeFreqSq L₁ L₂ h k ^ 4 = modeFreqSq L₁ L₂ h k ^ 3 * modeFreqSq L₁ L₂ h k := by ring
    rw [h4]; linarith only [hm2]
  have hineq : ∀ t ∈ Icc 0 T,
      Y3 t + ∫ s in Ioo 0 t, (νmin * D4 s) ≤
        Y3 0 + (∫ s in Ioo 0 t, bFun s) + ∫ s in Ioo 0 t, aFun s * Y3 s := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hEt := hE t ht
    have hD4_sub : IntegrableOn (fun s ↦ νmin * D4 s) (Ioo 0 t) volume :=
      (hD4_int.mono_set hsub).const_mul νmin
    have hb_sub : IntegrableOn bFun (Ioo 0 t) volume := hb_int.mono_set hsub
    have haY3_sub : IntegrableOn (fun s ↦ aFun s * Y3 s) (Ioo 0 t) volume := haY3_int.mono_set hsub
    have hba_sub : IntegrableOn (fun s ↦ bFun s + aFun s * Y3 s) (Ioo 0 t) volume :=
      hb_sub.add haY3_sub
    have hI_visc : ∫ s in Ioo 0 t, (νmin * D4 s) ≤
        ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 3 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      integral_mono_ae hD4_sub (hvisc_int.mono_set hsub)
        (ae_restrict_of_ae_restrict_of_subset hsub hvisc_ge)
    have hI_conv : 2 * -(∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 *
          (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (νmin * D4 s + (bFun s + aFun s * Y3 s)) := by
      rw [← integral_neg, ← integral_const_mul]
      exact integral_mono_ae ((hconv_int.mono_set hsub).neg.const_mul 2)
        (hD4_sub.add hba_sub)
        (ae_restrict_of_ae_restrict_of_subset hsub hstep_ae)
    rw [integral_add hD4_sub hba_sub, integral_add hb_sub haY3_sub] at hI_conv
    dsimp only [Y3] at hEt ⊢
    linarith only [hEt, hI_visc, hI_conv]
  have hQ_nn_all : ∀ s, 0 ≤ Q s := fun s ↦ by
    have hg : 0 ≤ G1 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
    have hy2 : 0 ≤ Y2 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hy3 : 0 ≤ Y3 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
    dsimp only [Q]; linarith only [hg, hy2, hy3]
  have hgron := gronwall_integral_with_dissipation hMY
    (fun s _ ↦ mul_nonneg hνmin.le (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 4) (sq_nonneg _)))
    (fun s _ ↦ mul_nonneg hCa_nn (hQ_nn_all s))
    (fun s _ ↦ mul_nonneg hCb_nn (hQ_nn_all s))
    ha_int hb_int haY3_int hineq
  have hint_Q : ∫ s in Icc 0 T, Q s ≤ I_tot := by
    have hY2_2 : IntegrableOn (fun s ↦ 2 * Y2 s) (Icc 0 T) volume := hY2_int.const_mul 2
    have hG1Y2 : IntegrableOn (fun s ↦ G1 s + 2 * Y2 s) (Icc 0 T) volume := hG1_int.add hY2_2
    dsimp only [Q]
    rw [integral_add hG1Y2 hY3_int, integral_add hG1_int hY2_2, integral_const_mul]
    dsimp only [I_tot]; linarith only [hG1_int_le, hY2_int_le, hY3_int_le]
  have hint_b : ∫ s in Icc 0 T, bFun s ≤ C_b * I_tot := by
    dsimp only [bFun]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint_Q hCb_nn
  have hint_a : ∫ s in Icc 0 T, aFun s ≤ C_a * I_tot := by
    dsimp only [aFun]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint_Q hCa_nn
  have hbound : ∀ t ∈ Icc 0 T,
      (Y3 0 + ∫ s in Ioo 0 t, bFun s) * Real.exp (∫ s in Ioo 0 t, aFun s) ≤ M₃ := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hb_t : ∫ s in Ioo 0 t, bFun s ≤ C_b * I_tot :=
      (setIntegral_mono_set hb_int (ae_of_all _ fun s ↦ mul_nonneg hCb_nn (hQ_nn_all s))
        hsub.eventuallySubset).trans hint_b
    have ha_t : ∫ s in Ioo 0 t, aFun s ≤ C_a * I_tot :=
      (setIntegral_mono_set ha_int (ae_of_all _ fun s ↦ mul_nonneg hCa_nn (hQ_nn_all s))
        hsub.eventuallySubset).trans hint_a
    have hY0_eq : Y3 0 = Y3_0 := by dsimp only [Y3, Y3_0]; rw [hsol.init]
    rw [hY0_eq]
    dsimp only [M₃]
    refine mul_le_mul (add_le_add le_rfl hb_t) (Real.exp_le_exp.mpr ha_t)
      (Real.exp_pos _).le (add_nonneg hY3_0_nn (mul_nonneg hCb_nn hI_nn))
  refine ⟨fun t ht ↦ ?_, hD4_int, ?_⟩
  · have h1 := (hgron t ht).trans (hbound t ht)
    have hD_nn : 0 ≤ ∫ s in Ioo 0 t, (νmin * D4 s) :=
      integral_nonneg fun _ ↦ mul_nonneg hνmin.le (Finset.sum_nonneg fun _ _ ↦
        tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 4) (sq_nonneg _))
    exact (by linarith only [h1, hD_nn] : Y3 t ≤ M₃).trans (le_max_left _ _)
  · have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := (hgron T hT_mem).trans (hbound T hT_mem)
    have hY_nn : 0 ≤ Y3 T := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
    have hI_eq : ∫ s in Ioo 0 T, (νmin * D4 s) = νmin * ∫ s in Icc 0 T, D4 s := by
      rw [← integral_Icc_eq_integral_Ioo, integral_const_mul]
    rw [hI_eq] at h1
    have hdiv : ∫ s in Icc 0 T, D4 s ≤ M₃ / νmin :=
      (le_div_iff₀' hνmin).mpr (by linarith only [h1, hY_nn])
    exact hdiv.trans (le_max_right _ _)

private lemma peModalRHS_h2_sq_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h M₃ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM₃ : 0 ≤ M₃)
    {a : Fin 2 → Mode3 → ℂ}
    (ha4 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a i k‖ ^ 2)
    (hM3 : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2) ≤ M₃) :
    let νmax := max ν₁ (max ν₂ ν₃)
    let C_fac := 6 * νmax ^ 2 + 6 * γ ^ 2 / poincareFreqSq L₁ L₂ h +
      1152 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃
    (∀ i : Fin 2, Summable fun k : Mode3 ↦
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2) ∧
    (∑ i : Fin 2, ∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2) ≤
      C_fac * (∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2) := by
  intro νmax C_fac
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hsc_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  have ha3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  obtain ⟨hw2, hw2_le⟩ := baroclinic_h2_le_h3 (L₁ := L₁) (L₂ := L₂) hh ha3 hM3
  have hdiss_s : ∀ j, Summable fun k : Mode3 ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 := fun j ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le)
        (sq_nonneg _))
      (fun k ↦ by
        have h4 : modeWeight L₁ L₂ h 4 k =
            (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h 3 k := by
          rw [modeWeight_def, modeWeight_def, pow_succ']
        have hm : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k ≤ modeWeight L₁ L₂ h 4 k := by
          nlinarith only [h4, modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k]
        exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (ha4 j)
  have hconv_s : ∀ j : Fin 2,
      Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) ≤
        192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) :=
    fun j ↦ by
      obtain ⟨hsc_j, hbc_j⟩ := convect3DCoeff_h2_bound_deriv hL₁ hL₂ hh ha2 hw2 (ha3 j)
      have hdj_pt : ∀ k : Mode3,
          modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 ≤
            modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 := fun k ↦ by
        have h23 := modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (by decide : 2 ≤ 3) k
        have h1 := mul_le_mul_of_nonneg_right h23
          (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a j k‖)
        have heq : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 =
            modeWeight L₁ L₂ h 3 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 := by ring
        linarith only [h2, heq]
      have hdj_le : (∑' k : Mode3,
          modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤
          ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 := by
        have hs_lhs : Summable fun k ↦
            modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k))
              (sq_nonneg _)) hdj_pt (hdiss_s j)
        exact hs_lhs.tsum_le_tsum hdj_pt (hdiss_s j)
      refine ⟨hsc_j, hbc_j.trans ?_⟩
      have hnn1 : 0 ≤ ∑' k : Mode3,
          modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 _).le (modeFreqSq_nonneg _))
          (sq_nonneg _)
      have hmul1 : ((∑' k, modeWeight L₁ L₂ h 2 k * ‖a 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2)) *
          (∑' k, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤
          ((1 + h ^ 2) * M₃) *
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) :=
        mul_le_mul hw2_le hdj_le hnn1 (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (show 0 ≤ 192 * sobolevConst L₁ L₂ h by
        positivity)
      have heq : 192 * sobolevConst L₁ L₂ h *
          ((1 + h ^ 2) * M₃ *
            ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) =
          192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ *
            ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 := by ring
      linarith only [hmul2, heq]
  have hpt_i : ∀ (i : Fin 2) (k : Mode3),
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 ≤
      (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h) *
          (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2 +
            modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2) +
        3 * (modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2) :=
    fun i k ↦ by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, zero_mul]
        have h1 : 0 ≤ (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h) *
            (modeFreqSq L₁ L₂ h 0 * modeWeight L₁ L₂ h 3 0 * ‖a 0 0‖ ^ 2 +
              modeFreqSq L₁ L₂ h 0 * modeWeight L₁ L₂ h 3 0 * ‖a 1 0‖ ^ 2) := by
          have := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) 0
          have := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 0).le
          positivity
        have h2 : 0 ≤ 3 * (modeWeight L₁ L₂ h 2 0 *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) 0‖ ^ 2 +
          modeWeight L₁ L₂ h 2 0 *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) 0‖ ^ 2) := by
          have := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 0).le
          positivity
        linarith only [h1, h2]
      · simp only [hk, ↓reduceIte]
        let v : Fin 2 → ℂ := fun j ↦
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k -
            convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k
        have hleray : ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
          rw [peModalRHS_def]
          change ‖leray2D L₁ L₂ h k v i‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
          have h1 := leray2D_norm_sq_le L₁ L₂ h k v
          rw [Fin.sum_univ_two, Fin.sum_univ_two] at h1
          have hnn0 : 0 ≤ ‖leray2D L₁ L₂ h k v 0‖ ^ 2 := sq_nonneg _
          have hnn1 : 0 ≤ ‖leray2D L₁ L₂ h k v 1‖ ^ 2 := sq_nonneg _
          fin_cases i
          · change ‖leray2D L₁ L₂ h k v 0‖ ^ 2 ≤ _; linarith only [h1, hnn1]
          · change ‖leray2D L₁ L₂ h k v 1‖ ^ 2 ≤ _; linarith only [h1, hnn0]
        have hvisc_sq : modeWeight L₁ L₂ h 2 k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤
            νmax ^ 2 * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k) := by
          have hhi := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
            L₁ L₂ h k
          have hsq := pow_le_pow_left₀ (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)
            hhi 2
          rw [mul_pow] at hsq
          have h3 : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ^ 2 ≤
              modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k := by
            have hmw : modeWeight L₁ L₂ h 3 k =
                modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
              rw [modeWeight_def, modeWeight_def, pow_succ]
            have hnn := mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
              (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
            have heq : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k -
                modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ^ 2 =
                modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k := by rw [hmw]; ring
            linarith only [hnn, heq]
          have hm1 := mul_le_mul_of_nonneg_left hsq
            (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
          have hm2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg νmax)
          have heq : modeWeight L₁ L₂ h 2 k * (νmax ^ 2 * modeFreqSq L₁ L₂ h k ^ 2) =
              νmax ^ 2 * (modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ^ 2) := by ring
          linarith only [hm1, hm2, heq]
        have hcor_le : modeWeight L₁ L₂ h 2 k * γ ^ 2 ≤
            (γ ^ 2 / poincareFreqSq L₁ L₂ h) *
              (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k) := by
          have hpk := poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk
          have h1 : (1 : ℝ) ≤ modeFreqSq L₁ L₂ h k / poincareFreqSq L₁ L₂ h :=
            (one_le_div hP_pos).mpr hpk
          have h23 := modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (by decide : 2 ≤ 3) k
          have h2 : modeWeight L₁ L₂ h 2 k ≤
              (modeFreqSq L₁ L₂ h k / poincareFreqSq L₁ L₂ h) * modeWeight L₁ L₂ h 3 k := by
            calc modeWeight L₁ L₂ h 2 k ≤ 1 * modeWeight L₁ L₂ h 3 k := by linarith only [h23]
              _ ≤ _ := mul_le_mul_of_nonneg_right h1 (modeWeight_pos 3 k).le
          have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg γ)
          have heq : modeFreqSq L₁ L₂ h k / poincareFreqSq L₁ L₂ h *
              modeWeight L₁ L₂ h 3 k * γ ^ 2 =
              γ ^ 2 / poincareFreqSq L₁ L₂ h *
                (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k) := by ring
          linarith only [hm, heq]
        have hmw2 := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
        have hv_sum' : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤
            3 * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) +
              γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) +
              (‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
                ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2)) := by
          have hpart : ∀ j : Fin 2, ‖v j‖ ^ 2 ≤
              3 * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2 +
                ‖coriolisCoeff γ a j k‖ ^ 2 +
                ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) :=
            fun j ↦ by
              dsimp only [v]
              set x := -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k
              set y := -coriolisCoeff γ a j k
              set z := -convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k
              have hsub : -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k -
                  coriolisCoeff γ a j k -
                  convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k =
                  x + y + z := by ring
              rw [hsub]
              have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
                (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
              have h3 : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
                have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
                have hs1 := sq_nonneg (‖x‖ - ‖y‖)
                have hs2 := sq_nonneg (‖y‖ - ‖z‖)
                have hs3 := sq_nonneg (‖z‖ - ‖x‖)
                have hid : 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) - (‖x‖ + ‖y‖ + ‖z‖) ^ 2 =
                    (‖x‖ - ‖y‖) ^ 2 + (‖y‖ - ‖z‖) ^ 2 + (‖z‖ - ‖x‖) ^ 2 := by ring
                linarith only [h2, hs1, hs2, hs3, hid]
              have hx : ‖x‖ ^ 2 = anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2 := by
                dsimp only [x]
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg
                  (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k), mul_pow]
              have hy : ‖y‖ ^ 2 = ‖coriolisCoeff γ a j k‖ ^ 2 := by
                dsimp only [y]; rw [norm_neg]
              have hz : ‖z‖ ^ 2 =
                  ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2 :=
                by dsimp only [z]; rw [norm_neg]
              linarith only [h3, hx, hy, hz]
          have hy0 : ‖coriolisCoeff γ a 0 k‖ ^ 2 = γ ^ 2 * ‖a 1 k‖ ^ 2 := by
            rw [coriolisCoeff_zero, norm_mul, norm_neg, Complex.norm_real,
              Real.norm_eq_abs, mul_pow, sq_abs]
          have hy1 : ‖coriolisCoeff γ a 1 k‖ ^ 2 = γ ^ 2 * ‖a 0 k‖ ^ 2 := by
            rw [coriolisCoeff_one, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow, sq_abs]
          linarith only [hpart 0, hpart 1, hy0, hy1]
        have hmul := mul_le_mul_of_nonneg_left (hleray.trans hv_sum') hmw2
        have hm1 := mul_le_mul_of_nonneg_right hvisc_sq
          (show 0 ≤ ‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hcor_le
          (show 0 ≤ ‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2 by positivity)
        have heq1 : modeWeight L₁ L₂ h 2 k *
            (3 * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) +
              γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) +
              (‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
                ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2))) =
            3 * (modeWeight L₁ L₂ h 2 k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 *
              (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) +
            3 * (modeWeight L₁ L₂ h 2 k * γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) +
            3 * (modeWeight L₁ L₂ h 2 k *
                ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
              modeWeight L₁ L₂ h 2 k *
                ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2) := by ring
        have heq2 : 3 * (νmax ^ 2 * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k) *
              (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) +
            3 * (γ ^ 2 / poincareFreqSq L₁ L₂ h *
              (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k) *
              (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) =
            (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h) *
              (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2 +
                modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2) := by ring
        linarith only [hmul, hm1, hm2, heq1, heq2]
  have hdom_i : Summable fun k : Mode3 ↦
      (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h) *
          (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2 +
            modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2) +
        3 * (modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2) :=
    (((hdiss_s 0).add (hdiss_s 1)).mul_left _).add
      (((hconv_s 0).1.add (hconv_s 1).1).mul_left 3)
  have hrhs_s : ∀ i : Fin 2, Summable fun k : Mode3 ↦
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by
      split_ifs
      · exact le_rfl
      · exact (modeWeight_pos 2 k).le) (sq_nonneg _)) (hpt_i i) hdom_i
  refine ⟨hrhs_s, ?_⟩
  have hle_i : ∀ i : Fin 2, (∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2) ≤
      (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h +
        576 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃) *
        (∑ j : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) := fun i ↦ by
    have ht := (hrhs_s i).tsum_le_tsum (hpt_i i) hdom_i
    rw [(((hdiss_s 0).add (hdiss_s 1)).mul_left _).tsum_add
        (((hconv_s 0).1.add (hconv_s 1).1).mul_left 3),
      tsum_mul_left, tsum_mul_left, (hdiss_s 0).tsum_add (hdiss_s 1),
      (hconv_s 0).1.tsum_add (hconv_s 1).1] at ht
    rw [Fin.sum_univ_two]
    have hc0 := (hconv_s 0).2
    have hc1 := (hconv_s 1).2
    have heq : (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h) *
          ((∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2) +
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2)) +
        3 * (192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ *
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2) +
          192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃ *
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2)) =
        (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h +
          576 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃) *
          ((∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2) +
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2)) := by ring
    linarith only [ht, hc0, hc1, heq]
  rw [Fin.sum_univ_two]
  have h0 := hle_i 0
  have h1 := hle_i 1
  have heq : (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h +
        576 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃) *
        (∑ j : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) +
      (3 * νmax ^ 2 + 3 * γ ^ 2 / poincareFreqSq L₁ L₂ h +
        576 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃) *
        (∑ j : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) =
      C_fac * (∑ j : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) := by
    dsimp only [C_fac]; ring
  linarith only [h0, h1, heq]

/-- **Master uniform-in-`T` global a priori regularity bundle** for spectral PE local strong
solutions: uniform `H³` supremum `M₃` (enabling global chaining) and uniform `L²(0, T)` dissipation
and zero-mean `H²` time-derivative integral `C_glob` (enabling the Li–Titi hydrostatic velocity
difference estimate). -/
theorem peLocalSol_global_aPriori {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ} :
    ∃ (M₃ C_glob : ℝ), 0 ≤ M₃ ∧ 0 ≤ C_glob ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ (a : ℝ → Fin 2 → Mode3 → ℂ),
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a →
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ M₃) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) ≤ C_glob ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) ≤ C_glob := by
  obtain ⟨C₁, hC₁_nn, h1⟩ :=
    peLocalSol_h1_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  obtain ⟨C₂, hC₂_nn, h2⟩ :=
    peLocalSol_h2_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  obtain ⟨C₃, hC₃_nn, h3⟩ :=
    peLocalSol_h3_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hsc_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  let E0_zm : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
  let M0_mean : ℝ := ∑ i : Fin 2, ‖a₀ i 0‖ ^ 2
  let M0 : ℝ := M0_mean + E0_zm
  have hE0_nn : 0 ≤ E0_zm := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by
    split_ifs <;> positivity
  have hM0_nn : 0 ≤ M0 := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE0_nn
  let M₃ : ℝ := M0 + 3 * C₁ + 3 * C₂ + C₃
  have hM₃_nn : 0 ≤ M₃ := by dsimp only [M₃]; positivity
  let C_diss : ℝ := E0_zm / (2 * νmin) + 3 * C₁ + 3 * C₂ + C₃
  have hCdiss_nn : 0 ≤ C_diss := by dsimp only [C_diss]; positivity
  let C_rhs_fac : ℝ :=
    6 * νmax ^ 2 + 6 * γ ^ 2 / poincareFreqSq L₁ L₂ h +
      1152 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * M₃
  have hCrhs_nn : 0 ≤ C_rhs_fac := by dsimp only [C_rhs_fac]; positivity
  let C_glob : ℝ := max C_diss (C_rhs_fac * C_diss)
  refine ⟨M₃, C_glob, hM₃_nn, le_trans hCdiss_nn (le_max_left _ _), fun T hT a hsol ↦ ?_⟩
  obtain ⟨hG1_bdd, hY2_int, hY2_int_le⟩ := h1 T hT a hsol
  obtain ⟨hY2_bdd, hY3_int, hY3_int_le⟩ := h2 T hT a hsol
  obtain ⟨hY3_bdd, hD4_int, hD4_int_le⟩ := h3 T hT a hsol
  have hmean := peLocalSol_mean_energy_eq hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  obtain ⟨hzm_bdd, hG1_int, hG1_int_le, _⟩ :=
    peLocalSol_zeroMean_l2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  have hM3_bdd : ∀ t ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ M₃ := fun t ht ↦ by
    have hsplit : ∀ i : Fin 2, (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) =
        ‖a t i 0‖ ^ 2 +
        (∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a t i k‖ ^ 2) +
        3 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a t i k‖ ^ 2) +
        3 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a t i k‖ ^ 2) +
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a t i k‖ ^ 2) := fun i ↦ by
      have hs0 : Summable fun k : Mode3 ↦ ‖a t i k‖ ^ 2 := by
        simpa only [modeWeight_def, pow_zero, one_mul] using
          summable_modeWeight_mono (by decide : 0 ≤ 3) (hsol.h3 t ht i)
      have hs0a : Summable fun k : Mode3 ↦ (if k = 0 then (1 : ℝ) else 0) * ‖a t i k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [hk]
      have hs0b : Summable fun k : Mode3 ↦ (if k = 0 then (0 : ℝ) else 1) * ‖a t i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> linarith [sq_nonneg ‖a t i k‖]) hs0
      have hs_p : ∀ p : ℕ, p ≤ 3 →
          Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ p * ‖a t i k‖ ^ 2 := fun p hp ↦
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) p) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h hp k) (sq_nonneg _)) (hsol.h3 t ht i)
      have h0eq : (∑' k : Mode3, (if k = 0 then (1 : ℝ) else 0) * ‖a t i k‖ ^ 2) =
          ‖a t i 0‖ ^ 2 := by
        rw [tsum_eq_single (0 : Mode3)]
        · simp
        · intro k hk; simp [hk]
      have hs1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a t i k‖ ^ 2 := by
        simpa only [pow_one] using hs_p 1 (by decide)
      have hs2 := hs_p 2 (by decide)
      have hs3 := hs_p 3 (by decide)
      rw [← h0eq, ← tsum_mul_left, ← tsum_mul_left, ← hs0a.tsum_add hs0b,
        ← (hs0a.add hs0b).tsum_add (hs1.mul_left 3),
        ← ((hs0a.add hs0b).add (hs1.mul_left 3)).tsum_add (hs2.mul_left 3),
        ← (((hs0a.add hs0b).add (hs1.mul_left 3)).add (hs2.mul_left 3)).tsum_add hs3]
      refine tsum_congr fun k ↦ ?_
      rw [modeWeight_def]; by_cases hk : k = 0 <;> simp [hk] <;> ring
    have hsum_eq : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) =
        (∑ i : Fin 2, ‖a t i 0‖ ^ 2) +
        (∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a t i k‖ ^ 2) +
        3 * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a t i k‖ ^ 2) +
        3 * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a t i k‖ ^ 2) +
        (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a t i k‖ ^ 2) := by
      simp_rw [Fin.sum_univ_two, hsplit 0, hsplit 1]; ring
    rw [hsum_eq]
    have h0 := hmean t ht
    have hzm := hzm_bdd t ht
    have hg1 := hG1_bdd t ht
    have hy2 := hY2_bdd t ht
    have hy3 := hY3_bdd t ht
    dsimp only [M₃, M0, M0_mean, E0_zm] at h0 hzm hg1 hy2 hy3 ⊢
    linarith
  have hdiss_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) (Icc 0 T) volume :=
    integrableOn_weighted_sum_of_le_h4 (C_W := 1) hsol
      (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le)
      (fun k ↦ by
        rw [one_mul]
        have h4 : modeWeight L₁ L₂ h 4 k =
            (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h 3 k := by
          rw [modeWeight_def, modeWeight_def, pow_succ']
        nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k])
  have hdiss_eq_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) =
        (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) +
        3 * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) +
        3 * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2) +
        (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) := by
    filter_upwards [hsol.h4_ae] with s hs4
    have hi_eq : ∀ i : Fin 2, (∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) =
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) +
        3 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) +
        3 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2) +
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 4 * ‖a s i k‖ ^ 2) := fun i ↦ by
      have hs_p : ∀ p : ℕ, p ≤ 4 →
          Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ p * ‖a s i k‖ ^ 2 := fun p hp ↦
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg k) p) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h hp k) (sq_nonneg _)) (hs4 i)
      have hs1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
        simpa only [pow_one] using hs_p 1 (by decide)
      have hs2 := hs_p 2 (by decide)
      have hs3 := hs_p 3 (by decide)
      have hs4' := hs_p 4 le_rfl
      rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left 3),
        ← (hs1.add (hs2.mul_left 3)).tsum_add (hs3.mul_left 3),
        ← ((hs1.add (hs2.mul_left 3)).add (hs3.mul_left 3)).tsum_add hs4']
      refine tsum_congr fun k ↦ ?_
      rw [modeWeight_def]; ring
    simp_rw [Fin.sum_univ_two, hi_eq 0, hi_eq 1]; ring
  have hdiss_int_le : (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) ≤ C_diss := by
    have hY2_3 : IntegrableOn (fun s ↦ 3 * ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) (Icc 0 T) volume := hY2_int.const_mul 3
    have hY3_3 : IntegrableOn (fun s ↦ 3 * ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2) (Icc 0 T) volume := hY3_int.const_mul 3
    have h12 : IntegrableOn (fun s ↦
        (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) +
        3 * ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2)
        (Icc 0 T) volume := hG1_int.add hY2_3
    have h123 : IntegrableOn (fun s ↦
        ((∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) +
        3 * ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) +
        3 * ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2)
        (Icc 0 T) volume := h12.add hY3_3
    rw [integral_congr_ae hdiss_eq_ae, integral_add h123 hD4_int, integral_add h12 hY3_3,
      integral_add hG1_int hY2_3, integral_const_mul, integral_const_mul]
    dsimp only [C_diss]; linarith only [hG1_int_le, hY2_int_le, hY3_int_le, hD4_int_le]
  have hrhs_pt_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∀ i : Fin 2, Summable fun k : Mode3 ↦
        (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) ∧
      (∑ i : Fin 2, ∑' k : Mode3,
        (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) ≤
        C_rhs_fac * (∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs hs4
    exact peModalRHS_h2_sq_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM₃_nn hs4 (hM3_bdd s hs)
  have hrhs_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) (Icc 0 T) volume := by
    have hmeas : ∀ i : Fin 2, AEStronglyMeasurable (fun s ↦ ∑' k : Mode3,
        (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) (volume.restrict (Icc 0 T)) := fun i ↦ by
      have hpart : ∀ N : ℕ, AEStronglyMeasurable (fun s ↦ ∑ k ∈ modeBox N,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) (volume.restrict (Icc 0 T)) := fun N ↦
        Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
          ((hsol.rhs_int i k).aestronglyMeasurable.norm.pow 2).const_mul _
      have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
          Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N,
            (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
              ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) atTop
            (𝓝 (∑' k : Mode3,
              (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
                ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2)) := by
        filter_upwards [hrhs_pt_ae] with s hs
        exact (hs.1 i).hasSum.comp tendsto_modeBox_finset
      exact aestronglyMeasurable_of_tendsto_ae atTop hpart hlim
    refine Integrable.mono' (hdiss_int.const_mul C_rhs_fac)
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hmeas i) ?_
    filter_upwards [hrhs_pt_ae] with s hs
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (by
      split_ifs
      · exact le_rfl
      · exact (modeWeight_pos 2 k).le) (sq_nonneg _))]
    exact hs.2
  have hrhs_int_le : (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2) ≤ C_rhs_fac * C_diss := by
    have h1 := integral_mono_ae hrhs_int (hdiss_int.const_mul C_rhs_fac)
      (hrhs_pt_ae.mono fun _ h ↦ h.2)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdiss_int_le hCrhs_nn)
  exact ⟨hM3_bdd, hdiss_int, hdiss_int_le.trans (le_max_left _ _), hrhs_int,
    hrhs_int_le.trans (le_max_right _ _)⟩

end Stage5H3

end TauCeti.PDE

end

end
