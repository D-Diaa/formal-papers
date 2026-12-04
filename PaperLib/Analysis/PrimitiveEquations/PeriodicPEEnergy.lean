module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPEModal
public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicSobolev
public import PaperLib.Analysis.PDE.PeriodicLoomis
public import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall

/-!
# Spectral Energy Identity, Cao–Titi Stages 0–1, and Fourier Physical Bridge

This module proves the universal weighted spectral energy identity on any `IsSpectralPELocalSol`,
together with:
- Stage 0: exact conservation of the spatial-mean (`k = 0`) kinetic energy,
- Stage 1: zero-mean `L²` energy and uniform-in-`T` `L²(0, T; H¹)` dissipation,
- Physical-space Fourier bridge helpers (linearity, Parseval identities, pointwise 3D convection,
  and barotropic vertical-average evaluation).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section SpectralEnergyMachinery

/-- `H²` bound on `peModalRHS` in terms of the `H³` and `H⁴` spectral norms of `a`. -/
theorem peModalRHS_h2_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h B : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 ≤ B)
    {a : Fin 2 → Mode3 → ℂ}
    (ha4 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a i k‖ ^ 2)
    (hB_le : ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2 ≤ B) :
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    let C : ℝ := 6 * νmax ^ 2 + 6 * γ ^ 2 + 1152 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B ^ 2
    ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦
        modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2) ≤
        C * (1 + ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2) := by
  intro νmax C i
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have ha3 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  obtain ⟨hw2, hw2_le⟩ := baroclinic_h2_le_h3 (L₁ := L₁) (L₂ := L₂) hh ha3 hB_le
  have hconv : ∀ j : Fin 2,
      Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) ≤
        192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B ^ 2 := fun j ↦ by
    obtain ⟨hs, hb⟩ := convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (ha3 j)
    refine ⟨hs, hb.trans ?_⟩
    have h2_le_3 : (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 1 k‖ ^ 2) ≤ B := by
      have h0 := tsum_modeWeight_mono (by decide : 2 ≤ 3) (ha3 0)
      have h1 := tsum_modeWeight_mono (by decide : 2 ≤ 3) (ha3 1)
      rw [Fin.sum_univ_two] at hB_le
      linarith
    have hj_le : ∑' k, modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 ≤ B := by
      have hnn : ∀ r : Fin 2, 0 ≤ ∑' k, modeWeight L₁ L₂ h 3 k * ‖a r k‖ ^ 2 := fun r ↦
        tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
      rw [Fin.sum_univ_two] at hB_le
      fin_cases j
      · change ∑' k, modeWeight L₁ L₂ h 3 k * ‖a 0 k‖ ^ 2 ≤ B; linarith [hnn 1]
      · change ∑' k, modeWeight L₁ L₂ h 3 k * ‖a 1 k‖ ^ 2 ≤ B; linarith [hnn 0]
    have hS_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
    have hnn3 : 0 ≤ ∑' k, modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
    have hmul : ((∑' k, modeWeight L₁ L₂ h 2 k * ‖a 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 1 k‖ ^ 2) +
        ∑' k, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2) *
        (∑' k, modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) ≤ (1 + h ^ 2) * B ^ 2 := by
      have h1 : (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 1 k‖ ^ 2) +
          ∑' k, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 ≤
          (1 + h ^ 2) * B := by nlinarith
      calc _ ≤ ((1 + h ^ 2) * B) * B :=
            mul_le_mul h1 hj_le hnn3 (by positivity)
        _ = (1 + h ^ 2) * B ^ 2 := by ring
    nlinarith
  have hvisc_le : ∀ k : Mode3,
      anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 1 k := fun k ↦ by
    rw [anisoViscCoeff_def, modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]
    have h0 : ν₁ ≤ νmax := le_max_left _ _
    have h1 : ν₂ ≤ νmax := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : ν₃ ≤ νmax := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
      sq_nonneg (modeFreq L₁ L₂ h k 2)]
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 ≤
      3 * νmax ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 4 k * ‖a 1 k‖ ^ 2) +
      3 * γ ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 4 k * ‖a 1 k‖ ^ 2) +
      3 * (modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2) := by
    intro k
    let v : Fin 2 → ℂ := fun j ↦
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k -
        convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k
    have hler : ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [peModalRHS_def]
      have h1 : ‖leray2D L₁ L₂ h k v i‖ ^ 2 ≤ ∑ j : Fin 2, ‖leray2D L₁ L₂ h k v j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖leray2D L₁ L₂ h k v j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h2 := leray2D_norm_sq_le L₁ L₂ h k v
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
      rw [Fin.sum_univ_two] at h1
      linarith
    have hvj : ∀ j : Fin 2, ‖v j‖ ^ 2 ≤
        3 * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2 +
          γ ^ 2 * ‖a (if j = 0 then 1 else 0) k‖ ^ 2 +
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) := fun j ↦ by
      have htri : ‖v j‖ ≤ ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ +
          ‖coriolisCoeff γ a j k‖ +
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ := by
        dsimp only [v]
        have h1 := norm_sub_le
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k)
          (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k)
        have h2 := norm_sub_le
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k) (coriolisCoeff γ a j k)
        linarith
      have hsq : ‖v j‖ ^ 2 ≤ 3 * (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ ^ 2 +
          ‖coriolisCoeff γ a j k‖ ^ 2 +
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ -
            ‖coriolisCoeff γ a j k‖),
          sq_nonneg (‖coriolisCoeff γ a j k‖ -
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖),
          sq_nonneg (‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ -
            ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖)]
      have hn1 : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ ^ 2 =
          anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hn2 : ‖coriolisCoeff γ a j k‖ ^ 2 = γ ^ 2 * ‖a (if j = 0 then 1 else 0) k‖ ^ 2 := by
        fin_cases j
        · simp [coriolisCoeff_zero, mul_pow]
        · simp [coriolisCoeff_one, mul_pow]
      linarith
    have hmw4 : modeWeight L₁ L₂ h 2 k * modeWeight L₁ L₂ h 1 k ^ 2 = modeWeight L₁ L₂ h 4 k := by
      simp only [modeWeight_def]; ring
    have hmw24 : modeWeight L₁ L₂ h 2 k ≤ modeWeight L₁ L₂ h 4 k := by
      simp only [modeWeight_def]
      exact pow_le_pow_right₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        (by decide : 2 ≤ 4)
    have hvsq : modeWeight L₁ L₂ h 2 k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤
        νmax ^ 2 * modeWeight L₁ L₂ h 4 k := by
      have h1 := pow_le_pow_left₀ (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)
        (hvisc_le k) 2
      rw [mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
      rw [mul_left_comm, hmw4] at h2
      exact h2
    have h0 := hvj 0
    have h1 := hvj 1
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
    have hw2_nn : 0 ≤ modeWeight L₁ L₂ h 2 k := (modeWeight_pos 2 k).le
    have hcomb := mul_le_mul_of_nonneg_left (hler.trans (add_le_add h0 h1)) hw2_nn
    have hv0 := mul_le_mul_of_nonneg_right hvsq (sq_nonneg ‖a 0 k‖)
    have hv1 := mul_le_mul_of_nonneg_right hvsq (sq_nonneg ‖a 1 k‖)
    have hg0 := mul_le_mul_of_nonneg_right hmw24 (mul_nonneg (sq_nonneg γ) (sq_nonneg ‖a 0 k‖))
    have hg1 := mul_le_mul_of_nonneg_right hmw24 (mul_nonneg (sq_nonneg γ) (sq_nonneg ‖a 1 k‖))
    linarith
  have hdom : Summable fun k : Mode3 ↦
      3 * νmax ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 4 k * ‖a 1 k‖ ^ 2) +
      3 * γ ^ 2 * (modeWeight L₁ L₂ h 4 k * ‖a 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 4 k * ‖a 1 k‖ ^ 2) +
      3 * (modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2) :=
    ((((ha4 0).add (ha4 1)).mul_left _).add (((ha4 0).add (ha4 1)).mul_left _)).add
      (((hconv 0).1.add (hconv 1).1).mul_left _)
  have hs : Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum hpt hdom
  rw [((((ha4 0).add (ha4 1)).mul_left _).add (((ha4 0).add (ha4 1)).mul_left _)).tsum_add
      (((hconv 0).1.add (hconv 1).1).mul_left _),
    (((ha4 0).add (ha4 1)).mul_left _).tsum_add (((ha4 0).add (ha4 1)).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    (ha4 0).tsum_add (ha4 1), (hconv 0).1.tsum_add (hconv 1).1] at hle
  rw [Fin.sum_univ_two]
  have h4_nn : 0 ≤ (∑' k, modeWeight L₁ L₂ h 4 k * ‖a 0 k‖ ^ 2) +
      ∑' k, modeWeight L₁ L₂ h 4 k * ‖a 1 k‖ ^ 2 :=
    add_nonneg (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 4 k).le (sq_nonneg _))
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 4 k).le (sq_nonneg _))
  have hS_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  have hSB_nn : 0 ≤ 1152 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B ^ 2 := by positivity
  dsimp only [C]
  nlinarith [(hconv 0).2, (hconv 1).2, sq_nonneg νmax, sq_nonneg γ, h4_nn, hSB_nn]

/-- The `k = 0` Fourier mode of a 3D divergence-free convection term vanishes identically. -/
theorem convect3DCoeff_zero_eq_zero {L₁ L₂ h : ℝ} {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i : Fin 2, Summable fun m : Mode3 ↦ ‖uh i m‖ ^ 2)
    (hu3 : Summable fun m : Mode3 ↦ ‖u3 m‖ ^ 2)
    (hg : Summable fun m : Mode3 ↦ modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2)
    (hdiv : ∀ m : Mode3,
      (modeFreq L₁ L₂ h m 0 : ℂ) * uh 0 m + (modeFreq L₁ L₂ h m 1 : ℂ) * uh 1 m +
        (modeFreq L₁ L₂ h m 2 : ℂ) * u3 m = 0) :
    convect3DCoeff L₁ L₂ h uh u3 g 0 = 0 := by
  have hdj : ∀ j : Fin 3, Summable fun m : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2 :=
    fun j ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ by
      rw [norm_fourierDerivCoeff, mul_pow, sq_abs, modeFreqSq_def]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)) hg
  let e : Mode3 ≃ Mode3 :=
    { toFun := fun m ↦ 0 - m, invFun := fun m ↦ 0 - m,
      left_inv := fun m ↦ sub_sub_cancel 0 m, right_inv := fun m ↦ sub_sub_cancel 0 m }
  have hss : ∀ {u v : Mode3 → ℂ}, (Summable fun m ↦ ‖u m‖ ^ 2) → (Summable fun m ↦ ‖v m‖ ^ 2) →
      Summable fun m : Mode3 ↦ u (0 - m) * v m := fun hu hv ↦ by
    have hcomp := (summable_mul_sub_of_l2 hu hv 0).comp_injective e.injective
    exact hcomp.congr fun m ↦ by simp only [Function.comp_apply, e, Equiv.coe_fn_mk, sub_sub_cancel]
  have hs0 := hss (huh 0) (hdj 0)
  have hs1 := hss (huh 1) (hdj 1)
  have hs2 := hss hu3 (hdj 2)
  have hswap : ∀ (a b : Mode3 → ℂ),
      fourierConv a b 0 = ∑' m : Mode3, a (0 - m) * b m := fun a b ↦ by
    rw [fourierConv_def]
    have h1 := (Equiv.tsum_eq e (fun m ↦ a m * b (0 - m))).symm
    exact h1.trans (tsum_congr fun m ↦ by simp only [e, Equiv.coe_fn_mk, sub_sub_cancel])
  rw [convect3DCoeff_def, hswap, hswap, hswap, ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  have hzero : ∀ m : Mode3,
      uh 0 (0 - m) * fourierDerivCoeff L₁ L₂ h 0 g m +
      uh 1 (0 - m) * fourierDerivCoeff L₁ L₂ h 1 g m +
      u3 (0 - m) * fourierDerivCoeff L₁ L₂ h 2 g m = 0 := fun m ↦ by
    simp only [zero_sub, fourierDerivCoeff_def]
    have hmf : ∀ j : Fin 3, (modeFreq L₁ L₂ h m j : ℂ) = -(modeFreq L₁ L₂ h (-m) j : ℂ) :=
      fun j ↦ by
        rw [modeFreq_def, modeFreq_def, Pi.neg_apply, Int.cast_neg]
        push_cast; ring
    rw [hmf 0, hmf 1, hmf 2]
    have hfac : uh 0 (-m) * (Complex.I * -(modeFreq L₁ L₂ h (-m) 0 : ℂ) * g m) +
        uh 1 (-m) * (Complex.I * -(modeFreq L₁ L₂ h (-m) 1 : ℂ) * g m) +
        u3 (-m) * (Complex.I * -(modeFreq L₁ L₂ h (-m) 2 : ℂ) * g m) =
        -Complex.I * g m * ((modeFreq L₁ L₂ h (-m) 0 : ℂ) * uh 0 (-m) +
          (modeFreq L₁ L₂ h (-m) 1 : ℂ) * uh 1 (-m) +
          (modeFreq L₁ L₂ h (-m) 2 : ℂ) * u3 (-m)) := by ring
    rw [hfac, hdiv (-m), mul_zero]
  simp_rw [hzero, tsum_zero]

/-- Universal weighted spectral energy identity on `IsSpectralPELocalSol` for any weight
`0 ≤ W k ≤ C_W * modeWeight L₁ L₂ h 3 k`. Both the barotropic Leray projection and the Coriolis
rotation drop out identically. -/
theorem peLocalSol_weighted_energy {ν₁ ν₂ ν₃ γ L₁ L₂ h T C_W : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T) (hCW : 0 ≤ C_W)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a)
    {W : Mode3 → ℝ} (hW : ∀ k : Mode3, 0 ≤ W k)
    (hW_le : ∀ k : Mode3, W k ≤ C_W * modeWeight L₁ L₂ h 3 k) :
    ContinuousOn (fun t ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a t i k‖ ^ 2) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3, W k * ‖a t i k‖ ^ 2) +
        2 * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
          W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) =
      (∑ i : Fin 2, ∑' k : Mode3, W k * ‖a 0 i k‖ ^ 2) -
        2 * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
          W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re)) ∧
    IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume ∧
    IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
        starRingEnd ℂ (a s i k)).re) (Icc 0 T) volume := by
  obtain ⟨B, hB_le⟩ := hsol.h3_bdd
  have hB_nn : 0 ≤ B := le_trans (Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)) (hB_le 0 ⟨le_rfl, hT⟩)
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  let C_rhs : ℝ :=
    6 * νmax ^ 2 + 6 * γ ^ 2 + 1152 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B ^ 2
  have hCrhs_nn : 0 ≤ C_rhs := by
    have hS_nn := sobolevConst_nonneg L₁ L₂ h
    dsimp only [C_rhs]; positivity
  have hW_summ : ∀ t ∈ Icc 0 T, ∀ i : Fin 2, Summable fun k : Mode3 ↦ W k * ‖a t i k‖ ^ 2 :=
    fun t ht i ↦ Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW k) (sq_nonneg _))
      (fun k ↦ by
        have h1 := mul_le_mul_of_nonneg_right (hW_le k) (sq_nonneg ‖a t i k‖)
        linarith)
      ((hsol.h3 t ht i).mul_left C_W)
  have hmw3_sq : ∀ k : Mode3,
      modeWeight L₁ L₂ h 3 k ^ 2 = modeWeight L₁ L₂ h 2 k * modeWeight L₁ L₂ h 4 k := fun k ↦ by
    simp only [modeWeight_def]; ring
  have hamgm_mw3 : ∀ (k : Mode3) (u v : ℝ),
      modeWeight L₁ L₂ h 3 k * (u * v) ≤
        (1 / 2) * (modeWeight L₁ L₂ h 2 k * u ^ 2 + modeWeight L₁ L₂ h 4 k * v ^ 2) :=
    fun k u v ↦ by
      have hw2_nn : 0 ≤ modeWeight L₁ L₂ h 2 k := (modeWeight_pos 2 k).le
      have hw4_nn : 0 ≤ modeWeight L₁ L₂ h 4 k := (modeWeight_pos 4 k).le
      have hsq : Real.sqrt (modeWeight L₁ L₂ h 2 k) * Real.sqrt (modeWeight L₁ L₂ h 4 k) =
          modeWeight L₁ L₂ h 3 k := by
        rw [← Real.sqrt_mul hw2_nn, ← hmw3_sq k, Real.sqrt_sq (modeWeight_pos 3 k).le]
      have h1 := sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h 2 k) * u -
        Real.sqrt (modeWeight L₁ L₂ h 4 k) * v)
      have h2 : (Real.sqrt (modeWeight L₁ L₂ h 2 k) * u) ^ 2 = modeWeight L₁ L₂ h 2 k * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw2_nn]
      have h3 : (Real.sqrt (modeWeight L₁ L₂ h 4 k) * v) ^ 2 = modeWeight L₁ L₂ h 4 k * v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw4_nn]
      have h4 : (Real.sqrt (modeWeight L₁ L₂ h 2 k) * u) *
          (Real.sqrt (modeWeight L₁ L₂ h 4 k) * v) = modeWeight L₁ L₂ h 3 k * (u * v) := by
        rw [← hsq]; ring
      nlinarith [h1, h2, h3, h4]
  have hvisc_le : ∀ k : Mode3,
      anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 1 k := fun k ↦ by
    rw [anisoViscCoeff_def, modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]
    have h0 : ν₁ ≤ νmax := le_max_left _ _
    have h1 : ν₂ ≤ νmax := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : ν₃ ≤ νmax := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
      sq_nonneg (modeFreq L₁ L₂ h k 2)]
  have hW_visc_le : ∀ k : Mode3,
      W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ C_W * νmax * modeWeight L₁ L₂ h 4 k := fun k ↦ by
    have h1 := mul_le_mul (hW_le k) (hvisc_le k)
      (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)
      (mul_nonneg hCW (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le)
    have hmw : modeWeight L₁ L₂ h 3 k * modeWeight L₁ L₂ h 1 k = modeWeight L₁ L₂ h 4 k := by
      simp only [modeWeight_def]; ring
    have heq : C_W * modeWeight L₁ L₂ h 3 k * (νmax * modeWeight L₁ L₂ h 1 k) =
        C_W * νmax * modeWeight L₁ L₂ h 4 k := by
      rw [← hmw]; ring
    exact h1.trans_eq heq
  let E4 : ℝ → ℝ := fun s ↦ ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2
  have hE4_int : IntegrableOn E4 (Icc 0 T) volume := by
    change IntegrableOn (fun s ↦ ∑ j : Fin 2, ∑' k : Mode3,
      modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2) (Icc 0 T) volume
    simp_rw [Fin.sum_univ_two]
    exact (hsol.h4_int 0).add (hsol.h4_int 1)
  have hdom_pt : ∀ s ∈ Icc 0 T,
      (∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2) →
      ∀ i : Fin 2,
        Summable (fun k ↦ W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖) ∧
        (∑' k, W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖) ≤
          (C_W / 2) * (C_rhs * (1 + E4 s) + E4 s) := by
    intro s hs ha4 i
    obtain ⟨hrhs_s, hrhs_le⟩ := peModalRHS_h2_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hB_nn ha4
      (hB_le s hs) i
    have hpt : ∀ k : Mode3,
        W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖ ≤
          (C_W / 2) * (modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2 +
            modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) := fun k ↦ by
      have ham := hamgm_mw3 k ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ‖a s i k‖
      have hW1 := mul_le_mul_of_nonneg_right (hW_le k)
        (mul_nonneg (norm_nonneg (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k)) (norm_nonneg (a s i k)))
      nlinarith [mul_le_mul_of_nonneg_left ham hCW]
    have hdom_s : Summable fun k : Mode3 ↦ (C_W / 2) *
        (modeWeight L₁ L₂ h 2 k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ ^ 2 +
          modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) := (hrhs_s.add (ha4 i)).mul_left (C_W / 2)
    have hs_dom : Summable fun k ↦ W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖ :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity [hW k]) hpt hdom_s
    refine ⟨hs_dom, ?_⟩
    have hts := hs_dom.tsum_le_tsum hpt hdom_s
    rw [tsum_mul_left, hrhs_s.tsum_add (ha4 i)] at hts
    have hi_le : ∑' k, modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2 ≤ E4 s :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ ∑' k, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 4 k).le (sq_nonneg _))
        (Finset.mem_univ i)
    have h1 := add_le_add hrhs_le hi_le
    exact hts.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hdom_ae : ∀ i : Fin 2, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      Summable fun k ↦ W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖ := fun i ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs ha4
    exact (hdom_pt s hs ha4 i).1
  have hdom_int : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k, W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖)
      (Icc 0 T) volume := fun i ↦ by
    have hmeas_part : ∀ N : ℕ, AEStronglyMeasurable
        (fun s ↦ ∑ k ∈ modeBox N, W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖)
        (volume.restrict (Icc 0 T)) := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        (((hsol.rhs_int i k).aestronglyMeasurable.norm).const_mul (W k)).mul
          ((hsol.cont i k).norm.aestronglyMeasurable measurableSet_Icc)
    have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N,
            W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖)
          atTop (𝓝 (∑' k, W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖)) := by
      filter_upwards [hdom_ae i] with s hs
      exact tendsto_sum_modeBox hs
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k, W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖)
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop hmeas_part hlim
    have hmaj : IntegrableOn (fun s ↦ (C_W / 2) * (C_rhs * (1 + E4 s) + E4 s)) (Icc 0 T) volume :=
      (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hE4_int).const_mul C_rhs |>.add
        hE4_int).const_mul (C_W / 2)
    refine Integrable.mono' hmaj hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs ha4
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦ by positivity [hW k])]
    exact (hdom_pt s hs ha4 i).2
  have hwt : ∀ i : Fin 2,
      ContinuousOn (fun t ↦ ∑' k : Mode3, W k * ‖a t i k‖ ^ 2) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∑' k : Mode3, W k * ‖a t i k‖ ^ 2) - (∑' k : Mode3, W k * ‖a 0 i k‖ ^ 2) =
        2 * ∫ s in Ioo 0 t, ∑' k : Mode3,
          W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re := fun i ↦
    weighted_tsum_norm_sq_sub_eq hW (fun t ht ↦ hW_summ t ht i) (fun k ↦ hsol.rhs_int i k)
      (fun k t ht ↦ by
        rw [hsol.init]
        exact hsol.eq_int t ht i k)
      (hdom_ae i) (hdom_int i)
  have hcont : ContinuousOn (fun t ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a t i k‖ ^ 2) (Icc 0 T) := by
    simp_rw [Fin.sum_univ_two]
    exact (hwt 0).1.add (hwt 1).1
  have hrhs_re_int : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k : Mode3,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re)
      (Icc 0 T) volume := fun i ↦ by
    have hmeas_part : ∀ N : ℕ, AEStronglyMeasurable
        (fun s ↦ ∑ k ∈ modeBox N,
          W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re)
        (volume.restrict (Icc 0 T)) := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        (Complex.reCLM.continuous.comp_aestronglyMeasurable
          ((hsol.rhs_int i k).aestronglyMeasurable.mul
            ((Complex.conjCLE.continuous.comp_continuousOn
              (hsol.cont i k)).aestronglyMeasurable measurableSet_Icc))).const_mul (W k)
    have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N,
            W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re)
          atTop (𝓝 (∑' k,
            W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re)) := by
      filter_upwards [hdom_ae i] with s hs
      refine tendsto_sum_modeBox (Summable.of_norm_bounded hs fun k ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW k), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, RCLike.norm_conj])) (hW k)
    refine Integrable.mono' (hdom_int i)
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_part hlim) ?_
    filter_upwards [hdom_ae i] with s hs
    have hterm : ∀ k, ‖W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k *
        starRingEnd ℂ (a s i k)).re‖ ≤
        W k * ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ * ‖a s i k‖ := fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW k), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, RCLike.norm_conj])) (hW k)
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs)).trans
      ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs).tsum_le_tsum hterm hs)
  have hvisc_int_i : ∀ i : Fin 2, IntegrableOn (fun s ↦ ∑' k : Mode3,
      W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume := fun i ↦ by
    have hmeas_part : ∀ N : ℕ, AEStronglyMeasurable
        (fun s ↦ ∑ k ∈ modeBox N, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2)
        (volume.restrict (Icc 0 T)) := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        (((hsol.cont i k).norm.pow 2).const_mul _).aestronglyMeasurable measurableSet_Icc
    have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N,
            W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2)
          atTop (𝓝 (∑' k, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2)) := by
      filter_upwards [hsol.h4_ae] with s ha4
      refine tendsto_sum_modeBox (Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
          (sq_nonneg _))
        (fun k ↦ by
          have h1 := mul_le_mul_of_nonneg_right (hW_visc_le k) (sq_nonneg ‖a s i k‖)
          linarith)
        ((ha4 i).mul_left (C_W * νmax)))
    refine Integrable.mono' ((hsol.h4_int i).const_mul (C_W * νmax))
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_part hlim) ?_
    filter_upwards [hsol.h4_ae] with s ha4
    have hs_v : Summable fun k ↦ W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
          (sq_nonneg _))
        (fun k ↦ by
          have h1 := mul_le_mul_of_nonneg_right (hW_visc_le k) (sq_nonneg ‖a s i k‖)
          linarith)
        ((ha4 i).mul_left (C_W * νmax))
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
        (sq_nonneg _))]
    calc ∑' k, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2
        ≤ ∑' k, (C_W * νmax) * (modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) :=
          hs_v.tsum_le_tsum (fun k ↦ by
            have h1 := mul_le_mul_of_nonneg_right (hW_visc_le k) (sq_nonneg ‖a s i k‖)
            linarith) ((ha4 i).mul_left (C_W * νmax))
      _ = C_W * νmax * ∑' k, modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2 := tsum_mul_left
  have hvisc_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume := by
    simp_rw [Fin.sum_univ_two]
    exact (hvisc_int_i 0).add (hvisc_int_i 1)
  have hae_split : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∑ i : Fin 2, ∑' k : Mode3,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re) =
      -(∑ i : Fin 2, ∑' k : Mode3, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) -
      (∑ i : Fin 2, ∑' k : Mode3,
        W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs ha4
    have ha3 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a s j k‖ ^ 2 :=
      fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
    have ha2 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2 :=
      fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
    obtain ⟨hw2, _⟩ := baroclinic_h2_le_h3 (L₁ := L₁) (L₂ := L₂) hh ha3 (hB_le s hs)
    have hconv_s : ∀ i : Fin 2, Summable fun k ↦
        W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re := fun i ↦ by
      obtain ⟨hc2, _⟩ := convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (ha3 i)
      refine Summable.of_norm_bounded ((hc2.add (ha4 i)).mul_left (C_W / 2)) fun k ↦ ?_
      have hre : |(convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re| ≤
          ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ * ‖a s i k‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW k)]
      have h1 := mul_le_mul (hW_le k) hre (abs_nonneg _)
        (mul_nonneg hCW (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le)
      have ham := hamgm_mw3 k
        ‖convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k‖ ‖a s i k‖
      nlinarith [mul_le_mul_of_nonneg_left ham hCW]
    have hvisc_s : ∀ i : Fin 2, Summable fun k ↦
        W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := fun i ↦
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
          (sq_nonneg _))
        (fun k ↦ by
          have h1 := mul_le_mul_of_nonneg_right (hW_visc_le k) (sq_nonneg ‖a s i k‖)
          linarith)
        ((ha4 i).mul_left (C_W * νmax))
    have hrhs_s : ∀ i : Fin 2, Summable fun k ↦
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re := fun i ↦
      Summable.of_norm_bounded (hdom_pt s hs ha4 i).1 fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW k), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, RCLike.norm_conj])) (hW k)
    have hpt_eq : ∀ k : Mode3,
        (∑ i : Fin 2, W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k *
            starRingEnd ℂ (a s i k)).re) =
        -(∑ i : Fin 2, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) -
        (∑ i : Fin 2, W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s))
            (a s i) k * starRingEnd ℂ (a s i k)).re) := fun k ↦ by
      let v : Fin 2 → ℂ := fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k - coriolisCoeff γ (a s) j k -
          convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s j) k
      have hler := leray2D_inner_eq L₁ L₂ h k v (fun j ↦ a s j k) (hsol.div s hs k)
      have hre := congrArg Complex.re hler
      simp only [Fin.sum_univ_two, Complex.add_re] at hre ⊢
      have hcor : (-coriolisCoeff γ (a s) 0 k * starRingEnd ℂ (a s 0 k) +
          -coriolisCoeff γ (a s) 1 k * starRingEnd ℂ (a s 1 k)).re = 0 := by
        rw [coriolisCoeff_zero, coriolisCoeff_one]
        have hrew : -(-(γ : ℂ) * a s 1 k) * starRingEnd ℂ (a s 0 k) +
            -((γ : ℂ) * a s 0 k) * starRingEnd ℂ (a s 1 k) =
            (γ : ℂ) * (a s 1 k * starRingEnd ℂ (a s 0 k) -
              starRingEnd ℂ (a s 1 k * starRingEnd ℂ (a s 0 k))) := by
          simp [map_mul, mul_comm]; ring
        rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.conj_re]
        ring
      have hvv : ∀ j : Fin 2,
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s j k * starRingEnd ℂ (a s j k)).re =
            -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s j k‖ ^ 2) := fun j ↦ by
        rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, neg_mul, Complex.neg_re,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      have hsplit_v : (v 0 * starRingEnd ℂ (a s 0 k)).re + (v 1 * starRingEnd ℂ (a s 1 k)).re =
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s 0 k‖ ^ 2 +
            anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s 1 k‖ ^ 2) -
          ((convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s 0) k *
              starRingEnd ℂ (a s 0 k)).re +
            (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s 1) k *
              starRingEnd ℂ (a s 1 k)).re) := by
        dsimp only [v]
        simp only [sub_mul, Complex.sub_re]
        simp only [Complex.add_re, neg_mul, Complex.neg_re] at hcor
        have h0 := hvv 0; have h1 := hvv 1
        linarith
      have hlhs : (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) 0 k * starRingEnd ℂ (a s 0 k)).re +
          (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) 1 k * starRingEnd ℂ (a s 1 k)).re =
          (v 0 * starRingEnd ℂ (a s 0 k)).re + (v 1 * starRingEnd ℂ (a s 1 k)).re := by
        simpa only [peModalRHS_def] using hre
      have hmul := congrArg (W k * ·) (hlhs.trans hsplit_v)
      linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      ← (hrhs_s 0).tsum_add (hrhs_s 1), ← (hvisc_s 0).tsum_add (hvisc_s 1),
      ← (hconv_s 0).tsum_add (hconv_s 1), ← tsum_neg,
      ← ((hvisc_s 0).add (hvisc_s 1)).neg.tsum_sub ((hconv_s 0).add (hconv_s 1))]
    refine tsum_congr fun k ↦ ?_
    simpa only [Fin.sum_univ_two] using hpt_eq k
  have hconv_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
        starRingEnd ℂ (a s i k)).re) (Icc 0 T) volume := by
    have hsum_rhs : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re)
        (Icc 0 T) volume := by
      simp_rw [Fin.sum_univ_two]
      exact (hrhs_re_int 0).add (hrhs_re_int 1)
    refine (hsum_rhs.neg.sub hvisc_int).congr ?_
    filter_upwards [hae_split] with s hs
    simp only [Pi.sub_apply, Pi.neg_apply]
    linarith
  refine ⟨hcont, fun t ht ↦ ?_, hvisc_int, hconv_int⟩
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have h0 := (hwt 0).2 t ht
  have h1 := (hwt 1).2 t ht
  have hint_sum : (∫ s in Ioo 0 t, ∑' k,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) 0 k * starRingEnd ℂ (a s 0 k)).re) +
      (∫ s in Ioo 0 t, ∑' k,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) 1 k * starRingEnd ℂ (a s 1 k)).re) =
      ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re := by
    rw [← integral_add ((hrhs_re_int 0).mono_set hsub) ((hrhs_re_int 1).mono_set hsub)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Fin.sum_univ_two]
  have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      (∑ i : Fin 2, ∑' k : Mode3,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re) =
      -(∑ i : Fin 2, ∑' k : Mode3, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) -
      (∑ i : Fin 2, ∑' k : Mode3,
        W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re) :=
    ae_restrict_of_ae_restrict_of_subset hsub hae_split
  have hint_eq : (∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k,
        W k * (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re) =
      -(∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k,
          W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) -
        (∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k,
          W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re) := by
    rw [integral_congr_ae hae_Ioo,
      integral_sub (hvisc_int.mono_set hsub).fun_neg (hconv_int.mono_set hsub), integral_neg]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith

end SpectralEnergyMachinery

section StagesZeroOne

/-- **Cao–Titi Stage 0**: exact conservation of the `k = 0` spatial-mean kinetic energy. -/
theorem peLocalSol_mean_energy_eq {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a) :
    ∀ t ∈ Icc 0 T, ∑ i : Fin 2, ‖a t i 0‖ ^ 2 = ∑ i : Fin 2, ‖a₀ i 0‖ ^ 2 := by
  let W : Mode3 → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hW : ∀ k, 0 ≤ W k := fun k ↦ by dsimp only [W]; split_ifs <;> norm_num
  have hW_le : ∀ k, W k ≤ 1 * modeWeight L₁ L₂ h 3 k := fun k ↦ by
    dsimp only [W]; split_ifs
    · linarith [modeWeight_ge_one (L₁ := L₁) (L₂ := L₂) (h := h) 3 k]
    · linarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k]
  obtain ⟨_, hE, _, _⟩ := peLocalSol_weighted_energy hν₁ hν₂ hν₃ hL₁ hL₂ hh hT zero_le_one
    hsol hW hW_le
  intro t ht
  have hEt := hE t ht
  have htsum_eq : ∀ u : Fin 2 → Mode3 → ℂ,
      (∑ i : Fin 2, ∑' k : Mode3, W k * ‖u i k‖ ^ 2) = ∑ i : Fin 2, ‖u i 0‖ ^ 2 := fun u ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tsum_eq_single (0 : Mode3)]
    · simp [W]
    · intro k hk; simp [W, hk]
  have hvisc_zero : ∀ s : ℝ,
      (∑ i : Fin 2, ∑' k : Mode3, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2) =
        0 := fun s ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [tsum_eq_single (0 : Mode3)]
    · simp [W, anisoViscCoeff_def, modeFreq_def]
    · intro k hk; simp [W, hk]
  have hconv_zero : ∀ s ∈ Ioo 0 t,
      (∑ i : Fin 2, ∑' k : Mode3,
        W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re) = 0 := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have ha3 := hsol.h3 s hsT
    have ha0 : ∀ j : Fin 2, Summable fun m ↦ ‖a s j m‖ ^ 2 := fun j ↦ by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 3) (ha3 j)
    have ha1 : ∀ j : Fin 2, Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖a s j m‖ ^ 2 := fun j ↦
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (by
          rw [modeWeight_def, pow_one]; linarith) (sq_nonneg _))
        (summable_modeWeight_mono (by decide : 1 ≤ 3) (ha3 j))
    have hw0 := (baroclinic_l2_le_freq (L₁ := L₁) (L₂ := L₂) hh ha1).1
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [tsum_eq_single (0 : Mode3)]
    · have hz := convect3DCoeff_zero_eq_zero ha0 hw0 (ha1 i)
        (baroclinic_div3D_eq_zero hh (hsol.div s hsT))
      rw [hz]
      simp [W]
    · intro k hk; simp [W, hk]
  rw [htsum_eq (a t), htsum_eq (a 0), hsol.init,
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ hvisc_zero s,
    setIntegral_congr_fun measurableSet_Ioo hconv_zero,
    integral_zero] at hEt
  linarith

/-- **Cao–Titi Stage 1**: zero-mean `L²` energy balance and uniform-in-`T` `L²(0, T; H¹)`
dissipation bound. -/
theorem peLocalSol_zeroMean_l2_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let E0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
    (∀ t ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a t i k‖ ^ 2) ≤ E0) ∧
    IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
      (Icc 0 T) volume ∧
    (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤
      E0 / (2 * νmin) ∧
    (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
        (if k = 0 then (0 : ℝ) else 1) * ‖a s i k‖ ^ 2) ≤
      E0 / (2 * νmin * poincareFreqSq L₁ L₂ h) := by
  intro νmin E0
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  let W : Mode3 → ℝ := fun k ↦ if k = 0 then 0 else 1
  have hW : ∀ k, 0 ≤ W k := fun k ↦ by dsimp only [W]; split_ifs <;> norm_num
  have hW_le : ∀ k, W k ≤ 1 * modeWeight L₁ L₂ h 3 k := fun k ↦ by
    dsimp only [W]; split_ifs
    · linarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k]
    · linarith [modeWeight_ge_one (L₁ := L₁) (L₂ := L₂) (h := h) 3 k]
  obtain ⟨hcont_W, hE, hvisc_int, _⟩ :=
    peLocalSol_weighted_energy hν₁ hν₂ hν₃ hL₁ hL₂ hh hT zero_le_one hsol hW hW_le
  have h1s_all : ∀ s ∈ Icc 0 T, ∀ i : Fin 2,
      Summable fun m : Mode3 ↦ modeFreqSq L₁ L₂ h m * ‖a s i m‖ ^ 2 := fun s hs i ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right (by rw [modeWeight_def, pow_one]; linarith)
        (sq_nonneg _))
      (summable_modeWeight_mono (by decide : 1 ≤ 3) (hsol.h3 s hs i))
  have hconv_zero : ∀ s ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3,
        W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re) = 0 := fun s hs ↦ by
    have ha3 := hsol.h3 s hs
    have ha2 : ∀ j : Fin 2, Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖a s j m‖ ^ 2 :=
      fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
    have ha0 : ∀ j : Fin 2, Summable fun m ↦ ‖a s j m‖ ^ 2 := fun j ↦ by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 3) (ha3 j)
    have ha1 := h1s_all s hs
    obtain ⟨B, hB_le⟩ := hsol.h3_bdd
    obtain ⟨hw2, _⟩ := baroclinic_h2_le_h3 (L₁ := L₁) (L₂ := L₂) hh ha3 (hB_le s hs)
    have hw0 := (baroclinic_l2_le_freq (L₁ := L₁) (L₂ := L₂) hh ha1).1
    have hdiv := baroclinic_div3D_eq_zero hh (hsol.div s hs)
    have ha_l1 : ∀ j : Fin 2, Summable fun m ↦ ‖a s j m‖ :=
      fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha2 j)
    have hw_l1 : Summable fun m ↦ ‖baroclinicCoeff L₁ L₂ h (a s) m‖ :=
      summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hw2
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz := convect3DCoeff_zero_eq_zero ha0 hw0 (ha1 i) hdiv
    have htsum_all := tsum_convect3DCoeff_re_mul_conj_eq_zero (L₁ := L₁) (L₂ := L₂) (h := h)
      (hsol.herm s hs) (baroclinicCoeff_herm (hsol.herm s hs)) hdiv ha_l1 hw_l1 (ha0 i) (ha1 i)
    have heq_f : (fun k : Mode3 ↦ W k * (convect3DCoeff L₁ L₂ h (a s)
          (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k * starRingEnd ℂ (a s i k)).re) =
        fun k ↦ (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re := by
      ext k; dsimp only [W]; by_cases hk : k = 0
      · subst hk; rw [hz]; simp
      · simp [hk]
    rw [heq_f, htsum_all]
  have hfreq_int_i : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume := fun i ↦ by
    have hmeas_part : ∀ N : ℕ, AEStronglyMeasurable
        (fun s ↦ ∑ k ∈ modeBox N, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
        (volume.restrict (Icc 0 T)) := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        (((hsol.cont i k).norm.pow 2).const_mul _).aestronglyMeasurable measurableSet_Icc
    have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
          atTop (𝓝 (∑' k, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact tendsto_sum_modeBox (h1s_all s hs i)
    refine Integrable.mono' (hsol.h4_int i)
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_part hlim) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs ha4
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦
      mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))]
    refine (h1s_all s hs i).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (ha4 i)
    have hle1 : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k := by
      rw [modeWeight_def, pow_one]; linarith
    exact hle1.trans (by
      rw [modeWeight_def, modeWeight_def]
      exact pow_le_pow_right₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        (by decide : 1 ≤ 4))
  have hfreq_int : IntegrableOn
      (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
      (Icc 0 T) volume := by
    simp_rw [Fin.sum_univ_two]
    exact (hfreq_int_i 0).add (hfreq_int_i 1)
  have hvisc_ge : ∀ s ∈ Icc 0 T,
      (∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) →
      νmin * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤
      ∑ i : Fin 2, ∑' k : Mode3, W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
    intro s hs ha4
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    have hvs : Summable fun k ↦ W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
          (sq_nonneg _))
        (fun k ↦ by
          have h1 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 1 k := by
            rw [anisoViscCoeff_def, modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]
            have h0 : ν₁ ≤ νmax := le_max_left _ _
            have h1' : ν₂ ≤ νmax := (le_max_left _ _).trans (le_max_right _ _)
            have h2' : ν₃ ≤ νmax := (le_max_right _ _).trans (le_max_right _ _)
            nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
              sq_nonneg (modeFreq L₁ L₂ h k 2)]
          have hmw : modeWeight L₁ L₂ h 1 k ≤ modeWeight L₁ L₂ h 4 k := by
            rw [modeWeight_def, modeWeight_def]
            exact pow_le_pow_right₀
              (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) (by decide : 1 ≤ 4)
          have hW1 : W k ≤ 1 := by dsimp only [W]; split_ifs <;> norm_num
          have hνm_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
          have h2 : W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 4 k :=
            (mul_le_mul_of_nonneg_right hW1
              (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k)).trans
              (by rw [one_mul]; exact h1.trans (mul_le_mul_of_nonneg_left hmw hνm_nn))
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖a s i k‖)
          linarith)
        ((ha4 i).mul_left νmax)
    rw [← tsum_mul_left]
    refine ((h1s_all s hs i).mul_left νmin).tsum_le_tsum (fun k ↦ ?_) hvs
    by_cases hk : k = 0
    · subst hk; simp [modeFreqSq_def, modeFreq_def, W]
    · simp only [W, hk, ↓reduceIte, one_mul]
      have hlo : νmin * modeFreqSq L₁ L₂ h k ≤ anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k :=
        min_mul_modeFreqSq_le_anisoViscCoeff L₁ L₂ h k
      have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖a s i k‖)
      linarith
  have hbal : ∀ t ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3, W k * ‖a t i k‖ ^ 2) +
        2 * νmin * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤ E0 := fun t ht ↦ by
    have hEt := hE t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hcz : (∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
        W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        hconv_zero s ⟨hs.1.le, hs.2.le.trans ht.2⟩, integral_zero]
    rw [hcz, hsol.init, mul_zero, sub_zero] at hEt
    have hle_int : νmin * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤
        ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
          W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hfreq_int.mono_set hsub).const_mul νmin)
        (hvisc_int.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae] with s hs ha4
      exact hvisc_ge s ⟨hs.1.le, hs.2.le.trans ht.2⟩ ha4
    dsimp only [E0]
    linarith
  have hT_bal := hbal T ⟨hT, le_rfl⟩
  have hET_nn : 0 ≤ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a T i k‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦ mul_nonneg (hW k) (sq_nonneg _)
  have hint_eq_Icc : (∫ s in Ioo 0 T, ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) =
      ∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
    setIntegral_congr_set Ioo_ae_eq_Icc
  have hfreq_le : (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤ E0 / (2 * νmin) := by
    rw [le_div_iff₀ (by positivity)]
    rw [hint_eq_Icc] at hT_bal
    linarith
  have hpoinc_le : (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a s i k‖ ^ 2) ≤
      E0 / (2 * νmin * poincareFreqSq L₁ L₂ h) := by
    have hP_mul : poincareFreqSq L₁ L₂ h *
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a s i k‖ ^ 2) ≤
        ∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hcont_W.integrableOn_Icc.const_mul _) hfreq_int
        measurableSet_Icc fun s hs ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hWs : Summable fun k ↦ W k * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW k) (sq_nonneg _))
          (fun k ↦ by
            have h1 := mul_le_mul_of_nonneg_right (hW_le k) (sq_nonneg ‖a s i k‖)
            simpa only [one_mul] using h1)
          (hsol.h3 s hs i)
      rw [← tsum_mul_left]
      refine (hWs.mul_left _).tsum_le_tsum (fun k ↦ ?_) (h1s_all s hs i)
      by_cases hk : k = 0
      · subst hk; simp [W, modeFreqSq_def, modeFreq_def]
      · simp only [W, hk, ↓reduceIte, one_mul]
        exact mul_le_mul_of_nonneg_right (poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk) (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity)).mp hfreq_le
    nlinarith
  refine ⟨fun t ht ↦ ?_, hfreq_int, hfreq_le, hpoinc_le⟩
  have hnn_int : 0 ≤ ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
    integral_nonneg fun s ↦ Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦
      mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  nlinarith [hbal t ht]

end StagesZeroOne

section FourierPhysicalBridge

/-- Pointwise linearity of `fourierEval` under addition of `ℓ¹` Fourier series. -/
theorem fourierEval_add {L₁ L₂ h : ℝ} {a b : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ ‖a k‖) (hb : Summable fun k : Mode3 ↦ ‖b k‖)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h (a + b) x = fourierEval L₁ L₂ h a x + fourierEval L₁ L₂ h b x := by
  have hca : Summable fun k ↦ a k * perMode L₁ L₂ h k x :=
    Summable.of_norm_bounded ha fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  have hcb : Summable fun k ↦ b k * perMode L₁ L₂ h k x :=
    Summable.of_norm_bounded hb fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  simp only [fourierEval_def, Pi.add_apply, add_mul, hca.tsum_add hcb, Complex.add_re]

/-- Pointwise linearity of `fourierEval` under subtraction of `ℓ¹` Fourier series. -/
theorem fourierEval_sub {L₁ L₂ h : ℝ} {a b : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ ‖a k‖) (hb : Summable fun k : Mode3 ↦ ‖b k‖)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h (a - b) x = fourierEval L₁ L₂ h a x - fourierEval L₁ L₂ h b x := by
  have hca : Summable fun k ↦ a k * perMode L₁ L₂ h k x :=
    Summable.of_norm_bounded ha fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  have hcb : Summable fun k ↦ b k * perMode L₁ L₂ h k x :=
    Summable.of_norm_bounded hb fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  simp only [fourierEval_def, Pi.sub_apply, sub_mul, hca.tsum_sub hcb, Complex.sub_re]

/-- Pointwise real scalar multiplication of `fourierEval`. -/
theorem fourierEval_const_mul {L₁ L₂ h : ℝ} (c : ℝ) {a : Mode3 → ℂ}
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h (fun k ↦ (c : ℂ) * a k) x = c * fourierEval L₁ L₂ h a x := by
  simp only [fourierEval_def, mul_assoc, tsum_mul_left, Complex.re_ofReal_mul]

/-- Parseval `L²` norm identity for `fourierEval` of a Hermitian `H²` Fourier series. -/
theorem setIntegral_periodicBox_fourierEval_sq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) :
    ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x ^ 2 =
      boxVolume L₁ L₂ h * ∑' k : Mode3, ‖a k‖ ^ 2 := by
  obtain ⟨_, hcont, _, hfc⟩ := fourierEval_props hL₁ hL₂ hh le_rfl ha_herm ha2
  have hlp : MemLp (fourierEval L₁ L₂ h a) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
      (integrableOn_periodicBox_of_continuous (hcont.pow 2))
  rw [setIntegral_sq_eq_fourierHkSq_zero hL₁ hL₂ hh hlp, fourierHkSq_def]
  simp only [modeWeight_def, pow_zero, one_mul, hfc]

/-- Parseval `L²` inner product identity for `fourierEval` of two Hermitian `H²` Fourier series. -/
theorem setIntegral_periodicBox_fourierEval_mul {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a b : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (hb_herm : ∀ k, b (-k) = starRingEnd ℂ (b k))
    (ha2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2)
    (hb2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) :
    ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x =
      boxVolume L₁ L₂ h * ∑' k : Mode3, (a k * starRingEnd ℂ (b k)).re := by
  obtain ⟨_, hca, _, hfca⟩ := fourierEval_props hL₁ hL₂ hh le_rfl ha_herm ha2
  obtain ⟨_, hcb, _, hfcb⟩ := fourierEval_props hL₁ hL₂ hh le_rfl hb_herm hb2
  have hlpa : MemLp (fourierEval L₁ L₂ h a) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memLp_two_iff_integrable_sq hca.aestronglyMeasurable).mpr
      (integrableOn_periodicBox_of_continuous (hca.pow 2))
  have hlpb : MemLp (fourierEval L₁ L₂ h b) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memLp_two_iff_integrable_sq hcb.aestronglyMeasurable).mpr
      (integrableOn_periodicBox_of_continuous (hcb.pow 2))
  rw [setIntegral_mul_eq_tsum_perFourierCoeff hL₁ hL₂ hh hlpa hlpb]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [hfca k, hfcb k]
  have hconj : (starRingEnd ℂ (a k) * b k).re = (a k * starRingEnd ℂ (b k)).re := by
    have h1 := Complex.conj_re (a k * starRingEnd ℂ (b k))
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    exact h1
  exact hconj

/-- Pointwise evaluation of `convect3DCoeff` equals the physical-space 3D convection product. -/
theorem fourierEval_convect3DCoeff {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hg_herm : ∀ k, g (-k) = starRingEnd ℂ (g k))
    (huh2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3_2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (hg3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h (convect3DCoeff L₁ L₂ h uh u3 g) x =
      fourierEval L₁ L₂ h (uh 0) x * fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 g) x +
      fourierEval L₁ L₂ h (uh 1) x * fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1 g) x +
      fourierEval L₁ L₂ h u3 x * fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 g) x := by
  have hd2 : ∀ j : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
      ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_fourierDerivCoeff (s := 2) j hg3
  have hd_l1 : ∀ j : Fin 3, Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j g k‖ :=
    fun j ↦ summable_norm_fourierDerivCoeff_of_h3 hL₁ hL₂ hh j hg3
  have huh_l1 : ∀ i : Fin 2, Summable fun k ↦ ‖uh i k‖ :=
    fun i ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (huh2 i)
  have hu3_l1 : Summable fun k ↦ ‖u3 k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hu3_2
  have hc0 : Summable fun k ↦ ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (huh2 0) (hd2 0)).1
  have hc1 : Summable fun k ↦ ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (huh2 1) (hd2 1)).1
  have hc2 : Summable fun k ↦ ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh hu3_2 (hd2 2)).1
  have hdef : convect3DCoeff L₁ L₂ h uh u3 g =
      (fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) +
        fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g)) +
      fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) := by
    ext k; exact convect3DCoeff_def L₁ L₂ h uh u3 g k
  have hc01 : Summable fun k ↦
      ‖(fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) +
        fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g)) k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_add_le _ _) (hc0.add hc1)
  rw [hdef, fourierEval_add hc01 hc2 x, fourierEval_add hc0 hc1 x,
    ← fourierEval_mul (huh_herm 0) (fourierDerivCoeff_herm 0 hg_herm) (huh_l1 0) (hd_l1 0) x,
    ← fourierEval_mul (huh_herm 1) (fourierDerivCoeff_herm 1 hg_herm) (huh_l1 1) (hd_l1 1) x,
    ← fourierEval_mul hu3_herm (fourierDerivCoeff_herm 2 hg_herm) hu3_l1 (hd_l1 2) x]

/-- Vertical integral of a single periodic mode `perMode L₁ L₂ h k` over `(-h, h)`:
equals `2h * perMode k (slabJoin y 0)` if `k₂ = 0` and `0` if `k₂ ≠ 0`. -/
private lemma integral_Ioo_perMode_vert {L₁ L₂ h : ℝ} (hh : 0 < h) (k : Mode3)
    (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ∫ z' in Ioo (-h) h, perMode L₁ L₂ h k (slabJoin y z') =
      (if k 2 = 0 then ((2 * h : ℝ) : ℂ) * perMode L₁ L₂ h k (slabJoin y z) else 0) := by
  let θ : ℂ := Complex.I *
    ((modeFreq L₁ L₂ h k 0 * y 0 + modeFreq L₁ L₂ h k 1 * y 1 : ℝ) : ℂ)
  have hfac : ∀ z' : ℝ, perMode L₁ L₂ h k (slabJoin y z') =
      Complex.exp θ * Complex.exp (Complex.I * ((modeFreq L₁ L₂ h k 2 * z' : ℝ) : ℂ)) :=
    fun z' ↦ by
      change Complex.exp (Complex.I *
        ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * (slabJoin y z') j : ℝ) : ℂ)) = _
      rw [Fin.sum_univ_three, slabJoin_apply_zero, slabJoin_apply_one,
        slabJoin_apply_two, Complex.ofReal_add, mul_add, Complex.exp_add]
  simp_rw [hfac, integral_const_mul]
  by_cases hk : k 2 = 0
  · simp only [hk, ↓reduceIte]
    have hξ : modeFreq L₁ L₂ h k 2 = 0 := by rw [modeFreq_two, hk]; simp
    simp only [hξ, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ h - -h), Complex.real_smul]
    have h2h : ((h - -h : ℝ) : ℂ) = ((2 * h : ℝ) : ℂ) := by push_cast; ring
    rw [h2h, mul_one, mul_one, mul_comm]
  · simp only [hk, ↓reduceIte]
    have hξ_ne : modeFreq L₁ L₂ h k 2 ≠ 0 := by
      rw [modeFreq_two]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)) hh.ne'
    let c : ℂ := Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ_ne)
    let F : ℝ → ℂ := fun z' ↦ c⁻¹ * Complex.exp (c * (z' : ℂ))
    have hderiv : ∀ z' ∈ uIcc (-h) h, HasDerivAt F (Complex.exp (c * (z' : ℂ))) z' :=
      fun z' _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c z' := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
            (Complex.ofRealCLM.hasDerivAt (x := z')).const_mul c
        have h2 := (h1.cexp).const_mul c⁻¹
        simpa only [F, mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne,
          one_mul] using h2
    have hcont : Continuous fun z' : ℝ ↦ Complex.exp (c * (z' : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint : ∫ z' in Ioo (-h) h, Complex.exp (c * (z' : ℂ)) = F h - F (-h) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-h) h)]
    have hrew : (fun z' : ℝ ↦ Complex.exp (Complex.I * ((modeFreq L₁ L₂ h k 2 * z' : ℝ) : ℂ))) =
        fun z' : ℝ ↦ Complex.exp (c * (z' : ℂ)) := by
      ext z'; dsimp only [c]; push_cast; ring_nf
    have hper : F h = F (-h) := by
      dsimp only [F]
      congr 1
      have hdiff : c * (h : ℂ) = c * ((-h : ℝ) : ℂ) + (k 2 : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        rw [modeFreq_two]
        push_cast
        field_simp [hh.ne']
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hrew, hint, hper, sub_self, mul_zero]

/-- Evaluating the barotropic part (`k₂ = 0`) of an `ℓ¹` Fourier series equals the vertical
average `(2h)⁻¹ ∫_{-h}^h fourierEval a (y, z') dz'`. -/
theorem fourierEval_barotropic_eq_vertAvg {L₁ L₂ h : ℝ} (hh : 0 < h) {a : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ ‖a k‖) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    fourierEval L₁ L₂ h (fun k ↦ if k 2 = 0 then a k else 0) (slabJoin y z) =
      (2 * h)⁻¹ * ∫ z' in Ioo (-h) h, fourierEval L₁ L₂ h a (slabJoin y z') := by
  let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
  have hterm_cont : ∀ k : Mode3,
      Continuous fun z' : ℝ ↦ a k * perMode L₁ L₂ h k (slabJoin y z') := fun k ↦
    continuous_const.mul ((contDiff_perMode k).continuous.comp
      (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id)))
  have hterm_int : ∀ k : Mode3, Integrable (fun z' ↦ a k * perMode L₁ L₂ h k (slabJoin y z')) μz :=
    fun k ↦ (hterm_cont k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have htsum_norm : Summable fun k : Mode3 ↦
      ∫ z', ‖a k * perMode L₁ L₂ h k (slabJoin y z')‖ ∂μz := by
    have hval : ∀ k : Mode3,
        ∫ z', ‖a k * perMode L₁ L₂ h k (slabJoin y z')‖ ∂μz = (2 * h) * ‖a k‖ := fun k ↦ by
      simp_rw [norm_mul, norm_perMode, mul_one]
      rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ h - -h)]
      ring
    simp_rw [hval]
    exact ha.mul_left (2 * h)
  have hswap := integral_tsum_of_summable_integral_norm hterm_int htsum_norm
  have hre_swap : ∫ z' in Ioo (-h) h, fourierEval L₁ L₂ h a (slabJoin y z') =
      (∫ z' in Ioo (-h) h, ∑' k : Mode3, a k * perMode L₁ L₂ h k (slabJoin y z')).re := by
    have hcont_sum : Continuous fun z' : ℝ ↦ ∑' k : Mode3,
        a k * perMode L₁ L₂ h k (slabJoin y z') :=
      continuous_tsum hterm_cont ha fun k z' ↦ by rw [norm_mul, norm_perMode, mul_one]
    have hint_sum : Integrable
        (fun z' ↦ ∑' k : Mode3, a k * perMode L₁ L₂ h k (slabJoin y z')) μz :=
      hcont_sum.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sum
    simpa only [μz, Complex.reCLM_apply, fourierEval_def] using hcomm
  rw [hre_swap, ← hswap]
  have hterm_eq : ∀ k : Mode3,
      (∫ z', a k * perMode L₁ L₂ h k (slabJoin y z') ∂μz) =
        ((2 * h : ℝ) : ℂ) * ((if k 2 = 0 then a k else 0) * perMode L₁ L₂ h k (slabJoin y z)) :=
    fun k ↦ by
      dsimp only [μz]
      rw [integral_const_mul, integral_Ioo_perMode_vert hh k y z]
      split_ifs <;> ring
  simp_rw [hterm_eq, tsum_mul_left, Complex.re_ofReal_mul, fourierEval_def]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end FourierPhysicalBridge

end TauCeti.PDE

