module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPELocal

/-!
# Spectral Bilinearity and Local Strong Solution Predicate for the 3D Periodic PE

This module provides bilinear identities for the spectral baroclinic vertical velocity and
3D convective operator, reusable $H^2$/$H^3$ baroclinic spectral bounds, the barotropic-projected
spectral right-hand side `peModalRHS`, and the local spectral strong solution predicate
`IsSpectralPELocalSol` together with its time-gluing lemma `IsSpectralPELocalSol.append`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section SpectralBilinearity

theorem baroclinicCoeff_add (L₁ L₂ h : ℝ) (a b : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h (a + b) k =
      baroclinicCoeff L₁ L₂ h a k + baroclinicCoeff L₁ L₂ h b k := by
  simp only [baroclinicCoeff_def, Pi.add_apply]
  split_ifs <;> ring

theorem baroclinicCoeff_sub (L₁ L₂ h : ℝ) (a b : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h (a - b) k =
      baroclinicCoeff L₁ L₂ h a k - baroclinicCoeff L₁ L₂ h b k := by
  simp only [baroclinicCoeff_def, Pi.sub_apply]
  split_ifs <;> ring

theorem baroclinic_div3D_eq_zero {L₁ L₂ h : ℝ} (hh : 0 < h) {a : Fin 2 → Mode3 → ℂ}
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (k : Mode3) :
    (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * baroclinicCoeff L₁ L₂ h a k = 0 := by
  rw [baroclinicCoeff_def]
  by_cases hk : k 2 = 0
  · simp only [hk, ↓reduceIte, mul_zero, add_zero]
    exact hdiv k hk
  · simp only [hk, ↓reduceIte]
    have hξ2 : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, modeFreq_two]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)) hh.ne'
    field_simp [hξ2]
    ring

theorem summable_mul_sub_of_l2 {a b : Mode3 → ℂ}
    (ha : Summable fun m ↦ ‖a m‖ ^ 2) (hb : Summable fun m ↦ ‖b m‖ ^ 2) (k : Mode3) :
    Summable fun m : Mode3 ↦ a m * b (k - m) := by
  have hb_shift : Summable fun m : Mode3 ↦ ‖b (k - m)‖ ^ 2 := by
    let e : Mode3 ≃ Mode3 :=
      { toFun := fun m ↦ k - m, invFun := fun m ↦ k - m,
        left_inv := fun m ↦ sub_sub_cancel k m, right_inv := fun m ↦ sub_sub_cancel k m }
    exact hb.comp_injective e.injective
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((ha.add hb_shift).mul_left (1 / 2))
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a m‖ - ‖b (k - m)‖)]

theorem fourierConv_add_left {a₁ a₂ b : Mode3 → ℂ}
    (ha₁ : Summable fun m ↦ ‖a₁ m‖ ^ 2) (ha₂ : Summable fun m ↦ ‖a₂ m‖ ^ 2)
    (hb : Summable fun m ↦ ‖b m‖ ^ 2) (k : Mode3) :
    fourierConv (a₁ + a₂) b k = fourierConv a₁ b k + fourierConv a₂ b k := by
  simp only [fourierConv_def, Pi.add_apply, add_mul]
  exact (summable_mul_sub_of_l2 ha₁ hb k).tsum_add (summable_mul_sub_of_l2 ha₂ hb k)

theorem fourierConv_add_right {a b₁ b₂ : Mode3 → ℂ}
    (ha : Summable fun m ↦ ‖a m‖ ^ 2) (hb₁ : Summable fun m ↦ ‖b₁ m‖ ^ 2)
    (hb₂ : Summable fun m ↦ ‖b₂ m‖ ^ 2) (k : Mode3) :
    fourierConv a (b₁ + b₂) k = fourierConv a b₁ k + fourierConv a b₂ k := by
  simp only [fourierConv_def, Pi.add_apply, mul_add]
  exact (summable_mul_sub_of_l2 ha hb₁ k).tsum_add (summable_mul_sub_of_l2 ha hb₂ k)

theorem fourierDerivCoeff_add (L₁ L₂ h : ℝ) (j : Fin 3) (g₁ g₂ : Mode3 → ℂ)
    (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h j (g₁ + g₂) k =
      fourierDerivCoeff L₁ L₂ h j g₁ k + fourierDerivCoeff L₁ L₂ h j g₂ k := by
  simp only [fourierDerivCoeff_def, Pi.add_apply]; ring

theorem fourierDerivCoeff_sub (L₁ L₂ h : ℝ) (j : Fin 3) (g₁ g₂ : Mode3 → ℂ)
    (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h j (g₁ - g₂) k =
      fourierDerivCoeff L₁ L₂ h j g₁ k - fourierDerivCoeff L₁ L₂ h j g₂ k := by
  simp only [fourierDerivCoeff_def, Pi.sub_apply]; ring

private lemma summable_fourierDerivCoeff_l2 {L₁ L₂ h : ℝ} (j : Fin 3) {g : Mode3 → ℂ}
    (hg : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2) :
    Summable fun m ↦ ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hg
  rw [norm_fourierDerivCoeff, mul_pow, sq_abs, modeFreqSq_def]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)

theorem convect3DCoeff_add_vel {L₁ L₂ h : ℝ} {uh₁ uh₂ : Fin 2 → Mode3 → ℂ}
    {u3₁ u3₂ g : Mode3 → ℂ}
    (huh₁ : ∀ i, Summable fun m ↦ ‖uh₁ i m‖ ^ 2)
    (huh₂ : ∀ i, Summable fun m ↦ ‖uh₂ i m‖ ^ 2)
    (hu3₁ : Summable fun m ↦ ‖u3₁ m‖ ^ 2) (hu3₂ : Summable fun m ↦ ‖u3₂ m‖ ^ 2)
    (hg : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2) (k : Mode3) :
    convect3DCoeff L₁ L₂ h (uh₁ + uh₂) (u3₁ + u3₂) g k =
      convect3DCoeff L₁ L₂ h uh₁ u3₁ g k + convect3DCoeff L₁ L₂ h uh₂ u3₂ g k := by
  simp only [convect3DCoeff_def, Pi.add_apply]
  have hd0 := summable_fourierDerivCoeff_l2 0 hg
  have hd1 := summable_fourierDerivCoeff_l2 1 hg
  have hd2 := summable_fourierDerivCoeff_l2 2 hg
  rw [fourierConv_add_left (huh₁ 0) (huh₂ 0) hd0,
    fourierConv_add_left (huh₁ 1) (huh₂ 1) hd1,
    fourierConv_add_left hu3₁ hu3₂ hd2]
  ring

theorem convect3DCoeff_add_right {L₁ L₂ h : ℝ} {uh : Fin 2 → Mode3 → ℂ}
    {u3 g₁ g₂ : Mode3 → ℂ}
    (huh : ∀ i, Summable fun m ↦ ‖uh i m‖ ^ 2) (hu3 : Summable fun m ↦ ‖u3 m‖ ^ 2)
    (hg₁ : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖g₁ m‖ ^ 2)
    (hg₂ : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖g₂ m‖ ^ 2) (k : Mode3) :
    convect3DCoeff L₁ L₂ h uh u3 (g₁ + g₂) k =
      convect3DCoeff L₁ L₂ h uh u3 g₁ k + convect3DCoeff L₁ L₂ h uh u3 g₂ k := by
  simp only [convect3DCoeff_def]
  have hf : ∀ j : Fin 3, fourierDerivCoeff L₁ L₂ h j (g₁ + g₂) =
      fourierDerivCoeff L₁ L₂ h j g₁ + fourierDerivCoeff L₁ L₂ h j g₂ := fun j ↦
    funext fun m ↦ fourierDerivCoeff_add L₁ L₂ h j g₁ g₂ m
  rw [hf 0, hf 1, hf 2,
    fourierConv_add_right (huh 0) (summable_fourierDerivCoeff_l2 0 hg₁)
      (summable_fourierDerivCoeff_l2 0 hg₂),
    fourierConv_add_right (huh 1) (summable_fourierDerivCoeff_l2 1 hg₁)
      (summable_fourierDerivCoeff_l2 1 hg₂),
    fourierConv_add_right hu3 (summable_fourierDerivCoeff_l2 2 hg₁)
      (summable_fourierDerivCoeff_l2 2 hg₂)]
  ring

theorem baroclinic_l2_le_freq {L₁ L₂ h : ℝ} (hh : 0 < h) {u : Fin 2 → Mode3 → ℂ}
    (hf : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖u i k‖ ^ 2) :
    Summable (fun k : Mode3 ↦ ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ∧
      (∑' k : Mode3, ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ≤
        h ^ 2 * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖u i k‖ ^ 2) := by
  have hdom := ((hf 0).add (hf 1)).mul_left (h ^ 2)
  have hpt : ∀ k : Mode3, ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 ≤
      h ^ 2 * (modeFreqSq L₁ L₂ h k * ‖u 0 k‖ ^ 2 + modeFreqSq L₁ L₂ h k * ‖u 1 k‖ ^ 2) :=
    fun k ↦ by
      have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh u k
      linarith
  have hs : Summable fun k : Mode3 ↦ ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
  refine ⟨hs, ?_⟩
  calc ∑' k : Mode3, ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2
      ≤ ∑' k : Mode3,
          h ^ 2 * (modeFreqSq L₁ L₂ h k * ‖u 0 k‖ ^ 2 + modeFreqSq L₁ L₂ h k * ‖u 1 k‖ ^ 2) :=
        hs.tsum_le_tsum hpt hdom
    _ = h ^ 2 * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖u i k‖ ^ 2) := by
        rw [tsum_mul_left, (hf 0).tsum_add (hf 1), Fin.sum_univ_two]

theorem baroclinic_h2_le_h3 {L₁ L₂ h B : ℝ} (hh : 0 < h) {u : Fin 2 → Mode3 → ℂ}
    (hs3 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2)
    (hE3 : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2) ≤ B) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u 1 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ≤
        (1 + h ^ 2) * B := by
  have hs2 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hs3 i)
  have h23 : ∀ i : Fin 2,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2) ≤
        ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2 := fun i ↦
    (hs2 i).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (modeWeight_mono_order (by decide : 2 ≤ 3) k) (sq_nonneg _)) (hs3 i)
  have hdom := ((hs3 0).add (hs3 1)).mul_left (h ^ 2)
  have hpt : ∀ k : Mode3,
      modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 ≤
        h ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖u 0 k‖ ^ 2 +
          modeWeight L₁ L₂ h 3 k * ‖u 1 k‖ ^ 2) := fun k ↦ by
    have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh u k
    have hmw3 : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
      have heq : modeWeight L₁ L₂ h 3 k =
          modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
        rw [modeWeight_def, modeWeight_def, pow_succ]
      nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]
    have h1 := mul_le_mul_of_nonneg_left hb
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    have h2 := mul_le_mul_of_nonneg_right hmw3
      (show 0 ≤ ‖u 0 k‖ ^ 2 + ‖u 1 k‖ ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    nlinarith
  have hws : Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) hpt hdom
  have hw_le : (∑' k : Mode3,
      modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ≤ h ^ 2 * B := by
    calc _ ≤ ∑' k : Mode3, h ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖u 0 k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖u 1 k‖ ^ 2) := hws.tsum_le_tsum hpt hdom
      _ = h ^ 2 * (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2) := by
          rw [tsum_mul_left, (hs3 0).tsum_add (hs3 1), Fin.sum_univ_two]
      _ ≤ h ^ 2 * B := mul_le_mul_of_nonneg_left hE3 (sq_nonneg h)
  rw [Fin.sum_univ_two] at hE3
  exact ⟨hws, by nlinarith [h23 0, h23 1]⟩

end SpectralBilinearity

section SpectralPELocalDef

/-- Barotropic-projected spectral right-hand side of the 3D viscous periodic primitive
equations. -/
def peModalRHS (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (a : Fin 2 → Mode3 → ℂ) (i : Fin 2)
    (k : Mode3) : ℂ :=
  leray2D L₁ L₂ h k (fun j ↦
    -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k -
      convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k) i

@[simp] theorem peModalRHS_def (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (a : Fin 2 → Mode3 → ℂ) (i : Fin 2)
    (k : Mode3) :
    peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k =
      leray2D L₁ L₂ h k (fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k -
          convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k) i := rfl

theorem peGalerkinField_eq_peModalRHS {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} {N : ℕ} {x : PEState N}
    (hcl : ballRetract R x = x) (i : Fin 2) (k : ModeBoxSub N) :
    peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N x i k =
      peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (peEmbed N x) i k.1 := by
  rw [peGalerkinField_def, Pi.sub_apply, Pi.sub_apply, hcl, peLinear_apply, peBilin_apply,
    peModalRHS_def, ← leray2D_sub]
  congr 1; ext j
  rw [Pi.sub_apply, peEmbed_apply_of_mem x j k.2]

/-- Spectral local strong solution of the 3D viscous periodic primitive equations on `[0, T]`. -/
structure IsSpectralPELocalSol (ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ)
    (a₀ : Fin 2 → Mode3 → ℂ) (a : ℝ → Fin 2 → Mode3 → ℂ) : Prop where
  init : a 0 = a₀
  herm : ∀ t ∈ Icc 0 T, ∀ i k, a t i (-k) = starRingEnd ℂ (a t i k)
  even : ∀ t ∈ Icc 0 T, ∀ i k, a t i (modeVertReflect k) = a t i k
  div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, k 2 = 0 →
    (modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k = 0
  cont : ∀ i k, ContinuousOn (fun t ↦ a t i k) (Icc 0 T)
  h3 : ∀ t ∈ Icc 0 T, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2
  h3_bdd : ∃ B, ∀ t ∈ Icc 0 T,
    (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ B
  h4_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖a t i k‖ ^ 2
  h4_int : ∀ i,
    IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a t i k‖ ^ 2)
      (Icc 0 T) volume
  rhs_int : ∀ i k,
    IntegrableOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k) (Icc 0 T) volume
  eq_int : ∀ t ∈ Icc 0 T, ∀ i k,
    a t i k = a₀ i k + ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k

theorem IsSpectralPELocalSol.at_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a) : a 0 = a₀ := hsol.init

private lemma integrableOn_comp_sub_Icc {E : Type*} [NormedAddCommGroup E]
    {T₁ T₂ : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc 0 T₂) volume) :
    IntegrableOn (fun s ↦ f (s - T₁)) (Icc T₁ (T₁ + T₂)) volume := by
  have hcomp := (measurePreserving_add_right volume (-T₁)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (-T₁)).measurableEmbedding |>.mpr hf
  have hpre : (fun x : ℝ ↦ x + -T₁) ⁻¹' Icc 0 T₂ = Icc T₁ (T₁ + T₂) := by
    ext s; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre] at hcomp
  exact hcomp.congr_fun (fun s _ ↦ by simp [sub_eq_add_neg]) measurableSet_Icc

/-- Glue two consecutive spectral local PE solutions on `[0, T₁]` and `[0, T₂]` into one on
`[0, T₁ + T₂]`. -/
theorem IsSpectralPELocalSol.append {ν₁ ν₂ ν₃ γ L₁ L₂ h T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {a₀ : Fin 2 → Mode3 → ℂ} {a b : ℝ → Fin 2 → Mode3 → ℂ}
    (ha : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T₁ a₀ a)
    (hb : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T₂ (a T₁) b) :
    IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h (T₁ + T₂) a₀
      (fun t ↦ if t ≤ T₁ then a t else b (t - T₁)) := by
  let c : ℝ → Fin 2 → Mode3 → ℂ := fun t ↦ if t ≤ T₁ then a t else b (t - T₁)
  change IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h (T₁ + T₂) a₀ c
  have hc_le : ∀ t, t ≤ T₁ → c t = a t := fun t ht ↦ by simp only [c, ht, ↓reduceIte]
  have hc_ge : ∀ t, T₁ ≤ t → c t = b (t - T₁) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · simp only [c, le_refl, ↓reduceIte, sub_self, hb.init]
    · simp only [c, not_le.mpr hlt, ↓reduceIte]
  have hunion : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) :=
    (Icc_union_Icc_eq_Icc hT₁ (by linarith)).symm
  refine ⟨by rw [hc_le 0 hT₁, ha.init], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i k
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact ha.herm t ⟨ht.1, hle⟩ i k
    · have hge := (not_le.mp hle).le
      rw [hc_ge t hge]; exact hb.herm (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ i k
  · intro t ht i k
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact ha.even t ⟨ht.1, hle⟩ i k
    · have hge := (not_le.mp hle).le
      rw [hc_ge t hge]; exact hb.even (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ i k
  · intro t ht k hk
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact ha.div t ⟨ht.1, hle⟩ k hk
    · have hge := (not_le.mp hle).le
      rw [hc_ge t hge]; exact hb.div (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ k hk
  · intro i k
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (ha.cont i k).congr fun t ht ↦ by rw [hc_le t ht.2]
    · have hcomp : ContinuousOn (fun t ↦ b (t - T₁) i k) (Icc T₁ (T₁ + T₂)) :=
        (hb.cont i k).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hcomp.congr fun t ht ↦ by rw [hc_ge t ht.1]
  · intro t ht i
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact ha.h3 t ⟨ht.1, hle⟩ i
    · have hge := (not_le.mp hle).le
      rw [hc_ge t hge]; exact hb.h3 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ i
  · obtain ⟨B₁, hB₁⟩ := ha.h3_bdd
    obtain ⟨B₂, hB₂⟩ := hb.h3_bdd
    refine ⟨max B₁ B₂, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]; exact (hB₁ t ⟨ht.1, hle⟩).trans (le_max_left _ _)
    · have hge := (not_le.mp hle).le
      rw [hc_ge t hge]
      exact (hB₂ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩).trans (le_max_right _ _)
  · rw [hunion, ae_restrict_iff' (measurableSet_Icc.union measurableSet_Icc)]
    have h1 : ∀ᵐ t, t ∈ Icc 0 T₁ →
        ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖c t i k‖ ^ 2 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp ha.h4_ae] with t ht hmem
      rw [hc_le t hmem.2]; exact ht hmem
    have h2 : ∀ᵐ t, t ∈ Icc T₁ (T₁ + T₂) →
        ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖c t i k‖ ^ 2 := by
      have hmp := (measurePreserving_add_right volume (-T₁)).quasiMeasurePreserving
      have hpull := hmp.ae ((ae_restrict_iff' measurableSet_Icc).mp hb.h4_ae)
      filter_upwards [hpull] with t ht hmem
      rw [hc_ge t hmem.1]
      have hsub : t + -T₁ = t - T₁ := (sub_eq_add_neg t T₁).symm
      rw [← hsub]
      exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    filter_upwards [h1, h2] with t ht1 ht2 hmem
    rcases hmem with hmem | hmem
    · exact ht1 hmem
    · exact ht2 hmem
  · intro i
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact (ha.h4_int i).congr_fun (fun t ht ↦ by rw [hc_le t ht.2]) measurableSet_Icc
    · exact (integrableOn_comp_sub_Icc (hb.h4_int i)).congr_fun
        (fun t ht ↦ by rw [hc_ge t ht.1]) measurableSet_Icc
  · intro i k
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact (ha.rhs_int i k).congr_fun (fun t ht ↦ by rw [hc_le t ht.2]) measurableSet_Icc
    · exact (integrableOn_comp_sub_Icc (hb.rhs_int i k)).congr_fun
        (fun t ht ↦ by rw [hc_ge t ht.1]) measurableSet_Icc
  · intro t ht i k
    by_cases hle : t ≤ T₁
    · rw [hc_le t hle]
      have hcongr : (∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (c s) i k) =
          ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hc_le s (hs.2.le.trans hle)]
      rw [hcongr]; exact ha.eq_int t ⟨ht.1, hle⟩ i k
    · have hlt : T₁ < t := not_le.mp hle
      rw [hc_ge t hlt.le, hb.eq_int (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ i k,
        ha.eq_int T₁ ⟨hT₁, le_rfl⟩ i k]
      have hi2 : (∫ s in Ioo T₁ t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (c s) i k) =
          ∫ s in Ioo 0 (t - T₁), peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (b s) i k := by
        have hcon : (∫ s in Ioo T₁ t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (c s) i k) =
            ∫ s in Ioo T₁ t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (b (s - T₁)) i k :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hc_ge s hs.1.le]
        rw [hcon, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hlt.le,
          ← intervalIntegral.integral_of_le (show 0 ≤ t - T₁ by linarith),
          intervalIntegral.integral_comp_sub_right
            (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (b s) i k) T₁]
        simp
      rcases hT₁.eq_or_lt with rfl | hT₁_pos
      · simp only [Ioo_self, setIntegral_empty, add_zero, sub_zero] at hi2 ⊢
        rw [hi2]
      · have hsplit : Ioo 0 t = Ioo 0 T₁ ∪ Ico T₁ t :=
          (Ioo_union_Ico_eq_Ioo hT₁_pos hlt.le).symm
        have hdisj : Disjoint (Ioo 0 T₁) (Ico T₁ t) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
        have hint1 : IntegrableOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (c s) i k)
            (Ioo 0 T₁) volume :=
          ((ha.rhs_int i k).congr_fun (fun s hs ↦ by rw [hc_le s hs.2]) measurableSet_Icc).mono_set
            Ioo_subset_Icc_self
        have hint2 : IntegrableOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (c s) i k)
            (Ico T₁ t) volume :=
          ((integrableOn_comp_sub_Icc (hb.rhs_int i k)).congr_fun (fun s hs ↦ by rw [hc_ge s hs.1])
            measurableSet_Icc).mono_set fun s hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩
        rw [hsplit, setIntegral_union hdisj measurableSet_Ico hint1 hint2,
          integral_Ico_eq_integral_Ioo]
        have hi1 : (∫ s in Ioo 0 T₁, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (c s) i k) =
            ∫ s in Ioo 0 T₁, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hc_le s hs.2.le]
        rw [hi1, hi2, add_assoc]

end SpectralPELocalDef

end TauCeti.PDE
