module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicRegularity

/-!
# Pointwise Gradient and $H^1$ Convection Bounds for 3D $\varepsilon$-Anisotropic NS

This module proves the pointwise spectral/physical convection estimates used in the four-stage
Cao–Titi $u_3$-regularity cascade (`AnisotropicCascade`):
* `aniso_horizGrad_convect_bound` (Stage 1: exact 2D horizontal algebraic identity with
  $\mathrm{tr}(\nabla_h \mathbf{u}_h) = -\partial_z u_3$),
* `aniso_vertGrad_convect_bound` (Stage 2: $H^1 \times H^1 \to L^2$ product bound for
  $\partial_z \mathbf{u}_h \cdot \nabla_h \mathbf{u}_h \cdot \partial_z \mathbf{u}_h$),
* `aniso_convect_h1_bound_h2` (Stage 3: linear-in-$E_2$ bound on
  $\|(\mathbf{u}\cdot\nabla)\mathbf{u}\|_{H^1}^2$).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology PaperLib.Analysis.PDE
open scoped BigOperators ENNReal

section AnisoCascadePointwise

/-- Horizontal squared Fourier frequency $\xi_0(k)^2 + \xi_1(k)^2$. -/
def anisoHorizFreqSq (L₁ L₂ h : ℝ) (k : Mode3) : ℝ :=
  modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2

/-- Definitional unfolding lemma for `anisoHorizFreqSq`. -/
@[simp, grind =] theorem anisoHorizFreqSq_def (L₁ L₂ h : ℝ) (k : Mode3) :
    anisoHorizFreqSq L₁ L₂ h k = modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 := rfl

/-- `anisoHorizFreqSq` is non-negative. -/
theorem anisoHorizFreqSq_nonneg (L₁ L₂ h : ℝ) (k : Mode3) :
    0 ≤ anisoHorizFreqSq L₁ L₂ h k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Decomposition of full squared frequency into horizontal and vertical parts. -/
theorem anisoHorizFreqSq_add_vert (L₁ L₂ h : ℝ) (k : Mode3) :
    anisoHorizFreqSq L₁ L₂ h k + modeFreq L₁ L₂ h k 2 ^ 2 = modeFreqSq L₁ L₂ h k := by
  simp only [anisoHorizFreqSq_def, modeFreqSq_def, Fin.sum_univ_three]

/-- Squared frequency is bounded by the second-order mode weight. -/
theorem modeFreqSq_le_modeWeight_two (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 2 k := by
  have hmf := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
  rw [modeWeight_def]; nlinarith

/-- Horizontal squared frequency is bounded by the second-order mode weight. -/
theorem anisoHorizFreqSq_le_modeWeight_two (L₁ L₂ h : ℝ) (k : Mode3) :
    anisoHorizFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 2 k := by
  have h1 : anisoHorizFreqSq L₁ L₂ h k ≤ modeFreqSq L₁ L₂ h k := by
    linarith [anisoHorizFreqSq_add_vert L₁ L₂ h k, sq_nonneg (modeFreq L₁ L₂ h k 2)]
  exact h1.trans (modeFreqSq_le_modeWeight_two L₁ L₂ h k)

/-- Vertical squared frequency is bounded by the second-order mode weight. -/
theorem vertFreqSq_le_modeWeight_two (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreq L₁ L₂ h k 2 ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
  have h1 : modeFreq L₁ L₂ h k 2 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    linarith [anisoHorizFreqSq_add_vert L₁ L₂ h k, anisoHorizFreqSq_nonneg L₁ L₂ h k]
  exact h1.trans (modeFreqSq_le_modeWeight_two L₁ L₂ h k)

private lemma modeFreq_sq_le_modeFreqSq (L₁ L₂ h : ℝ) (k : Mode3) (r : Fin 3) :
    modeFreq L₁ L₂ h k r ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
  rw [modeFreqSq_def]
  exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (modeFreq L₁ L₂ h k m)) (Finset.mem_univ r)

private lemma anisoHorizFreqSq_mul_modeFreqSq_le (L₁ L₂ h : ℝ) (k : Mode3) :
    anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
  have h1 := mul_le_mul_of_nonneg_right (anisoHorizFreqSq_le_modeWeight_two L₁ L₂ h k)
    (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
  have h2 := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
  linarith only [h1, h2]

private lemma vertFreqSq_mul_modeFreqSq_le (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
  have h1 := mul_le_mul_of_nonneg_right (vertFreqSq_le_modeWeight_two L₁ L₂ h k)
    (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
  have h2 := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
  linarith only [h1, h2]

/-- Pointwise `L^∞` bound on any first partial derivative of `u_2` in terms of `‖u_2‖_{H^3}^2`. -/
private lemma sq_fourierEval_deriv_u3_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {u3 : Mode3 → ℂ}
    (hu3 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖u3 k‖ ^ 2)
    (r : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r u3) x ^ 2 ≤
      sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u3 k‖ ^ 2 := by
  have hd2 := summable_modeWeight_fourierDerivCoeff (s := 2) r hu3
  have h1 := sq_fourierEval_le_sobolevConst_mul hL₁ hL₂ hh hd2 x
  have hts : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h r u3 k‖ ^ 2) ≤
      ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u3 k‖ ^ 2 := by
    refine hd2.tsum_le_tsum (fun k ↦ ?_) hu3
    rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs]
    have hfr := modeFreq_sq_le_modeFreqSq L₁ L₂ h k r
    have hmw := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
    have h2 : modeWeight L₁ L₂ h 2 k * modeFreq L₁ L₂ h k r ^ 2 ≤ modeWeight L₁ L₂ h 3 k := by
      have hm := mul_le_mul_of_nonneg_left hfr
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
      linarith only [hm, hmw]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u3 k‖)
    linarith only [h3]
  exact h1.trans (mul_le_mul_of_nonneg_left hts (sobolevConst_nonneg L₁ L₂ h))

/-- Stage 1 pointwise horizontal-gradient convection bound using the exact 2D horizontal algebraic
identity `tr(A^T A^2) = (tr A)(‖A‖_F^2 - det A)` with `tr A = -∂_z u_3`. -/
theorem aniso_horizGrad_convect_bound {L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a : Fin 3 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (ha3 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) :
    let S : ℝ := sobolevConst L₁ L₂ h
    let u3H3 : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a 2 k‖ ^ 2
    let D0 : ℝ := ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    let Eh : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2;
    (-2 : ℝ) * (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) ≤
      (4 + 6 * S * u3H3) * Eh + 2 * D0 := by
  intro S u3H3 D0 Eh
  have hvol_pos := boxVolume_pos hL₁ hL₂ hh
  have hvol_nn : 0 ≤ boxVolume L₁ L₂ h := hvol_pos.le
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hu3H3_nn : 0 ≤ u3H3 := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
  have hEh_nn : 0 ≤ Eh := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
  have hD0_nn : 0 ≤ D0 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
  let dU : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a j))
  have hdU_c : ∀ j r : Fin 3, Continuous (dU j r) := fun j r ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm r (ha_herm j))
      (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j))).2.1
  have hdU_sq : ∀ j r : Fin 3,
      ∫ x in periodicBox L₁ L₂ h, dU j r x ^ 2 =
        boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2 :=
    fun j r ↦ setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh r (ha_herm j) (ha3 j)
  have hfreq_s : ∀ (j r : Fin 3), Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2 :=
    fun j r ↦ Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right ((modeFreq_sq_le_modeFreqSq L₁ L₂ h k r).trans
        ((modeFreqSq_le_modeWeight_two L₁ L₂ h k).trans
          (modeWeight_mono_order (by decide : 2 ≤ 3) k))) (sq_nonneg _)) (ha3 j)
  have hdiv_pt : ∀ x : EuclideanSpace ℝ (Fin 3), dU 0 0 x + dU 1 1 x + dU 2 2 x = 0 := by
    intro x
    have hl1 : ∀ j : Fin 3, Summable fun k : Mode3 ↦
        fourierDerivCoeff L₁ L₂ h j (a j) k * perMode L₁ L₂ h k x := fun j ↦
      Summable.of_norm_bounded
        (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
          (summable_modeWeight_fourierDerivCoeff (s := 2) j (ha3 j)))
        fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    have hsum0 : (∑' k : Mode3,
        fourierDerivCoeff L₁ L₂ h 0 (a 0) k * perMode L₁ L₂ h k x) +
        (∑' k : Mode3, fourierDerivCoeff L₁ L₂ h 1 (a 1) k * perMode L₁ L₂ h k x) +
        (∑' k : Mode3, fourierDerivCoeff L₁ L₂ h 2 (a 2) k * perMode L₁ L₂ h k x) = 0 := by
      rw [← (hl1 0).tsum_add (hl1 1), ← ((hl1 0).add (hl1 1)).tsum_add (hl1 2)]
      have hzero : ∀ k : Mode3,
          fourierDerivCoeff L₁ L₂ h 0 (a 0) k * perMode L₁ L₂ h k x +
          fourierDerivCoeff L₁ L₂ h 1 (a 1) k * perMode L₁ L₂ h k x +
          fourierDerivCoeff L₁ L₂ h 2 (a 2) k * perMode L₁ L₂ h k x = 0 := fun k ↦ by
        simp only [fourierDerivCoeff_def]
        linear_combination Complex.I * perMode L₁ L₂ h k x * ha_div k
      simp_rw [hzero, tsum_zero]
    have hre := congrArg Complex.re hsum0
    simp only [Complex.add_re, Complex.zero_re] at hre
    simpa only [dU, fourierEval_def] using hre
  have hu3_linf : ∀ (r : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), dU 2 r x ^ 2 ≤ S * u3H3 :=
    fun r x ↦ sq_fourierEval_deriv_u3_le hL₁ hL₂ hh (ha3 2) r x
  have hsum_h : ∀ i : Fin 3,
      (∫ x in periodicBox L₁ L₂ h, dU i 0 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU i 1 x ^ 2) =
        boxVolume L₁ L₂ h * ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2 := fun i ↦ by
    rw [hdU_sq i 0, hdU_sq i 1, ← mul_add, ← (hfreq_s i 0).tsum_add (hfreq_s i 1)]
    congr 1; refine tsum_congr fun k ↦ by rw [anisoHorizFreqSq]; ring
  have hEh_eq : boxVolume L₁ L₂ h * Eh =
      ((∫ x in periodicBox L₁ L₂ h, dU 0 0 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU 0 1 x ^ 2)) +
      ((∫ x in periodicBox L₁ L₂ h, dU 1 0 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU 1 1 x ^ 2)) +
      ε ^ 2 * ((∫ x in periodicBox L₁ L₂ h, dU 2 0 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, dU 2 1 x ^ 2)) := by
    dsimp only [Eh]
    rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
      one_mul, one_mul, mul_add, mul_add, hsum_h 0, hsum_h 1, ← mul_assoc,
      mul_comm (boxVolume L₁ L₂ h) (ε ^ 2), mul_assoc, hsum_h 2]
  have hD0_ge : (∫ x in periodicBox L₁ L₂ h, dU 0 2 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, dU 1 2 x ^ 2) ≤ boxVolume L₁ L₂ h * D0 := by
    have hcomp : ∀ i : Fin 2, ∫ x in periodicBox L₁ L₂ h, dU i.castSucc 2 x ^ 2 ≤
        boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a i.castSucc k‖ ^ 2 := fun i ↦ by
      rw [hdU_sq i.castSucc 2]
      refine mul_le_mul_of_nonneg_left ?_ hvol_nn
      have hs : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a i.castSucc k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            ((modeFreqSq_le_modeWeight_two L₁ L₂ h k).trans
              (modeWeight_mono_order (by decide : 2 ≤ 3) k)) (sq_nonneg _)) (ha3 i.castSucc)
      exact (hfreq_s i.castSucc 2).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (by
        linarith [anisoHorizFreqSq_add_vert L₁ L₂ h k, anisoHorizFreqSq_nonneg L₁ L₂ h k])
        (sq_nonneg _)) hs
    have h0 := hcomp 0; have h1 := hcomp 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    dsimp only [D0]
    rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
      one_mul, one_mul, mul_add, mul_add]
    have hnn2 : 0 ≤ boxVolume L₁ L₂ h * (ε ^ 2 *
        ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a 2 k‖ ^ 2) :=
      mul_nonneg hvol_nn (mul_nonneg (sq_nonneg _)
        (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)))
    linarith only [h0, h1, hnn2]
  have hint_c : ∀ j i r s t : Fin 3,
      IntegrableOn (fun x ↦ dU j r x * dU i s x * dU i t x) (periodicBox L₁ L₂ h) volume :=
    fun j i r s t ↦
      integrableOn_periodicBox_of_continuous (((hdU_c j r).mul (hdU_c i s)).mul (hdU_c i t))
  have hsq_c : ∀ j r : Fin 3,
      IntegrableOn (fun x ↦ dU j r x ^ 2) (periodicBox L₁ L₂ h) volume :=
    fun j r ↦ integrableOn_periodicBox_of_continuous ((hdU_c j r).pow 2)
  have hLHS : boxVolume L₁ L₂ h * (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) =
      ∑ i : Fin 3, epsCompWeight ε i * ∑ m : Fin 2, ∑ j : Fin 3,
        ∫ x in periodicBox L₁ L₂ h,
          dU j m.castSucc x * dU i j x * dU i m.castSucc x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    have hconv_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
        ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2 :=
      (convect3DCoeff_h2_bound hL₁ hL₂ hh
        (fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j.castSucc))
        (summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 2)) (ha3 i)).1
    have hsum_m : ∀ m : Fin 2, Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k m.castSucc ^ 2 *
        (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k *
          starRingEnd ℂ (a i k)).re := fun m ↦ by
      have hc0 : Summable fun k ↦ ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2 := by
        simpa only [modeWeight_def, pow_zero, one_mul] using
          summable_modeWeight_mono (Nat.zero_le 2) hconv_h2
      have ha_f : Summable fun k ↦ modeFreq L₁ L₂ h k m.castSucc ^ 4 * ‖a i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
          have h1 := modeFreq_sq_le_modeFreqSq L₁ L₂ h k m.castSucc
          have h2 : modeFreq L₁ L₂ h k m.castSucc ^ 4 ≤ modeWeight L₁ L₂ h 3 k := by
            have hsq : modeFreq L₁ L₂ h k m.castSucc ^ 4 ≤ modeFreqSq L₁ L₂ h k ^ 2 := by
              nlinarith only [h1, sq_nonneg (modeFreq L₁ L₂ h k m.castSucc)]
            have hw2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
              rw [modeWeight_def]
              nlinarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
            exact hsq.trans (hw2.trans (modeWeight_mono_order (by decide : 2 ≤ 3) k))
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (ha3 i)
      refine Summable.of_norm_bounded ((hc0.add ha_f).div_const 2) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hre : |(convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k *
          starRingEnd ℂ (a i k)).re| ≤
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ * ‖a i k‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
      have hmul := mul_le_mul_of_nonneg_left hre (sq_nonneg (modeFreq L₁ L₂ h k m.castSucc))
      nlinarith only [hmul, sq_nonneg (‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ -
        modeFreq L₁ L₂ h k m.castSucc ^ 2 * ‖a i k‖)]
    have hsplit : (∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) =
        (∑' k : Mode3, modeFreq L₁ L₂ h k 0 ^ 2 *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 1 ^ 2 *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) := by
      have h0 := hsum_m 0; have h1 := hsum_m 1
      simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
      rw [← h0.tsum_add h1]
      exact tsum_congr fun k ↦ by rw [anisoHorizFreqSq]; ring
    rw [hsplit, mul_add, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
      aniso_freqSq_convect_inner_eq_integral hL₁ hL₂ hh ha_herm ha_div ha3 i 0,
      aniso_freqSq_convect_inner_eq_integral hL₁ hL₂ hh ha_herm ha_div ha3 i 1]
  have hpure : -2 * (∑ m : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x in periodicBox L₁ L₂ h,
          dU j.castSucc m.castSucc x * dU i.castSucc j.castSucc x *
            dU i.castSucc m.castSucc x) ≤
      (3 / 2 : ℝ) * (1 + S * u3H3) *
        ((∫ x in periodicBox L₁ L₂ h, dU 0 0 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU 0 1 x ^ 2) +
         (∫ x in periodicBox L₁ L₂ h, dU 1 0 x ^ 2) +
         (∫ x in periodicBox L₁ L₂ h, dU 1 1 x ^ 2)) := by
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      -2 * (dU 0 0 x * dU 0 0 x * dU 0 0 x + dU 1 0 x * dU 0 1 x * dU 0 0 x +
        (dU 0 0 x * dU 1 0 x * dU 1 0 x + dU 1 0 x * dU 1 1 x * dU 1 0 x) +
        (dU 0 1 x * dU 0 0 x * dU 0 1 x + dU 1 1 x * dU 0 1 x * dU 0 1 x +
        (dU 0 1 x * dU 1 0 x * dU 1 1 x + dU 1 1 x * dU 1 1 x * dU 1 1 x)))
    let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (3 / 2 : ℝ) * (1 + S * u3H3) * (dU 0 0 x ^ 2 + dU 0 1 x ^ 2 + dU 1 0 x ^ 2 + dU 1 1 x ^ 2)
    have hL_eq : -2 * (∑ m : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
          ∫ x in periodicBox L₁ L₂ h,
            dU j.castSucc m.castSucc x * dU i.castSucc j.castSucc x *
              dU i.castSucc m.castSucc x) = ∫ x in periodicBox L₁ L₂ h, F x := by
      simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one]
      have ha1 : IntegrableOn (fun x ↦ dU 0 0 x * dU 0 0 x * dU 0 0 x +
          dU 1 0 x * dU 0 1 x * dU 0 0 x) (periodicBox L₁ L₂ h) volume :=
        (hint_c 0 0 0 0 0).add (hint_c 1 0 0 1 0)
      have ha2 : IntegrableOn (fun x ↦ dU 0 0 x * dU 1 0 x * dU 1 0 x +
          dU 1 0 x * dU 1 1 x * dU 1 0 x) (periodicBox L₁ L₂ h) volume :=
        (hint_c 0 1 0 0 0).add (hint_c 1 1 0 1 0)
      have ha3' : IntegrableOn (fun x ↦ dU 0 1 x * dU 0 0 x * dU 0 1 x +
          dU 1 1 x * dU 0 1 x * dU 0 1 x) (periodicBox L₁ L₂ h) volume :=
        (hint_c 0 0 1 0 1).add (hint_c 1 0 1 1 1)
      have ha4 : IntegrableOn (fun x ↦ dU 0 1 x * dU 1 0 x * dU 1 1 x +
          dU 1 1 x * dU 1 1 x * dU 1 1 x) (periodicBox L₁ L₂ h) volume :=
        (hint_c 0 1 1 0 1).add (hint_c 1 1 1 1 1)
      have h12 : IntegrableOn (fun x ↦ (dU 0 0 x * dU 0 0 x * dU 0 0 x +
          dU 1 0 x * dU 0 1 x * dU 0 0 x) +
          (dU 0 0 x * dU 1 0 x * dU 1 0 x + dU 1 0 x * dU 1 1 x * dU 1 0 x))
          (periodicBox L₁ L₂ h) volume := ha1.add ha2
      have h34 : IntegrableOn (fun x ↦ (dU 0 1 x * dU 0 0 x * dU 0 1 x +
          dU 1 1 x * dU 0 1 x * dU 0 1 x) +
          (dU 0 1 x * dU 1 0 x * dU 1 1 x + dU 1 1 x * dU 1 1 x * dU 1 1 x))
          (periodicBox L₁ L₂ h) volume := ha3'.add ha4
      dsimp only [F]
      rw [integral_const_mul, integral_add h12 h34, integral_add ha1 ha2, integral_add ha3' ha4,
        integral_add (hint_c 0 0 0 0 0) (hint_c 1 0 0 1 0),
        integral_add (hint_c 0 1 0 0 0) (hint_c 1 1 0 1 0),
        integral_add (hint_c 0 0 1 0 1) (hint_c 1 0 1 1 1),
        integral_add (hint_c 0 1 1 0 1) (hint_c 1 1 1 1 1)]
    have hR_eq : (3 / 2 : ℝ) * (1 + S * u3H3) *
          ((∫ x in periodicBox L₁ L₂ h, dU 0 0 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU 0 1 x ^ 2) +
           (∫ x in periodicBox L₁ L₂ h, dU 1 0 x ^ 2) +
           (∫ x in periodicBox L₁ L₂ h, dU 1 1 x ^ 2)) =
        ∫ x in periodicBox L₁ L₂ h, G x := by
      have ha : IntegrableOn (fun x ↦ dU 0 0 x ^ 2 + dU 0 1 x ^ 2)
          (periodicBox L₁ L₂ h) volume := (hsq_c 0 0).add (hsq_c 0 1)
      have hb : IntegrableOn (fun x ↦ dU 0 0 x ^ 2 + dU 0 1 x ^ 2 + dU 1 0 x ^ 2)
          (periodicBox L₁ L₂ h) volume := ha.add (hsq_c 1 0)
      dsimp only [G]
      rw [integral_const_mul, integral_add hb (hsq_c 1 1), integral_add ha (hsq_c 1 0),
        integral_add (hsq_c 0 0) (hsq_c 0 1)]
    rw [hL_eq, hR_eq]
    refine setIntegral_mono_on
      (integrableOn_periodicBox_of_continuous (by fun_prop))
      (integrableOn_periodicBox_of_continuous (by fun_prop))
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    set p := dU 0 0 x; set q := dU 0 1 x; set r := dU 1 0 x; set s := dU 1 1 x; set w := dU 2 2 x
    have hps : p + s = -w := by linarith only [hdiv_pt x]
    have hfac : F x = 2 * w * (p ^ 2 - p * s + s ^ 2 + q ^ 2 + r ^ 2 + q * r) := by
      dsimp only [F]; linear_combination -2 * (p ^ 2 - p * s + s ^ 2 + q ^ 2 + r ^ 2 + q * r) * hps
    have hq_nn : 0 ≤ p ^ 2 - p * s + s ^ 2 + q ^ 2 + r ^ 2 + q * r := by
      nlinarith only [sq_nonneg (p - s), sq_nonneg (q + r), sq_nonneg p, sq_nonneg s,
        sq_nonneg q, sq_nonneg r]
    have hq_le : p ^ 2 - p * s + s ^ 2 + q ^ 2 + r ^ 2 + q * r ≤
        (3 / 2 : ℝ) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
      nlinarith only [sq_nonneg (p + s), sq_nonneg (q - r)]
    have hw_le : 2 * w ≤ 1 + S * u3H3 := by
      have hw2 := hu3_linf 2 x
      nlinarith only [sq_nonneg (w - 1), hw2]
    have h1 := mul_le_mul_of_nonneg_right hw_le hq_nn
    have h2 := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 1 + S * u3H3)
    dsimp only [G]; linarith only [hfac, h1, h2]
  have hmixed_i2 : ∀ (i m : Fin 2),
      -2 * (∫ x in periodicBox L₁ L₂ h,
        dU 2 m.castSucc x * dU i.castSucc 2 x * dU i.castSucc m.castSucc x) ≤
      (S * u3H3) * (∫ x in periodicBox L₁ L₂ h, dU i.castSucc m.castSucc x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, dU i.castSucc 2 x ^ 2) := fun i m ↦ by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hsq_c i.castSucc m.castSucc).const_mul (S * u3H3)) (hsq_c i.castSucc 2)]
    refine setIntegral_mono_on
      ((hint_c 2 i.castSucc m.castSucc 2 m.castSucc).const_mul (-2))
      (((hsq_c i.castSucc m.castSucc).const_mul (S * u3H3)).add (hsq_c i.castSucc 2))
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    have hsq := sq_nonneg (dU 2 m.castSucc x * dU i.castSucc m.castSucc x + dU i.castSucc 2 x)
    have hlinf := mul_le_mul_of_nonneg_right (hu3_linf m.castSucc x)
      (sq_nonneg (dU i.castSucc m.castSucc x))
    nlinarith only [hsq, hlinf]
  have hmixed_2j : ∀ (j m : Fin 2),
      -2 * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h,
        dU j.castSucc m.castSucc x * dU 2 j.castSucc x * dU 2 m.castSucc x) ≤
      (S * u3H3) * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 m.castSucc x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, dU j.castSucc m.castSucc x ^ 2) := fun j m ↦ by
    rw [← mul_assoc, ← integral_const_mul, ← mul_assoc, ← integral_const_mul,
      ← integral_add ((hsq_c 2 m.castSucc).const_mul _) (hsq_c j.castSucc m.castSucc)]
    refine setIntegral_mono_on
      ((hint_c j.castSucc 2 m.castSucc j.castSucc m.castSucc).const_mul _)
      (((hsq_c 2 m.castSucc).const_mul _).add (hsq_c j.castSucc m.castSucc))
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    have hsq := sq_nonneg (ε * (dU 2 j.castSucc x * dU 2 m.castSucc x +
      dU j.castSucc m.castSucc x))
    have hlinf := mul_le_mul_of_nonneg_right (hu3_linf j.castSucc x)
      (mul_nonneg (sq_nonneg ε) (sq_nonneg (dU 2 m.castSucc x)))
    have heps := mul_le_mul_of_nonneg_right hε2_le1 (sq_nonneg (dU j.castSucc m.castSucc x))
    nlinarith only [hsq, hlinf, heps]
  have hmixed_22 : ∀ m : Fin 2,
      -2 * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h,
        dU 2 m.castSucc x * dU 2 2 x * dU 2 m.castSucc x) ≤
      (1 + S * u3H3) * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 m.castSucc x ^ 2) := fun m ↦ by
    rw [← mul_assoc, ← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hint_c 2 2 m.castSucc 2 m.castSucc).const_mul _)
      ((hsq_c 2 m.castSucc).const_mul _)
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    have hsq := sq_nonneg (dU 2 2 x + 1)
    have hw2 := hu3_linf 2 x
    have h1 : -2 * dU 2 2 x ≤ 1 + S * u3H3 := by nlinarith only [hsq, hw2]
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sq_nonneg ε) (sq_nonneg (dU 2 m.castSucc x)))
    linarith only [h2]
  have htot : boxVolume L₁ L₂ h * (-2 * ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) ≤
      boxVolume L₁ L₂ h * ((4 + 6 * S * u3H3) * Eh + 2 * D0) := by
    have hL2 : boxVolume L₁ L₂ h * (-2 * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k *
            (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) =
        -2 * (∑ i : Fin 3, epsCompWeight ε i * ∑ m : Fin 2, ∑ j : Fin 3,
          ∫ x in periodicBox L₁ L₂ h,
            dU j m.castSucc x * dU i j x * dU i m.castSucc x) := by
      rw [← hLHS]; ring
    rw [hL2]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
      epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two, one_mul] at hpure ⊢
    have h00 := hmixed_i2 0 0; have h01 := hmixed_i2 0 1
    have h10 := hmixed_i2 1 0; have h11 := hmixed_i2 1 1
    have g00 := hmixed_2j 0 0; have g01 := hmixed_2j 0 1
    have g10 := hmixed_2j 1 0; have g11 := hmixed_2j 1 1
    have f0 := hmixed_22 0; have f1 := hmixed_22 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h00 h01 h10 h11 g00 g01 g10 g11 f0 f1
    have hnn_d : ∀ (j r : Fin 3), 0 ≤ ∫ x in periodicBox L₁ L₂ h, dU j r x ^ 2 :=
      fun j r ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hnn_eps : 0 ≤ ε ^ 2 * ((∫ x in periodicBox L₁ L₂ h, dU 2 0 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, dU 2 1 x ^ 2)) :=
      mul_nonneg (sq_nonneg ε) (add_nonneg (hnn_d 2 0) (hnn_d 2 1))
    have hnn_h : 0 ≤ ((∫ x in periodicBox L₁ L₂ h, dU 0 0 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, dU 0 1 x ^ 2)) +
        ((∫ x in periodicBox L₁ L₂ h, dU 1 0 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU 1 1 x ^ 2)) :=
      add_nonneg (add_nonneg (hnn_d 0 0) (hnn_d 0 1)) (add_nonneg (hnn_d 1 0) (hnn_d 1 1))
    have hnn_Su3 : 0 ≤ S * u3H3 := mul_nonneg hS_nn hu3H3_nn
    have hR : boxVolume L₁ L₂ h * ((4 + 6 * S * u3H3) * Eh + 2 * D0) =
        (4 + 6 * (S * u3H3)) * (boxVolume L₁ L₂ h * Eh) + 2 * (boxVolume L₁ L₂ h * D0) := by ring
    rw [hR, hEh_eq]
    nlinarith only [hpure, h00, h01, h10, h11, g00, g01, g10, g11, f0, f1, hD0_ge,
      hnn_eps, hnn_h, hnn_Su3]
  exact le_of_mul_le_mul_left htot hvol_pos

/-- Stage 2 pointwise vertical-gradient convection bound using
`integral_periodicBox_fourierEval_mul_sq_le_h1` for the pure horizontal
`∂_z u_h · ∇_h u_h · ∂_z u_h` terms and `L^∞` control of `∇ u_3` for all remaining terms. -/
theorem aniso_vertGrad_convect_bound {νmin L₁ L₂ h ε : ℝ}
    (hνmin : 0 < νmin) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a : Fin 3 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (ha3 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) :
    let S : ℝ := sobolevConst L₁ L₂ h
    let L6 : ℝ := loomisSixConst L₁ L₂ h
    let vol : ℝ := boxVolume L₁ L₂ h
    let u3H3 : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a 2 k‖ ^ 2
    let Eh : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    let Dh : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    let Ez : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a i k‖ ^ 2
    let Dz : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2;
    (-2 : ℝ) * (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) ≤
      νmin * Dz +
        (3 + νmin + 4 * S * u3H3 + (16 / νmin) * Real.sqrt L6 * vol * (Eh + Dh)) * Ez := by
  intro S L6 vol u3H3 Eh Dh Ez Dz
  have hvol_pos : 0 < vol := boxVolume_pos hL₁ hL₂ hh
  have hvol_nn : 0 ≤ vol := hvol_pos.le
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hu3H3_nn : 0 ≤ u3H3 := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
  have hEh_nn : 0 ≤ Eh := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
  have hDh_nn : 0 ≤ Dh := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg
        (mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _))
  have hEz_nn : 0 ≤ Ez := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hDz_nn : 0 ≤ Dz := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i) (tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
  let dU : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a j))
  have hdU_c : ∀ j r : Fin 3, Continuous (dU j r) := fun j r ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm r (ha_herm j))
      (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j))).2.1
  have hdU_sq : ∀ j r : Fin 3,
      ∫ x in periodicBox L₁ L₂ h, dU j r x ^ 2 =
        vol * ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖a j k‖ ^ 2 :=
    fun j r ↦ setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh r (ha_herm j) (ha3 j)
  have hu3_linf : ∀ (r : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), dU 2 r x ^ 2 ≤ S * u3H3 :=
    fun r x ↦ sq_fourierEval_deriv_u3_le hL₁ hL₂ hh (ha3 2) r x
  have hEz_eq : vol * Ez =
      (∫ x in periodicBox L₁ L₂ h, dU 0 2 x ^ 2) + (∫ x in periodicBox L₁ L₂ h, dU 1 2 x ^ 2) +
        ε ^ 2 * (∫ x in periodicBox L₁ L₂ h, dU 2 2 x ^ 2) := by
    dsimp only [Ez]
    rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
      one_mul, one_mul, mul_add, mul_add, hdU_sq 0 2, hdU_sq 1 2, ← mul_assoc,
      mul_comm vol (ε ^ 2), mul_assoc, hdU_sq 2 2]
  have hsq_c : ∀ j r : Fin 3,
      IntegrableOn (fun x ↦ dU j r x ^ 2) (periodicBox L₁ L₂ h) volume :=
    fun j r ↦ integrableOn_periodicBox_of_continuous ((hdU_c j r).pow 2)
  have hint_c : ∀ j i : Fin 3,
      IntegrableOn (fun x ↦ dU j 2 x * dU i j x * dU i 2 x) (periodicBox L₁ L₂ h) volume :=
    fun j i ↦ integrableOn_periodicBox_of_continuous (((hdU_c j 2).mul (hdU_c i j)).mul (hdU_c i 2))
  have hLHS : vol * (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) =
      ∑ i : Fin 3, epsCompWeight ε i * ∑ j : Fin 3,
        ∫ x in periodicBox L₁ L₂ h, dU j 2 x * dU i j x * dU i 2 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    exact aniso_freqSq_convect_inner_eq_integral hL₁ hL₂ hh ha_herm ha_div ha3 i 2
  have hhor_h1 : ∀ (i j : Fin 2),
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
        ‖fourierDerivCoeff L₁ L₂ h j.castSucc (a i.castSucc) k‖ ^ 2) ≤ Eh + Dh := fun i j ↦ by
    have hd1 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k *
        ‖fourierDerivCoeff L₁ L₂ h j.castSucc (a i.castSucc) k‖ ^ 2 :=
      summable_modeWeight_mono (by decide : 1 ≤ 2)
        (summable_modeWeight_fourierDerivCoeff (s := 2) j.castSucc (ha3 i.castSucc))
    have hEh_s : Summable fun k : Mode3 ↦ anisoHorizFreqSq L₁ L₂ h k * ‖a i.castSucc k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          ((anisoHorizFreqSq_le_modeWeight_two L₁ L₂ h k).trans
            (modeWeight_mono_order (by decide : 2 ≤ 3) k)) (sq_nonneg _)) (ha3 i.castSucc)
    have hDh_s : Summable fun k : Mode3 ↦
        anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a i.castSucc k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
          (mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (anisoHorizFreqSq_mul_modeFreqSq_le L₁ L₂ h k) (sq_nonneg _)) (ha3 i.castSucc)
    have hts := hd1.tsum_le_tsum (fun k ↦ by
      rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        mul_pow, Real.norm_eq_abs, sq_abs, modeWeight_def, pow_one]
      have hfr : modeFreq L₁ L₂ h k j.castSucc ^ 2 ≤ anisoHorizFreqSq L₁ L₂ h k := by
        rw [anisoHorizFreqSq_def]
        fin_cases j
        · change modeFreq L₁ L₂ h k 0 ^ 2 ≤ _
          linarith only [sq_nonneg (modeFreq L₁ L₂ h k 1)]
        · change modeFreq L₁ L₂ h k 1 ^ 2 ≤ _
          linarith only [sq_nonneg (modeFreq L₁ L₂ h k 0)]
      have h1 := mul_le_mul_of_nonneg_right hfr
        (mul_nonneg (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k] :
          0 ≤ 1 + modeFreqSq L₁ L₂ h k) (sq_nonneg ‖a i.castSucc k‖))
      linarith only [h1]) (hEh_s.add hDh_s)
    rw [hEh_s.tsum_add hDh_s] at hts
    have hle1 : (∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a i.castSucc k‖ ^ 2) ≤ Eh := by
      have h1 := Finset.single_le_sum
        (f := fun m : Fin 3 ↦ epsCompWeight ε m * ∑' k, anisoHorizFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2)
        (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
          (tsum_nonneg fun k ↦ mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _)))
        (Finset.mem_univ i.castSucc)
      have hw : epsCompWeight ε i.castSucc = 1 := by
        fin_cases i
        · exact epsCompWeight_zero ε
        · exact epsCompWeight_one ε
      rwa [hw, one_mul] at h1
    have hle2 : (∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k *
        ‖a i.castSucc k‖ ^ 2) ≤ Dh := by
      have h1 := Finset.single_le_sum
        (f := fun m : Fin 3 ↦ epsCompWeight ε m *
          ∑' k, anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2)
        (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
          (tsum_nonneg fun k ↦ mul_nonneg
            (mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _)))
        (Finset.mem_univ i.castSucc)
      have hw : epsCompWeight ε i.castSucc = 1 := by
        fin_cases i
        · exact epsCompWeight_zero ε
        · exact epsCompWeight_one ε
      rwa [hw, one_mul] at h1
    linarith only [hts, hle1, hle2]
  have hvert_h1 : ∀ j : Fin 2,
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
        ‖fourierDerivCoeff L₁ L₂ h 2 (a j.castSucc) k‖ ^ 2) ≤ Ez + Dz := fun j ↦ by
    have hd1 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k *
        ‖fourierDerivCoeff L₁ L₂ h 2 (a j.castSucc) k‖ ^ 2 :=
      summable_modeWeight_mono (by decide : 1 ≤ 2)
        (summable_modeWeight_fourierDerivCoeff (s := 2) 2 (ha3 j.castSucc))
    have hEz_s : Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j.castSucc k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          ((vertFreqSq_le_modeWeight_two L₁ L₂ h k).trans
            (modeWeight_mono_order (by decide : 2 ≤ 3) k)) (sq_nonneg _)) (ha3 j.castSucc)
    have hDz_s : Summable fun k : Mode3 ↦
        modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j.castSucc k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
          (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (vertFreqSq_mul_modeFreqSq_le L₁ L₂ h k) (sq_nonneg _)) (ha3 j.castSucc)
    have hts := hd1.tsum_le_tsum (fun k ↦ by
      rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        mul_pow, Real.norm_eq_abs, sq_abs, modeWeight_def, pow_one]; ring_nf; exact le_rfl)
      (hEz_s.add hDz_s)
    rw [hEz_s.tsum_add hDz_s] at hts
    have hle1 : (∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j.castSucc k‖ ^ 2) ≤ Ez := by
      have h1 := Finset.single_le_sum
        (f := fun m : Fin 3 ↦ epsCompWeight ε m * ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a m k‖ ^ 2)
        (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
          (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (Finset.mem_univ j.castSucc)
      have hw : epsCompWeight ε j.castSucc = 1 := by
        fin_cases j
        · exact epsCompWeight_zero ε
        · exact epsCompWeight_one ε
      rwa [hw, one_mul] at h1
    have hle2 : (∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k *
        ‖a j.castSucc k‖ ^ 2) ≤ Dz := by
      have h1 := Finset.single_le_sum
        (f := fun m : Fin 3 ↦ epsCompWeight ε m *
          ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2)
        (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
          (tsum_nonneg fun k ↦ mul_nonneg
            (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _)))
        (Finset.mem_univ j.castSucc)
      have hw : epsCompWeight ε j.castSucc = 1 := by
        fin_cases j
        · exact epsCompWeight_zero ε
        · exact epsCompWeight_one ε
      rwa [hw, one_mul] at h1
    linarith only [hts, hle1, hle2]
  have hpure_ij : ∀ i j : Fin 2,
      -2 * (∫ x in periodicBox L₁ L₂ h,
        dU j.castSucc 2 x * dU i.castSucc j.castSucc x * dU i.castSucc 2 x) ≤
      (νmin / 4) * vol * (Ez + Dz) +
        (4 / νmin) * Real.sqrt L6 * vol ^ 2 * (Eh + Dh) * Ez := fun i j ↦ by
    let X : ℝ := ∫ x in periodicBox L₁ L₂ h,
      |dU i.castSucc j.castSucc x * dU j.castSucc 2 x| * |dU i.castSucc 2 x|
    have hX_nn : 0 ≤ X := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hneg_le : -(∫ x in periodicBox L₁ L₂ h,
        dU j.castSucc 2 x * dU i.castSucc j.castSucc x * dU i.castSucc 2 x) ≤ X := by
      rw [← integral_neg]
      refine setIntegral_mono_on (hint_c j.castSucc i.castSucc).neg
        (integrableOn_periodicBox_of_continuous
          ((((hdU_c i.castSucc j.castSucc).mul (hdU_c j.castSucc 2)).abs).mul
            (hdU_c i.castSucc 2).abs))
        (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
      rw [← abs_mul]
      have h2 : |dU j.castSucc 2 x * dU i.castSucc j.castSucc x * dU i.castSucc 2 x| =
          |dU i.castSucc j.castSucc x * dU j.castSucc 2 x * dU i.castSucc 2 x| := by
        congr 1; ring
      exact (neg_le_abs _).trans_eq h2
    have hcs := sq_integral_mul_le (μ := volume.restrict (periodicBox L₁ L₂ h))
      (f := fun x ↦ |dU i.castSucc j.castSucc x * dU j.castSucc 2 x|)
      (g := fun x ↦ |dU i.castSucc 2 x|)
      (integrableOn_periodicBox_of_continuous
        ((((hdU_c i.castSucc j.castSucc).mul (hdU_c j.castSucc 2)).abs).pow 2))
      (integrableOn_periodicBox_of_continuous ((hdU_c i.castSucc 2).abs.pow 2))
      (integrableOn_periodicBox_of_continuous
        ((((hdU_c i.castSucc j.castSucc).mul (hdU_c j.castSucc 2)).abs).mul
          (hdU_c i.castSucc 2).abs))
    simp_rw [sq_abs] at hcs
    have hprod := integral_periodicBox_fourierEval_mul_sq_le_h1 hL₁ hL₂ hh
      (fourierDerivCoeff_herm j.castSucc (ha_herm i.castSucc))
      (fourierDerivCoeff_herm 2 (ha_herm j.castSucc))
      (summable_modeWeight_fourierDerivCoeff (s := 2) j.castSucc (ha3 i.castSucc))
      (summable_modeWeight_fourierDerivCoeff (s := 2) 2 (ha3 j.castSucc))
    have hprod_le : (∫ x in periodicBox L₁ L₂ h,
        (dU i.castSucc j.castSucc x * dU j.castSucc 2 x) ^ 2) ≤
        Real.sqrt L6 * ((vol * (Eh + Dh)) * (vol * (Ez + Dz))) :=
      hprod.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left (hhor_h1 i j) hvol_nn)
          (mul_le_mul_of_nonneg_left (hvert_h1 j) hvol_nn)
          (mul_nonneg hvol_nn
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)))
          (mul_nonneg hvol_nn (add_nonneg hEh_nn hDh_nn)))
        (Real.sqrt_nonneg _))
    have hlast_le : (∫ x in periodicBox L₁ L₂ h, dU i.castSucc 2 x ^ 2) ≤ vol * Ez := by
      have hnn : ∀ m : Fin 3, 0 ≤ ∫ x in periodicBox L₁ L₂ h, dU m 2 x ^ 2 :=
        fun m ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 2 x ^ 2 :=
        mul_nonneg (sq_nonneg _) (hnn 2)
      fin_cases i
      · change (∫ x in periodicBox L₁ L₂ h, dU 0 2 x ^ 2) ≤ vol * Ez
        linarith only [hEz_eq, hnn 1, hnn2]
      · change (∫ x in periodicBox L₁ L₂ h, dU 1 2 x ^ 2) ≤ vol * Ez
        linarith only [hEz_eq, hnn 0, hnn2]
    have hX2 : X ^ 2 ≤ Real.sqrt L6 * vol ^ 3 * (Eh + Dh) * (Ez + Dz) * Ez := by
      have h1 : X ^ 2 ≤ (Real.sqrt L6 * ((vol * (Eh + Dh)) * (vol * (Ez + Dz)))) * (vol * Ez) :=
        hcs.trans (mul_le_mul hprod_le hlast_le (integral_nonneg fun _ ↦ sq_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hvol_nn (add_nonneg hEh_nn hDh_nn))
              (mul_nonneg hvol_nn (add_nonneg hEz_nn hDz_nn)))))
      linarith only [h1]
    set A : ℝ := (νmin / 4) * vol * (Ez + Dz)
    set B : ℝ := (4 / νmin) * Real.sqrt L6 * vol ^ 2 * (Eh + Dh) * Ez
    have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) hvol_nn) (add_nonneg hEz_nn hDz_nn)
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.sqrt_nonneg _)) (sq_nonneg _)) (add_nonneg hEh_nn hDh_nn)) hEz_nn
    have hAB : A * B = Real.sqrt L6 * vol ^ 3 * (Eh + Dh) * (Ez + Dz) * Ez := by
      dsimp only [A, B]; field_simp [hνmin.ne']
    have hsq2 : (2 * X) ^ 2 ≤ (A + B) ^ 2 := by
      nlinarith only [hX2, hAB, sq_nonneg (A - B)]
    have h2X : 2 * X ≤ A + B := le_of_sq_le_sq hsq2 (add_nonneg hA_nn hB_nn)
    linarith only [hneg_le, h2X]
  have hu3_i2 : ∀ i : Fin 2,
      -2 * (∫ x in periodicBox L₁ L₂ h, dU 2 2 x * dU i.castSucc 2 x * dU i.castSucc 2 x) ≤
        (1 + S * u3H3) * (∫ x in periodicBox L₁ L₂ h, dU i.castSucc 2 x ^ 2) := fun i ↦ by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on ((hint_c 2 i.castSucc).const_mul (-2))
      ((hsq_c i.castSucc 2).const_mul _) (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    have h1 : -2 * dU 2 2 x ≤ 1 + S * u3H3 := by
      nlinarith only [sq_nonneg (dU 2 2 x + 1), hu3_linf 2 x]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (dU i.castSucc 2 x))
    linarith only [h2]
  have hu3_2j : ∀ j : Fin 2,
      -2 * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU j.castSucc 2 x * dU 2 j.castSucc x * dU 2 2 x) ≤
        (S * u3H3) * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 2 x ^ 2) +
          (∫ x in periodicBox L₁ L₂ h, dU j.castSucc 2 x ^ 2) := fun j ↦ by
    rw [← mul_assoc, ← integral_const_mul, ← mul_assoc, ← integral_const_mul,
      ← integral_add ((hsq_c 2 2).const_mul _) (hsq_c j.castSucc 2)]
    refine setIntegral_mono_on ((hint_c j.castSucc 2).const_mul _)
      (((hsq_c 2 2).const_mul _).add (hsq_c j.castSucc 2))
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    have hsq := sq_nonneg (ε * (dU 2 j.castSucc x * dU 2 2 x + dU j.castSucc 2 x))
    have hlinf := mul_le_mul_of_nonneg_right (hu3_linf j.castSucc x)
      (mul_nonneg (sq_nonneg ε) (sq_nonneg (dU 2 2 x)))
    have heps := mul_le_mul_of_nonneg_right hε2_le1 (sq_nonneg (dU j.castSucc 2 x))
    nlinarith only [hsq, hlinf, heps]
  have hu3_22 :
      -2 * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 2 x * dU 2 2 x * dU 2 2 x) ≤
        (1 + S * u3H3) * (ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 2 x ^ 2) := by
    rw [← mul_assoc, ← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_mono_on ((hint_c 2 2).const_mul _) ((hsq_c 2 2).const_mul _)
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    have h1 : -2 * dU 2 2 x ≤ 1 + S * u3H3 := by
      nlinarith only [sq_nonneg (dU 2 2 x + 1), hu3_linf 2 x]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ε) (sq_nonneg (dU 2 2 x)))
    linarith only [h2]
  have htot : vol * (-2 * ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) ≤
      vol * (νmin * Dz +
        (3 + νmin + 4 * S * u3H3 + (16 / νmin) * Real.sqrt L6 * vol * (Eh + Dh)) * Ez) := by
    have hL2 : vol * (-2 * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
            (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re) =
        -2 * ∑ i : Fin 3, epsCompWeight ε i * ∑ j : Fin 3,
          ∫ x in periodicBox L₁ L₂ h, dU j 2 x * dU i j x * dU i 2 x := by
      rw [← hLHS]; ring
    rw [hL2]
    simp only [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
      one_mul]
    have p00 := hpure_ij 0 0; have p01 := hpure_ij 0 1
    have p10 := hpure_ij 1 0; have p11 := hpure_ij 1 1
    have q0 := hu3_i2 0; have q1 := hu3_i2 1
    have r0 := hu3_2j 0; have r1 := hu3_2j 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at p00 p01 p10 p11 q0 q1 r0 r1
    have hnn0 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, dU 0 2 x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn1 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, dU 1 2 x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ε ^ 2 * ∫ x in periodicBox L₁ L₂ h, dU 2 2 x ^ 2 :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hnn_Su3 : 0 ≤ S * u3H3 := mul_nonneg hS_nn hu3H3_nn
    have hR : vol * (νmin * Dz +
          (3 + νmin + 4 * S * u3H3 + (16 / νmin) * Real.sqrt L6 * vol * (Eh + Dh)) * Ez) =
        4 * ((νmin / 4) * vol * (Ez + Dz) + (4 / νmin) * Real.sqrt L6 * vol ^ 2 * (Eh + Dh) * Ez) +
          (3 + 4 * (S * u3H3)) * (vol * Ez) := by ring
    rw [hR, hEz_eq, mul_add, mul_add]
    nlinarith only [p00, p01, p10, p11, q0, q1, r0, r1, hu3_22, hnn0, hnn1, hnn2, hnn_Su3]
  exact le_of_mul_le_mul_left htot hvol_pos

/-- Stage 3 pointwise linear-in-`E_2` bound on the spectral `H^1` norm of the convection term,
with coefficient controlled linearly by `E_0 + 2(E_h + E_z) + D_h + D_z`. -/
theorem aniso_convect_h1_bound_h2 {L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a : Fin 3 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha3 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2) :
    let S : ℝ := sobolevConst L₁ L₂ h
    let vol : ℝ := boxVolume L₁ L₂ h
    let L6 : ℝ := loomisSixConst L₁ L₂ h
    let E0 : ℝ := ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖a i k‖ ^ 2
    let Eh : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    let Ez : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a i k‖ ^ 2
    let Dh : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    let Dz : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    let E2 : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2
    (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
        ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) ≤
      (21 * S + 18 * vol * Real.sqrt L6) * (ε ^ 2)⁻¹ *
        (E0 + 2 * (Eh + Ez) + (Dh + Dz)) * E2 := by
  intro S vol L6 E0 Eh Ez Dh Dz E2
  have ha2 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have ha0 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ ‖a j k‖ ^ 2 := fun j ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 3) (ha3 j)
  have hda2 : ∀ r j : Fin 3, Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h r (a j) k‖ ^ 2 :=
    fun r j ↦ summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j)
  have hda0 : ∀ r j : Fin 3, Summable fun k : Mode3 ↦
      ‖fourierDerivCoeff L₁ L₂ h r (a j) k‖ ^ 2 := fun r j ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) (hda2 r j)
  have hd2a0 : ∀ r s j : Fin 3, Summable fun k : Mode3 ↦
      ‖fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h s (a j)) k‖ ^ 2 := fun r s j ↦ by
    have h1 := summable_modeWeight_fourierDerivCoeff (s := 1) r (hda2 s j)
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 1) h1
  let H2sum : ℝ := ∑ j : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2
  have hH2_nn : 0 ≤ H2sum := Finset.sum_nonneg fun j _ ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hH2_le : H2sum ≤ (ε ^ 2)⁻¹ * (E0 + 2 * (Eh + Ez) + (Dh + Dz)) := by
    have hcomp : ∀ j : Fin 3,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) =
          (∑' k : Mode3, ‖a j k‖ ^ 2) +
          2 * ((∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) +
               (∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2)) +
          ((∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) +
           (∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2)) := by
      intro j
      have hs1 : Summable fun k : Mode3 ↦ anisoHorizFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (anisoHorizFreqSq_le_modeWeight_two L₁ L₂ h k)
            (sq_nonneg _)) (ha2 j)
      have hs2 : Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (vertFreqSq_le_modeWeight_two L₁ L₂ h k)
            (sq_nonneg _)) (ha2 j)
      have hs3 : Summable fun k : Mode3 ↦
          anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
            (mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (anisoHorizFreqSq_mul_modeFreqSq_le L₁ L₂ h k) (sq_nonneg _)) (ha3 j)
      have hs4 : Summable fun k : Mode3 ↦
          modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
            (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (vertFreqSq_mul_modeFreqSq_le L₁ L₂ h k) (sq_nonneg _)) (ha3 j)
      rw [← hs1.tsum_add hs2, ← tsum_mul_left, ← (ha0 j).tsum_add ((hs1.add hs2).mul_left 2),
        ← hs3.tsum_add hs4, ← ((ha0 j).add ((hs1.add hs2).mul_left 2)).tsum_add (hs3.add hs4)]
      refine tsum_congr fun k ↦ ?_
      have hav := anisoHorizFreqSq_add_vert L₁ L₂ h k
      rw [modeWeight_def, ← hav]; ring
    have hE2_eq : E2 = E0 + 2 * (Eh + Ez) + (Dh + Dz) := by
      dsimp only [E2, E0, Eh, Ez, Dh, Dz]
      simp_rw [hcomp, Fin.sum_univ_three]
      ring
    have heps_lb : ∀ j : Fin 3, ε ^ 2 ≤ epsCompWeight ε j := fun j ↦ by
      fin_cases j
      · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
      · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
      · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
    have h1 : ε ^ 2 * H2sum ≤ E2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (heps_lb j)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul, hE2_eq] at h2
    exact h2
  have hcomp_i : ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
        ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) ≤
      (21 * S + 18 * vol * Real.sqrt L6) * H2sum *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := by
    intro i
    have hfreq_ai : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_two L₁ L₂ h k) (sq_nonneg _))
        (ha2 i)
    have hc_l2 := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      (fun j ↦ ha2 j.castSucc) (ha2 2) hfreq_ai
    have hc_l2_le : (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) ≤
        3 * S * H2sum * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := by
      have h1 : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2 :=
        hfreq_ai.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (modeFreqSq_le_modeWeight_two L₁ L₂ h k) (sq_nonneg _)) (ha2 i)
      have hH2_eq : (∑' k, modeWeight L₁ L₂ h 2 k * ‖a (Fin.castSucc 0) k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖a (Fin.castSucc 1) k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 2 k‖ ^ 2) = H2sum := by
        dsimp only [H2sum]; rw [Fin.sum_univ_three]; rfl
      have hcl2' := hc_l2.2
      rw [hH2_eq] at hcl2'
      exact hcl2'.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num)
        (sobolevConst_nonneg L₁ L₂ h)) hH2_nn))
    have hc_deriv : ∀ m : Fin 3,
        Summable (fun k : Mode3 ↦ modeFreq L₁ L₂ h k m ^ 2 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) ∧
        (∑' k : Mode3, modeFreq L₁ L₂ h k m ^ 2 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) ≤
        6 * (S + vol * Real.sqrt L6) * H2sum *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := by
      intro m
      have hterm1 : ∀ j : Fin 3,
          Summable (fun k ↦ ‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
            (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2) ∧
          (∑' k, ‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
            (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2) ≤
          vol * Real.sqrt L6 *
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := fun j ↦ by
        have h1 := tsum_sq_fourierConv_le_h1 hL₁ hL₂ hh
          (fourierDerivCoeff_herm m (ha_herm j)) (fourierDerivCoeff_herm j (ha_herm i))
          (hda2 m j) (hda2 j i)
        refine ⟨h1.1, h1.2.trans ?_⟩
        have hmw_le : ∀ (r p : Fin 3),
            (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierDerivCoeff L₁ L₂ h r (a p) k‖ ^ 2) ≤
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a p k‖ ^ 2 := fun r p ↦ by
          refine (summable_modeWeight_mono (by decide : 1 ≤ 2) (hda2 r p)).tsum_le_tsum
            (fun k ↦ ?_) (ha2 p)
          rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            mul_pow, Real.norm_eq_abs, sq_abs]
          have hfr := modeFreq_sq_le_modeFreqSq L₁ L₂ h k r
          have hmw := modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k
          have hb : modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k r ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
            have hm := mul_le_mul_of_nonneg_left hfr
              (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
            linarith only [hm, hmw]
          have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖a p k‖)
          linarith only [hc]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hmw_le m j)
            (mul_nonneg (boxVolume_pos hL₁ hL₂ hh).le (Real.sqrt_nonneg _)))
          (hmw_le j i)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
          (mul_nonneg (mul_nonneg (boxVolume_pos hL₁ hL₂ hh).le (Real.sqrt_nonneg _))
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      have hterm2 : ∀ j : Fin 3,
          Summable (fun k ↦ ‖fourierConv (a j)
            (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k‖ ^ 2) ∧
          (∑' k, ‖fourierConv (a j)
            (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k‖ ^ 2) ≤
          S * (∑' k, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := fun j ↦ by
        have h1 := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh (ha2 j) (hd2a0 m j i)
        refine ⟨h1.1, h1.2.trans ?_⟩
        have hle : (∑' k : Mode3,
            ‖fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2) ≤
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2 := by
          refine (hd2a0 m j i).tsum_le_tsum (fun k ↦ ?_) (ha2 i)
          simp only [fourierDerivCoeff_def, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            mul_pow, Real.norm_eq_abs, sq_abs]
          have hf1 := modeFreq_sq_le_modeFreqSq L₁ L₂ h k m
          have hf2 := modeFreq_sq_le_modeFreqSq L₁ L₂ h k j
          have hprod : modeFreq L₁ L₂ h k m ^ 2 * modeFreq L₁ L₂ h k j ^ 2 ≤
              modeWeight L₁ L₂ h 2 k := by
            have h1 := mul_le_mul hf1 hf2 (sq_nonneg _) (modeFreqSq_nonneg k)
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
          have h2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖a i k‖)
          linarith only [h2]
        exact mul_le_mul_of_nonneg_left hle (mul_nonneg (sobolevConst_nonneg L₁ L₂ h)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      have hdom : Summable fun k : Mode3 ↦ 6 * ∑ j : Fin 3,
          (‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
            (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 +
           ‖fourierConv (a j)
            (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k‖ ^ 2) :=
        (summable_sum fun j _ ↦ (hterm1 j).1.add (hterm2 j).1).mul_left 6
      have hpt : ∀ k : Mode3, modeFreq L₁ L₂ h k m ^ 2 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2 ≤
          6 * ∑ j : Fin 3,
            (‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
              (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 +
             ‖fourierConv (a j)
              (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k‖ ^ 2) := by
        intro k
        have heq : modeFreq L₁ L₂ h k m ^ 2 *
              ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2 =
            ‖fourierDerivCoeff L₁ L₂ h m
              (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i)) k‖ ^ 2 := by
          rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            mul_pow, Real.norm_eq_abs, sq_abs]
        have hleib : fourierDerivCoeff L₁ L₂ h m
              (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i)) k =
            ∑ j : Fin 3, (fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
                (fourierDerivCoeff L₁ L₂ h j (a i)) k +
              fourierConv (a j)
                (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k) := by
          have hlin : fourierDerivCoeff L₁ L₂ h m
                (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i)) k =
              fourierDerivCoeff L₁ L₂ h m
                (fourierConv (a 0) (fourierDerivCoeff L₁ L₂ h 0 (a i))) k +
              fourierDerivCoeff L₁ L₂ h m
                (fourierConv (a 1) (fourierDerivCoeff L₁ L₂ h 1 (a i))) k +
              fourierDerivCoeff L₁ L₂ h m
                (fourierConv (a 2) (fourierDerivCoeff L₁ L₂ h 2 (a i))) k := by
            simp only [fourierDerivCoeff_def, convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one]
            ring
          rw [hlin, Fin.sum_univ_three,
            fourierDerivCoeff_fourierConv_l2 m (ha0 0) (hda0 0 i) (hda0 m 0) (hd2a0 m 0 i) k,
            fourierDerivCoeff_fourierConv_l2 m (ha0 1) (hda0 1 i) (hda0 m 1) (hd2a0 m 1 i) k,
            fourierDerivCoeff_fourierConv_l2 m (ha0 2) (hda0 2 i) (hda0 m 2) (hd2a0 m 2 i) k]
        rw [heq, hleib, Fin.sum_univ_three, Fin.sum_univ_three]
        set z0 := fourierConv (fourierDerivCoeff L₁ L₂ h m (a 0))
          (fourierDerivCoeff L₁ L₂ h 0 (a i)) k
        set w0 := fourierConv (a 0)
          (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h 0 (a i))) k
        set z1 := fourierConv (fourierDerivCoeff L₁ L₂ h m (a 1))
          (fourierDerivCoeff L₁ L₂ h 1 (a i)) k
        set w1 := fourierConv (a 1)
          (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h 1 (a i))) k
        set z2 := fourierConv (fourierDerivCoeff L₁ L₂ h m (a 2))
          (fourierDerivCoeff L₁ L₂ h 2 (a i)) k
        set w2 := fourierConv (a 2)
          (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h 2 (a i))) k
        have htri : ‖(z0 + w0) + (z1 + w1) + (z2 + w2)‖ ≤
            (‖z0‖ + ‖w0‖) + (‖z1‖ + ‖w1‖) + (‖z2‖ + ‖w2‖) := by
          have h1 := norm_add_le ((z0 + w0) + (z1 + w1)) (z2 + w2)
          have h2 := norm_add_le (z0 + w0) (z1 + w1)
          have h3 := norm_add_le z0 w0
          have h4 := norm_add_le z1 w1
          have h5 := norm_add_le z2 w2
          linarith only [h1, h2, h3, h4, h5]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        set s0 := ‖z0‖ + ‖w0‖; set s1 := ‖z1‖ + ‖w1‖; set s2 := ‖z2‖ + ‖w2‖
        have h3 : (s0 + s1 + s2) ^ 2 ≤ 3 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) := by
          nlinarith only [sq_nonneg (s0 - s1), sq_nonneg (s0 - s2), sq_nonneg (s1 - s2)]
        have hp0 : s0 ^ 2 ≤ 2 * (‖z0‖ ^ 2 + ‖w0‖ ^ 2) := by
          dsimp only [s0]; nlinarith only [sq_nonneg (‖z0‖ - ‖w0‖)]
        have hp1 : s1 ^ 2 ≤ 2 * (‖z1‖ ^ 2 + ‖w1‖ ^ 2) := by
          dsimp only [s1]; nlinarith only [sq_nonneg (‖z1‖ - ‖w1‖)]
        have hp2 : s2 ^ 2 ≤ 2 * (‖z2‖ ^ 2 + ‖w2‖ ^ 2) := by
          dsimp only [s2]; nlinarith only [sq_nonneg (‖z2‖ - ‖w2‖)]
        linarith only [hsq, h3, hp0, hp1, hp2]
      have hs : Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k m ^ 2 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpt hdom
      refine ⟨hs, ?_⟩
      have hts := hs.tsum_le_tsum hpt hdom
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦ (hterm1 j).1.add (hterm2 j).1)] at hts
      have hsum_j : (∑ j : Fin 3, ∑' k : Mode3,
            (‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
              (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 +
             ‖fourierConv (a j)
              (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k‖ ^ 2)) ≤
          (S + vol * Real.sqrt L6) * H2sum *
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := by
        have hstep : ∀ j : Fin 3,
            (∑' k : Mode3,
              (‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
                (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 +
               ‖fourierConv (a j)
                (fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i))) k‖ ^ 2)) ≤
            (S + vol * Real.sqrt L6) * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) *
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := fun j ↦ by
          rw [(hterm1 j).1.tsum_add (hterm2 j).1]
          linarith only [(hterm1 j).2, (hterm2 j).2]
        have hsum3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep j
        have hrhs : (∑ j : Fin 3, (S + vol * Real.sqrt L6) *
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) *
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2)) =
            (S + vol * Real.sqrt L6) * H2sum *
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2) := by
          dsimp only [H2sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
        linarith only [hsum3, hrhs]
      linarith only [hts, hsum_j]
    have hsplit : (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) =
        (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 0 ^ 2 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 1 ^ 2 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2) := by
      have hcl2_s : Summable fun k : Mode3 ↦
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k‖ ^ 2 := hc_l2.1
      rw [← hcl2_s.tsum_add (hc_deriv 0).1,
        ← (hcl2_s.add (hc_deriv 0).1).tsum_add (hc_deriv 1).1,
        ← ((hcl2_s.add (hc_deriv 0).1).add (hc_deriv 1).1).tsum_add (hc_deriv 2).1]
      refine tsum_congr fun k ↦ ?_
      rw [modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]; ring
    rw [hsplit]
    linarith only [hc_l2_le, (hc_deriv 0).2, (hc_deriv 1).2, (hc_deriv 2).2]
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hcomp_i i) (epsCompWeight_nonneg ε i)
  have hrhs_eq : (∑ i : Fin 3, epsCompWeight ε i *
        ((21 * S + 18 * vol * Real.sqrt L6) * H2sum *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2)) =
      (21 * S + 18 * vol * Real.sqrt L6) * H2sum * E2 := by
    dsimp only [E2]
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs_eq] at hsum_all
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
  have hC_nn : 0 ≤ 21 * S + 18 * vol * Real.sqrt L6 := by
    have h1 := sobolevConst_nonneg L₁ L₂ h
    have h2 := (boxVolume_pos hL₁ hL₂ hh).le
    have h3 := Real.sqrt_nonneg L6
    positivity
  rw [mul_assoc (21 * S + 18 * vol * Real.sqrt L6) (ε ^ 2)⁻¹]
  exact hsum_all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH2_le hC_nn) hE2_nn)

end AnisoCascadePointwise

end TauCeti.PDE

end

end
