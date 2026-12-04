module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicLimit
public import PaperLib.Analysis.PrimitiveEquations.PeriodicPE

/-!
# Baroclinic Lift and Difference Residual Bounds for 3D $\varepsilon$-Anisotropic NS

This module provides the spectral 3D baroclinic lift `peToAniso3 L₁ L₂ h u` of a horizontal
periodic primitive-equation field `u`, together with the pointwise inner-product identity,
vertical-momentum residual $H^1$ bound, and nonlinear convection $H^2$ bound used to derive the
uniform-in-$(\varepsilon, T)$ Li–Titi difference energy inequality in `AnisotropicGlobal`.

## Main declarations

* `TauCeti.PDE.peToAniso3`: 3D baroclinic lift `(u 0, u 1, baroclinicCoeff L₁ L₂ h u)` of a
  horizontal spectral velocity field.
* `TauCeti.PDE.anisoDiff_epsInner_identity`: exact modewise $\varepsilon$-weighted inner-product
  cancellation of the 3D $\varepsilon$-Leray and 2D horizontal Leray pressure projectors.
* `TauCeti.PDE.anisoDiff_res3_h1_bound`: $H^1$ bound on the vertical-momentum PE residual.
* `TauCeti.PDE.anisoDiff_convect_U_U_bound`: self-convection $H^2$ estimate with $\sqrt{E} D$
  scaling independent of $\varepsilon$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

/-! ### 1. 3D baroclinic lift of spectral PE trajectories -/

section PE3DEmbedding

/-- 3D baroclinic lift `(u 0, u 1, baroclinicCoeff L₁ L₂ h u)` of a horizontal spectral velocity
field `u : Fin 2 → Mode3 → ℂ`. -/
def peToAniso3 (L₁ L₂ h : ℝ) (u : Fin 2 → Mode3 → ℂ) : Fin 3 → Mode3 → ℂ :=
  fun i ↦ if i = 0 then u 0 else if i = 1 then u 1 else baroclinicCoeff L₁ L₂ h u

@[simp] theorem peToAniso3_zero (L₁ L₂ h : ℝ) (u : Fin 2 → Mode3 → ℂ) :
    peToAniso3 L₁ L₂ h u 0 = u 0 := rfl

@[simp] theorem peToAniso3_one (L₁ L₂ h : ℝ) (u : Fin 2 → Mode3 → ℂ) :
    peToAniso3 L₁ L₂ h u 1 = u 1 := rfl

@[simp] theorem peToAniso3_two (L₁ L₂ h : ℝ) (u : Fin 2 → Mode3 → ℂ) :
    peToAniso3 L₁ L₂ h u 2 = baroclinicCoeff L₁ L₂ h u := rfl

@[simp] theorem anisoHoriz_peToAniso3 (L₁ L₂ h : ℝ) (u : Fin 2 → Mode3 → ℂ) :
    anisoHoriz (peToAniso3 L₁ L₂ h u) = u := by
  ext i k; fin_cases i <;> rfl

theorem peToAniso3_herm {L₁ L₂ h : ℝ} {u : Fin 2 → Mode3 → ℂ}
    (hu : ∀ i k, u i (-k) = starRingEnd ℂ (u i k)) (i : Fin 3) (k : Mode3) :
    peToAniso3 L₁ L₂ h u i (-k) = starRingEnd ℂ (peToAniso3 L₁ L₂ h u i k) := by
  fin_cases i
  · exact hu 0 k
  · exact hu 1 k
  · exact baroclinicCoeff_herm hu k

theorem peToAniso3_even0 {L₁ L₂ h : ℝ} {u : Fin 2 → Mode3 → ℂ}
    (hu : ∀ i k, u i (modeVertReflect k) = u i k) (k : Mode3) :
    peToAniso3 L₁ L₂ h u 0 (modeVertReflect k) = peToAniso3 L₁ L₂ h u 0 k := hu 0 k

theorem peToAniso3_even1 {L₁ L₂ h : ℝ} {u : Fin 2 → Mode3 → ℂ}
    (hu : ∀ i k, u i (modeVertReflect k) = u i k) (k : Mode3) :
    peToAniso3 L₁ L₂ h u 1 (modeVertReflect k) = peToAniso3 L₁ L₂ h u 1 k := hu 1 k

theorem peToAniso3_odd2 {L₁ L₂ h : ℝ} {u : Fin 2 → Mode3 → ℂ}
    (hu : ∀ i k, u i (modeVertReflect k) = u i k) (k : Mode3) :
    peToAniso3 L₁ L₂ h u 2 (modeVertReflect k) = -peToAniso3 L₁ L₂ h u 2 k := by
  simp only [peToAniso3_two]
  have h1 := baroclinicCoeff_vertReflect_neg L₁ L₂ h u k
  have heq : (fun i m ↦ u i (modeVertReflect m)) = u := by ext i m; exact hu i m
  rw [heq] at h1
  linear_combination h1

theorem peToAniso3_div {L₁ L₂ h : ℝ} (hh : 0 < h) {u : Fin 2 → Mode3 → ℂ}
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k = 0)
    (k : Mode3) :
    (modeFreq L₁ L₂ h k 0 : ℂ) * peToAniso3 L₁ L₂ h u 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * peToAniso3 L₁ L₂ h u 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * peToAniso3 L₁ L₂ h u 2 k = 0 :=
  baroclinic_div3D_eq_zero hh hdiv k

/-- Time integrability and integral-equation lift of a spectral PE solution to 3D via
`peToAniso3`. -/
theorem peToAniso3_rhs_int_and_eq_int {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    {a₀ : Fin 2 → Mode3 → ℂ} {u : ℝ → Fin 2 → Mode3 → ℂ}
    (hu : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ u) :
    (∀ i k, IntegrableOn
      (fun s ↦ peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k)
      (Icc 0 T) volume) ∧
    ∀ t ∈ Icc 0 T, ∀ i k,
      peToAniso3 L₁ L₂ h (u t) i k =
        peToAniso3 L₁ L₂ h a₀ i k +
          ∫ s in Ioo 0 t,
            peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k := by
  have hint : ∀ i k, IntegrableOn
      (fun s ↦ peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k)
      (Icc 0 T) volume := fun i k ↦ by
    fin_cases i
    · exact hu.rhs_int 0 k
    · exact hu.rhs_int 1 k
    · change IntegrableOn
        (fun s ↦
          baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) k)
        (Icc 0 T) volume
      by_cases hk2 : k 2 = 0
      · simp only [baroclinicCoeff_def, hk2, ↓reduceIte]
        exact integrableOn_zero
      · simp only [baroclinicCoeff_def, hk2, ↓reduceIte]
        have h0 := (hu.rhs_int 0 k).const_mul (modeFreq L₁ L₂ h k 0 : ℂ)
        have h1 := (hu.rhs_int 1 k).const_mul (modeFreq L₁ L₂ h k 1 : ℂ)
        exact ((h0.add h1).neg).div_const (modeFreq L₁ L₂ h k 2 : ℂ)
  refine ⟨hint, fun t ht i k ↦ ?_⟩
  fin_cases i
  · exact hu.eq_int t ht 0 k
  · exact hu.eq_int t ht 1 k
  · simp only [Fin.reduceFinMk, peToAniso3_two, baroclinicCoeff_def]
    by_cases hk2 : k 2 = 0
    · simp only [hk2, ↓reduceIte, integral_zero, add_zero]
    · simp only [hk2, ↓reduceIte]
      have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have h0 := ((hu.rhs_int 0 k).mono_set hsub).const_mul (modeFreq L₁ L₂ h k 0 : ℂ)
      have h1 := ((hu.rhs_int 1 k).mono_set hsub).const_mul (modeFreq L₁ L₂ h k 1 : ℂ)
      rw [hu.eq_int t ht 0 k, hu.eq_int t ht 1 k, integral_div, integral_neg,
        integral_add h0 h1, integral_const_mul, integral_const_mul]
      ring

/-- Express `peModalRHS` as the 2D Leray projection of the horizontal components of `anisoRawTerm`
evaluated on `peToAniso3 L₁ L₂ h u`. -/
theorem peModalRHS_eq_leray2D_anisoRawTerm (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ)
    (u : Fin 2 → Mode3 → ℂ) (i : Fin 2) (k : Mode3) :
    peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u i k =
      leray2D L₁ L₂ h k (fun j ↦
        anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h
          (peToAniso3 L₁ L₂ h u) j.castSucc k) i := by
  rw [peModalRHS_def]
  congr 1; ext j
  fin_cases j
  · simp [anisoRawTerm_apply, coriolis3DCoeff_zero, coriolisCoeff_zero]
  · simp [anisoRawTerm_apply, coriolis3DCoeff_one, coriolisCoeff_one]

/-- Exact modewise $\varepsilon$-weighted inner-product cancellation of the 3D $\varepsilon$-Leray
and 2D horizontal Leray projectors when testing `anisoModalRHS a - peToAniso3 (peModalRHS u)`
against `U = a - peToAniso3 u`. -/
theorem anisoDiff_epsInner_identity {ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ}
    (hh : 0 < h) (hε0 : 0 < ε)
    {a : Fin 3 → Mode3 → ℂ} {u : Fin 2 → Mode3 → ℂ}
    (ha_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (ha_odd2 : ∀ k : Mode3, a 2 (modeVertReflect k) = -a 2 k)
    (hu_even : ∀ i k, u i (modeVertReflect k) = u i k)
    (hu_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k = 0)
    (k : Mode3) :
    let v := peToAniso3 L₁ L₂ h u
    let U : Fin 3 → Mode3 → ℂ := fun i m ↦ a i m - v i m
    (∑ i : Fin 3, (epsCompWeight ε i : ℂ) *
      (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
        peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
      starRingEnd ℂ (U i k)) =
    (∑ i : Fin 3, (epsCompWeight ε i : ℂ) *
      (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k -
        anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v i k) *
      starRingEnd ℂ (U i k)) +
    (ε ^ 2 : ℂ) *
      (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 2 k -
        baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) k) *
      starRingEnd ℂ (U 2 k) := by
  intro v U
  have hv_div := peToAniso3_div hh hu_div k
  have hU_div : (modeFreq L₁ L₂ h k 0 : ℂ) * U 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * U 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * U 2 k = 0 := by
    dsimp only [U]; linear_combination ha_div k - hv_div
  have hU_div2D : k 2 = 0 → (modeFreq L₁ L₂ h k 0 : ℂ) * U 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * U 1 k = 0 := fun hk2 ↦ by
    have hU_odd : ∀ m, U 2 (modeVertReflect m) = -U 2 m := fun m ↦ by
      dsimp only [U, v]; rw [ha_odd2 m, peToAniso3_odd2 hu_even m]; ring
    have hmr : modeVertReflect k = k := by
      ext j; fin_cases j <;> simp [hk2]
    have hU2_0 : U 2 k = 0 := by
      have h1 := hU_odd k; rw [hmr] at h1
      linear_combination (1 / 2 : ℂ) * h1
    rw [hU2_0, mul_zero, add_zero] at hU_div
    exact hU_div
  have hU_div_conj : (modeFreq L₁ L₂ h k 0 : ℂ) * starRingEnd ℂ (U 0 k) +
      (modeFreq L₁ L₂ h k 1 : ℂ) * starRingEnd ℂ (U 1 k) +
      (modeFreq L₁ L₂ h k 2 : ℂ) * starRingEnd ℂ (U 2 k) = 0 := by
    have h1 := congrArg (starRingEnd ℂ) hU_div
    simpa [map_add, map_mul, map_zero, Complex.conj_ofReal] using h1
  have hler2 := leray2D_inner_eq L₁ L₂ h k
    (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v j.castSucc k)
    (fun j ↦ U j.castSucc k) hU_div2D
  have hε2_ne : (ε : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hε0.ne')
  have hε_cancel : (ε : ℂ) ^ 2 * ((ε : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hε2_ne
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, anisoModalRHS_apply, peToAniso3_zero,
    peToAniso3_one, peToAniso3_two, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
    epsInvCompWeight_zero, epsInvCompWeight_one, epsInvCompWeight_two, Complex.ofReal_one,
    one_mul, Complex.ofReal_inv, Complex.ofReal_pow, Fin.castSucc_zero, Fin.castSucc_one]
      at hler2 ⊢
  rw [peModalRHS_eq_leray2D_anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h u 0 k,
    peModalRHS_eq_leray2D_anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h u 1 k]
  dsimp only [v] at hler2 ⊢
  linear_combination
    -Complex.I * anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k * hU_div_conj -
      Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) *
        anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k * starRingEnd ℂ (U 2 k) * hε_cancel -
      hler2

end PE3DEmbedding

/-! ### 2. Pointwise $H^2$ difference inner-product and residual bounds -/

section AnisoDiffPointwise

/-- Elementary spectral weight step: $|\xi_k|^2 W_n(k) \le W_{n+1}(k)$. -/
theorem modeFreqSq_mul_modeWeight_le (L₁ L₂ h : ℝ) (n : ℕ) (k : Mode3) :
    modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h n k ≤ modeWeight L₁ L₂ h (n + 1) k := by
  rw [modeWeight_def, modeWeight_def, pow_succ']
  have hnn : 0 ≤ (1 + modeFreqSq L₁ L₂ h k) ^ n :=
    pow_nonneg (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) n
  nlinarith

/-- Weighted $H^2$ pairing estimate when the zero mode of either `f` or `g` vanishes:
$2 |\sum_k W_2(k) \mathrm{Re}(f_k \overline{g_k})| \le \alpha \| \nabla g \|_{H^2}^2 +
\alpha^{-1} (1 + \lambda_1^{-1}) \|f\|_{H^1}^2$. -/
theorem aniso_w2_inner_zero_bound {L₁ L₂ h α : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (hα : 0 < α) {f g : Mode3 → ℂ} (hzero : f 0 = 0 ∨ g 0 = 0)
    (hf : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2)
    (hg : Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re) ∧
    2 * |∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re| ≤
      α * (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        α⁻¹ * (1 + (poincareFreqSq L₁ L₂ h)⁻¹) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) := by
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  let C : ℝ := 1 + (poincareFreqSq L₁ L₂ h)⁻¹
  have hC_pos : 0 < C := by positivity
  have hpt : ∀ k : Mode3,
      2 * ‖modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re‖ ≤
      α * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        α⁻¹ * C * (modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      have hfg0 : f 0 * starRingEnd ℂ (g 0) = 0 := by
        rcases hzero with hf0 | hg0
        · simp [hf0]
        · simp [hg0]
      rw [hfg0, Complex.zero_re, mul_zero, norm_zero, mul_zero]
      exact add_nonneg
        (mul_nonneg hα.le (mul_nonneg (mul_nonneg (modeFreqSq_nonneg _) (modeWeight_pos 2 _).le)
          (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hα.le) hC_pos.le)
          (mul_nonneg (modeWeight_pos 1 _).le (sq_nonneg _)))
    · have hfreq_ge : poincareFreqSq L₁ L₂ h ≤ modeFreqSq L₁ L₂ h k :=
        poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk0
      have h1_le : 1 ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * modeFreqSq L₁ L₂ h k := by
        have h := mul_le_mul_of_nonneg_left hfreq_ge (inv_nonneg.mpr hP_pos.le)
        rwa [inv_mul_cancel₀ hP_pos.ne'] at h
      have hw_sq : modeWeight L₁ L₂ h 2 k ^ 2 ≤
          C * (modeWeight L₁ L₂ h 1 k *
            (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k)) := by
        have hrel : modeWeight L₁ L₂ h 2 k ^ 2 =
            modeWeight L₁ L₂ h 1 k *
              (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h 2 k := by
          simp only [modeWeight_def]; ring
        rw [hrel]
        have h1p : 1 + modeFreqSq L₁ L₂ h k ≤ C * modeFreqSq L₁ L₂ h k := by
          dsimp only [C]; linarith
        have hmul := mul_le_mul_of_nonneg_left h1p
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
        have hmul2 := mul_le_mul_of_nonneg_right hmul
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
        linarith
      have hre : ‖modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re‖ ≤
          modeWeight L₁ L₂ h 2 k * ‖f k‖ * ‖g k‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (modeWeight_pos 2 k).le, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (modeWeight_pos 2 k).le
        exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      have hsq : (modeWeight L₁ L₂ h 2 k * ‖f k‖ * ‖g k‖) ^ 2 ≤
          (α⁻¹ * C * (modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2)) *
            (α * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2)) := by
        have hcan : α⁻¹ * C * (modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
            (α * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2)) =
            C * (modeWeight L₁ L₂ h 1 k *
              (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k)) *
              (‖f k‖ ^ 2 * ‖g k‖ ^ 2) := by
          field_simp [hα.ne']
        rw [hcan]
        have hm := mul_le_mul_of_nonneg_right hw_sq
          (mul_nonneg (sq_nonneg ‖f k‖) (sq_nonneg ‖g k‖))
        linarith only [hm, show (modeWeight L₁ L₂ h 2 k * ‖f k‖ * ‖g k‖) ^ 2 =
          modeWeight L₁ L₂ h 2 k ^ 2 * (‖f k‖ ^ 2 * ‖g k‖ ^ 2) by ring]
      set A := α * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2)
      set B := α⁻¹ * C * (modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2)
      have hA : 0 ≤ A := mul_nonneg hα.le
        (mul_nonneg (mul_nonneg (modeFreqSq_nonneg _) (modeWeight_pos 2 _).le) (sq_nonneg _))
      have hB : 0 ≤ B := mul_nonneg (mul_nonneg (inv_nonneg.mpr hα.le) hC_pos.le)
        (mul_nonneg (modeWeight_pos 1 _).le (sq_nonneg _))
      have h2ab : 2 * (modeWeight L₁ L₂ h 2 k * ‖f k‖ * ‖g k‖) ≤ A + B := by
        have h4 : (2 * (modeWeight L₁ L₂ h 2 k * ‖f k‖ * ‖g k‖)) ^ 2 ≤
            (A + B) ^ 2 := by
          nlinarith [sq_nonneg (A - B)]
        exact le_of_sq_le_sq h4 (add_nonneg hA hB)
      linarith
  have hdom : Summable fun k ↦
      (1 / 2 : ℝ) *
        (α * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
          α⁻¹ * C * (modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2)) :=
    ((hg.mul_left α).add (hf.mul_left (α⁻¹ * C))).mul_left (1 / 2)
  have hsumm_norm : Summable fun k ↦
      ‖modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by linarith [hpt k]) hdom
  refine ⟨hsumm_norm.of_norm, ?_⟩
  have hts : 2 * (∑' k : Mode3,
        ‖modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re‖) ≤
      α * (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        α⁻¹ * C * (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) := by
    have hle := (hsumm_norm.mul_left 2).tsum_le_tsum hpt
      ((hg.mul_left α).add (hf.mul_left (α⁻¹ * C)))
    rw [(hg.mul_left α).tsum_add (hf.mul_left (α⁻¹ * C)), tsum_mul_left, tsum_mul_left,
      tsum_mul_left] at hle
    exact hle
  have habs : |∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re| ≤
      ∑' k : Mode3, ‖modeWeight L₁ L₂ h 2 k * (f k * starRingEnd ℂ (g k)).re‖ := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm
  linarith

/-- $H^1$ bound on the vertical-momentum PE residual
`r3 = anisoRawTerm (peToAniso3 u) 2 - baroclinicCoeff (peModalRHS u)`. -/
theorem anisoDiff_res3_h1_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h M₃ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM₃ : 0 ≤ M₃)
    {u : Fin 2 → Mode3 → ℂ}
    (hu4 : ∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖u i k‖ ^ 2)
    (hu3_le : (∑ i : Fin 2, ∑' k : Mode3,
      modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2) ≤ M₃) :
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    let v := peToAniso3 L₁ L₂ h u
    let r3 : Mode3 → ℂ := fun k ↦
      anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 2 k -
        baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) k
    let gPE : ℝ := ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2
    let dtPE : ℝ := ∑ i : Fin 2, ∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u i k‖ ^ 2
    (Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖r3 k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖r3 k‖ ^ 2) ≤
        (3 * νmax ^ 2 * h ^ 2 + 72 * S * (1 + h ^ 2) * h ^ 2 * M₃) * gPE +
          3 * h ^ 2 * dtPE := by
  intro νmax S v r3 gPE dtPE
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hu3 : ∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hu4 i)
  have hu2 : ∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hu3 i)
  have hu_g3 : ∀ i : Fin 2, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le) (sq_nonneg _))
      (fun k ↦ by
        have hle : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k ≤
            modeWeight L₁ L₂ h 4 k := by
          rw [modeWeight_def, modeWeight_def, pow_succ]
          have hnn : 0 ≤ (1 + modeFreqSq L₁ L₂ h k) ^ 3 :=
            pow_nonneg (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) 3
          nlinarith
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hu4 i)
  obtain ⟨hv2_h2, hv_h2_le⟩ := baroclinic_h2_le_h3 hh hu3 hu3_le
  obtain ⟨hv2_g2, hv2_g2_le⟩ := baroclinic_grad_modeWeight_le hh 2 hu_g3
  have hv2_g1 : Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖v 2 k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 1 ≤ 2) k)
          (modeFreqSq_nonneg k)) (sq_nonneg _)) hv2_g2
  have hv2_g1_le : (∑' k,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖v 2 k‖ ^ 2) ≤ h ^ 2 * gPE :=
    (hv2_g1.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 1 ≤ 2) k)
        (modeFreqSq_nonneg k)) (sq_nonneg _)) hv2_g2).trans hv2_g2_le
  have hv_h1_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖u 0 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 1 k * ‖u 1 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 1 k * ‖v 2 k‖ ^ 2) ≤ (1 + h ^ 2) * M₃ := by
    have h12 : ∀ (f : Mode3 → ℂ),
        (Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) →
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2 := fun f hf ↦
      (summable_modeWeight_mono (by decide : 1 ≤ 2) hf).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (modeWeight_mono_order (by decide : 1 ≤ 2) k)
          (sq_nonneg _)) hf
    dsimp only [v, peToAniso3_two]
    linarith [h12 (u 0) (hu2 0), h12 (u 1) (hu2 1),
      h12 (baroclinicCoeff L₁ L₂ h u) hv2_h2, hv_h2_le]
  let t_visc : Mode3 → ℂ := fun k ↦
    -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * v 2 k
  let t_conv : Mode3 → ℂ := fun k ↦ convect3DCoeff L₁ L₂ h u (v 2) (v 2) k
  let t_dt : Mode3 → ℂ := fun k ↦
    baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) k
  have hr3_eq : ∀ k, r3 k = t_visc k - t_conv k - t_dt k := fun k ↦ by
    simp only [r3, t_visc, t_conv, t_dt, anisoRawTerm_apply, coriolis3DCoeff_two, sub_zero,
      anisoHoriz_peToAniso3, v]
  have hvisc_pt : ∀ k, modeWeight L₁ L₂ h 1 k * ‖t_visc k‖ ^ 2 ≤
      νmax ^ 2 *
        (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2) := fun k ↦ by
    have hvc : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤
        νmax * modeFreqSq L₁ L₂ h k :=
      anisoViscCoeff_le_max_mul_modeFreqSq L₁ L₂ h k
    have hvc_nn := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k
    have hsq : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤
        νmax ^ 2 * modeFreqSq L₁ L₂ h k ^ 2 := by
      have := pow_le_pow_left₀ hvc_nn hvc 2; rwa [mul_pow] at this
    have hnorm : ‖t_visc k‖ ^ 2 =
        anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖v 2 k‖ ^ 2 := by
      simp only [t_visc, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hvc_nn, mul_pow]
    have hmw : modeWeight L₁ L₂ h 1 k * modeFreqSq L₁ L₂ h k ^ 2 ≤
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k := by
      simp only [modeWeight_def]
      have hfq := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
      nlinarith [sq_nonneg (modeFreqSq L₁ L₂ h k)]
    rw [hnorm]
    have h1 := mul_le_mul_of_nonneg_left hsq
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v 2 k‖)
    have h3 := mul_le_mul_of_nonneg_left hmw (sq_nonneg νmax)
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v 2 k‖)
    linarith
  have hvisc_s : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖t_visc k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
      hvisc_pt (hv2_g2.mul_left (νmax ^ 2))
  have hvisc_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖t_visc k‖ ^ 2) ≤
      νmax ^ 2 * h ^ 2 * gPE := by
    calc _ ≤ ∑' k, νmax ^ 2 *
            (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2) :=
          hvisc_s.tsum_le_tsum hvisc_pt (hv2_g2.mul_left (νmax ^ 2))
      _ = νmax ^ 2 *
            ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2 :=
          tsum_mul_left
      _ ≤ νmax ^ 2 * (h ^ 2 * gPE) := mul_le_mul_of_nonneg_left hv2_g2_le (sq_nonneg νmax)
      _ = νmax ^ 2 * h ^ 2 * gPE := by ring
  obtain ⟨hconv_s, hconv_bd⟩ := convect3DCoeff_h1_bound_h1_h2 hL₁ hL₂ hh hu2 hv2_h2 hv2_g2
  have hconv_s' : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖t_conv k‖ ^ 2 := hconv_s
  have hconv_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖t_conv k‖ ^ 2) ≤
      24 * S * (1 + h ^ 2) * h ^ 2 * M₃ * gPE := by
    have h1 := mul_le_mul hv_h1_le hv2_g2_le
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _)) (by positivity)
    have h2 := mul_le_mul hv_h2_le hv2_g1_le
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
        (sq_nonneg _)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 12 * S)
    dsimp only [t_conv, v, peToAniso3_two, S, gPE] at h3 ⊢
    change _ ≤ _ at hconv_bd
    have h23 : (2 + 1 : ℕ) = 3 := rfl
    rw [h23] at h3
    linarith [hconv_bd]
  have hdt_s_comp : ∀ i : Fin 2, Summable fun k : Mode3 ↦
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u i k‖ ^ 2 := fun i ↦ by
    have hraw_w2 : ∀ j : Fin 2, Summable fun k : Mode3 ↦
        modeWeight L₁ L₂ h 2 k *
          ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * u j k -
            coriolisCoeff γ u j k -
            convect3DCoeff L₁ L₂ h u (v 2) (u j) k‖ ^ 2 := fun j ↦ by
      have hv_j : Summable fun k ↦
          modeWeight L₁ L₂ h 2 k *
            ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * u j k‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
          (fun k ↦ ?_) ((hu4 j).mul_left (νmax ^ 2))
        have hvc : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤
            νmax * modeFreqSq L₁ L₂ h k :=
          anisoViscCoeff_le_max_mul_modeFreqSq L₁ L₂ h k
        have hvc_nn := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k
        have hsq : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤
            νmax ^ 2 * modeFreqSq L₁ L₂ h k ^ 2 := by
          have := pow_le_pow_left₀ hvc_nn hvc 2; rwa [mul_pow] at this
        have hnorm : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * u j k‖ ^ 2 =
            anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 * ‖u j k‖ ^ 2 := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hvc_nn, mul_pow]
        have hmw : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ^ 2 ≤
            modeWeight L₁ L₂ h 4 k := by
          simp only [modeWeight_def]
          have hfq := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
          nlinarith [sq_nonneg (modeFreqSq L₁ L₂ h k), sq_nonneg (1 + modeFreqSq L₁ L₂ h k)]
        rw [hnorm]
        have h1 := mul_le_mul_of_nonneg_left hsq
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u j k‖)
        have h3 := mul_le_mul_of_nonneg_left hmw (sq_nonneg νmax)
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u j k‖)
        linarith
      have hcor_j : Summable fun k ↦
          modeWeight L₁ L₂ h 2 k * ‖coriolisCoeff γ u j k‖ ^ 2 := by
        fin_cases j
        · refine ((hu2 1).mul_left (γ ^ 2)).congr fun k ↦ ?_
          simp only [Fin.zero_eta, coriolisCoeff_zero, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]; ring
        · refine ((hu2 0).mul_left (γ ^ 2)).congr fun k ↦ ?_
          simp only [Fin.mk_one, coriolisCoeff_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hconv_j : Summable fun k ↦
          modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h u (v 2) (u j) k‖ ^ 2 :=
        (convect3DCoeff_h2_bound hL₁ hL₂ hh hu2 hv2_h2 (hu3 j)).1
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
        (fun k ↦ ?_) (((hv_j.add hcor_j).add hconv_j).mul_left 3)
      have h3 : ∀ z₀ z₁ z₂ : ℂ, ‖z₀ - z₁ - z₂‖ ^ 2 ≤
          3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
        intro z₀ z₁ z₂
        have h1 : ‖z₀ - z₁ - z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖), sq_nonneg (‖z₀‖ - ‖z₂‖),
          sq_nonneg (‖z₁‖ - ‖z₂‖)]
      have h3k := h3 (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * u j k)
        (coriolisCoeff γ u j k) (convect3DCoeff L₁ L₂ h u (v 2) (u j) k)
      have hm := mul_le_mul_of_nonneg_left h3k
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
      linarith
    refine Summable.of_nonneg_of_le
      (fun k ↦ by
        split_ifs
        · simp
        · exact mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      (fun k ↦ ?_) ((hraw_w2 0).add (hraw_w2 1))
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, zero_mul]
      exact add_nonneg (mul_nonneg (modeWeight_pos 2 _).le (sq_nonneg _))
        (mul_nonneg (modeWeight_pos 2 _).le (sq_nonneg _))
    · simp only [hk0, ↓reduceIte, peModalRHS_def]
      let raw : Fin 2 → ℂ := fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * u j k - coriolisCoeff γ u j k -
          convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k
      have hler := leray2D_norm_sq_le L₁ L₂ h k raw
      have hi_le : ‖leray2D L₁ L₂ h k raw i‖ ^ 2 ≤
          ‖raw 0‖ ^ 2 + ‖raw 1‖ ^ 2 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at hler
        fin_cases i
        · simp only [Fin.zero_eta]
          linarith [sq_nonneg ‖leray2D L₁ L₂ h k raw 1‖]
        · simp only [Fin.mk_one]
          linarith [sq_nonneg ‖leray2D L₁ L₂ h k raw 0‖]
      have hm := mul_le_mul_of_nonneg_left hi_le
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
      dsimp only [raw, v, peToAniso3_two] at hm ⊢
      linarith
  have hdt_pt : ∀ k : Mode3, modeWeight L₁ L₂ h 1 k * ‖t_dt k‖ ^ 2 ≤
      h ^ 2 * ((if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u 0 k‖ ^ 2 +
        (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u 1 k‖ ^ 2) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : t_dt 0 = 0 := by simp [t_dt, baroclinicCoeff_def]
      simp [h0]
    · simp only [hk0, ↓reduceIte]
      have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh
        (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) k
      have hmw : modeWeight L₁ L₂ h 1 k * modeFreqSq L₁ L₂ h k ≤
          modeWeight L₁ L₂ h 2 k := by
        simp only [modeWeight_def]
        nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
      have h1 := mul_le_mul_of_nonneg_left hb
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
      have h2 := mul_le_mul_of_nonneg_right hmw
        (add_nonneg (sq_nonneg ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u 0 k‖)
          (sq_nonneg ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u 1 k‖))
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
      linarith
  have hdt_s : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖t_dt k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
      hdt_pt (((hdt_s_comp 0).add (hdt_s_comp 1)).mul_left (h ^ 2))
  have hdt_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖t_dt k‖ ^ 2) ≤ h ^ 2 * dtPE := by
    have hle := hdt_s.tsum_le_tsum hdt_pt (((hdt_s_comp 0).add (hdt_s_comp 1)).mul_left (h ^ 2))
    rw [tsum_mul_left, (hdt_s_comp 0).tsum_add (hdt_s_comp 1)] at hle
    simpa only [dtPE, Fin.sum_univ_two] using hle
  have hr3_pt : ∀ k, modeWeight L₁ L₂ h 1 k * ‖r3 k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 1 k * ‖t_visc k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖t_conv k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖t_dt k‖ ^ 2) := fun k ↦ by
    rw [hr3_eq k]
    have h1 : ‖t_visc k - t_conv k - t_dt k‖ ≤
        ‖t_visc k‖ + ‖t_conv k‖ + ‖t_dt k‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ‖t_visc k - t_conv k - t_dt k‖ ^ 2 ≤
        3 * (‖t_visc k‖ ^ 2 + ‖t_conv k‖ ^ 2 + ‖t_dt k‖ ^ 2) := by
      nlinarith [sq_nonneg (‖t_visc k‖ - ‖t_conv k‖),
        sq_nonneg (‖t_visc k‖ - ‖t_dt k‖), sq_nonneg (‖t_conv k‖ - ‖t_dt k‖)]
    have hm := mul_le_mul_of_nonneg_left h3
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
    linarith
  have hr3_s : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖r3 k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
      hr3_pt (((hvisc_s.add hconv_s').add hdt_s).mul_left 3)
  refine ⟨hr3_s, ?_⟩
  have hle := hr3_s.tsum_le_tsum hr3_pt (((hvisc_s.add hconv_s').add hdt_s).mul_left 3)
  rw [tsum_mul_left, (hvisc_s.add hconv_s').tsum_add hdt_s, hvisc_s.tsum_add hconv_s'] at hle
  linarith

/-- Self-convection $H^2$ estimate for a 3D divergence-free odd-vertical-component difference field
`U`, with an $\varepsilon$-independent constant scaling as $K_{\mathrm{nl}} \sqrt{E} D$. -/
theorem anisoDiff_convect_U_U_bound {L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {U : Fin 3 → Mode3 → ℂ}
    (hU_herm : ∀ i k, U i (-k) = starRingEnd ℂ (U i k))
    (hU_odd2 : ∀ k, U 2 (modeVertReflect k) = -U 2 k)
    (hU_div : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * U 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * U 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * U 2 k = 0)
    (hU_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖U i k‖ ^ 2) :
    let E : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
    let D : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
    let K_nl : ℝ := 12 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) + 1
    (∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re) ∧
    (∑ i : Fin 3, 2 * epsCompWeight ε i * |∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re|) ≤
      K_nl * Real.sqrt E * D := by
  intro E D K_nl
  have hS_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  have hU_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hU_h3 i)
  have hU_h1 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 1 ≤ 2) (hU_h2 i)
  have hU_l2 : ∀ i, Summable fun k ↦ ‖U i k‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) (hU_h2 i)
  have hU_l1 : ∀ i, Summable fun k ↦ ‖U i k‖ := fun i ↦
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hU_h2 i)
  have hU_g2 : ∀ i, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k)
        (sq_nonneg _)) (hU_h3 i)
  have hU_g1 : ∀ i, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k)
        (sq_nonneg _)) (hU_h2 i)
  have hU2_eq : U 2 = baroclinicCoeff L₁ L₂ h (anisoHoriz U) :=
    funext (eq_baroclinicCoeff_of_div3D_odd hh hU_div hU_odd2).2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _))
  have hUh_h2_le : (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2) ≤ E := by
    dsimp only [E]
    rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, one_mul, one_mul]
    have h2_nn : 0 ≤ epsCompWeight ε 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2 :=
      mul_nonneg (epsCompWeight_nonneg ε 2)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    linarith
  have hUh_h1_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) ≤ E := by
    have h12 : ∀ j : Fin 3, (∑' k, modeWeight L₁ L₂ h 1 k * ‖U j k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 2 k * ‖U j k‖ ^ 2 := fun j ↦
      (hU_h1 j).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (modeWeight_mono_order (by decide : 1 ≤ 2) k) (sq_nonneg _)) (hU_h2 j)
    linarith [h12 0, h12 1]
  have hU2_h1_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 2 k‖ ^ 2) ≤ h ^ 2 * E := by
    rw [hU2_eq]
    have hb := (baroclinic_modeWeight_le_grad (L₁ := L₁) (L₂ := L₂) hh 1 (u := anisoHoriz U)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_g1])).2
    have hle : ∀ j : Fin 3,
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U j k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 2 k * ‖U j k‖ ^ 2 := fun j ↦
      (hU_g1 j).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k) (sq_nonneg _)) (hU_h2 j)
    rw [Fin.sum_univ_two, anisoHoriz_zero, anisoHoriz_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hle 0, hle 1]) (sq_nonneg h))
  have hU2_h2_le : (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2) ≤ h ^ 2 * D := by
    rw [hU2_eq]
    have hb := (baroclinic_modeWeight_le_grad (L₁ := L₁) (L₂ := L₂) hh 2 (u := anisoHoriz U)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_g2])).2
    rw [Fin.sum_univ_two, anisoHoriz_zero, anisoHoriz_one] at hb
    have hUh_g2_le :
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2) ≤
        D := by
      dsimp only [D]
      rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, one_mul, one_mul]
      have h2_nn : 0 ≤ epsCompWeight ε 2 *
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2 :=
        mul_nonneg (epsCompWeight_nonneg ε 2)
          (tsum_nonneg fun k ↦ mul_nonneg
            (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_left hUh_g2_le (sq_nonneg h))
  have hcomp : ∀ i : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re) ∧
      2 * epsCompWeight ε i * |∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re| ≤
        4 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) *
          Real.sqrt E * D := fun i ↦ by
    obtain ⟨hc_h1, hc_bd⟩ := convect3DCoeff_h1_bound_h1_h2 (uh := anisoHoriz U) (u3 := U 2)
      (g := U i) hL₁ hL₂ hh
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_h2])
      (hU_h2 2) (hU_g2 i)
    obtain ⟨hs, hsq⟩ := convect3DCoeff_w2_inner_sq_le
      (uh := anisoHoriz U) (u3 := U 2) (g := U i)
      (fun j k ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_herm])
      (hU_herm 2) (by simpa [anisoHoriz_zero, anisoHoriz_one] using hU_div)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_l1])
      (hU_l1 2) hc_h1 (hU_l2 i) (hU_g2 i)
    refine ⟨hs, ?_⟩
    have hw_nn : 0 ≤ epsCompWeight ε i := epsCompWeight_nonneg ε i
    have hgi2_le : epsCompWeight ε i *
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) ≤ D :=
      Finset.single_le_sum
        (f := fun j ↦ epsCompWeight ε j *
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U j k‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
          (tsum_nonneg fun k ↦ mul_nonneg
            (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
            (sq_nonneg _))) (Finset.mem_univ i)
    have hgi1_le_E : epsCompWeight ε i *
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2) ≤
        E := by
      have h1 :
          (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 :=
        (hU_g1 i).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k) (sq_nonneg _)) (hU_h2 i)
      exact (mul_le_mul_of_nonneg_left h1 hw_nn).trans (Finset.single_le_sum
        (f := fun j ↦ epsCompWeight ε j * ∑' k, modeWeight L₁ L₂ h 2 k * ‖U j k‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
        (Finset.mem_univ i))
    have hgi1_le_D : epsCompWeight ε i *
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2) ≤
        D := by
      have h1 :
          (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2) ≤
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 :=
        (hU_g1 i).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 1 ≤ 2) k)
            (modeFreqSq_nonneg k)) (sq_nonneg _)) (hU_g2 i)
      exact (mul_le_mul_of_nonneg_left h1 hw_nn).trans hgi2_le
    have hwc_le : epsCompWeight ε i *
        (∑' k, modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k‖ ^ 2) ≤
        24 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * E * D := by
      have hmul := mul_le_mul_of_nonneg_left hc_bd hw_nn
      simp only [anisoHoriz_zero, anisoHoriz_one] at hmul
      set s1 := (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 2 k‖ ^ 2)
      set s2h := (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2)
      set s2v := ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2
      set g2 := ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
      set g1 := ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2
      have hs1_le : s1 ≤ (1 + h ^ 2) * E := by linarith
      have hg2_nn : 0 ≤ epsCompWeight ε i * g2 := mul_nonneg hw_nn
        (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
          (sq_nonneg _))
      have hg1_nn : 0 ≤ epsCompWeight ε i * g1 := mul_nonneg hw_nn
        (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
          (sq_nonneg _))
      have ht1 : s1 * (epsCompWeight ε i * g2) ≤ (1 + h ^ 2) * E * D :=
        mul_le_mul hs1_le hgi2_le hg2_nn (by positivity)
      have ht2a : s2h * (epsCompWeight ε i * g1) ≤ E * D :=
        mul_le_mul hUh_h2_le hgi1_le_D hg1_nn hE_nn
      have ht2b : s2v * (epsCompWeight ε i * g1) ≤ (h ^ 2 * D) * E :=
        mul_le_mul hU2_h2_le hgi1_le_E hg1_nn (by positivity)
      have hcomb : epsCompWeight ε i * (s1 * g2 + (s2h + s2v) * g1) ≤
          2 * (1 + h ^ 2) * E * D := by linarith
      have hmul2 := mul_le_mul_of_nonneg_left hcomb
        (by positivity : 0 ≤ 12 * sobolevConst L₁ L₂ h)
      linarith
    have hsq_tot : (2 * epsCompWeight ε i * |∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k *
          starRingEnd ℂ (U i k)).re|) ^ 2 ≤
        (4 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) * Real.sqrt E * D) ^ 2 := by
      have h1 : (2 * epsCompWeight ε i * |∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k *
            starRingEnd ℂ (U i k)).re|) ^ 2 =
          4 * epsCompWeight ε i ^ 2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k *
              starRingEnd ℂ (U i k)).re) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * epsCompWeight ε i ^ 2)
      have h3 : 4 * epsCompWeight ε i ^ 2 * (4 * (∑' k, modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k‖ ^ 2) *
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2)) =
          16 * (epsCompWeight ε i * (∑' k, modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k‖ ^ 2)) *
          (epsCompWeight ε i * (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
            ‖U i k‖ ^ 2)) := by ring
      have h4 : 16 * (epsCompWeight ε i * (∑' k, modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k‖ ^ 2)) *
          (epsCompWeight ε i * (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
            ‖U i k‖ ^ 2)) ≤
          16 * (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * E * D) * D :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwc_le (by norm_num)) hgi2_le
          (mul_nonneg hw_nn (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k)
            (modeWeight_pos 2 k).le) (sq_nonneg _))) (by positivity)
      have h5 : (4 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) *
            Real.sqrt E * D) ^ 2 =
          16 * (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * E * D) * D := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE_nn]; ring
      linarith
    exact le_of_sq_le_sq hsq_tot (by positivity)
  refine ⟨fun i ↦ (hcomp i).1, ?_⟩
  rw [Fin.sum_univ_three]
  have h012 : 4 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) * Real.sqrt E * D +
      4 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) * Real.sqrt E * D +
      4 * Real.sqrt (24 * sobolevConst L₁ L₂ h * (1 + h ^ 2)) * Real.sqrt E * D ≤
      K_nl * Real.sqrt E * D := by
    dsimp only [K_nl]
    nlinarith [mul_nonneg (Real.sqrt_nonneg E) hD_nn]
  linarith [(hcomp 0).2, (hcomp 1).2, (hcomp 2).2]

end AnisoDiffPointwise

end TauCeti.PDE

end

end
