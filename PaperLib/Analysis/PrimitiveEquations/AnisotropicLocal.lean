module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicGalerkin
public import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall

/-!
# Local Uniform $H^2$ Bounds and Parabolic Smoothing for 3D $\varepsilon$-Anisotropic NS

This module proves uniform-in-`N` local $H^2$ bounds, automatic unclamping, $L^2(0, \delta; H^3)$
dissipation bounds, and instantaneous $t \cdot E_3^\varepsilon(t)$ parabolic smoothing for the
clamped 3D $\varepsilon$-anisotropic Galerkin approximations defined in `AnisotropicGalerkin`.

## Main sections

1. **Weighted $H^s$ energies and uniform local $H^2 / L^2 H^3$ bounds**: `anisoStateEnergy`,
   `anisoStateDissip`, `anisoLocalQuadConst`, `anisoLocalStep`, `anisoGalerkinSol_energy_id`,
   `anisoGalerkinSol_energy_deriv_le`, `anisoGalerkinSol_h2_integral_ineq`, and
   `anisoGalerkinSol_uniform_bounds`.
2. **Instantaneous $t \cdot E_3^\varepsilon$ parabolic smoothing**: `anisoSmoothRate`,
   `anisoSmoothConst`, and `anisoGalerkinSol_h3_smoothing` via `integral_prod_rule_of_eq_integral`
   and `gronwall_integral_with_dissipation`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Weighted $H^s$ Galerkin energy identities and uniform local $H^2 / L^2 H^3$ bounds -/

section AnisoUniformLocalBounds

/-- $\varepsilon$-weighted spectral $H^s$ energy of a state `x : AnisoState N`. -/
def anisoStateEnergy (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) : ℝ :=
  ∑ i : Fin 3, epsCompWeight ε i *
    ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2

@[simp] theorem anisoStateEnergy_def (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) :
    anisoStateEnergy L₁ L₂ h ε s N x =
      ∑ i : Fin 3, epsCompWeight ε i *
        ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2 := rfl

/-- $\varepsilon$-weighted spectral dissipation
$\sum_i w_i^\varepsilon \sum_k W_s(k) |\xi_k|^2 \|x_{i,k}\|^2$ on `AnisoState N`. -/
def anisoStateDissip (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) : ℝ :=
  ∑ i : Fin 3, epsCompWeight ε i *
    ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * modeFreqSq L₁ L₂ h k.1 * ‖x i k‖ ^ 2

@[simp] theorem anisoStateDissip_def (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) :
    anisoStateDissip L₁ L₂ h ε s N x =
      ∑ i : Fin 3, epsCompWeight ε i *
        ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * modeFreqSq L₁ L₂ h k.1 * ‖x i k‖ ^ 2 := rfl

theorem anisoStateEnergy_nonneg (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) :
    0 ≤ anisoStateEnergy L₁ L₂ h ε s N x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (modeWeight_pos s k.1).le (sq_nonneg _))

theorem anisoStateDissip_nonneg (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) :
    0 ≤ anisoStateDissip L₁ L₂ h ε s N x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
    (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (modeWeight_pos s k.1).le (modeFreqSq_nonneg k.1)) (sq_nonneg _))

theorem anisoStateEnergy_succ_eq_add_dissip (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) :
    anisoStateEnergy L₁ L₂ h ε (s + 1) N x =
      anisoStateEnergy L₁ L₂ h ε s N x + anisoStateDissip L₁ L₂ h ε s N x := by
  simp only [anisoStateEnergy_def, anisoStateDissip_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [modeWeight_def, modeWeight_def, pow_succ]; ring

theorem anisoStateEnergy_eq_tsum (L₁ L₂ h ε : ℝ) (s N : ℕ) (x : AnisoState N) :
    anisoStateEnergy L₁ L₂ h ε s N x =
      ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖anisoEmbed N x i k‖ ^ 2 := by
  rw [anisoStateEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk], ← Finset.sum_coe_sort (modeBox N)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

theorem anisoStateEnergy_clampBall_le (L₁ L₂ h ε : ℝ) {R : ℝ} (hR : 0 ≤ R) (s N : ℕ)
    (x : AnisoState N) :
    anisoStateEnergy L₁ L₂ h ε s N (ballRetract R x) ≤ anisoStateEnergy L₁ L₂ h ε s N x := by
  by_cases hnorm : ‖x‖ ≤ R
  · rw [ballRetract_eq_self hnorm]
  · have hcl : ballRetract R x = (R / ‖x‖) • x := by
      change (if ‖x‖ ≤ R then x else (R / ‖x‖) • x) = _
      simp only [hnorm, ↓reduceIte]
    rw [hcl]; push Not at hnorm
    have hlam_nn : 0 ≤ R / ‖x‖ := div_nonneg hR (norm_nonneg x)
    have hlam_sq : (R / ‖x‖) ^ 2 ≤ 1 := by
      have h1 : R / ‖x‖ ≤ 1 := (div_le_one (lt_of_le_of_lt hR hnorm)).mpr hnorm.le
      nlinarith
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (epsCompWeight_nonneg ε i)
    have hpt : ‖((R / ‖x‖) • x) i k‖ ^ 2 ≤ ‖x i k‖ ^ 2 := by
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hlam_nn, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hlam_sq
    exact mul_le_mul_of_nonneg_left hpt (modeWeight_pos s k.1).le

theorem eps_sq_mul_norm_sq_le_anisoStateEnergy {L₁ L₂ h ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (s N : ℕ) (x : AnisoState N) :
    ε ^ 2 * ‖x‖ ^ 2 ≤ anisoStateEnergy L₁ L₂ h ε s N x := by
  have hnorm_le : ‖x‖ ≤ ε⁻¹ * Real.sqrt (anisoStateEnergy L₁ L₂ h ε s N x) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
    have hmw : 1 ≤ modeWeight L₁ L₂ h s k.1 := by
      rw [modeWeight_def]
      exact one_le_pow₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k.1])
    have h1 : ε ^ 2 * ‖x i k‖ ^ 2 ≤
        epsCompWeight ε i * (modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2) :=
      mul_le_mul (eps_sq_le_epsCompWeight hε0.le hε1 i)
        (by nlinarith [sq_nonneg ‖x i k‖]) (sq_nonneg _) (epsCompWeight_nonneg ε i)
    have h2 : epsCompWeight ε i * (modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2) ≤
        anisoStateEnergy L₁ L₂ h ε s N x := by
      have hk := Finset.single_le_sum
        (f := fun m : ModeBoxSub N ↦ modeWeight L₁ L₂ h s m.1 * ‖x i m‖ ^ 2)
        (fun m _ ↦ mul_nonneg (modeWeight_pos s m.1).le (sq_nonneg _)) (Finset.mem_univ k)
      exact (mul_le_mul_of_nonneg_left hk (epsCompWeight_nonneg ε i)).trans
        (Finset.single_le_sum
          (f := fun j : Fin 3 ↦ epsCompWeight ε j *
            ∑ m : ModeBoxSub N, modeWeight L₁ L₂ h s m.1 * ‖x j m‖ ^ 2)
          (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
            (Finset.sum_nonneg fun m _ ↦ mul_nonneg (modeWeight_pos s m.1).le (sq_nonneg _)))
          (Finset.mem_univ i))
    have h3 : ε * ‖x i k‖ ≤ Real.sqrt (anisoStateEnergy L₁ L₂ h ε s N x) :=
      (Real.le_sqrt (by positivity) (anisoStateEnergy_nonneg L₁ L₂ h ε s N x)).mpr
        (by rw [mul_pow]; exact h1.trans h2)
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hε0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at h4
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hnorm_le 2
  rw [mul_pow, Real.sq_sqrt (anisoStateEnergy_nonneg L₁ L₂ h ε s N x)] at hsq
  have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)
  have hcan : ε ^ 2 * (ε⁻¹ ^ 2 * anisoStateEnergy L₁ L₂ h ε s N x) =
      anisoStateEnergy L₁ L₂ h ε s N x := by field_simp [hε0.ne']
  linarith only [hm, hcan]

theorem anisoStateEnergy_anisoTrunc_le (L₁ L₂ h ε : ℝ) (s N : ℕ) {a₀ : Fin 3 → Mode3 → ℂ}
    (ha₀ : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖a₀ i k‖ ^ 2) :
    anisoStateEnergy L₁ L₂ h ε s N (anisoTrunc N a₀) ≤
      ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a₀ i k‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (epsCompWeight_nonneg ε i)
  have heq : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖anisoTrunc N a₀ i k‖ ^ 2) =
      ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖a₀ i k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (modeBox N)]; rfl
  rw [heq]
  exact (ha₀ i).sum_le_tsum (modeBox N) fun k _ ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)

theorem anisoStateEnergy_unweighted_le {L₁ L₂ h ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (s N : ℕ) (x : AnisoState N) :
    (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖anisoEmbed N x 0 k‖ ^ 2) +
      (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖anisoEmbed N x 1 k‖ ^ 2) +
      (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖anisoEmbed N x 2 k‖ ^ 2) ≤
      (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε s N x := by
  rw [anisoStateEnergy_eq_tsum, Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one,
    epsCompWeight_two, one_mul, one_mul]
  have hinv_ge : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hε0)).mpr (by nlinarith)
  have hnn : ∀ i : Fin 3, 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖anisoEmbed N x i k‖ ^ 2 :=
    fun i ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)
  have hcan : (ε ^ 2)⁻¹ * (ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h s k *
      ‖anisoEmbed N x 2 k‖ ^ 2) =
      ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖anisoEmbed N x 2 k‖ ^ 2 := by
    field_simp [hε0.ne']
  nlinarith [hnn 0, hnn 1, hnn 2]

/-- Quadratic growth constant for the local $H^2$ anisotropic Navier–Stokes energy inequality. -/
def anisoLocalQuadConst (ν₁ ν₂ ν₃ L₁ L₂ h ε : ℝ) : ℝ :=
  min ν₁ (min ν₂ ν₃) + 3 * h1ProdConst L₁ L₂ h / (min ν₁ (min ν₂ ν₃) * ε ^ 2)

@[simp] theorem anisoLocalQuadConst_def (ν₁ ν₂ ν₃ L₁ L₂ h ε : ℝ) :
    anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε =
      min ν₁ (min ν₂ ν₃) + 3 * h1ProdConst L₁ L₂ h / (min ν₁ (min ν₂ ν₃) * ε ^ 2) := rfl

theorem anisoLocalQuadConst_pos {ν₁ ν₂ ν₃ L₁ L₂ h ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) : 0 < anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε := by
  rw [anisoLocalQuadConst_def]
  have hν : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hhp := h1ProdConst_nonneg hL₁ hL₂ hh
  positivity

/-- Explicit positive local existence horizon for 3D $\varepsilon$-anisotropic data with
$E_2^\varepsilon(a_0) \le M$. -/
def anisoLocalStep (ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ) : ℝ :=
  1 / (8 * anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε * (M + 1))

@[simp] theorem anisoLocalStep_def (ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ) :
    anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M =
      1 / (8 * anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε * (M + 1)) := rfl

theorem anisoLocalStep_pos {ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) (hM : 0 ≤ M) : 0 < anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M := by
  rw [anisoLocalStep_def]
  have hc := anisoLocalQuadConst_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε
  positivity

/-- Exact integral energy identity for `anisoStateEnergy` of any order `s : ℕ` along the clamped
3D $\varepsilon$-anisotropic Galerkin flow. -/
theorem anisoGalerkinSol_energy_id {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (s N : ℕ) (a₀ : Fin 3 → Mode3 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀
    let f := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
    anisoStateEnergy L₁ L₂ h ε s N (sol t) - anisoStateEnergy L₁ L₂ h ε s N (sol 0) =
      ∫ r in Ioo 0 t, ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 *
        (2 * ∑ i : Fin 3, epsCompWeight ε i * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re) := by
  intro sol f
  have hlip := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR N).choose_spec
  have hsol_cont : Continuous sol := continuous_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR N a₀
  have hf_cont : Continuous (fun r ↦ f (sol r)) := hlip.continuous.comp hsol_cont
  have hmode_id : ∀ (i : Fin 3) (k : ModeBoxSub N),
      ‖sol t i k‖ ^ 2 - ‖sol 0 i k‖ ^ 2 =
        2 * ∫ r in Ioo 0 t, (f (sol r) i k * starRingEnd ℂ (sol r i k)).re := fun i k ↦ by
    have hint : IntegrableOn (fun r ↦ f (sol r) i k) (Icc 0 t) volume :=
      ((continuous_apply_apply i k).comp hf_cont).continuousOn.integrableOn_Icc
    exact norm_sq_sub_eq_two_integral_complex (a := fun r ↦ sol r i k) hint
      (fun r hr ↦ by
        have h0 : sol 0 i k = a₀ i k.1 := by simp [sol]
        rw [h0]; exact anisoGalerkinSol_eq_add_integral hL₁ hL₂ hh hε0 hε1 hR N a₀ i k hr.1)
      t ⟨ht, le_rfl⟩
  have hint_ik : ∀ (i : Fin 3) (k : ModeBoxSub N),
      IntegrableOn (fun r ↦ epsCompWeight ε i * (modeWeight L₁ L₂ h s k.1 *
        (2 * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re))) (Ioo 0 t) volume := fun i k ↦
    (continuous_const.mul (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp <|
      ((continuous_apply_apply i k).comp hf_cont).mul
      (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hsol_cont)))))
      ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : anisoStateEnergy L₁ L₂ h ε s N (sol t) - anisoStateEnergy L₁ L₂ h ε s N (sol 0) =
      ∑ i : Fin 3, ∑ k : ModeBoxSub N, ∫ r in Ioo 0 t,
        epsCompWeight ε i * (modeWeight L₁ L₂ h s k.1 *
          (2 * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re)) := by
    simp only [anisoStateEnergy_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, hmode_id i k, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [h1]
  have hinner : ∀ i : Fin 3,
      (∑ k : ModeBoxSub N, ∫ r in Ioo 0 t, epsCompWeight ε i * (modeWeight L₁ L₂ h s k.1 *
        (2 * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re))) =
      ∫ r in Ioo 0 t, ∑ k : ModeBoxSub N, epsCompWeight ε i * (modeWeight L₁ L₂ h s k.1 *
        (2 * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re)) := fun i ↦
    (integral_finsetSum _ fun k _ ↦ hint_ik i k).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise-in-time energy-dissipation differential bound of order `m + 1` along the clamped
3D $\varepsilon$-anisotropic Galerkin flow using $\varepsilon$-Leray orthogonality, Coriolis
cancellation, and Young's inequality on $W_{m+1}^2 = W_m W_{m+2}$. -/
theorem anisoGalerkinSol_energy_deriv_le {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (m N : ℕ) {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0) (r : ℝ) :
    let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀
    let f := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
    let x := sol r
    let c := ballRetract R x
    let νmin := min ν₁ (min ν₂ ν₃)
    (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h (m + 1) k.1 *
      (2 * ∑ i : Fin 3, epsCompWeight ε i * (f x i k * starRingEnd ℂ (x i k)).re)) +
      νmin * anisoStateDissip L₁ L₂ h ε (m + 1) N x ≤
    νmin * anisoStateEnergy L₁ L₂ h ε (m + 1) N x +
      νmin⁻¹ * ∑ i : Fin 3, epsCompWeight ε i *
        ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h m k.1 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
            (anisoEmbed N c i) k.1‖ ^ 2 := by
  intro sol f x c νmin
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hdiv_r := (anisoGalerkinSol_symmetries (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR N h0_herm h0_even0 h0_even1 h0_odd2 h0_div r).2.2.2.2
  let Nconv : Fin 3 → Mode3 → ℂ := fun i k ↦
    convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2) (anisoEmbed N c i) k
  have hmode : ∀ k : ModeBoxSub N,
      modeWeight L₁ L₂ h (m + 1) k.1 *
        (2 * ∑ i : Fin 3, epsCompWeight ε i * (f x i k * starRingEnd ℂ (x i k)).re) ≤
      -νmin * modeWeight L₁ L₂ h (m + 1) k.1 * modeFreqSq L₁ L₂ h k.1 *
          (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) +
        νmin * modeWeight L₁ L₂ h (m + 1) k.1 * (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) +
        νmin⁻¹ * modeWeight L₁ L₂ h m k.1 *
          (∑ i : Fin 3, epsCompWeight ε i * ‖Nconv i k.1‖ ^ 2) := by
    intro k
    have hdiv_k : (modeFreq L₁ L₂ h k.1 0 : ℂ) * x 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * x 1 k +
        (modeFreq L₁ L₂ h k.1 2 : ℂ) * x 2 k = 0 := by
      have h := hdiv_r k.1
      rwa [anisoEmbed_apply_of_mem x 0 k.2, anisoEmbed_apply_of_mem x 1 k.2,
        anisoEmbed_apply_of_mem x 2 k.2] at h
    have hinner : ∑ i : Fin 3, (epsCompWeight ε i : ℂ) * f x i k * starRingEnd ℂ (x i k) =
        (∑ i : Fin 3, (epsCompWeight ε i : ℂ) *
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x i k -
            coriolis3DCoeff γ (anisoEmbed N x) i k.1) * starRingEnd ℂ (x i k)) -
        ∑ i : Fin 3, (epsCompWeight ε i : ℂ) * Nconv i k.1 * starRingEnd ℂ (x i k) := by
      have hsub : ∀ i : Fin 3, (epsCompWeight ε i : ℂ) * f x i k * starRingEnd ℂ (x i k) =
          (epsCompWeight ε i : ℂ) * anisoLinear ν₁ ν₂ ν₃ γ L₁ L₂ h ε N x i k *
            starRingEnd ℂ (x i k) -
          (epsCompWeight ε i : ℂ) * anisoBilin L₁ L₂ h ε N c c i k * starRingEnd ℂ (x i k) :=
        fun i ↦ by simp only [f, anisoGalerkinField_def, Pi.sub_apply, c]; ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      congr 1
      · exact leray3DEps_epsInner_eq hε0.ne' k.1 _ (fun j ↦ x j k) hdiv_k
      · exact leray3DEps_epsInner_eq hε0.ne' k.1 _ (fun j ↦ x j k) hdiv_k
    have hre_eq : ∑ i : Fin 3, epsCompWeight ε i * (f x i k * starRingEnd ℂ (x i k)).re =
        -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) -
          ∑ i : Fin 3, epsCompWeight ε i * (Nconv i k.1 * starRingEnd ℂ (x i k)).re := by
      have h1 := congrArg Complex.re hinner
      have hreal : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
        simp [Complex.mul_re]
      simp only [Complex.re_sum, Complex.sub_re, mul_assoc, hreal] at h1
      rw [h1]; congr 1
      have hcor : ∑ i : Fin 3, epsCompWeight ε i *
          (coriolis3DCoeff γ (anisoEmbed N x) i k.1 * starRingEnd ℂ (x i k)).re = 0 := by
        simpa [anisoEmbed_apply_of_mem x _ k.2] using
          coriolis3DCoeff_epsInner_re_eq_zero γ ε (anisoEmbed N x) k.1
      have hvisc : ∑ i : Fin 3, epsCompWeight ε i *
          ((-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x i k -
            coriolis3DCoeff γ (anisoEmbed N x) i k.1) * starRingEnd ℂ (x i k)).re =
          -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) -
          ∑ i : Fin 3, epsCompWeight ε i *
            (coriolis3DCoeff γ (anisoEmbed N x) i k.1 * starRingEnd ℂ (x i k)).re := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_mul, Complex.sub_re, mul_sub]; congr 1
        have hmul : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x i k *
            starRingEnd ℂ (x i k)).re = -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖x i k‖ ^ 2 := by
          rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        rw [hmul]; ring
      rw [hvisc, hcor, sub_zero]
    have hyoung : -2 * modeWeight L₁ L₂ h (m + 1) k.1 *
          (∑ i : Fin 3, epsCompWeight ε i * (Nconv i k.1 * starRingEnd ℂ (x i k)).re) ≤
        νmin⁻¹ * modeWeight L₁ L₂ h m k.1 * (∑ i : Fin 3, epsCompWeight ε i * ‖Nconv i k.1‖ ^ 2) +
          νmin * modeWeight L₁ L₂ h (m + 2) k.1 *
            (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hre_le : -(Nconv i k.1 * starRingEnd ℂ (x i k)).re ≤ ‖Nconv i k.1‖ * ‖x i k‖ := by
        rw [← Complex.neg_re]
        exact (Complex.re_le_norm _).trans_eq (by rw [norm_neg, norm_mul, Complex.norm_conj])
      have hsq : 0 ≤ (Real.sqrt (modeWeight L₁ L₂ h m k.1) * ‖Nconv i k.1‖ -
          νmin * Real.sqrt (modeWeight L₁ L₂ h (m + 2) k.1) * ‖x i k‖) ^ 2 := sq_nonneg _
      have hsr : Real.sqrt (modeWeight L₁ L₂ h m k.1) * Real.sqrt (modeWeight L₁ L₂ h (m + 2) k.1) =
          modeWeight L₁ L₂ h (m + 1) k.1 := by
        rw [← Real.sqrt_mul (modeWeight_pos m k.1).le]
        have heq : modeWeight L₁ L₂ h m k.1 * modeWeight L₁ L₂ h (m + 2) k.1 =
            modeWeight L₁ L₂ h (m + 1) k.1 ^ 2 := by simp only [modeWeight_def]; ring
        rw [heq, Real.sqrt_sq (modeWeight_pos (m + 1) k.1).le]
      have h1 : 2 * νmin * modeWeight L₁ L₂ h (m + 1) k.1 * (‖Nconv i k.1‖ * ‖x i k‖) ≤
          modeWeight L₁ L₂ h m k.1 * ‖Nconv i k.1‖ ^ 2 +
            νmin ^ 2 * modeWeight L₁ L₂ h (m + 2) k.1 * ‖x i k‖ ^ 2 := by
        have hexp : (Real.sqrt (modeWeight L₁ L₂ h m k.1) * ‖Nconv i k.1‖ -
            νmin * Real.sqrt (modeWeight L₁ L₂ h (m + 2) k.1) * ‖x i k‖) ^ 2 =
            modeWeight L₁ L₂ h m k.1 * ‖Nconv i k.1‖ ^ 2 +
              νmin ^ 2 * modeWeight L₁ L₂ h (m + 2) k.1 * ‖x i k‖ ^ 2 -
              2 * νmin * (Real.sqrt (modeWeight L₁ L₂ h m k.1) *
                Real.sqrt (modeWeight L₁ L₂ h (m + 2) k.1)) * (‖Nconv i k.1‖ * ‖x i k‖) := by
          have hs1 : Real.sqrt (modeWeight L₁ L₂ h m k.1) ^ 2 = modeWeight L₁ L₂ h m k.1 :=
            Real.sq_sqrt (modeWeight_pos m k.1).le
          have hs2 : Real.sqrt (modeWeight L₁ L₂ h (m + 2) k.1) ^ 2 =
              modeWeight L₁ L₂ h (m + 2) k.1 := Real.sq_sqrt (modeWeight_pos (m + 2) k.1).le
          rw [sub_sq, mul_pow, mul_pow, mul_pow, hs1, hs2]; ring
        rw [hsr] at hexp; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν_pos.le)
      have hL : νmin⁻¹ * (2 * νmin * modeWeight L₁ L₂ h (m + 1) k.1 * (‖Nconv i k.1‖ * ‖x i k‖)) =
          2 * modeWeight L₁ L₂ h (m + 1) k.1 * (‖Nconv i k.1‖ * ‖x i k‖) := by
        field_simp [hν_pos.ne']
      have hR : νmin⁻¹ * (modeWeight L₁ L₂ h m k.1 * ‖Nconv i k.1‖ ^ 2 +
            νmin ^ 2 * modeWeight L₁ L₂ h (m + 2) k.1 * ‖x i k‖ ^ 2) =
          νmin⁻¹ * modeWeight L₁ L₂ h m k.1 * ‖Nconv i k.1‖ ^ 2 +
            νmin * modeWeight L₁ L₂ h (m + 2) k.1 * ‖x i k‖ ^ 2 := by field_simp [hν_pos.ne']
      have h3 : -2 * modeWeight L₁ L₂ h (m + 1) k.1 * (Nconv i k.1 * starRingEnd ℂ (x i k)).re ≤
          νmin⁻¹ * modeWeight L₁ L₂ h m k.1 * ‖Nconv i k.1‖ ^ 2 +
            νmin * modeWeight L₁ L₂ h (m + 2) k.1 * ‖x i k‖ ^ 2 := by
        have hmw_nn := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) (m + 1) k.1).le
        have h4 := mul_le_mul_of_nonneg_left hre_le
          (show 0 ≤ 2 * modeWeight L₁ L₂ h (m + 1) k.1 by linarith)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h3 (epsCompWeight_nonneg ε i)
      linarith only [h5]
    have hmw2 : modeWeight L₁ L₂ h (m + 2) k.1 =
        modeWeight L₁ L₂ h (m + 1) k.1 +
          modeWeight L₁ L₂ h (m + 1) k.1 * modeFreqSq L₁ L₂ h k.1 := by
      simp only [modeWeight_def, pow_succ]; ring
    have hvisc_lb := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
      L₁ L₂ h k.1
    have hsum_nn : 0 ≤ ∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i) (sq_nonneg _)
    have hv_term : -2 * modeWeight L₁ L₂ h (m + 1) k.1 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
          (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) ≤
        -2 * νmin * modeWeight L₁ L₂ h (m + 1) k.1 * modeFreqSq L₁ L₂ h k.1 *
          (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) := by
      have hmw_nn := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) (m + 1) k.1).le
      nlinarith [mul_le_mul_of_nonneg_right hvisc_lb hsum_nn]
    rw [hre_eq]
    have hmw2_mul : νmin * modeWeight L₁ L₂ h (m + 2) k.1 *
          (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) =
        νmin * modeWeight L₁ L₂ h (m + 1) k.1 * (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) +
          νmin * modeWeight L₁ L₂ h (m + 1) k.1 * modeFreqSq L₁ L₂ h k.1 *
            (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2) := by rw [hmw2]; ring
    linarith only [hyoung, hv_term, hmw2_mul]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmode k
  simp only [Finset.sum_add_distrib] at hsum
  have hD : (∑ k : ModeBoxSub N, -νmin * modeWeight L₁ L₂ h (m + 1) k.1 * modeFreqSq L₁ L₂ h k.1 *
        (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2)) =
      -νmin * anisoStateDissip L₁ L₂ h ε (m + 1) N x := by
    rw [anisoStateDissip_def, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hE : (∑ k : ModeBoxSub N, νmin * modeWeight L₁ L₂ h (m + 1) k.1 *
        (∑ i : Fin 3, epsCompWeight ε i * ‖x i k‖ ^ 2)) =
      νmin * anisoStateEnergy L₁ L₂ h ε (m + 1) N x := by
    rw [anisoStateEnergy_def, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hN : (∑ k : ModeBoxSub N, νmin⁻¹ * modeWeight L₁ L₂ h m k.1 *
        (∑ i : Fin 3, epsCompWeight ε i * ‖Nconv i k.1‖ ^ 2)) =
      νmin⁻¹ * ∑ i : Fin 3, epsCompWeight ε i *
        ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h m k.1 * ‖Nconv i k.1‖ ^ 2 := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hD, hE, hN] at hsum
  linarith only [hsum]

/-- Integral $H^2$ energy inequality for the clamped 3D $\varepsilon$-anisotropic Galerkin flow. -/
theorem anisoGalerkinSol_h2_integral_ineq {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (N : ℕ) {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) hL₁ hL₂ hh hε0 hε1 hR N a₀
    anisoStateEnergy L₁ L₂ h ε 2 N (sol t) +
        min ν₁ (min ν₂ ν₃) * ∫ r in Ioo 0 t, anisoStateDissip L₁ L₂ h ε 2 N (sol r) ≤
      anisoStateEnergy L₁ L₂ h ε 2 N (sol 0) +
        anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε *
          ∫ r in Ioo 0 t, (1 + anisoStateEnergy L₁ L₂ h ε 2 N (sol r)) ^ 2 := by
  intro sol
  let f := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
  let νmin := min ν₁ (min ν₂ ν₃)
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hsol_cont : Continuous sol := continuous_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR N a₀
  have hlip := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR N).choose_spec
  have hf_cont : Continuous (fun r ↦ f (sol r)) := hlip.continuous.comp hsol_cont
  have hpt : ∀ r : ℝ,
      (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
        (2 * ∑ i : Fin 3, epsCompWeight ε i * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re)) +
      νmin * anisoStateDissip L₁ L₂ h ε 2 N (sol r) ≤
      anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε *
        (1 + anisoStateEnergy L₁ L₂ h ε 2 N (sol r)) ^ 2 := by
    intro r
    set x := sol r
    set c := ballRetract R x
    have hbase := anisoGalerkinSol_energy_deriv_le (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hR
      1 N h0_herm h0_even0 h0_even1 h0_odd2 h0_div r
    have hx_herm := (anisoGalerkinSol_symmetries (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      hL₁ hL₂ hh hε0 hε1 hR N h0_herm h0_even0 h0_even1 h0_odd2 h0_div r).1
    have hc_herm : ∀ i k, anisoEmbed N c i (-k) = starRingEnd ℂ (anisoEmbed N c i k) := by
      have hxH : anisoHermCLM N x = x := by
        ext i k; simp only [anisoHermCLM_apply]
        have h := hx_herm i (-k.1)
        rw [neg_neg, anisoEmbed_apply_of_mem x i k.2,
          anisoEmbed_apply_of_mem x i (neg_mem_modeBox k.2)] at h
        exact h.symm
      have hcH : anisoHermCLM N c = c := by
        change (anisoHermCLM N).toLinearMap (ballRetract R x) = ballRetract R x
        rw [ballRetract_comm_norm_preserving (anisoHermCLM N).toLinearMap (anisoHermCLM_norm N) R x]
        exact congrArg (ballRetract R) hxH
      intro i k
      have h := anisoEmbed_anisoHermCLM N c i (-k)
      rw [hcH, neg_neg] at h; exact h
    have hN_i : ∀ i : Fin 3,
        (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 1 k.1 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
            (anisoEmbed N c i) k.1‖ ^ 2) ≤
        3 * h1ProdConst L₁ L₂ h * ((ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 2 N c) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c i k‖ ^ 2) := fun i ↦ by
      have hsupp_c : ∀ j k, k ∉ modeBox N → anisoEmbed N c j k = 0 :=
        fun j _ hk ↦ anisoEmbed_apply_of_not_mem c j hk
      have hconv_supp : ∀ k, k ∉ modeBox (2 * N) →
          convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
            (anisoEmbed N c i) k = 0 := fun k hk ↦ by
        rw [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one]
        have hdi : ∀ r m, m ∉ modeBox N → fourierDerivCoeff L₁ L₂ h r (anisoEmbed N c i) m = 0 :=
          fun r m hm ↦ by rw [fourierDerivCoeff_def, hsupp_c i m hm, mul_zero]
        have h0 := fourierConv_eq_zero_of_not_mem_two (hsupp_c 0) (hdi 0) hk
        have h1 := fourierConv_eq_zero_of_not_mem_two (hsupp_c 1) (hdi 1) hk
        have h2 := fourierConv_eq_zero_of_not_mem_two (hsupp_c 2) (hdi 2) hk
        rw [h0, h1, h2]; ring
      have hle_tsum : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 1 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
              (anisoEmbed N c i) k.1‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
              (anisoEmbed N c i) k‖ ^ 2 := by
        rw [Finset.sum_coe_sort (modeBox N) (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
            (anisoEmbed N c i) k‖ ^ 2)]
        exact (summable_modeWeight_of_finSupport 1 hconv_supp).sum_le_tsum (modeBox N) fun k _ ↦
          mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
      have hcb : (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
              (anisoEmbed N c i) k‖ ^ 2) ≤
          3 * h1ProdConst L₁ L₂ h *
            ((∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c 0 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c 1 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c 2 k‖ ^ 2)) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c i k‖ ^ 2) := by
        simpa [anisoHoriz_zero, anisoHoriz_one] using convect3DCoeff_h1_bound_h2_h2 hL₁ hL₂ hh
          (fun j ↦ hsupp_c j.castSucc) (hsupp_c 2) (hsupp_c i)
          (fun j ↦ hc_herm j.castSucc) (hc_herm 2) (hc_herm i)
      have hunw := anisoStateEnergy_unweighted_le (L₁ := L₁) (L₂ := L₂) (h := h) hε0 hε1 2 N c
      have hhp := h1ProdConst_nonneg hL₁ hL₂ hh
      exact (hle_tsum.trans hcb).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hunw (by positivity))
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
    have hN_sum : (∑ i : Fin 3, epsCompWeight ε i *
          ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 1 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N c)) (anisoEmbed N c 2)
              (anisoEmbed N c i) k.1‖ ^ 2) ≤
        3 * h1ProdConst L₁ L₂ h * (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 2 N x ^ 2 := by
      have h1 : _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
          (3 * h1ProdConst L₁ L₂ h * ((ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 2 N c) *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c i k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hN_i i) (epsCompWeight_nonneg ε i)
      have h2 : (∑ i : Fin 3, epsCompWeight ε i *
            (3 * h1ProdConst L₁ L₂ h * ((ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 2 N c) *
              ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c i k‖ ^ 2)) =
          3 * h1ProdConst L₁ L₂ h * (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 2 N c ^ 2 := by
        set Ec := anisoStateEnergy L₁ L₂ h ε 2 N c
        have hrew : (∑ i : Fin 3, epsCompWeight ε i *
              (3 * h1ProdConst L₁ L₂ h * ((ε ^ 2)⁻¹ * Ec) *
                ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c i k‖ ^ 2)) =
            3 * h1ProdConst L₁ L₂ h * ((ε ^ 2)⁻¹ * Ec) *
              ∑ i : Fin 3, epsCompWeight ε i *
                ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N c i k‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew, ← anisoStateEnergy_eq_tsum L₁ L₂ h ε 2 N c]; ring
      have hcl := anisoStateEnergy_clampBall_le L₁ L₂ h ε hR 2 N x
      have hcl_sq : anisoStateEnergy L₁ L₂ h ε 2 N c ^ 2 ≤ anisoStateEnergy L₁ L₂ h ε 2 N x ^ 2 :=
        pow_le_pow_left₀ (anisoStateEnergy_nonneg L₁ L₂ h ε 2 N c) hcl 2
      have hhp := h1ProdConst_nonneg hL₁ hL₂ hh
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hcl_sq (by positivity))
    have hE_nn := anisoStateEnergy_nonneg L₁ L₂ h ε 2 N x
    have hhp := h1ProdConst_nonneg hL₁ hL₂ hh
    have hN_sc := mul_le_mul_of_nonneg_left hN_sum (inv_nonneg.mpr hν_pos.le)
    have hrew : νmin⁻¹ * (3 * h1ProdConst L₁ L₂ h * (ε ^ 2)⁻¹ *
          anisoStateEnergy L₁ L₂ h ε 2 N x ^ 2) =
        (3 * h1ProdConst L₁ L₂ h / (νmin * ε ^ 2)) * anisoStateEnergy L₁ L₂ h ε 2 N x ^ 2 := by
      field_simp [hν_pos.ne', hε0.ne']
    rw [anisoLocalQuadConst_def]
    have hc2_nn : 0 ≤ 3 * h1ProdConst L₁ L₂ h / (νmin * ε ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show anisoStateEnergy L₁ L₂ h ε 2 N x ≤
        (1 + anisoStateEnergy L₁ L₂ h ε 2 N x) ^ 2 by nlinarith) hν_pos.le,
      mul_le_mul_of_nonneg_left (show anisoStateEnergy L₁ L₂ h ε 2 N x ^ 2 ≤
        (1 + anisoStateEnergy L₁ L₂ h ε 2 N x) ^ 2 by nlinarith) hc2_nn]
  have hcont_E : Continuous (fun r ↦ anisoStateEnergy L₁ L₂ h ε 2 N (sol r)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2))
  have hcont_D : Continuous (fun r ↦ anisoStateDissip L₁ L₂ h ε 2 N (sol r)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2))
  have hcont_L : Continuous (fun r ↦ ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
      (2 * ∑ i : Fin 3, epsCompWeight ε i * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re)) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (Complex.continuous_re.comp <|
        ((continuous_apply_apply i k).comp hf_cont).mul
        (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hsol_cont)))))
  have hint_L := (hcont_L.continuousOn.integrableOn_Icc (a := 0) (b := t) (μ := volume)).mono_set
    Ioo_subset_Icc_self
  have hint_D := ((hcont_D.const_mul νmin).continuousOn.integrableOn_Icc (a := 0) (b := t)
    (μ := volume)).mono_set Ioo_subset_Icc_self
  have hint_R := (((((continuous_const (y := (1 : ℝ))).add hcont_E).pow 2).const_mul
    (anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε)).continuousOn.integrableOn_Icc (a := 0) (b := t)
    (μ := volume)).mono_set Ioo_subset_Icc_self
  have hmono := setIntegral_mono_on (hint_L.add hint_D) hint_R measurableSet_Ioo fun r _ ↦ hpt r
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_L hint_D, integral_const_mul, integral_const_mul] at hmono
  have hid := anisoGalerkinSol_energy_id (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR 2 N a₀ ht
  simp only [Pi.pow_apply, Pi.add_apply] at hmono
  dsimp only [νmin, sol, f] at hmono hid ⊢
  linarith only [hmono, hid]

/-- Uniform-in-`N` local $H^2$ bound, automatic unclamping, and $L^2(0, \delta; H^3)$ bound for
the 3D $\varepsilon$-anisotropic Galerkin approximations on `[0, anisoLocalStep]`. -/
theorem anisoGalerkinSol_uniform_bounds {ν₁ ν₂ ν₃ γ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    (h0_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2)
    (h0_le : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2) ≤ M) (N : ℕ) :
    let δ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M
    let R := ε⁻¹ * Real.sqrt (2 * M + 1)
    let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (R := R) hL₁ hL₂ hh hε0 hε1 (by positivity) N a₀
    (∀ t ∈ Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 2 N (sol t) ≤ 2 * M + 1) ∧
    (∀ t ∈ Icc 0 δ, ballRetract R (sol t) = sol t) ∧
    ∫ r in Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 3 N (sol r) ≤
      (δ + (min ν₁ (min ν₂ ν₃))⁻¹) * (2 * M + 1) := by
  intro δ R sol
  have hν_pos : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hC_pos := anisoLocalQuadConst_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0
  have hδ_pos := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM
  have hR_nn : 0 ≤ R := by positivity
  have hsol_cont : Continuous sol := continuous_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR_nn N a₀
  have hE_cont : Continuous (fun t ↦ anisoStateEnergy L₁ L₂ h ε 2 N (sol t)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2))
  have hD_cont : Continuous (fun t ↦ anisoStateDissip L₁ L₂ h ε 2 N (sol t)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2))
  have hE0 : anisoStateEnergy L₁ L₂ h ε 2 N (sol 0) ≤ M := by
    rw [show sol 0 = anisoTrunc N a₀ from anisoGalerkinSol_zero hL₁ hL₂ hh hε0 hε1 hR_nn N a₀]
    exact (anisoStateEnergy_anisoTrunc_le L₁ L₂ h ε 2 N h0_h2).trans h0_le
  have hE_le : ∀ t ∈ Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 2 N (sol t) ≤ 2 * M + 1 := by
    refine quadratic_escape_bound hM hC_pos le_rfl hE_cont.continuousOn
      (fun t _ ↦ anisoStateEnergy_nonneg L₁ L₂ h ε 2 N (sol t)) hE0 fun t ht ↦ ?_
    have hineq := anisoGalerkinSol_h2_integral_ineq (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
      hR_nn N h0_herm h0_even0 h0_even1 h0_odd2 h0_div ht.1
    have hd_nn : 0 ≤ ∫ r in Ioo 0 t, anisoStateDissip L₁ L₂ h ε 2 N (sol r) :=
      setIntegral_nonneg measurableSet_Ioo fun r _ ↦ anisoStateDissip_nonneg L₁ L₂ h ε 2 N (sol r)
    nlinarith
  have hunclamp : ∀ t ∈ Icc 0 δ, ballRetract R (sol t) = sol t := fun t ht ↦ by
    refine ballRetract_eq_self ?_
    have hsq := (eps_sq_mul_norm_sq_le_anisoStateEnergy hε0 hε1 2 N (sol t)).trans (hE_le t ht)
    have h1 : ε * ‖sol t‖ ≤ Real.sqrt (2 * M + 1) :=
      (Real.le_sqrt (by positivity) (by linarith)).mpr (by rw [mul_pow]; exact hsq)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at h2
  refine ⟨hE_le, hunclamp, ?_⟩
  have hineqδ := anisoGalerkinSol_h2_integral_ineq (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
    hR_nn N h0_herm h0_even0 h0_even1 h0_odd2 h0_div hδ_pos.le
  have hsq_le : (∫ r in Ioo 0 δ, (1 + anisoStateEnergy L₁ L₂ h ε 2 N (sol r)) ^ 2) ≤
      δ * (2 * M + 2) ^ 2 := by
    calc ∫ r in Ioo 0 δ, (1 + anisoStateEnergy L₁ L₂ h ε 2 N (sol r)) ^ 2
        ≤ ∫ _ in Ioo 0 δ, (2 * M + 2) ^ 2 := by
          refine setIntegral_mono_on (((continuous_const.add hE_cont).pow 2
            ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo fun r hr ↦
            pow_le_pow_left₀ (by linarith [anisoStateEnergy_nonneg L₁ L₂ h ε 2 N (sol r)])
              (by linarith [hE_le r ⟨hr.1.le, hr.2.le⟩]) 2
      _ = δ * (2 * M + 2) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul]
  have hCδ : anisoLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h ε * (δ * (2 * M + 2) ^ 2) = (M + 1) / 2 := by
    dsimp only [δ, anisoLocalStep]
    field_simp [hC_pos.ne', (show (0 : ℝ) < M + 1 by linarith).ne']; ring
  have hD_int_le : (∫ r in Ioo 0 δ, anisoStateDissip L₁ L₂ h ε 2 N (sol r)) ≤
      (min ν₁ (min ν₂ ν₃))⁻¹ * (2 * M + 1) := by
    have hEδ_nn := anisoStateEnergy_nonneg L₁ L₂ h ε 2 N (sol δ)
    have h1 : min ν₁ (min ν₂ ν₃) * ∫ r in Ioo 0 δ, anisoStateDissip L₁ L₂ h ε 2 N (sol r) ≤
        2 * M + 1 := by
      have := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hν_pos.ne', one_mul] at h2
  have hE_int_le : (∫ r in Ioo 0 δ, anisoStateEnergy L₁ L₂ h ε 2 N (sol r)) ≤ δ * (2 * M + 1) := by
    calc ∫ r in Ioo 0 δ, anisoStateEnergy L₁ L₂ h ε 2 N (sol r)
        ≤ ∫ _ in Ioo 0 δ, (2 * M + 1) :=
          setIntegral_mono_on (hE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo fun r hr ↦
            hE_le r ⟨hr.1.le, hr.2.le⟩
      _ = δ * (2 * M + 1) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul]
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  have hrew : (fun r ↦ anisoStateEnergy L₁ L₂ h ε 3 N (sol r)) =
      fun r ↦ anisoStateEnergy L₁ L₂ h ε 2 N (sol r) + anisoStateDissip L₁ L₂ h ε 2 N (sol r) :=
    funext fun r ↦ anisoStateEnergy_succ_eq_add_dissip L₁ L₂ h ε 2 N (sol r)
  rw [hrew, integral_add (hE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hD_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  linarith

end AnisoUniformLocalBounds

/-! ### 2. Instantaneous $t \cdot E_3^\varepsilon(t)$ parabolic smoothing -/

section AnisoParabolicSmoothing

/-- Exponential Grönwall growth rate in the $t \cdot E_3^\varepsilon(t)$ parabolic smoothing bound
on `[0, anisoLocalStep]`. -/
def anisoSmoothRate (ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ) : ℝ :=
  min ν₁ (min ν₂ ν₃) + 192 * sobolevConst L₁ L₂ h * (2 * M + 1) / (min ν₁ (min ν₂ ν₃) * ε ^ 2)

@[simp] theorem anisoSmoothRate_def (ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ) :
    anisoSmoothRate ν₁ ν₂ ν₃ L₁ L₂ h ε M =
      min ν₁ (min ν₂ ν₃) +
        192 * sobolevConst L₁ L₂ h * (2 * M + 1) / (min ν₁ (min ν₂ ν₃) * ε ^ 2) := rfl

theorem anisoSmoothRate_nonneg {ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hε : 0 < ε) (hM : 0 ≤ M) :
    0 ≤ anisoSmoothRate ν₁ ν₂ ν₃ L₁ L₂ h ε M := by
  rw [anisoSmoothRate_def]
  have hν : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hS := sobolevConst_nonneg L₁ L₂ h
  positivity

/-- Uniform-in-`N` constant bounding $t \cdot E_3^\varepsilon(u^N(t))$ on `[0, anisoLocalStep]`. -/
def anisoSmoothConst (ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ) : ℝ :=
  (anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M + (min ν₁ (min ν₂ ν₃))⁻¹) * (2 * M + 1) *
    Real.exp (anisoSmoothRate ν₁ ν₂ ν₃ L₁ L₂ h ε M * anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M)

@[simp] theorem anisoSmoothConst_def (ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ) :
    anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M =
      (anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M + (min ν₁ (min ν₂ ν₃))⁻¹) * (2 * M + 1) *
        Real.exp (anisoSmoothRate ν₁ ν₂ ν₃ L₁ L₂ h ε M *
          anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M) := rfl

theorem anisoSmoothConst_nonneg {ν₁ ν₂ ν₃ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) (hM : 0 ≤ M) :
    0 ≤ anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M := by
  rw [anisoSmoothConst_def]
  have hν : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hδ := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε hM
  positivity

/-- Uniform-in-`N` instantaneous parabolic smoothing $t \cdot E_3^\varepsilon(u^N(t)) \le C$ on
`[0, anisoLocalStep]`, guaranteeing immediate $H^3$ regularity of the limiting 3D velocity for
every $t > 0$. -/
theorem anisoGalerkinSol_h3_smoothing {ν₁ ν₂ ν₃ γ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    (h0_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2)
    (h0_le : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2) ≤ M) (N : ℕ) :
    let δ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M
    let R := ε⁻¹ * Real.sqrt (2 * M + 1)
    let sol := anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (R := R) hL₁ hL₂ hh hε0 hε1 (by positivity) N a₀
    ∀ t ∈ Icc 0 δ, t * anisoStateEnergy L₁ L₂ h ε 3 N (sol t) ≤
      anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M := by
  intro δ R sol
  have hν_pos : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hδ_pos := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨hE2_le, hunclamp, hE3_int⟩ := anisoGalerkinSol_uniform_bounds (γ := γ)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM h0_herm h0_even0 h0_even1 h0_odd2 h0_div h0_h2 h0_le N
  let f := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
  let νmin := min ν₁ (min ν₂ ν₃)
  let Asm := anisoSmoothRate ν₁ ν₂ ν₃ L₁ L₂ h ε M
  let E3 : ℝ → ℝ := fun r ↦ anisoStateEnergy L₁ L₂ h ε 3 N (sol r)
  let D3 : ℝ → ℝ := fun r ↦ anisoStateDissip L₁ L₂ h ε 3 N (sol r)
  let g3 : ℝ → ℝ := fun r ↦ ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 3 k.1 *
    (2 * ∑ i : Fin 3, epsCompWeight ε i * (f (sol r) i k * starRingEnd ℂ (sol r i k)).re)
  let y : ℝ → ℝ := fun r ↦ r * E3 r
  have hsol_cont : Continuous sol := continuous_anisoGalerkinSol hL₁ hL₂ hh hε0 hε1 hR_nn N a₀
  have hlip := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    hL₁ hL₂ hh hε0 hε1 hR_nn N).choose_spec
  have hf_cont : Continuous (fun r ↦ f (sol r)) := hlip.continuous.comp hsol_cont
  have hE3_cont : Continuous E3 :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2))
  have hD3_cont : Continuous D3 :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2))
  have hg3_cont : Continuous g3 :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (Complex.continuous_re.comp <|
        ((continuous_apply_apply i k).comp hf_cont).mul
        (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hsol_cont)))))
  have hy_cont : Continuous y := continuous_id.mul hE3_cont
  have hy_prod : ∀ t ∈ Icc 0 δ, y t = ∫ s in Ioo 0 t, (E3 s + s * g3 s) := by
    have hprod := integral_prod_rule_of_eq_integral (T := δ)
      (f := id) (f' := fun _ ↦ (1 : ℝ)) (g := E3) (g' := g3)
      continuousOn_const.integrableOn_Icc hg3_cont.continuousOn.integrableOn_Icc
      (fun t ht ↦ by
        simp only [id, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal ht.1, smul_eq_mul, mul_one, zero_add])
      (fun t ht ↦ by
        have hid := anisoGalerkinSol_energy_id (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
          hL₁ hL₂ hh hε0 hε1 hR_nn 3 N a₀ ht.1
        dsimp only [E3, g3, sol, f] at hid ⊢; linarith only [hid])
    intro t ht
    have h := hprod t ht
    simp only [id, zero_mul, sub_zero, one_mul] at h
    exact h
  have hg3_le : ∀ s ∈ Icc 0 δ, g3 s + νmin * D3 s ≤ Asm * E3 s := fun s hs ↦ by
    have hbase := anisoGalerkinSol_energy_deriv_le (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hR_nn
      2 N h0_herm h0_even0 h0_even1 h0_odd2 h0_div s
    have hcl : ballRetract R (sol s) = sol s := hunclamp s hs
    have hsupp : ∀ j k, k ∉ modeBox N → anisoEmbed N (sol s) j k = 0 :=
      fun j _ hk ↦ anisoEmbed_apply_of_not_mem (sol s) j hk
    have hNi : ∀ i : Fin 3,
        (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (sol s))) (anisoEmbed N (sol s) 2)
            (anisoEmbed N (sol s) i) k.1‖ ^ 2) ≤
        192 * sobolevConst L₁ L₂ h * ((ε ^ 2)⁻¹ * (2 * M + 1)) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖anisoEmbed N (sol s) i k‖ ^ 2) := fun i ↦ by
      have hcb := (convect3DCoeff_h2_bound hL₁ hL₂ hh
        (fun j ↦ summable_modeWeight_of_finSupport 2 (hsupp j.castSucc))
        (summable_modeWeight_of_finSupport 2 (hsupp 2))
        (summable_modeWeight_of_finSupport 3 (hsupp i)))
      have hle_tsum : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (sol s))) (anisoEmbed N (sol s) 2)
              (anisoEmbed N (sol s) i) k.1‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (sol s))) (anisoEmbed N (sol s) 2)
              (anisoEmbed N (sol s) i) k‖ ^ 2 := by
        rw [Finset.sum_coe_sort (modeBox N) (fun k ↦ modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (sol s))) (anisoEmbed N (sol s) 2)
            (anisoEmbed N (sol s) i) k‖ ^ 2)]
        exact hcb.1.sum_le_tsum (modeBox N) fun k _ ↦
          mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
      have hcb2 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (sol s))) (anisoEmbed N (sol s) 2)
              (anisoEmbed N (sol s) i) k‖ ^ 2) ≤
          192 * sobolevConst L₁ L₂ h *
            ((∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N (sol s) 0 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N (sol s) 1 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖anisoEmbed N (sol s) 2 k‖ ^ 2)) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖anisoEmbed N (sol s) i k‖ ^ 2) := by
        simpa [anisoHoriz_zero, anisoHoriz_one] using hcb.2
      have hunw := (anisoStateEnergy_unweighted_le (L₁ := L₁) (L₂ := L₂) (h := h) hε0 hε1 2 N
        (sol s)).trans (mul_le_mul_of_nonneg_left (hE2_le s hs) (by positivity))
      have hS := sobolevConst_nonneg L₁ L₂ h
      exact (hle_tsum.trans hcb2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hunw (by positivity))
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)))
    have hNsum : (∑ i : Fin 3, epsCompWeight ε i *
          ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (anisoEmbed N (sol s))) (anisoEmbed N (sol s) 2)
              (anisoEmbed N (sol s) i) k.1‖ ^ 2) ≤
        192 * sobolevConst L₁ L₂ h * ((ε ^ 2)⁻¹ * (2 * M + 1)) * E3 s := by
      have h1 : _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
          (192 * sobolevConst L₁ L₂ h * ((ε ^ 2)⁻¹ * (2 * M + 1)) *
            ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖anisoEmbed N (sol s) i k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hNi i) (epsCompWeight_nonneg ε i)
      refine h1.trans_eq ?_
      rw [show E3 s = ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖anisoEmbed N (sol s) i k‖ ^ 2 from
          anisoStateEnergy_eq_tsum L₁ L₂ h ε 3 N (sol s), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsc := mul_le_mul_of_nonneg_left hNsum (inv_nonneg.mpr hν_pos.le)
    have hrew : νmin⁻¹ * (192 * sobolevConst L₁ L₂ h * ((ε ^ 2)⁻¹ * (2 * M + 1)) * E3 s) =
        (192 * sobolevConst L₁ L₂ h * (2 * M + 1) / (νmin * ε ^ 2)) * E3 s := by
      field_simp [hν_pos.ne', hε0.ne']
    dsimp only [g3, D3, E3, Asm, anisoSmoothRate, νmin, sol, f] at hbase hsc hrew ⊢
    rw [hcl] at hbase
    linarith only [hbase, hsc, hrew]
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := y) hy_cont.continuousOn
  have hgron := gronwall_integral_with_dissipation (T := δ) (M := My)
    (y := y) (d := fun s ↦ νmin * s * D3 s) (a := fun _ ↦ Asm) (b := E3)
    (fun t ht ↦ (le_abs_self (y t)).trans (hMy t ht))
    (fun t ht ↦ mul_nonneg (mul_nonneg hν_pos.le ht.1)
      (anisoStateDissip_nonneg L₁ L₂ h ε 3 N (sol t)))
    (fun _ _ ↦ anisoSmoothRate_nonneg hν₁ hν₂ hν₃ hε0 hM)
    (fun t _ ↦ anisoStateEnergy_nonneg L₁ L₂ h ε 3 N (sol t))
    continuousOn_const.integrableOn_Icc
    hE3_cont.continuousOn.integrableOn_Icc
    (continuous_const.mul hy_cont).continuousOn.integrableOn_Icc
    (fun t ht ↦ by
      have hint_L1 : IntegrableOn (fun s ↦ E3 s + s * g3 s) (Ioo 0 t) volume :=
        ((hE3_cont.add (continuous_id.mul hg3_cont)).continuousOn.integrableOn_Icc
          (a := 0) (b := t) (μ := volume)).mono_set Ioo_subset_Icc_self
      have hint_L2 : IntegrableOn (fun s ↦ νmin * s * D3 s) (Ioo 0 t) volume :=
        (((continuous_const.mul continuous_id).mul hD3_cont).continuousOn.integrableOn_Icc
          (a := 0) (b := t) (μ := volume)).mono_set Ioo_subset_Icc_self
      have hint_R1 : IntegrableOn E3 (Ioo 0 t) volume :=
        (hE3_cont.continuousOn.integrableOn_Icc (a := 0) (b := t) (μ := volume)).mono_set
          Ioo_subset_Icc_self
      have hint_R2 : IntegrableOn (fun s ↦ Asm * y s) (Ioo 0 t) volume :=
        ((continuous_const.mul hy_cont).continuousOn.integrableOn_Icc
          (a := 0) (b := t) (μ := volume)).mono_set Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on (hint_L1.add hint_L2) (hint_R1.add hint_R2)
        measurableSet_Ioo fun s hs ↦ by
          have hgs := hg3_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩
          have hmul := mul_le_mul_of_nonneg_left hgs hs.1.le
          simp only [Pi.add_apply, y]; linarith
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint_L1 hint_L2, integral_add hint_R1 hint_R2] at hmono
      have hy0 : y 0 = 0 := by simp [y]
      rw [hy_prod t ht, hy0, zero_add]; exact hmono)
  intro t ht
  have hgt := hgron t ht
  have hd_nn : 0 ≤ ∫ s in Ioo 0 t, νmin * s * D3 s :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (mul_nonneg hν_pos.le hs.1.le) (anisoStateDissip_nonneg L₁ L₂ h ε 3 N (sol s))
  have hy0 : y 0 = 0 := by simp [y]
  have hE3_t : (∫ s in Ioo 0 t, E3 s) ≤ (δ + νmin⁻¹) * (2 * M + 1) := by
    have hsub := setIntegral_mono_set
      (hE3_cont.continuousOn.integrableOn_Icc (a := 0) (b := δ) (μ := volume))
      (ae_of_all _ fun s ↦ anisoStateEnergy_nonneg L₁ L₂ h ε 3 N (sol s))
      (Eventually.of_forall (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    exact hsub.trans hE3_int
  have hexp_le : Real.exp (∫ _ in Ioo 0 t, Asm) ≤ Real.exp (Asm * δ) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.1, smul_eq_mul, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
      (anisoSmoothRate_nonneg hν₁ hν₂ hν₃ hε0 hM))
  rw [hy0, zero_add] at hgt
  have hprod_le : (∫ s in Ioo 0 t, E3 s) * Real.exp (∫ _ in Ioo 0 t, Asm) ≤
      anisoSmoothConst ν₁ ν₂ ν₃ L₁ L₂ h ε M := by
    rw [anisoSmoothConst_def]
    exact mul_le_mul hE3_t hexp_le (Real.exp_pos _).le (by positivity)
  exact (show y t ≤ y t + ∫ s in Ioo 0 t, νmin * s * D3 s by linarith).trans (hgt.trans hprod_le)

end AnisoParabolicSmoothing

end TauCeti.PDE

end

end
